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
# Busy Beaver Machine `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_HHH0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# Holdout `797:#371 / 608:#281` (`1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`) — Official One-Sided Word-Stack Reduction

Standalone kernel-verified `HasOneSidedWordStackReduction target_tm` witness (`5` modes, `(3 + 3)` tokens,
`ndDfaStates = 0 ≤ 47`, bilateral `PopsTop` 6-cell word sweeps):
- **5 nullary control modes (`StackMode`, `5 ≤ 6`):** `mB1`, `mB0`, `mC1`, `mC0`, `mD`,
  eliminating TM states `0, 4, 5` (`q_elim = 5`).
- **Nowhere-dense word-stack side (`L`, `NoFactor [0, 0, 1]`):** `L1 = [1]`, `L10 = [1, 0]`, `L50 = [1, 1, 1, 1, 1, 0]` (`t_L = .L50`).
- **Dense word-stack side (`R`):** `Z = [0]`, `O = [1]`, `W = [1, 0, 0, 1, 1, 1]` (`t_R = .W`).
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** sliding-window head/window/tail checks only.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- ============================================================================

inductive StackMode
  | mB1
  | mB0
  | mC1
  | mC0
  | mD
  deriving DecidableEq, Repr

inductive TokL
  | L1
  | L10
  | L50
  deriving DecidableEq, Repr

inductive TokR
  | Z
  | O
  | W
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL (_ : StackMode) : List (TokL × WordStackCountTag) → Bool
  | [] => false
  | _ => true

def headOkR (_ : StackMode) (_ : List (TokR × WordStackCountTag)) : Bool := true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L1, _), (.L1, _), _ => false
  | (.L10, _), (.L10, _), _ => false
  | (.L50, _), (.L50, _), _ => false
  | (.L1, _), (.L50, _), _ => false
  | (.L1, (c₁, _)), (.L10, _), _ => !(Nat.beq c₁.val 3)
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.L1, _) => true
  | _ => false

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.Z, _), (.Z, _), _ => false
  | (.O, _), (.O, _), _ => false
  | (.W, _), (.W, _), _ => false
  | (.O, _), (.Z, (c₂, _)), some (.O, (c₃, _)) => !(Nat.beq c₂.val 1 && Nat.ble 2 c₃.val)
  | (.W, _), (.Z, (c₂, _)), some (.O, (c₃, _)) => !(Nat.beq c₂.val 1 && Nat.ble 2 c₃.val)
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.Z, _) => false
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

def divMod2 : ℕ → ℕ × Bool
  | 0 => (0, false)
  | n + 1 =>
      let p := divMod2 n
      if p.2 then (p.1 + 1, false) else (p.1, true)

def divMod3 : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
      let p := divMod3 n
      match p.2 with
      | 0 => (p.1, 1)
      | 1 => (p.1, 2)
      | _ => (p.1 + 1, 0)

def decND10 (d : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (.L10, d') :: rest

def decND50 (d : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (.L50, d') :: rest

def pushND10_1 : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L10, d) :: rest => (.L10, d + 1) :: rest
  | xs => (.L10, 0) :: xs

def pushND50 (k : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match k with
  | 0 => xs
  | k' + 1 =>
      match xs with
      | (.L50, d) :: rest => (.L50, d + k' + 1) :: rest
      | _ => (.L50, k') :: xs

def pushND1 (c : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match c with
  | 0 => xs
  | c' + 1 =>
      match xs with
      | [] => [(.L1, c')]
      | (.L1, d₀) :: rest =>
          if Nat.beq (d₀ + c' + 1) 3 then
            match rest with
            | (.L10, e) :: rest2 => pushND50 1 (decND10 e rest2)
            | _ => (.L1, 3) :: rest
          else
            (.L1, d₀ + c' + 1) :: rest
      | (.L10, d₀) :: rest =>
          if Nat.beq c' 3 then pushND50 1 (decND10 d₀ rest)
          else (.L1, c') :: (.L10, d₀) :: rest
      | (.L50, d₀) :: rest =>
          (.L1, c' + 4) :: pushND10_1 (decND50 d₀ rest)

def repND_1_10 : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L1, 0) :: (.L10, 0) :: repND_1_10 k

def pushND_011 (isB0 : Bool) (q' : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  repND_1_10 q' ++ (if isB0 then (.L1, 0) :: pushND10_1 xs else pushND1 2 xs)

def pushND_111 (isB0 : Bool) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  if isB0 then (.L1, 1) :: pushND10_1 xs else pushND1 3 xs

def decWD (w : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match w with
  | 0 => xs
  | w' + 1 => (.W, w') :: xs

def decZD (z : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match z with
  | 0 => xs
  | z' + 1 => (.Z, z') :: xs

def pushWD1 : List (TokR × ℕ) → List (TokR × ℕ)
  | (.W, w) :: rest => (.W, w + 1) :: rest
  | xs => (.W, 0) :: xs

def pushOD (c : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match c with
  | 0 => xs
  | c' + 1 =>
      match xs with
      | [] => [(.O, c')]
      | (.O, d₀) :: rest => (.O, d₀ + c' + 1) :: rest
      | (.W, w) :: rest => (.O, c') :: (.W, w) :: rest
      | (.Z, 1) :: (.O, d₁ + 2) :: rt2 =>
          let tail := match d₁ with | 0 => rt2 | d₁' + 1 => (.O, d₁') :: rt2
          let mid := pushWD1 tail
          match c' with
          | 0 => mid
          | c'' + 1 => (.O, c'') :: mid
      | (.Z, d₀) :: rest => (.O, c') :: (.Z, d₀) :: rest

def pushZD (c : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match c with
  | 0 => xs
  | c' + 1 =>
      match xs with
      | [] => []
      | (.Z, d₀) :: rest => (.Z, d₀ + c' + 1) :: rest
      | f :: rest => (.Z, c') :: f :: rest

def repWO5 : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.W, 0) :: (.O, 5) :: repWO5 k

def push50D (m : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match m with
  | 0 => xs
  | m' + 1 => (.O, 3) :: repWO5 m' ++ pushWD1 (pushOD 2 xs)

def pushOD5_push50D (m : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match m with
  | 0 => pushOD 5 xs
  | m' + 1 => (.O, 8) :: repWO5 m' ++ pushWD1 (pushOD 2 xs)

def stepMain (isB0 : Bool) (nd : List (TokL × ℕ)) (d : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  let mA : StackMode := if isB0 then .mC0 else .mC1
  match d with
  | [] => some ⟨mA, nd, [(.O, 0)]⟩
  | (.Z, d₀) :: rt => some ⟨mA, nd, pushOD 1 (decZD d₀ rt)⟩
  | (.W, d₀) :: rt =>
      let nd' := if isB0 then pushND50 (d₀ + 1) nd else pushND50 d₀ (pushND1 5 nd)
      some ⟨.mB0, nd', rt⟩
  | (.O, 0) :: rt =>
      match rt with
      | [] => some ⟨.mB1, pushND_111 isB0 nd, []⟩
      | (.W, w) :: rt2 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushOD 4 (decWD w rt2)⟩
      | (.Z, 0) :: (.O, 0) :: (.W, w) :: rt4 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushZD 3 (pushOD 3 (decWD w rt4))⟩
      | (.Z, 0) :: (.O, 1) :: rt3 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushZD 1 rt3⟩
      | (.Z, 0) :: (.O, a + 2) :: rt3 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushZD 1 (pushOD (a + 1) rt3)⟩
      | (.Z, 0) :: _ => none
      | (.Z, 1) :: rt2 => some ⟨.mB1, pushND_111 isB0 nd, rt2⟩
      | (.Z, 2) :: rt2 => some ⟨.mC1, pushND_111 isB0 nd, pushOD 1 rt2⟩
      | (.Z, z + 3) :: rt2 =>
          some ⟨.mC1, pushND_111 isB0 nd, pushOD 1 ((.Z, z) :: rt2)⟩
      | (.O, _) :: _ => none
  | (.O, 1) :: rt =>
      match rt with
      | [] => some ⟨.mB0, pushND_011 isB0 0 nd, []⟩
      | (.W, w) :: rt2 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, [(.O, 0), (.Z, 0)] ++ pushOD 3 (decWD w rt2)⟩
      | (.Z, 0) :: rt2 => some ⟨.mB0, pushND_011 isB0 0 nd, rt2⟩
      | (.Z, 1) :: rt2 => some ⟨.mB0, pushND_011 isB0 0 nd, (.Z, 0) :: rt2⟩
      | (.Z, z + 2) :: rt2 =>
          some ⟨.mC0, pushND_011 isB0 0 nd, pushOD 1 ((.Z, z) :: rt2)⟩
      | (.O, _) :: _ => none
  | (.O, d₀ + 2) :: rt =>
      match rt with
      | (.W, w) :: rt2 =>
          let p := divMod3 (d₀ + 1)
          match p.2 with
          | 0 =>
              some ⟨.mC0, pushND_011 isB0 p.1 nd, [(.O, 0), (.Z, 0)] ++ pushOD 3 (decWD w rt2)⟩
          | 1 =>
              some ⟨.mB0, pushND50 (w + 1) (pushND_011 isB0 p.1 nd), rt2⟩
          | _ =>
              some ⟨.mC0, pushND_011 isB0 (p.1 + 1) nd, pushOD 4 (decWD w rt2)⟩
      | _ =>
          let p := divMod3 d₀
          match p.2 with
          | 0 => some ⟨.mB0, pushND_011 isB0 p.1 nd, rt⟩
          | 1 => some ⟨.mD, pushND_011 isB0 p.1 nd, (.O, 0) :: rt⟩
          | _ => some ⟨.mD, pushND_011 isB0 p.1 nd, (.O, 1) :: rt⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  let nd := s.L
  let d := s.R
  match s.mode with
  | .mD => some ⟨.mB0, nd, d⟩
  | .mB1 => stepMain false nd d
  | .mB0 => stepMain true nd d
  | .mC1 =>
      match nd with
      | [] => none
      | (.L1, d₀) :: [] =>
          some ⟨.mB1, [(.L1, 0)], pushOD (d₀ + 2) d⟩
      | (.L1, d₀) :: (.L10, 0) :: ls2 =>
          some ⟨.mC0, ls2, pushOD (d₀ + 2) d⟩
      | (.L1, d₀) :: (.L10, e' + 1) :: ls2 =>
          let ls_rem := match e' with | 0 => ls2 | e'' + 1 => (.L10, e'') :: ls2
          some ⟨.mB1, pushND1 1 ls_rem, [(.O, 0), (.Z, 0)] ++ pushOD (d₀ + 2) d⟩
      | (.L1, _) :: _ :: _ => none
      | (.L10, 0) :: ls =>
          some ⟨.mC0, ls, pushOD 1 d⟩
      | (.L10, d' + 1) :: ls =>
          let ls_rem := match d' with | 0 => ls | d'' + 1 => (.L10, d'') :: ls
          some ⟨.mB1, pushND1 1 ls_rem, [(.O, 0), (.Z, 0)] ++ pushOD 1 d⟩
      | (.L50, d₀) :: ls =>
          let p := divMod2 d₀
          if p.2 then
            some ⟨.mC1, ls, push50D (p.1 + 1) d⟩
          else
            some ⟨.mC0, ls, pushOD5_push50D p.1 d⟩
  | .mC0 =>
      match nd with
      | [] => none
      | (.L1, d₀) :: [] =>
          some ⟨.mB1, [(.L1, 0)], pushOD 1 (pushZD (d₀ + 1) d)⟩
      | (.L1, d₀) :: ls =>
          some ⟨.mC0, ls, pushZD (d₀ + 1) d⟩
      | (.L10, d₀) :: ls =>
          let ls_rem := match d₀ with | 0 => ls | d' + 1 => (.L10, d') :: ls
          let ln := pushND1 1 ls_rem
          match d with
          | [] => some ⟨.mB1, pushND_111 false ln, []⟩
          | _ :: _ => some ⟨.mB1, ln, pushOD 1 (pushZD 1 d)⟩
      | (.L50, d₀) :: ls =>
          let p := divMod2 d₀
          let r_mid := pushOD 5 (pushZD 2 d)
          if p.2 then
            some ⟨.mC0, ls, pushOD5_push50D p.1 r_mid⟩
          else
            some ⟨.mC1, ls, push50D p.1 r_mid⟩

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L1 => [1]
    | .L10 => [1, 0]
    | .L50 => [1, 1, 1, 1, 1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .Z => [0]
    | .O => [1]
    | .W => [1, 0, 0, 1, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mB1 => true
  | .mB0 => true
  | .mC1 => false
  | .mC0 => false
  | .mD => false

def modePfxL : StackMode → List (Fin 2)
  | .mB0 => [0]
  | .mC0 => [0]
  | _ => []

def modePfxR : StackMode → List (Fin 2)
  | .mD => [0]
  | _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mB1 => l {{1}}> r
  | .mB0 => ((0 : Fin 2) >> l) {{1}}> r
  | .mC1 => l <{{2}} r
  | .mC0 => ((0 : Fin 2) >> l) <{{2}} r
  | .mD => l <{{3}} ((0 : Fin 2) >> r)

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Structural Validity Mirrors & `ListBlank` / `^` Algebra
-- ============================================================================

private def notNilND : List (TokL × ℕ) → Bool
  | [] => false
  | _ :: _ => true

private def validND : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L1, _)] => true
  | [(_, _)] => false
  | (.L1, d₁) :: (.L10, d₂) :: rest => !(Nat.beq d₁ 3) && validND ((.L10, d₂) :: rest)
  | (.L1, _) :: _ :: _ => false
  | (.L10, _) :: (.L10, _) :: _ => false
  | (.L10, _) :: g :: rest => validND (g :: rest)
  | (.L50, _) :: (.L50, _) :: _ => false
  | (.L50, _) :: g :: rest => validND (g :: rest)

private def validD : List (TokR × ℕ) → Bool
  | [] => true
  | [(.Z, _)] => false
  | [(_, _)] => true
  | (.Z, _) :: (.Z, _) :: _ => false
  | (.O, _) :: (.O, _) :: _ => false
  | (.W, _) :: (.W, _) :: _ => false
  | (.O, _) :: (.Z, d₂) :: (.O, d₃) :: rest =>
      !(Nat.beq d₂ 1 && Nat.ble 2 d₃) && validD ((.Z, d₂) :: (.O, d₃) :: rest)
  | (.W, _) :: (.Z, d₂) :: (.O, d₃) :: rest =>
      !(Nat.beq d₂ 1 && Nat.ble 2 d₃) && validD ((.Z, d₂) :: (.O, d₃) :: rest)
  | _ :: g :: rest => validD (g :: rest)

private lemma validND_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validND (f :: rest) = true → validND rest = true
  | _, [], _ => rfl
  | (.L1, d₁), (.L10, d₂) :: rest, hv => (Bool.and_eq_true _ _ |>.mp hv).2
  | (.L1, _), (.L1, _) :: _, hv => by nomatch hv
  | (.L1, _), (.L50, _) :: _, hv => by nomatch hv
  | (.L10, _), (.L10, _) :: _, hv => by nomatch hv
  | (.L10, _), (.L1, _) :: _, hv => hv
  | (.L10, _), (.L50, _) :: _, hv => hv
  | (.L50, _), (.L50, _) :: _, hv => by nomatch hv
  | (.L50, _), (.L1, _) :: _, hv => hv
  | (.L50, _), (.L10, _) :: _, hv => hv

private lemma validD_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validD (f :: rest) = true → validD rest = true
  | _, [], _ => rfl
  | (.Z, _), (.Z, _) :: _, hv => by nomatch hv
  | (.Z, _), (.O, _) :: _, hv => hv
  | (.Z, _), (.W, _) :: _, hv => hv
  | (.O, _), (.O, _) :: _, hv => by nomatch hv
  | (.O, _), (.W, _) :: _, hv => hv
  | (.O, _), (.Z, _) :: [], hv => hv
  | (.O, _), (.Z, _) :: (t₃, _) :: _, hv => by
      cases t₃ with
      | Z => nomatch hv
      | W => exact hv
      | O => exact (Bool.and_eq_true _ _ |>.mp hv).2
  | (.W, _), (.W, _) :: _, hv => by nomatch hv
  | (.W, _), (.O, _) :: _, hv => hv
  | (.W, _), (.Z, _) :: [], hv => hv
  | (.W, _), (.Z, _) :: (t₃, _) :: _, hv => by
      cases t₃ with
      | Z => nomatch hv
      | W => exact hv
      | O => exact (Bool.and_eq_true _ _ |>.mp hv).2

private lemma tag_beq3 (d : ℕ) : Nat.beq (tagWordStackCount d).1.val 3 = Nat.beq d 3 := by
  match d with | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

private lemma tag_beq1 (d : ℕ) : Nat.beq (tagWordStackCount d).1.val 1 = Nat.beq d 1 := by
  match d with | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

private lemma tag_ble2 (d : ℕ) : Nat.ble 2 (tagWordStackCount d).1.val = Nat.ble 2 d := by
  match d with | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

private lemma checkWinTailND_eq : ∀ xs : List (TokL × ℕ),
    (checkWordStackWindows winOkL xs && checkWordStackTail tailOkL xs) = validND xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      cases t₁ with
      | L1 => cases t₂ with | L1 => rfl | L50 => rfl | L10 => change (!(Nat.beq (tagWordStackCount d₁).1.val 3) && false) = (!(Nat.beq d₁ 3) && false); rw [Bool.and_false, Bool.and_false]
      | L10 => cases t₂ with | L1 => rfl | L10 => rfl | L50 => rfl
      | L50 => cases t₂ with | L1 => rfl | L10 => rfl | L50 => rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailND_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ with
      | L1 =>
          cases t₂ with
          | L1 => rfl
          | L50 => rfl
          | L10 => change (!(Nat.beq (tagWordStackCount d₁).1.val 3) && _) = _; rw [tag_beq3]; rfl
      | L10 => cases t₂ <;> rfl
      | L50 => cases t₂ <;> rfl

private lemma checkWinTailD_eq : ∀ xs : List (TokR × ℕ),
    (checkWordStackWindows winOkR xs && checkWordStackTail tailOkR xs) = validD xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailD_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ with
      | Z => cases t₂ <;> rfl
      | O =>
          cases t₂ with
          | O => rfl
          | W => rfl
          | Z =>
              cases t₃ with
              | Z => rfl
              | W => rfl
              | O =>
                  change (!(Nat.beq (tagWordStackCount d₂).1.val 1 && Nat.ble 2 (tagWordStackCount d₃).1.val) &&
                    validD ((.Z, d₂) :: (.O, d₃) :: rest)) = _
                  rw [tag_beq1, tag_ble2]; rfl
      | W =>
          cases t₂ with
          | O => rfl
          | W => rfl
          | Z =>
              cases t₃ with
              | Z => rfl
              | W => rfl
              | O =>
                  change (!(Nat.beq (tagWordStackCount d₂).1.val 1 && Nat.ble 2 (tagWordStackCount d₃).1.val) &&
                    validD ((.Z, d₂) :: (.O, d₃) :: rest)) = _
                  rw [tag_beq1, tag_ble2]; rfl

private lemma evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = (notNilND s.L && validND s.L && validD s.R) := by
  have hND := checkWinTailND_eq s.L
  have hD := checkWinTailD_eq s.R
  have hdfa : evalOneSidedDfa trivialDfa s.mode s.L s.R = true := rfl
  have hhd : headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = notNilND s.L := by
    cases s.L with | nil => rfl | cons _ _ => rfl
  rw [← hND, ← hD]; unfold evalOneSidedValid; dsimp only [guardSpec]; rw [hhd, hdfa]
  cases notNilND s.L <;> cases checkWordStackWindows winOkL s.L <;>
    cases checkWordStackTail tailOkL s.L <;>
    cases checkWordStackWindows winOkR s.R <;> cases checkWordStackTail tailOkR s.R <;> rfl

private lemma evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      notNilND s.L = true ∧ validND s.L = true ∧ validD s.R = true := by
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
private lemma lb_pow_10_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_50_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_W_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl

private lemma lb_cons_inj {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ := by
  have h1 := congrArg ListBlank.head h
  have h2 := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private lemma encND_nil : encGuardedHalf specL [] = default := rfl
private lemma encD_nil : encGuardedHalf specR [] = default := rfl

private lemma encND_cons_1 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encND_cons_10 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L10, d) :: xs) = (([1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encND_cons_50 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L50, d) :: xs) = (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encD_cons_Z (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.Z, d) :: xs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encD_cons_O (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.O, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encD_cons_W (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.W, d) :: xs) = (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma blND_1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blND_10 (d : ℕ) : guardedFrameBitLen specL (.L10, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega
private lemma blND_50 (d : ℕ) : guardedFrameBitLen specL (.L50, d) = 6 * (d + 1) := by
  change 6 * (1 * d + 1) = 6 * (d + 1); omega
private lemma blD_Z (d : ℕ) : guardedFrameBitLen specR (.Z, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blD_O (d : ℕ) : guardedFrameBitLen specR (.O, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blD_W (d : ℕ) : guardedFrameBitLen specR (.W, d) = 6 * (d + 1) := by
  change 6 * (1 * d + 1) = 6 * (d + 1); omega

private lemma bitLen_append {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (a b : List (Tok × ℕ)) :
    guardedStackBitLen spec (a ++ b) = guardedStackBitLen spec a + guardedStackBitLen spec b := by
  induction a with
  | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | cons x xs ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih, Nat.add_assoc]

-- ============================================================================
-- Section 4: Frame Hygiene, Anti-Cofactoring (`NoAdjNonPrimRawNonComm`),
--            and Bilateral `GuardedCoalescedWord`
-- ============================================================================

private lemma merged_ND : ∀ {xs : List (TokL × ℕ)}, validND xs = true → GuardedMergedFrames specL xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_ND (validND_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma merged_D : ∀ {xs : List (TokR × ℕ)}, validD xs = true → GuardedMergedFrames specR xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_D (validD_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma noAdjStride0_ND : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_ND (f :: rest)⟩

private lemma noAdjStride0_D : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_D (f :: rest)⟩

private lemma noTripleCommute_ND : ∀ {xs : List (TokL × ℕ)}, validND xs = true → NoTripleCommute specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_ND (validND_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | L1 => cases t₂ with | L1 => nomatch hv | L50 => nomatch hv | L10 => exact absurd h12 (by decide)
      | L10 => cases t₂ with | L10 => nomatch hv | L1 => exact absurd h12 (by decide) | L50 => exact absurd h12 (by decide)
      | L50 => cases t₂ with | L50 => nomatch hv | L1 => exact absurd h12 (by decide) | L10 => exact absurd h12 (by decide)

private lemma noTripleCommute_D : ∀ {xs : List (TokR × ℕ)}, validD xs = true → NoTripleCommute specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_D (validD_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | Z => cases t₂ with | Z => nomatch hv | O => exact absurd h12 (by decide) | W => exact absurd h12 (by decide)
      | O => cases t₂ with | O => nomatch hv | Z => exact absurd h12 (by decide) | W => exact absurd h12 (by decide)
      | W => cases t₂ with | W => nomatch hv | Z => exact absurd h12 (by decide) | O => exact absurd h12 (by decide)

private lemma no3Distinct_ND : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_ND ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma no3Distinct_D : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_D ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma anchored_ND : ∀ {xs : List (TokL × ℕ)}, validND xs = true → GuardedAnchoredFrames specL xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | L1 => rw [GuardedAnchoredFrames_singleton]; exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | L10 => nomatch hv
      | L50 => nomatch hv
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_ND (validND_tail hv)

private lemma anchored_D : ∀ {xs : List (TokR × ℕ)}, validD xs = true → GuardedAnchoredFrames specR xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | Z => nomatch hv
      | O => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | W => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_D (validD_tail hv)

-- Cyclic-shift contradiction helpers for `NoAdjNonPrimRawNonComm`

private lemma getElem_pow_bit (b : Fin 2) (n i : ℕ) (hi : i < n) :
    (([b] : List (Fin 2)) ^ n)[i]? = some b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by omega)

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

private lemma getElem_pow50 (n i : ℕ) (hi : i < 6 * n) :
    (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ n)[i]? =
      some (if i % 6 = 5 then (0 : Fin 2) else 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | i + 6 =>
          change (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 6) % 6 = i % 6 by omega]

private lemma getElem_powW (n i : ℕ) (hi : i < 6 * n) :
    (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ n)[i]? =
      some (if i % 6 = 1 ∨ i % 6 = 2 then (0 : Fin 2) else 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | i + 6 =>
          change (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ n)[i]? = _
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

-- Pair 1: `[1]^(a+1) ++ [0]^(b+1)` & `[0]^(a+1) ++ [1]^(b+1)`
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

-- Pair 2: `[0,1]^(a+1) ++ [1]^(b+1)` -> `[1,0]^(a+1) ++ [1]^(b+1)` & `[1]^(a+1) ++ [1,0]^(b+1)`
private lemma not_pp_01_1 (a b : ℕ) :
    gsIsProperPower (([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)
  have hget01 : ∀ (n i : ℕ), i < 2 * n → (([0, 1] : List (Fin 2)) ^ n)[i]? =
      some (if i % 2 = 0 then (0 : Fin 2) else 1) := by
    intro n i hi
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 =>
            change (([0, 1] : List (Fin 2)) ^ n)[i]? = _
            rw [ih i (by omega), show (i + 2) % 2 = i % 2 by omega]
  have hlen : u.length = 2 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 2 * (a + 1) then (if i % 2 = 0 then (0 : Fin 2) else 1) else 1) := by
    intro i hi
    by_cases hlt : i < 2 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 2; omega),
        hget01 (a + 1) i hlt, if_pos hlt]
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
    intro k; induction k with | zero => rfl | succ k ih => rw [list_pow_succ_left, ih]; rfl
  rw [h10 a]
  change (([0, 1] : List (Fin 2)) ^ (a + 1)) ++ (([1] : List (Fin 2)) ^ (b + 1)) =
    (([0, 1] : List (Fin 2)) ^ a ++ [(0 : Fin 2)]) ++ (([1] : List (Fin 2)) ^ (b + 1)) ++ [(1 : Fin 2)]
  rw [show ([0, 1] : List (Fin 2)) ^ (a + 1) = ([0, 1] : List (Fin 2)) ^ a ++ [0, 1] by rw [list_pow_add]; rfl]
  have h1s : (([1] : List (Fin 2)) ^ (b + 1)) ++ [(1 : Fin 2)] = [(1 : Fin 2)] ++ (([1] : List (Fin 2)) ^ (b + 1)) := by
    induction b with | zero => rfl | succ b ih => rw [list_pow_succ_left, List.append_assoc, ih]
  rw [List.append_assoc _ _ [(1 : Fin 2)], h1s]; simp [List.append_assoc]

private lemma not_pp_1_10 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_10_1 b a)

-- Pair 3: `[1,1,1,1,1,0]^(a+1) ++ [1]^(b+1)`
private lemma not_pp_50_1 (a b : ℕ) :
    gsIsProperPower (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 6 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 6 * (a + 1) then (if i % 6 = 5 then (0 : Fin 2) else 1) else 1) := by
    intro i hi
    by_cases hlt : i < 6 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 6; omega),
        getElem_pow50 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 6 ≤ i; omega),
        list_pow_length, getElem_pow_bit 1 (b + 1) _ (by change i - (a + 1) * 6 < b + 1; omega), if_neg hlt]
  match a with
  | 0 =>
      have h5 : u[5]? = some 0 := by rw [hget 5 (by omega), if_pos (by omega)]; rfl
      have hr5 := rot_getElem hp (i := 5) (by omega) hrot
      rw [h5] at hr5
      by_cases hlt : (5 + p) % u.length < 6
      · have hne5 : (5 + p) % u.length ≠ 5 := by
          have : 5 < 5 + p := by omega
          have : 5 + p < 5 + u.length := by omega
          by_cases hw : 5 + p < u.length
          · rw [Nat.mod_eq_of_lt hw]; omega
          · have : 5 + p = (5 + p - u.length) + u.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hget _ (Nat.mod_lt _ (by omega)), if_pos hlt, if_neg (by omega)] at hr5
        nomatch hr5
      · rw [hget _ (Nat.mod_lt _ (by omega)), if_neg hlt] at hr5
        nomatch hr5
  | a' + 1 =>
      have h5p : 5 + p < u.length := by omega
      have h5 : u[5]? = some 0 := by rw [hget 5 (by omega), if_pos (by omega)]; rfl
      have hr5 := rot_getElem hp (i := 5) (by omega) hrot
      rw [h5, Nat.mod_eq_of_lt h5p, hget (5 + p) h5p] at hr5
      by_cases hp6 : p % 6 = 0
      · have h6dvd : 6 ∣ u.length := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp6) hdvd
        rcases h6dvd with ⟨m, hm⟩
        rw [hlen] at hm
        have hb6 : 6 ≤ b + 1 := by omega
        by_cases hpb : p ≤ b + 1
        · have hlast : u[6 * (a' + 1) + 5]? = some 0 := by
            rw [hget (6 * (a' + 1) + 5) (by omega), if_pos (by omega), if_pos (by omega)]
          have hlt : 6 * (a' + 1) + 5 + p < u.length := by omega
          have hr := rot_getElem hp (i := 6 * (a' + 1) + 5) (by omega) hrot
          rw [hlast, Nat.mod_eq_of_lt hlt, hget _ hlt, if_neg (by omega)] at hr
          nomatch hr
        · have hpa : p < 6 * (a' + 2) := by omega
          set idx := 6 * (a' + 2) + 5 - p
          have hidx_lt : idx < 6 * (a' + 2) := by omega
          have hidx_mod : idx % 6 = 5 := by omega
          have hidx0 : u[idx]? = some 0 := by
            rw [hget idx (by omega), if_pos hidx_lt, if_pos hidx_mod]
          have hshift : idx + p = 6 * (a' + 2) + 5 := by omega
          have hlt : idx + p < u.length := by omega
          have hr := rot_getElem hp (i := idx) (by omega) hrot
          rw [hidx0, Nat.mod_eq_of_lt hlt, hget _ hlt, if_neg (by omega)] at hr
          nomatch hr
      · by_cases hlt : 5 + p < 6 * (a' + 2)
        · rw [if_pos hlt, if_neg (by omega)] at hr5; nomatch hr5
        · rw [if_neg hlt] at hr5; nomatch hr5

-- Pair 4: `[1,1,1,1,1,0]^(a+1) ++ [1,0]^(b+1)` & `[1,0]^(a+1) ++ [1,1,1,1,1,0]^(b+1)`
private lemma not_pp_50_10 (a b : ℕ) :
    gsIsProperPower (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 6 * (a + 1) + 2 * (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 6 * (a + 1) then (if i % 6 = 5 then (0 : Fin 2) else 1)
            else (if (i - 6 * (a + 1)) % 2 = 0 then (1 : Fin 2) else 0)) := by
    intro i hi
    by_cases hlt : i < 6 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 6; omega),
        getElem_pow50 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega),
        list_pow_length]
      dsimp only [List.length]
      rw [getElem_pow10 (b + 1) _ (by omega),
        show (a + 1) * 6 = 6 * (a + 1) by omega, if_neg hlt]
  have h01 : u[0]? = some 1 ∧ u[1]? = some 1 := by
    constructor <;> (rw [hget _ (by omega), if_pos (by omega)]; rfl)
  have hp1_lt : p + 1 < u.length := by omega
  have hr0 := rot_getElem hp (i := 0) (by omega) hrot
  have hr1 := rot_getElem hp (i := 1) (by omega) hrot
  rw [h01.1, Nat.zero_add, Nat.mod_eq_of_lt hp, hget p hp] at hr0
  rw [h01.2, show 1 + p = p + 1 by omega, Nat.mod_eq_of_lt hp1_lt, hget (p + 1) hp1_lt] at hr1
  by_cases hpbound : p < 6 * (a + 1) - 1
  · by_cases hp6 : p % 6 = 0
    · have h6dvd : 6 ∣ u.length := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp6) hdvd
      rcases h6dvd with ⟨m, hm⟩
      rw [hlen] at hm
      have hb3 : 6 ≤ 2 * (b + 1) := by omega
      have hpa : p ≤ 6 * a := by omega
      by_cases hpb : p ≤ 2 * (b + 1)
      · have h1 : u[6 * a]? = some 1 ∧ u[6 * a + 1]? = some 1 := by
          constructor
          · rw [hget (6 * a) (by omega), if_pos (by omega), if_neg (by omega)]
          · rw [hget (6 * a + 1) (by omega), if_pos (by omega), if_neg (by omega)]
        have hlt1 : 6 * a + p + 1 < u.length := by omega
        have hr_a := rot_getElem hp (i := 6 * a) (by omega) hrot
        have hr_b := rot_getElem hp (i := 6 * a + 1) (by omega) hrot
        rw [h1.1, Nat.mod_eq_of_lt (by omega), hget (6 * a + p) (by omega), if_neg (by omega)] at hr_a
        rw [h1.2, show 6 * a + 1 + p = 6 * a + p + 1 by omega, Nat.mod_eq_of_lt hlt1,
          hget (6 * a + p + 1) hlt1, if_neg (by omega)] at hr_b
        by_cases he : (6 * a + p - 6 * (a + 1)) % 2 = 0
        · rw [if_neg (by omega)] at hr_b; nomatch hr_b
        · rw [if_neg he] at hr_a; nomatch hr_a
      · set idx := 6 * (a + 1) + 1 - p
        have hidx_lt : idx < 6 * (a + 1) := by omega
        have hidx_mod : idx % 6 ≠ 5 := by omega
        have hidx1 : u[idx]? = some 1 := by
          rw [hget idx (by omega), if_pos hidx_lt, if_neg hidx_mod]
        have hlt : idx + p < u.length := by omega
        have hr := rot_getElem hp (i := idx) (by omega) hrot
        rw [hidx1, Nat.mod_eq_of_lt hlt, hget _ hlt, if_neg (by omega), if_neg (by omega)] at hr
        nomatch hr
    · set r := p % 6
      set idx := 5 - r
      have hidx_lt5 : idx < 5 := by omega
      have hidx1 : u[idx]? = some 1 := by
        rw [hget idx (by omega), if_pos (by omega), if_neg (by omega)]
      have hsum_lt : idx + p < 6 * (a + 1) := by omega
      have hsum_mod : (idx + p) % 6 = 5 := by omega
      have hr := rot_getElem hp (i := idx) (by omega) hrot
      rw [hidx1, Nat.mod_eq_of_lt (by omega), hget (idx + p) (by omega),
        if_pos hsum_lt, if_pos hsum_mod] at hr
      nomatch hr
  · by_cases hpeq : p = 6 * (a + 1) - 1
    · rw [if_pos (by omega), if_pos (by omega)] at hr0; nomatch hr0
    · rw [if_neg (by omega)] at hr0
      rw [if_neg (by omega)] at hr1
      by_cases he : (p - 6 * (a + 1)) % 2 = 0
      · rw [if_neg (by omega)] at hr1; nomatch hr1
      · rw [if_neg he] at hr0; nomatch hr0

private lemma not_pp_10_50 (a b : ℕ) :
    gsIsProperPower (([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1, 0] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_50_10 b a)

-- Pair 5: `[0]^(a+1) ++ [1,0,0,1,1,1]^(b+1)` & `[1,0,0,1,1,1]^(a+1) ++ [0]^(b+1)`
private lemma not_pp_0_W (a b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = (a + 1) + 6 * (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < a + 1 then (0 : Fin 2)
            else (if (i - (a + 1)) % 6 = 1 ∨ (i - (a + 1)) % 6 = 2 then (0 : Fin 2) else 1)) := by
    intro i hi
    by_cases hlt : i < a + 1
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 1; omega),
        getElem_pow_bit 0 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega),
        list_pow_length]
      dsimp only [List.length]
      rw [getElem_powW (b + 1) _ (by omega),
        show (a + 1) * 1 = a + 1 by omega, if_neg hlt]
  match a with
  | 0 =>
      have h0 : u[0]? = some 0 := by rw [hget 0 (by omega), if_pos (by omega)]
      have hr := rot_getElem hp (i := 0) (by omega) hrot
      rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hp, hget p hp, if_neg (by omega)] at hr
      by_cases hm : (p - 1) % 6 = 1 ∨ (p - 1) % 6 = 2
      · rcases hm with h2 | h3
        · have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
          have h2n := Nat.dvd_trans h2dvd hdvd
          rcases h2n with ⟨m, hm2⟩; rw [hlen] at hm2; omega
        · have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
          have h3n := Nat.dvd_trans h3dvd hdvd
          rcases h3n with ⟨m, hm3⟩; rw [hlen] at hm3; omega
      · rw [if_neg hm] at hr; nomatch hr
  | 1 =>
      have hp2 : p + 2 < u.length := by omega
      cases p with
      | zero => omega
      | succ p' =>
          cases p' with
          | zero =>
              have h1 : u[1]? = some 0 := by rw [hget 1 (by omega), if_pos (by omega)]
              have hr := rot_getElem hp (i := 1) (by omega) hrot
              rw [h1, Nat.mod_eq_of_lt (by omega), hget 2 (by omega), if_neg (by omega), if_neg (by omega)] at hr
              nomatch hr
          | succ p'' =>
              have hr0 := rot_getElem hp (i := 0) (by omega) hrot
              have hr1 := rot_getElem hp (i := 1) (by omega) hrot
              have hr2 := rot_getElem hp (i := 2) (by omega) hrot
              have h00 : u[0]? = some 0 := by rw [hget 0 (by omega), if_pos (by omega)]
              have h01 : u[1]? = some 0 := by rw [hget 1 (by omega), if_pos (by omega)]
              have h02 : u[2]? = some 1 := by rw [hget 2 (by omega), if_neg (by omega), if_neg (by omega)]
              rw [h00, Nat.zero_add, Nat.mod_eq_of_lt hp, hget _ hp, if_neg (by omega)] at hr0
              rw [h01, Nat.mod_eq_of_lt (by omega), hget _ (by omega), if_neg (by omega)] at hr1
              rw [h02, Nat.mod_eq_of_lt (by omega), hget _ (by omega), if_neg (by omega)] at hr2
              by_cases hm0 : (p'' + 1 + 1 - (1 + 1)) % 6 = 1 ∨ (p'' + 1 + 1 - (1 + 1)) % 6 = 2
              · by_cases hm1 : (1 + (p'' + 1 + 1) - (1 + 1)) % 6 = 1 ∨ (1 + (p'' + 1 + 1) - (1 + 1)) % 6 = 2
                · by_cases hm2 : (2 + (p'' + 1 + 1) - (1 + 1)) % 6 = 1 ∨ (2 + (p'' + 1 + 1) - (1 + 1)) % 6 = 2
                  · rw [if_pos hm2] at hr2; nomatch hr2
                  · have h3dvd : 3 ∣ (p'' + 2) := Nat.dvd_of_mod_eq_zero (by omega)
                    have h3n := Nat.dvd_trans h3dvd hdvd
                    rcases h3n with ⟨m, hm3⟩; rw [hlen] at hm3; omega
                · rw [if_neg hm1] at hr1; nomatch hr1
              · rw [if_neg hm0] at hr0; nomatch hr0
  | a' + 2 =>
      by_cases hpa : p ≤ a' + 2
      · set idx := a' + 3 - p
        have hidx0 : u[idx]? = some 0 := by rw [hget idx (by omega), if_pos (by omega)]
        have hlt : idx + p < u.length := by omega
        have hr := rot_getElem hp (i := idx) (by omega) hrot
        rw [hidx0, Nat.mod_eq_of_lt hlt, hget _ hlt, if_neg (by omega), if_neg (by omega)] at hr
        nomatch hr
      · have hp2 : p + 2 < u.length := by omega
        have h00 : u[0]? = some 0 := by rw [hget 0 (by omega), if_pos (by omega)]
        have h01 : u[1]? = some 0 := by rw [hget 1 (by omega), if_pos (by omega)]
        have h02 : u[2]? = some 0 := by rw [hget 2 (by omega), if_pos (by omega)]
        have hr0 := rot_getElem hp (i := 0) (by omega) hrot
        have hr1 := rot_getElem hp (i := 1) (by omega) hrot
        have hr2 := rot_getElem hp (i := 2) (by omega) hrot
        rw [h00, Nat.zero_add, Nat.mod_eq_of_lt hp, hget p hp, if_neg (by omega)] at hr0
        rw [h01, Nat.mod_eq_of_lt (by omega), hget (1 + p) (by omega), if_neg (by omega)] at hr1
        rw [h02, Nat.mod_eq_of_lt (by omega), hget (2 + p) (by omega), if_neg (by omega)] at hr2
        by_cases h0 : (p - (a' + 3)) % 6 = 1 ∨ (p - (a' + 3)) % 6 = 2
        · by_cases h1 : (1 + p - (a' + 3)) % 6 = 1 ∨ (1 + p - (a' + 3)) % 6 = 2
          · by_cases h2 : (2 + p - (a' + 3)) % 6 = 1 ∨ (2 + p - (a' + 3)) % 6 = 2
            · omega
            · rw [if_neg h2] at hr2; nomatch hr2
          · rw [if_neg h1] at hr1; nomatch hr1
        · rw [if_neg h0] at hr0; nomatch hr0

private lemma not_pp_W_0 (a b : ℕ) :
    gsIsProperPower (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_0_W b a)

-- Pair 6: `[1]^(a+1) ++ [1,0,0,1,1,1]^(b+1)` & `[1,0,0,1,1,1]^(a+1) ++ [1]^(b+1)`
private lemma not_pp_1_W (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = (a + 1) + 6 * (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < a + 1 then (1 : Fin 2)
            else (if (i - (a + 1)) % 6 = 1 ∨ (i - (a + 1)) % 6 = 2 then (0 : Fin 2) else 1)) := by
    intro i hi
    by_cases hlt : i < a + 1
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 1; omega),
        getElem_pow_bit 1 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega),
        list_pow_length]
      dsimp only [List.length]
      rw [getElem_powW (b + 1) _ (by omega),
        show (a + 1) * 1 = a + 1 by omega, if_neg hlt]
  by_cases hpa : p ≤ a + 2
  · set idx := a + 2 - p
    have hidx1 : u[idx]? = some 1 := by
      rw [hget idx (by omega)]
      by_cases hlt : idx < a + 1
      · rw [if_pos hlt]
      · rw [if_neg hlt, if_neg (by omega)]
    have hlt : idx + p < u.length := by omega
    have hr := rot_getElem hp (i := idx) (by omega) hrot
    rw [hidx1, Nat.mod_eq_of_lt hlt, hget _ hlt, if_neg (by omega), if_pos (by omega)] at hr
    nomatch hr
  · match b with
    | 0 =>
        have h1 : u[0]? = some 1 := by rw [hget 0 (by omega), if_pos (by omega)]
        have hr := rot_getElem hp (i := 0) (by omega) hrot
        rw [h1, Nat.zero_add, Nat.mod_eq_of_lt hp, hget p hp, if_neg (by omega), if_pos (by omega)] at hr
        nomatch hr
    | _ + 1 =>
        by_cases hp3 : p = a + 3
        · have h1 : u[0]? = some 1 := by rw [hget 0 (by omega), if_pos (by omega)]
          have hr := rot_getElem hp (i := 0) (by omega) hrot
          rw [h1, Nat.zero_add, Nat.mod_eq_of_lt hp, hget p hp, if_neg (by omega), if_pos (by omega)] at hr
          nomatch hr
        · by_cases hp4 : p = a + 4
          · have h1 : u[u.length - 1]? = some 1 := by rw [hget (u.length - 1) (by omega), if_neg (by omega), if_neg (by omega)]
            have hr := rot_getElem hp (i := u.length - 1) (by omega) hrot
            rw [h1, show (u.length - 1 + p) % u.length = p - 1 by
              have : u.length - 1 + p = (p - 1) + u.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
              hget (p - 1) (by omega), if_neg (by omega), if_pos (by omega)] at hr
            nomatch hr
          · by_cases hp5 : p = a + 5
            · have h1 : u[u.length - 2]? = some 1 := by rw [hget (u.length - 2) (by omega), if_neg (by omega), if_neg (by omega)]
              have hr := rot_getElem hp (i := u.length - 2) (by omega) hrot
              rw [h1, show (u.length - 2 + p) % u.length = p - 2 by
                have : u.length - 2 + p = (p - 2) + u.length := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
                hget (p - 2) (by omega), if_neg (by omega), if_pos (by omega)] at hr
              nomatch hr
            · by_cases hp6 : p = a + 6
              · have h1 : u[u.length - 3]? = some 1 := by rw [hget (u.length - 3) (by omega), if_neg (by omega), if_neg (by omega)]
                have hr := rot_getElem hp (i := u.length - 3) (by omega) hrot
                rw [h1, show (u.length - 3 + p) % u.length = p - 3 by
                  have : u.length - 3 + p = (p - 3) + u.length := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
                  hget (p - 3) (by omega), if_neg (by omega), if_pos (by omega)] at hr
                nomatch hr
              · have hpge : a + 7 ≤ p := by omega
                have hpl1 : p + 1 < u.length := by omega
                have hn3 := rot_getElem hp (i := u.length - 3) (by omega) hrot
                have hn2 := rot_getElem hp (i := u.length - 2) (by omega) hrot
                have hn1 := rot_getElem hp (i := u.length - 1) (by omega) hrot
                have h0 := rot_getElem hp (i := 0) (by omega) hrot
                have h1 := rot_getElem hp (i := 1) (by omega) hrot
                have un3 : u[u.length - 3]? = some 1 := by rw [hget _ (by omega), if_neg (by omega), if_neg (by omega)]
                have un2 : u[u.length - 2]? = some 1 := by rw [hget _ (by omega), if_neg (by omega), if_neg (by omega)]
                have un1 : u[u.length - 1]? = some 1 := by rw [hget _ (by omega), if_neg (by omega), if_neg (by omega)]
                have u0 : u[0]? = some 1 := by rw [hget 0 (by omega), if_pos (by omega)]
                have u1 : u[1]? = some 1 := by
                  rw [hget 1 (by omega)]; by_cases hlt : 1 < a + 1
                  · rw [if_pos hlt]
                  · rw [if_neg hlt, if_neg (by omega)]
                rw [un3, show (u.length - 3 + p) % u.length = p - 3 by
                  have : u.length - 3 + p = (p - 3) + u.length := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
                  hget (p - 3) (by omega), if_neg (by omega)] at hn3
                rw [un2, show (u.length - 2 + p) % u.length = p - 2 by
                  have : u.length - 2 + p = (p - 2) + u.length := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
                  hget (p - 2) (by omega), if_neg (by omega)] at hn2
                rw [un1, show (u.length - 1 + p) % u.length = p - 1 by
                  have : u.length - 1 + p = (p - 1) + u.length := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
                  hget (p - 1) (by omega), if_neg (by omega)] at hn1
                rw [u0, Nat.zero_add, Nat.mod_eq_of_lt hp, hget p hp, if_neg (by omega)] at h0
                rw [u1, show 1 + p = p + 1 by omega, Nat.mod_eq_of_lt hpl1, hget (p + 1) hpl1, if_neg (by omega)] at h1
                by_cases c3 : (p - 3 - (a + 1)) % 6 = 1 ∨ (p - 3 - (a + 1)) % 6 = 2
                · rw [if_pos c3] at hn3; nomatch hn3
                · by_cases c2 : (p - 2 - (a + 1)) % 6 = 1 ∨ (p - 2 - (a + 1)) % 6 = 2
                  · rw [if_pos c2] at hn2; nomatch hn2
                  · by_cases c1 : (p - 1 - (a + 1)) % 6 = 1 ∨ (p - 1 - (a + 1)) % 6 = 2
                    · rw [if_pos c1] at hn1; nomatch hn1
                    · by_cases c0 : (p - (a + 1)) % 6 = 1 ∨ (p - (a + 1)) % 6 = 2
                      · rw [if_pos c0] at h0; nomatch h0
                      · by_cases cp : (p + 1 - (a + 1)) % 6 = 1 ∨ (p + 1 - (a + 1)) % 6 = 2
                        · rw [if_pos cp] at h1; nomatch h1
                        · omega

private lemma not_pp_W_1 (a b : ℕ) :
    gsIsProperPower (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_1_W b a)

private lemma noAdjNonPrim_ND : ∀ {xs : List (TokL × ℕ)}, validND xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.L1, _) :: (.L1, _) :: _, hv => by nomatch hv
  | (.L1, _) :: (.L50, _) :: _, hv => by nomatch hv
  | (.L10, _) :: (.L10, _) :: _, hv => by nomatch hv
  | (.L50, _) :: (.L50, _) :: _, hv => by nomatch hv
  | (.L1, a) :: (.L10, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_ND (validND_tail hv)⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .L10 ^ (specL.stride .L10 * b + specL.offset .L10) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_10 a b hp
  | (.L10, a) :: (.L1, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_ND (validND_tail hv)⟩
      have h1 : specL.word .L10 ^ (specL.stride .L10 * a + specL.offset .L10) ++
          specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
          ([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_10_1 a b hp
  | (.L50, a) :: (.L1, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_ND (validND_tail hv)⟩
      have h1 : specL.word .L50 ^ (specL.stride .L50 * a + specL.offset .L50) ++
          specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
          ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_50_1 a b hp
  | (.L50, a) :: (.L10, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_ND (validND_tail hv)⟩
      have h1 : specL.word .L50 ^ (specL.stride .L50 * a + specL.offset .L50) ++
          specL.word .L10 ^ (specL.stride .L10 * b + specL.offset .L10) =
          ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_50_10 a b hp
  | (.L10, a) :: (.L50, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_ND (validND_tail hv)⟩
      have h1 : specL.word .L10 ^ (specL.stride .L10 * a + specL.offset .L10) ++
          specL.word .L50 ^ (specL.stride .L50 * b + specL.offset .L50) =
          ([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_10_50 a b hp

private lemma noAdjNonPrim_D : ∀ {xs : List (TokR × ℕ)}, validD xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.Z, _) :: (.Z, _) :: _, hv => by nomatch hv
  | (.O, _) :: (.O, _) :: _, hv => by nomatch hv
  | (.W, _) :: (.W, _) :: _, hv => by nomatch hv
  | (.Z, a) :: (.O, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .Z ^ (specR.stride .Z * a + specR.offset .Z) ++
          specR.word .O ^ (specR.stride .O * b + specR.offset .O) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_1 a b hp
  | (.O, a) :: (.Z, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .O ^ (specR.stride .O * a + specR.offset .O) ++
          specR.word .Z ^ (specR.stride .Z * b + specR.offset .Z) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_0 a b hp
  | (.Z, a) :: (.W, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .Z ^ (specR.stride .Z * a + specR.offset .Z) ++
          specR.word .W ^ (specR.stride .W * b + specR.offset .W) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_W a b hp
  | (.W, a) :: (.Z, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .W ^ (specR.stride .W * a + specR.offset .W) ++
          specR.word .Z ^ (specR.stride .Z * b + specR.offset .Z) =
          ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_W_0 a b hp
  | (.O, a) :: (.W, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .O ^ (specR.stride .O * a + specR.offset .O) ++
          specR.word .W ^ (specR.stride .W * b + specR.offset .W) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_W a b hp
  | (.W, a) :: (.O, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .W ^ (specR.stride .W * a + specR.offset .W) ++
          specR.word .O ^ (specR.stride .O * b + specR.offset .O) =
          ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_W_1 a b hp

-- `takeNonTwPrefix` & `GuardedCoalescedWord` on both sides

private lemma takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by
  cases xs <;> rfl

private lemma takeNonTw_ND50 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L50 ((.L50, d) :: rest) (f + 1) = [] := by
  change (if specL.word .L50 ≠ specL.word .L50 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma takeNonTw_ND1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L50 ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L50 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L50 ((.L1, d) :: rest) (f + 1) =
      if specL.word .L1 ≠ specL.word .L50 then
        ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
          takeNonTwPrefix specL .L50 rest
            (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L1 ≠ specL.word .L50), he]; rfl

private lemma takeNonTw_ND10 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L50 ((.L10, d) :: rest) (f + 1) =
      ((([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L50 rest
          (f + 1 - ((([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L10 * d + specL.offset .L10 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L50 ((.L10, d) :: rest) (f + 1) =
      if specL.word .L10 ≠ specL.word .L50 then
        ((specL.word .L10 ^ (specL.stride .L10 * d + specL.offset .L10)).take (f + 1)) ++
          takeNonTwPrefix specL .L50 rest
            (f + 1 - ((specL.word .L10 ^ (specL.stride .L10 * d + specL.offset .L10)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L10 ≠ specL.word .L50), he]; rfl

private lemma takeNonTw_DW (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .W ((.W, d) :: rest) (f + 1) = [] := by
  change (if specR.word .W ≠ specR.word .W then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma takeNonTw_DZ (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .W ((.Z, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .W rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .Z * d + specR.offset .Z = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .W ((.Z, d) :: rest) (f + 1) =
      if specR.word .Z ≠ specR.word .W then
        ((specR.word .Z ^ (specR.stride .Z * d + specR.offset .Z)).take (f + 1)) ++
          takeNonTwPrefix specR .W rest
            (f + 1 - ((specR.word .Z ^ (specR.stride .Z * d + specR.offset .Z)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .Z ≠ specR.word .W), he]; rfl

private lemma takeNonTw_DO (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .W ((.O, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .W rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .O * d + specR.offset .O = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .W ((.O, d) :: rest) (f + 1) =
      if specR.word .O ≠ specR.word .W then
        ((specR.word .O ^ (specR.stride .O * d + specR.offset .O)).take (f + 1)) ++
          takeNonTwPrefix specR .W rest
            (f + 1 - ((specR.word .O ^ (specR.stride .O * d + specR.offset .O)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .O ≠ specR.word .W), he]; rfl

private lemma takeNonTw_ND_length_le : ∀ (f : ℕ) (xs : List (TokL × ℕ)),
    (takeNonTwPrefix specL .L50 xs f).length ≤ f
  | 0, xs => by simp [takeNonTw_zero]
  | f + 1, [] => by simp [takeNonTwPrefix]
  | f + 1, (.L50, d) :: rest => by simp [takeNonTw_ND50]
  | f + 1, (.L1, d) :: rest => by
      rw [takeNonTw_ND1, List.length_append]
      have hlen : ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = min (f + 1) (d + 1) := by
        rw [List.length_take, list_pow_length]; dsimp only [List.length]; omega
      rw [hlen]
      have ih := takeNonTw_ND_length_le (f + 1 - min (f + 1) (d + 1)) rest
      omega
  | f + 1, (.L10, d) :: rest => by
      rw [takeNonTw_ND10, List.length_append]
      have hlen : ((([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = min (f + 1) (2 * (d + 1)) := by
        rw [List.length_take, list_pow_length]; dsimp only [List.length]; omega
      rw [hlen]
      have ih := takeNonTw_ND_length_le (f + 1 - min (f + 1) (2 * (d + 1))) rest
      omega
termination_by f _ => f

private lemma takeNonTw_D_length_le : ∀ (f : ℕ) (xs : List (TokR × ℕ)),
    (takeNonTwPrefix specR .W xs f).length ≤ f
  | 0, xs => by simp [takeNonTw_zero]
  | f + 1, [] => by simp [takeNonTwPrefix]
  | f + 1, (.W, d) :: rest => by simp [takeNonTw_DW]
  | f + 1, (.Z, d) :: rest => by
      rw [takeNonTw_DZ, List.length_append]
      have hlen : ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = min (f + 1) (d + 1) := by
        rw [List.length_take, list_pow_length]; dsimp only [List.length]; omega
      rw [hlen]
      have ih := takeNonTw_D_length_le (f + 1 - min (f + 1) (d + 1)) rest
      omega
  | f + 1, (.O, d) :: rest => by
      rw [takeNonTw_DO, List.length_append]
      have hlen : ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = min (f + 1) (d + 1) := by
        rw [List.length_take, list_pow_length]; dsimp only [List.length]; omega
      rw [hlen]
      have ih := takeNonTw_D_length_le (f + 1 - min (f + 1) (d + 1)) rest
      omega
termination_by f _ => f

-- ND coalescing: `No0111110`

private def No0111110 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 1 ∧ xs[i + 2]? = some 1 ∧
    xs[i + 3]? = some 1 ∧ xs[i + 4]? = some 1 ∧ xs[i + 5]? = some 1 ∧ xs[i + 6]? = some 0)

private def NoStart111110 (xs : List (Fin 2)) : Prop :=
  ¬ (xs[0]? = some (1 : Fin 2) ∧ xs[1]? = some 1 ∧ xs[2]? = some 1 ∧
    xs[3]? = some 1 ∧ xs[4]? = some 1 ∧ xs[5]? = some 0)

private lemma no0111110_nil : No0111110 [] :=
  fun i ⟨h, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private lemma noStart111110_nil : NoStart111110 [] :=
  fun ⟨h, _⟩ => by nomatch h

private lemma no0111110_take {xs : List (Fin 2)} (h : No0111110 xs) (n : ℕ) : No0111110 (xs.take n) := by
  intro i ⟨h0, h1, h2, h3, h4, h5, h6⟩
  by_cases hi : i + 6 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0 h1 h2 h3 h4 h5 h6
    exact h i ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · have hn : (xs.take n)[i + 6]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hn] at h6; nomatch h6

private lemma noStart111110_take {xs : List (Fin 2)} (h : NoStart111110 xs) (n : ℕ) : NoStart111110 (xs.take n) := by
  intro ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hn : 5 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0 h1 h2 h3 h4 h5
    exact h ⟨h0, h1, h2, h3, h4, h5⟩
  · have hnone : (xs.take n)[5]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h5; nomatch h5

private lemma no0111110_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No0111110 xs) :
    No0111110 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1, h2, h3, h4, h5, h6⟩
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 1 n i hlt] at h0; nomatch h0
  · have hadj : ∀ k, (([1] : List (Fin 2)) ^ n ++ xs)[i + k]? = xs[i - n + k]? := by
      intro k
      rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega), list_pow_length]
      dsimp only [List.length]; congr 1; omega
    have hadj0 : (([1] : List (Fin 2)) ^ n ++ xs)[i]? = xs[i - n]? := by simpa using hadj 0
    rw [hadj0] at h0
    rw [hadj 1] at h1
    rw [hadj 2] at h2
    rw [hadj 3] at h3
    rw [hadj 4] at h4
    rw [hadj 5] at h5
    rw [hadj 6] at h6
    exact h (i - n) ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma no0111110_pow10 (n : ℕ) {xs : List (Fin 2)}
    (hs : NoStart111110 xs) (h : No0111110 xs) :
    No0111110 (([1, 0] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1, h2, h3, h4, h5, h6⟩
  by_cases hlt : i + 2 < 2 * n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; dsimp only [List.length]; omega),
      getElem_pow10 n i (by omega)] at h0
    rw [List.getElem?_append_left (by rw [list_pow_length]; dsimp only [List.length]; omega),
      getElem_pow10 n (i + 2) (by omega)] at h2
    by_cases he : i % 2 = 0
    · rw [if_pos he] at h0; nomatch h0
    · have he2 : (i + 2) % 2 ≠ 0 := by omega
      rw [if_neg he2] at h2; nomatch h2
  · by_cases hi : i < 2 * n
    · rw [List.getElem?_append_left (by rw [list_pow_length]; dsimp only [List.length]; omega),
        getElem_pow10 n i hi] at h0
      have hie : i = 2 * n - 1 ∨ i = 2 * n - 2 := by omega
      rcases hie with rfl | rfl
      · have hap : ∀ k, 1 ≤ k → (([1, 0] : List (Fin 2)) ^ n ++ xs)[2 * n - 1 + k]? = xs[k - 1]? := by
          intro k hk
          rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega), list_pow_length]
          dsimp only [List.length]; congr 1; omega
        rw [hap 1 (by omega)] at h1
        rw [hap 2 (by omega)] at h2
        rw [hap 3 (by omega)] at h3
        rw [hap 4 (by omega)] at h4
        rw [hap 5 (by omega)] at h5
        rw [hap 6 (by omega)] at h6
        exact hs ⟨h1, h2, h3, h4, h5, h6⟩
      · have he : (2 * n - 2) % 2 = 0 := by omega
        rw [if_pos he] at h0; nomatch h0
    · have hadj : ∀ k, (([1, 0] : List (Fin 2)) ^ n ++ xs)[i + k]? = xs[i - 2 * n + k]? := by
        intro k
        rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega), list_pow_length]
        dsimp only [List.length]; congr 1; omega
      have hadj0 : (([1, 0] : List (Fin 2)) ^ n ++ xs)[i]? = xs[i - 2 * n]? := by simpa using hadj 0
      rw [hadj0] at h0
      rw [hadj 1] at h1
      rw [hadj 2] at h2
      rw [hadj 3] at h3
      rw [hadj 4] at h4
      rw [hadj 5] at h5
      rw [hadj 6] at h6
      exact h (i - 2 * n) ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma takeNonTw_ND_noStart111110 (xs : List (TokL × ℕ)) (f : ℕ) (hv : validND xs = true) :
    NoStart111110 (takeNonTwPrefix specL .L50 xs f) := by
  by_cases hfl : f ≤ 5
  · intro ⟨_, _, _, _, _, h5⟩
    have hle := takeNonTw_ND_length_le f xs
    rw [List.getElem?_eq_none (by omega)] at h5; nomatch h5
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 6 := ⟨f - 6, by omega⟩
    cases xs with
    | nil => exact noStart111110_nil
    | cons g rest =>
        rcases g with ⟨t, d⟩
        cases t with
        | L50 => rw [takeNonTw_ND50]; exact noStart111110_nil
        | L10 =>
            rw [takeNonTw_ND10]
            intro ⟨_, h1, _⟩
            have hlt : 1 < min (f' + 6) (2 * (d + 1)) := by omega
            rw [List.getElem?_append_left (by rw [List.length_take, list_pow_length]; change 1 < min (f' + 6) ((d + 1) * 2); omega),
              List.getElem?_take_of_lt (by omega), getElem_pow10 (d + 1) 1 (by omega)] at h1
            nomatch h1
        | L1 =>
            cases rest with
            | nil =>
                rw [takeNonTw_ND1]
                have hnil : ∀ m, takeNonTwPrefix specL .L50 [] m = [] := fun m => by cases m <;> rfl
                rw [hnil, List.append_nil]
                refine noStart111110_take (fun ⟨_, _, _, _, _, h5⟩ => ?_) _
                by_cases hlt : 5 < d + 1
                · rw [getElem_pow_bit 1 (d + 1) 5 hlt] at h5; nomatch h5
                · rw [List.getElem?_eq_none (by rw [list_pow_length]; change (d + 1) * 1 ≤ 5; omega)] at h5; nomatch h5
            | cons g₂ rest₂ =>
                rcases g₂ with ⟨t₂, d₂⟩
                cases t₂ with
                | L1 => nomatch hv
                | L50 => nomatch hv
                | L10 =>
                    have hne3 : d ≠ 3 := by intro hd3; subst hd3; nomatch hv
                    rw [takeNonTw_ND1]
                    by_cases hd2 : d ≤ 2
                    · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f' + 6) = ([1] : List (Fin 2)) ^ (d + 1) :=
                        List.take_of_length_le (by rw [list_pow_length]; dsimp only [List.length]; omega)
                      rw [htk]
                      have hlen1 : (([1] : List (Fin 2)) ^ (d + 1)).length = d + 1 := by
                        rw [list_pow_length]; dsimp only [List.length]; omega
                      rw [hlen1]
                      set rem := f' + 6 - (d + 1)
                      have hrem2 : 2 ≤ rem := by omega
                      obtain ⟨r', hr'⟩ : ∃ r', rem = r' + 2 := ⟨rem - 2, by omega⟩
                      rw [hr', takeNonTw_ND10]
                      intro ⟨_, h1, h2, h3, h4, _⟩
                      have h0b : ∀ (tl : List (Fin 2)),
                          (((([1, 0] : List (Fin 2)) ^ (d₂ + 1)).take (r' + 2)) ++ tl)[1]? = some 0 := by
                        intro tl
                        rw [List.getElem?_append_left (by rw [List.length_take, list_pow_length]; dsimp only [List.length]; omega),
                          List.getElem?_take_of_lt (by omega), getElem_pow10 (d₂ + 1) 1 (by omega)]; rfl
                      have hidx : (([1] : List (Fin 2)) ^ (d + 1) ++
                          (((([1, 0] : List (Fin 2)) ^ (d₂ + 1)).take (r' + 2)) ++
                            takeNonTwPrefix specL .L50 rest₂
                              (r' + 2 - ((([1, 0] : List (Fin 2)) ^ (d₂ + 1)).take (r' + 2)).length)))[d + 2]? = some 0 := by
                        rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1,
                          show d + 2 - (d + 1) = 1 by omega, h0b _]
                      rcases d with _ | _ | _ | _
                      · rw [hidx] at h2; nomatch h2
                      · rw [hidx] at h3; nomatch h3
                      · rw [hidx] at h4; nomatch h4
                      · omega
                    · by_cases hd4 : d = 4
                      · subst hd4
                        have htk : (([1] : List (Fin 2)) ^ 5).take (f' + 6) = ([1] : List (Fin 2)) ^ 5 :=
                          List.take_of_length_le (by rw [list_pow_length]; dsimp only [List.length]; omega)
                        rw [htk]
                        have hlen5 : (([1] : List (Fin 2)) ^ 5).length = 5 := by
                          rw [list_pow_length]; dsimp only [List.length]
                        rw [hlen5, show f' + 6 - 5 = f' + 1 by omega, takeNonTw_ND10]
                        intro ⟨_, _, _, _, _, h5⟩
                        rw [List.getElem?_append_right (by rw [hlen5]), hlen5, Nat.sub_self,
                          List.getElem?_append_left (by rw [List.length_take, list_pow_length]; dsimp only [List.length]; omega),
                          List.getElem?_take_of_lt (by omega), getElem_pow10 (d₂ + 1) 0 (by omega)] at h5
                        nomatch h5
                      · have hd5 : 5 ≤ d := by omega
                        intro ⟨_, _, _, _, _, h5⟩
                        have hlt : 5 < min (f' + 6) ((d + 1) * 1) := by omega
                        rw [List.getElem?_append_left (by rw [List.length_take, list_pow_length]; dsimp only [List.length]; omega),
                          List.getElem?_take_of_lt (by omega), getElem_pow_bit 1 (d + 1) 5 (by omega)] at h5
                        nomatch h5

private lemma takeNonTw_ND_no0111110 : ∀ (xs : List (TokL × ℕ)) (fuel : ℕ),
    validND xs = true → No0111110 (takeNonTwPrefix specL .L50 xs fuel)
  | [], f, _ => by cases f <;> exact no0111110_nil
  | _ :: _, 0, _ => no0111110_nil
  | (.L50, _) :: _, _ + 1, _ => by rw [takeNonTw_ND50]; exact no0111110_nil
  | (.L1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_ND1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 1) = 0; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        exact no0111110_take (by simpa using no0111110_pow1 (d + 1) no0111110_nil) (f + 1)
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 1 ≤ f + 1; omega)
        rw [htk]
        have hdec : f + 1 - (([1] : List (Fin 2)) ^ (d + 1)).length < f + 1 := by
          rw [list_pow_length]; change f + 1 - (d + 1) * 1 < f + 1; omega
        exact no0111110_pow1 (d + 1) (takeNonTw_ND_no0111110 rest _ (validND_tail hv))
  | (.L10, d) :: rest, f + 1, hv => by
      rw [takeNonTw_ND10]
      by_cases hf : f + 1 ≤ 2 * (d + 1)
      · have hrem : f + 1 - ((([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 2) = 0; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        exact no0111110_take (by simpa using no0111110_pow10 (d + 1) noStart111110_nil no0111110_nil) (f + 1)
      · have htk : (([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1, 0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 2 ≤ f + 1; omega)
        rw [htk]
        have hdec : f + 1 - (([1, 0] : List (Fin 2)) ^ (d + 1)).length < f + 1 := by
          rw [list_pow_length]; change f + 1 - (d + 1) * 2 < f + 1; omega
        exact no0111110_pow10 (d + 1)
          (takeNonTw_ND_noStart111110 rest _ (validND_tail hv))
          (takeNonTw_ND_no0111110 rest _ (validND_tail hv))
termination_by _ fuel _ => fuel

private lemma coalesced_ND : ∀ {xs : List (TokL × ℕ)},
    validND xs = true → GuardedCoalescedWord specL .L50 xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_ND (validND_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_ND_no0111110 (f :: rest) (3 * (specL.word .L50).length) hv
      have hpow : (specL.word .L50 ^ 2) = [(1 : Fin 2), 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0] := rfl
      have get_eq : ∀ k, k < 12 →
          (takeNonTwPrefix specL .L50 (f :: rest) (3 * (specL.word .L50).length))[p.length + k]? =
            ([(1 : Fin 2), 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 12; omega)] at hq
        exact hq.symm
      exact hno (p.length + 5) ⟨get_eq 5 (by omega), get_eq 6 (by omega), get_eq 7 (by omega),
        get_eq 8 (by omega), get_eq 9 (by omega), get_eq 10 (by omega), get_eq 11 (by omega)⟩

-- D coalescing: `No100111`

private def No100111 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some (1 : Fin 2) ∧ xs[i + 1]? = some 0 ∧ xs[i + 2]? = some 0 ∧
    xs[i + 3]? = some 1 ∧ xs[i + 4]? = some 1 ∧ xs[i + 5]? = some 1)

private def NoStart00111 (xs : List (Fin 2)) : Prop :=
  ¬ (xs[0]? = some (0 : Fin 2) ∧ xs[1]? = some 0 ∧ xs[2]? = some 1 ∧
    xs[3]? = some 1 ∧ xs[4]? = some 1)

private lemma no100111_nil : No100111 [] :=
  fun i ⟨h, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private lemma noStart00111_nil : NoStart00111 [] :=
  fun ⟨h, _⟩ => by nomatch h

private lemma no100111_take {xs : List (Fin 2)} (h : No100111 xs) (n : ℕ) : No100111 (xs.take n) := by
  intro i ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hi : i + 5 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0 h1 h2 h3 h4 h5
    exact h i ⟨h0, h1, h2, h3, h4, h5⟩
  · have hn : (xs.take n)[i + 5]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hn] at h5; nomatch h5

private lemma no100111_pow0 (n : ℕ) {xs : List (Fin 2)} (h : No100111 xs) :
    No100111 (([0] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 0 n i hlt] at h0; nomatch h0
  · have hadj : ∀ k, (([0] : List (Fin 2)) ^ n ++ xs)[i + k]? = xs[i - n + k]? := by
      intro k
      rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega), list_pow_length]
      dsimp only [List.length]; congr 1; omega
    have hadj0 : (([0] : List (Fin 2)) ^ n ++ xs)[i]? = xs[i - n]? := by simpa using hadj 0
    rw [hadj0] at h0
    rw [hadj 1] at h1
    rw [hadj 2] at h2
    rw [hadj 3] at h3
    rw [hadj 4] at h4
    rw [hadj 5] at h5
    exact h (i - n) ⟨h0, h1, h2, h3, h4, h5⟩

private lemma no100111_pow1 (n : ℕ) {xs : List (Fin 2)}
    (hs : NoStart00111 xs) (h : No100111 xs) :
    No100111 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hlt : i + 1 < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; dsimp only [List.length]; omega),
      getElem_pow_bit 1 n (i + 1) hlt] at h1; nomatch h1
  · by_cases hi : i < n
    · have hie : i = n - 1 := by omega
      subst hie
      have hap : ∀ k, 1 ≤ k → (([1] : List (Fin 2)) ^ n ++ xs)[n - 1 + k]? = xs[k - 1]? := by
        intro k hk
        rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega), list_pow_length]
        dsimp only [List.length]; congr 1; omega
      rw [hap 1 (by omega)] at h1
      rw [hap 2 (by omega)] at h2
      rw [hap 3 (by omega)] at h3
      rw [hap 4 (by omega)] at h4
      rw [hap 5 (by omega)] at h5
      exact hs ⟨h1, h2, h3, h4, h5⟩
    · have hadj : ∀ k, (([1] : List (Fin 2)) ^ n ++ xs)[i + k]? = xs[i - n + k]? := by
        intro k
        rw [List.getElem?_append_right (by rw [list_pow_length]; dsimp only [List.length]; omega), list_pow_length]
        dsimp only [List.length]; congr 1; omega
      have hadj0 : (([1] : List (Fin 2)) ^ n ++ xs)[i]? = xs[i - n]? := by simpa using hadj 0
      rw [hadj0] at h0
      rw [hadj 1] at h1
      rw [hadj 2] at h2
      rw [hadj 3] at h3
      rw [hadj 4] at h4
      rw [hadj 5] at h5
      exact h (i - n) ⟨h0, h1, h2, h3, h4, h5⟩

private lemma takeNonTw_D_head_zero_ne_one {xs : List (TokR × ℕ)} {f : ℕ}
    (hf : 1 ≤ f) (hv : validD xs = true) (hnoO : ∀ d rest, xs ≠ (.O, d) :: rest) :
    (takeNonTwPrefix specR .W xs f)[0]? ≠ some (1 : Fin 2) := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  cases xs with
  | nil => simp [takeNonTwPrefix]
  | cons g rest =>
      rcases g with ⟨t, d⟩
      cases t with
      | W => rw [takeNonTw_DW]; simp
      | O => exact absurd rfl (hnoO d rest)
      | Z =>
          rw [takeNonTw_DZ, List.getElem?_append_left (by rw [List.length_take, list_pow_length]; change 0 < min (f' + 1) ((d + 1) * 1); omega),
            List.getElem?_take_of_lt (by omega), getElem_pow_bit 0 (d + 1) 0 (by omega)]
          simp

private lemma takeNonTw_D_noStart00111 (d₀ : ℕ) (rest : List (TokR × ℕ)) (f : ℕ)
    (hv : validD ((.O, d₀) :: rest) = true) :
    NoStart00111 (takeNonTwPrefix specR .W rest f) := by
  by_cases hfl : f ≤ 4
  · intro ⟨_, _, _, _, h4⟩
    have hle := takeNonTw_D_length_le f rest
    rw [List.getElem?_eq_none (by omega)] at h4; nomatch h4
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 5 := ⟨f - 5, by omega⟩
    cases rest with
    | nil => exact noStart00111_nil
    | cons g rest2 =>
        rcases g with ⟨t, dz⟩
        cases t with
        | W => rw [takeNonTw_DW]; exact noStart00111_nil
        | O => nomatch hv
        | Z =>
            rw [takeNonTw_DZ]
            match dz with
            | 0 =>
                have htk : (([0] : List (Fin 2)) ^ 1).take (f' + 5) = [(0 : Fin 2)] :=
                  List.take_of_length_le (by rw [list_pow_length]; dsimp only [List.length]; omega)
                rw [htk, List.length_singleton, show f' + 5 - 1 = f' + 4 by omega]
                intro ⟨_, h1, _⟩
                cases rest2 with
                | nil => nomatch hv
                | cons g₂ rest3 =>
                    rcases g₂ with ⟨t₂, d₂⟩
                    cases t₂ with
                    | Z => nomatch hv
                    | W =>
                        rw [takeNonTw_DW, List.append_nil] at h1; nomatch h1
                    | O =>
                        rw [takeNonTw_DO] at h1
                        have hap : ∀ (tl : List (Fin 2)),
                            ([(0 : Fin 2)] ++ (((([1] : List (Fin 2)) ^ (d₂ + 1)).take (f' + 4)) ++ tl))[1]? = some 1 := by
                          intro tl
                          rw [List.getElem?_append_right (by simp), List.length_singleton, Nat.sub_self,
                            List.getElem?_append_left (by rw [List.length_take, list_pow_length]; change 0 < min (f' + 4) ((d₂ + 1) * 1); omega),
                            List.getElem?_take_of_lt (by omega), getElem_pow_bit 1 (d₂ + 1) 0 (by omega)]
                        rw [hap _] at h1; nomatch h1
            | 1 =>
                have htk : (([0] : List (Fin 2)) ^ 2).take (f' + 5) = [(0 : Fin 2), 0] :=
                  List.take_of_length_le (by rw [list_pow_length]; dsimp only [List.length]; omega)
                rw [htk]
                have hlen2 : ([(0 : Fin 2), 0] : List (Fin 2)).length = 2 := rfl
                rw [hlen2, show f' + 5 - 2 = f' + 3 by omega]
                intro ⟨_, _, h2, h3, h4⟩
                cases rest2 with
                | nil => nomatch hv
                | cons g₂ rest3 =>
                    rcases g₂ with ⟨t₂, d₂⟩
                    cases t₂ with
                    | Z => nomatch hv
                    | W => rw [takeNonTw_DW, List.append_nil] at h2; nomatch h2
                    | O =>
                        have hv2 : validD ((.O, d₂) :: rest3) = true := validD_tail (validD_tail hv)
                        have hdlt2 : d₂ < 2 := by
                          match d₂ with | 0 | 1 => omega | _ + 2 => nomatch hv
                        rw [takeNonTw_DO] at h2 h3 h4
                        match d₂ with
                        | 0 =>
                            have htkO : (([1] : List (Fin 2)) ^ 1).take (f' + 3) = [(1 : Fin 2)] :=
                              List.take_of_length_le (by rw [list_pow_length]; dsimp only [List.length]; omega)
                            rw [htkO, List.length_singleton, show f' + 3 - 1 = f' + 2 by omega] at h3
                            have h3eq : ([(0 : Fin 2), 0] ++ ([(1 : Fin 2)] ++ takeNonTwPrefix specR .W rest3 (f' + 2)))[3]? =
                                (takeNonTwPrefix specR .W rest3 (f' + 2))[0]? := by
                              rw [List.getElem?_append_right (by simp), hlen2,
                                List.getElem?_append_right (by simp), List.length_singleton]
                            rw [h3eq] at h3
                            have hnoO : ∀ d r, rest3 ≠ (.O, d) :: r := by
                              intro d r hr; subst hr; nomatch hv2
                            exact takeNonTw_D_head_zero_ne_one (by omega) (validD_tail hv2) hnoO h3
                        | 1 =>
                            have htkO : (([1] : List (Fin 2)) ^ 2).take (f' + 3) = [(1 : Fin 2), 1] :=
                              List.take_of_length_le (by rw [list_pow_length]; dsimp only [List.length]; omega)
                            rw [htkO] at h4
                            have hlenO : ([(1 : Fin 2), 1] : List (Fin 2)).length = 2 := rfl
                            rw [hlenO, show f' + 3 - 2 = f' + 1 by omega] at h4
                            have h4eq : ([(0 : Fin 2), 0] ++ ([(1 : Fin 2), 1] ++ takeNonTwPrefix specR .W rest3 (f' + 1)))[4]? =
                                (takeNonTwPrefix specR .W rest3 (f' + 1))[0]? := by
                              rw [List.getElem?_append_right (by simp), hlen2,
                                List.getElem?_append_right (by simp), hlenO]
                            rw [h4eq] at h4
                            have hnoO : ∀ d r, rest3 ≠ (.O, d) :: r := by
                              intro d r hr; subst hr; nomatch hv2
                            exact takeNonTw_D_head_zero_ne_one (by omega) (validD_tail hv2) hnoO h4
            | dz' + 2 =>
                intro ⟨_, _, h2, _⟩
                have hlt : 2 < min (f' + 5) ((dz' + 3) * 1) := by omega
                rw [List.getElem?_append_left (by rw [List.length_take, list_pow_length]; exact hlt),
                  List.getElem?_take_of_lt (by omega), getElem_pow_bit 0 (dz' + 3) 2 (by omega)] at h2
                nomatch h2

private lemma takeNonTw_D_no100111 : ∀ (xs : List (TokR × ℕ)) (fuel : ℕ),
    validD xs = true → No100111 (takeNonTwPrefix specR .W xs fuel)
  | [], f, _ => by cases f <;> exact no100111_nil
  | _ :: _, 0, _ => no100111_nil
  | (.W, _) :: _, _ + 1, _ => by rw [takeNonTw_DW]; exact no100111_nil
  | (.Z, d) :: rest, f + 1, hv => by
      rw [takeNonTw_DZ]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 1) = 0; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        exact no100111_take (by simpa using no100111_pow0 (d + 1) no100111_nil) (f + 1)
      · have htk : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 1 ≤ f + 1; omega)
        rw [htk]
        have hdec : f + 1 - (([0] : List (Fin 2)) ^ (d + 1)).length < f + 1 := by
          rw [list_pow_length]; change f + 1 - (d + 1) * 1 < f + 1; omega
        exact no100111_pow0 (d + 1) (takeNonTw_D_no100111 rest _ (validD_tail hv))
  | (.O, d) :: rest, f + 1, hv => by
      rw [takeNonTw_DO]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 1) = 0; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        exact no100111_take (by simpa using no100111_pow1 (d + 1) noStart00111_nil no100111_nil) (f + 1)
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 1 ≤ f + 1; omega)
        rw [htk]
        have hdec : f + 1 - (([1] : List (Fin 2)) ^ (d + 1)).length < f + 1 := by
          rw [list_pow_length]; change f + 1 - (d + 1) * 1 < f + 1; omega
        exact no100111_pow1 (d + 1)
          (takeNonTw_D_noStart00111 d rest _ hv)
          (takeNonTw_D_no100111 rest _ (validD_tail hv))
termination_by _ fuel _ => fuel

private lemma coalesced_D : ∀ {xs : List (TokR × ℕ)},
    validD xs = true → GuardedCoalescedWord specR .W xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_D (validD_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_D_no100111 (f :: rest) (3 * (specR.word .W).length) hv
      have hpow : (specR.word .W ^ 2) = [(1 : Fin 2), 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1] := rfl
      have get_eq : ∀ k, k < 6 →
          (takeNonTwPrefix specR .W (f :: rest) (3 * (specR.word .W).length))[p.length + k]? =
            ([(1 : Fin 2), 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 12; omega)] at hq
        exact hq.symm
      exact hno p.length ⟨get_eq 0 (by omega), get_eq 1 (by omega), get_eq 2 (by omega),
        get_eq 3 (by omega), get_eq 4 (by omega), get_eq 5 (by omega)⟩

-- ============================================================================
-- Section 5: Global Injectivity (`evalStackCfg_inj`) & Nowhere-Density (`NoFactor [0, 0, 1]`)
-- ============================================================================

private lemma lb_ones_cancel : ∀ (k₁ k₂ : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    (([1] : List (Fin 2)) ^ k₁) +> ((0 : Fin 2) >> t₁) =
      (([1] : List (Fin 2)) ^ k₂) +> ((0 : Fin 2) >> t₂) →
    k₁ = k₂ ∧ t₁ = t₂
  | 0, 0, _, _, h => ⟨rfl, (lb_cons_inj h).2⟩
  | 0, _ + 1, t₁, _, h => by
      have h0 := congrArg ListBlank.head h; rw [lb_pow_1_succ] at h0
      change ((0 : Fin 2) >> t₁).head = ((1 : Fin 2) >> _).head at h0
      rw [ListBlank.head_cons, ListBlank.head_cons] at h0; nomatch h0
  | _ + 1, 0, _, t₂, h => by
      have h0 := congrArg ListBlank.head h; rw [lb_pow_1_succ] at h0
      change ((1 : Fin 2) >> _).head = ((0 : Fin 2) >> t₂).head at h0
      rw [ListBlank.head_cons, ListBlank.head_cons] at h0; nomatch h0
  | k₁ + 1, k₂ + 1, t₁, t₂, h => by
      rw [lb_pow_1_succ, lb_pow_1_succ] at h
      have ⟨hk, ht⟩ := lb_ones_cancel k₁ k₂ (lb_cons_inj h).2
      exact ⟨congrArg Nat.succ hk, ht⟩

private lemma lb_zeros_cancel : ∀ (k₁ k₂ : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    (([0] : List (Fin 2)) ^ k₁) +> ((1 : Fin 2) >> t₁) =
      (([0] : List (Fin 2)) ^ k₂) +> ((1 : Fin 2) >> t₂) →
    k₁ = k₂ ∧ t₁ = t₂
  | 0, 0, _, _, h => ⟨rfl, (lb_cons_inj h).2⟩
  | 0, _ + 1, t₁, _, h => by
      have h0 := congrArg ListBlank.head h; rw [lb_pow_0_succ] at h0
      change ((1 : Fin 2) >> t₁).head = ((0 : Fin 2) >> _).head at h0
      rw [ListBlank.head_cons, ListBlank.head_cons] at h0; nomatch h0
  | _ + 1, 0, _, t₂, h => by
      have h0 := congrArg ListBlank.head h; rw [lb_pow_0_succ] at h0
      change ((0 : Fin 2) >> _).head = ((1 : Fin 2) >> t₂).head at h0
      rw [ListBlank.head_cons, ListBlank.head_cons] at h0; nomatch h0
  | k₁ + 1, k₂ + 1, t₁, t₂, h => by
      rw [lb_pow_0_succ, lb_pow_0_succ] at h
      have ⟨hk, ht⟩ := lb_zeros_cancel k₁ k₂ (lb_cons_inj h).2
      exact ⟨congrArg Nat.succ hk, ht⟩

-- Nowhere-dense side injectivity

private lemma encND_head_one {xs : List (TokL × ℕ)} (hne : xs ≠ []) :
    (encGuardedHalf specL xs).head = 1 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons f _ =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => rw [encND_cons_1, lb_pow_1_succ, ListBlank.head_cons]
      | L10 => rw [encND_cons_10, lb_pow_10_succ, ListBlank.head_cons]
      | L50 => rw [encND_cons_50, lb_pow_50_succ, ListBlank.head_cons]

private lemma encND_ne_default {xs : List (TokL × ℕ)} (hne : xs ≠ []) :
    encGuardedHalf specL xs ≠ default := by
  intro heq
  have h0 := congrArg ListBlank.head heq
  rw [encND_head_one hne, head_default] at h0; nomatch h0

private lemma validND_decND10 (d : ℕ) {rest : List (TokL × ℕ)}
    (hv : validND ((.L10, d) :: rest) = true) :
    validND (decND10 d rest) = true ∧ decND10 d rest ≠ [] := by
  cases d with
  | zero =>
      have hv' := validND_tail hv
      refine ⟨hv', ?_⟩
      cases rest with
      | nil => nomatch hv
      | cons _ _ => intro h; cases h
  | succ d' =>
      refine ⟨?_, fun h => by cases h⟩
      cases rest with
      | nil => nomatch hv
      | cons g _ => rcases g with ⟨t, _⟩; cases t <;> exact hv

private lemma validND_decND50 (d : ℕ) {rest : List (TokL × ℕ)}
    (hv : validND ((.L50, d) :: rest) = true) :
    validND (decND50 d rest) = true ∧ decND50 d rest ≠ [] := by
  cases d with
  | zero =>
      have hv' := validND_tail hv
      refine ⟨hv', ?_⟩
      cases rest with
      | nil => nomatch hv
      | cons _ _ => intro h; cases h
  | succ d' =>
      refine ⟨?_, fun h => by cases h⟩
      cases rest with
      | nil => nomatch hv
      | cons g _ => rcases g with ⟨t, _⟩; cases t <;> exact hv

private lemma blND_decND10 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (decND10 d rest) + 2 =
      guardedStackBitLen specL ((.L10, d) :: rest) := by
  cases d <;> (simp only [decND10, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_10]; omega)

private lemma blND_decND50 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (decND50 d rest) + 6 =
      guardedStackBitLen specL ((.L50, d) :: rest) := by
  cases d <;> (simp only [decND50, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_50]; omega)

private lemma encND_cons_10_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L10, d) :: rest) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (decND10 d rest) := by
  cases d with
  | zero => rw [encND_cons_10]; rfl
  | succ d' => rw [encND_cons_10, decND10, encND_cons_10, lb_pow_10_succ]

private lemma encND_cons_50_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L50, d) :: rest) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        encGuardedHalf specL (decND50 d rest) := by
  cases d with
  | zero => rw [encND_cons_50]; rfl
  | succ d' => rw [encND_cons_50, decND50, encND_cons_50, lb_pow_50_succ]

private lemma decND10_inj_of_valid {d₁ d₂ : ℕ} {r₁ r₂ : List (TokL × ℕ)}
    (hv₁ : validND ((.L10, d₁) :: r₁) = true) (hv₂ : validND ((.L10, d₂) :: r₂) = true)
    (heq : decND10 d₁ r₁ = decND10 d₂ r₂) : d₁ = d₂ ∧ r₁ = r₂ := by
  cases d₁ with
  | zero =>
      cases d₂ with
      | zero => exact ⟨rfl, heq⟩
      | succ d₂' =>
          rw [decND10, decND10] at heq; subst heq; nomatch hv₁
  | succ d₁' =>
      cases d₂ with
      | zero =>
          rw [decND10, decND10] at heq; rw [← heq] at hv₂; nomatch hv₂
      | succ d₂' =>
          rw [decND10, decND10] at heq; cases heq; exact ⟨rfl, rfl⟩

private lemma decND50_inj_of_valid {d₁ d₂ : ℕ} {r₁ r₂ : List (TokL × ℕ)}
    (hv₁ : validND ((.L50, d₁) :: r₁) = true) (hv₂ : validND ((.L50, d₂) :: r₂) = true)
    (heq : decND50 d₁ r₁ = decND50 d₂ r₂) : d₁ = d₂ ∧ r₁ = r₂ := by
  cases d₁ with
  | zero =>
      cases d₂ with
      | zero => exact ⟨rfl, heq⟩
      | succ d₂' =>
          rw [decND50, decND50] at heq; subst heq; nomatch hv₁
  | succ d₁' =>
      cases d₂ with
      | zero =>
          rw [decND50, decND50] at heq; rw [← heq] at hv₂; nomatch hv₂
      | succ d₂' =>
          rw [decND50, decND50] at heq; cases heq; exact ⟨rfl, rfl⟩

private lemma encND_decomp {xs : List (TokL × ℕ)} (hv : validND xs = true) (hne : xs ≠ []) :
    ∃ (k : ℕ) (tail : ListBlank (Fin 2)), encGuardedHalf specL xs = (([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> tail) ∧
      ((tail = default ∧ ∃ d, xs = [(.L1, d)] ∧ k = d + 1) ∨
       (∃ ys, validND ys = true ∧ ys ≠ [] ∧
         guardedStackBitLen specL ys < guardedStackBitLen specL xs ∧
         tail = encGuardedHalf specL ys ∧
         ((k = 1 ∧ ∃ d r, xs = (.L10, d) :: r ∧ ys = decND10 d r) ∨
          (k = 5 ∧ ∃ d r, xs = (.L50, d) :: r ∧ ys = decND50 d r) ∨
          (2 ≤ k ∧ k ≠ 5 ∧ ∃ d e r, xs = (.L1, d) :: (.L10, e) :: r ∧ k = d + 2 ∧ ys = decND10 e r)))) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L10 =>
          have ⟨hvy, hney⟩ := validND_decND10 d hv
          refine ⟨1, encGuardedHalf specL (decND10 d rest), encND_cons_10_dec d rest, Or.inr ?_⟩
          refine ⟨decND10 d rest, hvy, hney, by have := blND_decND10 d rest; omega, rfl,
            Or.inl ⟨rfl, d, rest, rfl, rfl⟩⟩
      | L50 =>
          have ⟨hvy, hney⟩ := validND_decND50 d hv
          refine ⟨5, encGuardedHalf specL (decND50 d rest), ?_, Or.inr ?_⟩
          · rw [encND_cons_50_dec]; rfl
          · refine ⟨decND50 d rest, hvy, hney, by have := blND_decND50 d rest; omega, rfl,
              Or.inr (Or.inl ⟨rfl, d, rest, rfl, rfl⟩)⟩
      | L1 =>
          cases rest with
          | nil =>
              refine ⟨d + 1, default, ?_, Or.inl ⟨rfl, d, rfl, rfl⟩⟩
              conv_lhs => rw [encND_cons_1, encND_nil, ← zero_cons_default]
          | cons g rest2 =>
              rcases g with ⟨t₂, d₂⟩
              cases t₂ with
              | L1 => nomatch hv
              | L50 => nomatch hv
              | L10 =>
                  have hne3 : d ≠ 3 := by intro hd3; subst hd3; nomatch hv
                  have hv10 : validND ((.L10, d₂) :: rest2) = true := validND_tail hv
                  have ⟨hvy, hney⟩ := validND_decND10 d₂ hv10
                  refine ⟨d + 2, encGuardedHalf specL (decND10 d₂ rest2), ?_, Or.inr ?_⟩
                  · rw [encND_cons_1, encND_cons_10_dec]
                    have hpow : (([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> encGuardedHalf specL (decND10 d₂ rest2)) =
                        (([1] : List (Fin 2)) ^ (d + 1)) +> ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (decND10 d₂ rest2)) := by
                      rw [show d + 2 = (d + 1) + 1 by omega, list_pow_add, append_assoc_lb]; rfl
                    exact hpow.symm
                  · refine ⟨decND10 d₂ rest2, hvy, hney, ?_, rfl, Or.inr (Or.inr ⟨by omega, by omega, d, d₂, rest2, rfl, rfl, rfl⟩)⟩
                    have hbl := blND_decND10 d₂ rest2
                    change guardedStackBitLen specL (decND10 d₂ rest2) <
                      guardedFrameBitLen specL (.L1, d) + guardedStackBitLen specL ((.L10, d₂) :: rest2)
                    rw [blND_1]; omega

private lemma encND_inj_aux : ∀ (N : ℕ) (xs₁ xs₂ : List (TokL × ℕ)),
    guardedStackBitLen specL xs₁ + guardedStackBitLen specL xs₂ ≤ N →
    validND xs₁ = true → validND xs₂ = true →
    encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ → xs₁ = xs₂
  | N, [], [], _, _, _, _ => rfl
  | _, [], f :: rest, _, _, _, heq => absurd heq.symm (encND_ne_default (fun h => by cases h))
  | _, f :: rest, [], _, _, _, heq => absurd heq (encND_ne_default (fun h => by cases h))
  | 0, f :: _, _ :: _, hN, _, _, _ => by
      exfalso; rcases f with ⟨t, d⟩; cases t <;> simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blND_1, blND_10, blND_50] at hN
  | N + 1, f₁ :: r₁, f₂ :: r₂, hN, hv₁, hv₂, heq => by
      obtain ⟨k₁, t₁, hdec₁, hinfo₁⟩ := encND_decomp hv₁ (fun h => by cases h)
      obtain ⟨k₂, t₂, hdec₂, hinfo₂⟩ := encND_decomp hv₂ (fun h => by cases h)
      rw [hdec₁, hdec₂] at heq
      obtain ⟨hk, ht⟩ := lb_ones_cancel k₁ k₂ heq
      subst hk
      rcases hinfo₁ with ⟨rfl, d₁, hxs₁, rfl⟩ | ⟨ys₁, hvy₁, hney₁, hlt₁, rfl, hc₁⟩
      · rcases hinfo₂ with ⟨_, d₂, hxs₂, hk2⟩ | ⟨ys₂, _, hney₂, _, ht2, _⟩
        · have hd : d₁ = d₂ := by omega
          rw [hxs₁, hxs₂, hd]
        · rw [← ht] at ht2
          exact absurd ht2.symm (encND_ne_default hney₂)
      · rcases hinfo₂ with ⟨ht1, _⟩ | ⟨ys₂, hvy₂, hney₂, hlt₂, rfl, hc₂⟩
        · rw [← ht] at ht1
          exact absurd ht1 (encND_ne_default hney₁)
        · have hy := encND_inj_aux N ys₁ ys₂ (by omega) hvy₁ hvy₂ ht
          subst hy
          rcases hc₁ with ⟨hk1, d₁, rt₁, hxs₁, rfl⟩ | ⟨hk5, d₁, rt₁, hxs₁, rfl⟩ | ⟨hk2, hk5, d₁, e₁, rt₁, hxs₁, hk_eq, rfl⟩
          · rcases hc₂ with ⟨_, d₂, rt₂, hxs₂, hy2⟩ | ⟨hc25, _⟩ | ⟨hc22, _⟩
            · rw [hxs₁] at hv₁ ⊢; rw [hxs₂] at hv₂ ⊢
              have ⟨hd, hr⟩ := decND10_inj_of_valid hv₁ hv₂ hy2
              rw [hd, hr]
            · omega
            · omega
          · rcases hc₂ with ⟨hc1, _⟩ | ⟨_, d₂, rt₂, hxs₂, hy2⟩ | ⟨_, hc5, _⟩
            · omega
            · rw [hxs₁] at hv₁ ⊢; rw [hxs₂] at hv₂ ⊢
              have ⟨hd, hr⟩ := decND50_inj_of_valid hv₁ hv₂ hy2
              rw [hd, hr]
            · exact absurd hk5 hc5
          · rcases hc₂ with ⟨hc1, _⟩ | ⟨hc5, _⟩ | ⟨_, _, d₂, e₂, rt₂, hxs₂, hk2_eq, hy2⟩
            · omega
            · exact absurd hc5 hk5
            · rw [hxs₁] at hv₁ ⊢; rw [hxs₂] at hv₂ ⊢
              have hv1' : validND ((.L10, e₁) :: rt₁) = true := validND_tail hv₁
              have hv2' : validND ((.L10, e₂) :: rt₂) = true := validND_tail hv₂
              have ⟨he, hr⟩ := decND10_inj_of_valid hv1' hv2' hy2
              have hd : d₁ = d₂ := by omega
              rw [hd, he, hr]

private lemma encND_inj {xs₁ xs₂ : List (TokL × ℕ)}
    (hv₁ : validND xs₁ = true) (hv₂ : validND xs₂ = true)
    (heq : encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂) : xs₁ = xs₂ :=
  encND_inj_aux (guardedStackBitLen specL xs₁ + guardedStackBitLen specL xs₂)
    xs₁ xs₂ le_rfl hv₁ hv₂ heq

-- Dense side injectivity (`{Z, O, W}` RTL-canonical)

private def noZ1Oge2 : List (TokR × ℕ) → Bool
  | (.Z, 1) :: (.O, _ + 2) :: _ => false
  | _ => true

private lemma noZ1Oge2_of_O {d : ℕ} {xs : List (TokR × ℕ)}
    (hv : validD ((.O, d) :: xs) = true) : noZ1Oge2 xs = true := by
  cases xs with
  | nil => rfl
  | cons g rt =>
      rcases g with ⟨t, dg⟩
      cases t with
      | O => nomatch hv
      | W => rfl
      | Z =>
          match dg with
          | 0 | _ + 2 => rfl
          | 1 =>
              cases rt with
              | nil => rfl
              | cons g₂ _ =>
                  rcases g₂ with ⟨t₂, d₂⟩
                  cases t₂ with | Z | W => rfl | O => match d₂ with | 0 | 1 => rfl | _ + 2 => nomatch hv

private lemma validD_decWD {w : ℕ} {xs : List (TokR × ℕ)}
    (hv : validD ((.W, w) :: xs) = true) : validD (decWD w xs) = true := by
  cases w with
  | zero => exact validD_tail hv
  | succ w' =>
      change validD ((.W, w') :: xs) = true
      cases xs with
      | nil => rfl
      | cons g rt =>
          rcases g with ⟨t, _⟩
          cases t with
          | W | O => exact hv
          | Z =>
              cases rt with
              | nil => exact hv
              | cons g₂ _ => rcases g₂ with ⟨t₂, _⟩; cases t₂ <;> exact hv

private lemma noZ1Oge2_decWD {w : ℕ} {xs : List (TokR × ℕ)}
    (hv : validD ((.W, w) :: xs) = true) : noZ1Oge2 (decWD w xs) = true := by
  cases w with
  | succ _ => rfl
  | zero =>
      change noZ1Oge2 xs = true
      cases xs with
      | nil => rfl
      | cons g rt =>
          rcases g with ⟨t, dg⟩
          cases t with
          | W => nomatch hv
          | O => rfl
          | Z =>
              match dg with
              | 0 | _ + 2 => rfl
              | 1 =>
                  cases rt with
                  | nil => rfl
                  | cons g₂ _ =>
                      rcases g₂ with ⟨t₂, d₂⟩
                      cases t₂ with | Z | W => rfl | O => match d₂ with | 0 | 1 => rfl | _ + 2 => nomatch hv

private lemma blD_decWD (w : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (decWD w xs) + 6 =
      guardedStackBitLen specR ((.W, w) :: xs) := by
  cases w <;> (simp only [decWD, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_W]; omega)

private lemma validD_decZD {z : ℕ} {xs : List (TokR × ℕ)}
    (hv : validD ((.Z, z) :: xs) = true) : validD (decZD z xs) = true := by
  cases z with
  | zero => exact validD_tail hv
  | succ z' => cases xs with | nil => nomatch hv | cons g _ => rcases g with ⟨t, _⟩; cases t <;> exact hv

private lemma blD_decZD (z : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (decZD z xs) + 1 =
      guardedStackBitLen specR ((.Z, z) :: xs) := by
  cases z <;> (simp only [decZD, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z]; omega)

private lemma encD_cons_W_dec (w : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.W, w) :: xs) =
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specR (decWD w xs) := by
  cases w with
  | zero => rw [encD_cons_W]; rfl
  | succ w' => rw [encD_cons_W, decWD, encD_cons_W, lb_pow_W_succ]

private lemma encD_cons_Z_dec (z : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.Z, z) :: xs) =
      (0 : Fin 2) >> encGuardedHalf specR (decZD z xs) := by
  cases z with
  | zero => rw [encD_cons_Z]; rfl
  | succ z' => rw [encD_cons_Z, decZD, encD_cons_Z, lb_pow_0_succ]

private lemma encD_head_one_of_OW {t : TokR} {d : ℕ} {xs : List (TokR × ℕ)}
    (hneZ : t ≠ .Z) : (encGuardedHalf specR ((t, d) :: xs)).head = 1 := by
  cases t with
  | Z => exact absurd rfl hneZ
  | O => rw [encD_cons_O, lb_pow_1_succ, ListBlank.head_cons]
  | W => rw [encD_cons_W, lb_pow_W_succ, ListBlank.head_cons]

private lemma encD_head_zero_of_Z (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.Z, d) :: xs)).head = 0 := by
  rw [encD_cons_Z, lb_pow_0_succ, ListBlank.head_cons]

private lemma encD_ne_default_of_valid : ∀ {f : TokR × ℕ} {xs : List (TokR × ℕ)},
    validD (f :: xs) = true → encGuardedHalf specR (f :: xs) ≠ default
  | (.O, d), xs, _ => fun heq => by
      have h0 := congrArg ListBlank.head heq
      rw [encD_head_one_of_OW (by decide), head_default] at h0; nomatch h0
  | (.W, d), xs, _ => fun heq => by
      have h0 := congrArg ListBlank.head heq
      rw [encD_head_one_of_OW (by decide), head_default] at h0; nomatch h0
  | (.Z, d), [], hv => by nomatch hv
  | (.Z, d), f₂ :: rest, hv => fun heq => by
      rw [encD_cons_Z] at heq
      have hstrip : ∀ (k : ℕ) (t : ListBlank (Fin 2)), (([0] : List (Fin 2)) ^ k) +> t = default → t = default := by
        intro k t hk; induction k with | zero => exact hk | succ _ ih =>
          rw [lb_pow_0_succ] at hk
          have ht := congrArg ListBlank.tail hk
          rw [ListBlank.tail_cons, tail_default] at ht; exact ih ht
      exact encD_ne_default_of_valid (validD_tail hv) (hstrip (d + 1) _ heq)

private lemma encD_not_00111_shift_aux : ∀ (N : ℕ) (xs₁ xs₂ : List (TokR × ℕ)),
    guardedStackBitLen specR xs₁ + guardedStackBitLen specR xs₂ ≤ N →
    validD xs₁ = true → noZ1Oge2 xs₁ = true →
    validD xs₂ = true → noZ1Oge2 xs₂ = true →
    encGuardedHalf specR xs₁ =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs₂ →
    False
  | N, [], _, _, _, _, _, _, heq => by
      have h2 := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.head) heq
      simp only [encD_nil, tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h2; nomatch h2
  | N, (.O, _) :: _, _, _, _, _, _, _, heq => by
      have h0 := congrArg ListBlank.head heq
      rw [encD_head_one_of_OW (by decide), ListBlank.head_cons] at h0; nomatch h0
  | N, (.W, _) :: _, _, _, _, _, _, _, heq => by
      have h0 := congrArg ListBlank.head heq
      rw [encD_head_one_of_OW (by decide), ListBlank.head_cons] at h0; nomatch h0
  | 0, (.Z, _) :: _, _, hN, _, _, _, _, _ => by
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z] at hN
  | N + 1, (.Z, dz) :: rest₁, xs₂, hN, hv₁, hnz₁, hv₂, hnz₂, heq => by
      match dz with
      | 0 =>
          cases rest₁ with
          | nil => nomatch hv₁
          | cons g rt₁ =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | Z => nomatch hv₁
              | O =>
                  rw [encD_cons_Z, lb_pow_0_succ] at heq
                  change (0 : Fin 2) >> encGuardedHalf specR ((.O, dg) :: rt₁) = _ at heq
                  have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) heq
                  simp only [ListBlank.tail_cons, ListBlank.head_cons] at h1
                  rw [encD_head_one_of_OW (by decide)] at h1
                  nomatch h1
              | W =>
                  rw [encD_cons_Z, lb_pow_0_succ] at heq
                  change (0 : Fin 2) >> encGuardedHalf specR ((.W, dg) :: rt₁) = _ at heq
                  have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) heq
                  simp only [ListBlank.tail_cons, ListBlank.head_cons] at h1
                  rw [encD_head_one_of_OW (by decide)] at h1
                  nomatch h1
      | dz' + 2 =>
          rw [encD_cons_Z, lb_pow_0_succ, lb_pow_0_succ, lb_pow_0_succ] at heq
          have h2 := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.head) heq
          simp only [ListBlank.tail_cons, ListBlank.head_cons] at h2; nomatch h2
      | 1 =>
          rw [encD_cons_Z] at heq
          change (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest₁ = _ at heq
          have ht := (lb_cons_inj (lb_cons_inj heq).2).2
          cases rest₁ with
          | nil => nomatch hv₁
          | cons g rt₁ =>
              rcases g with ⟨t₁, d₁⟩
              cases t₁ with
              | Z => nomatch hv₁
              | W =>
                  rw [encD_cons_W_dec] at ht
                  have h3 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht
                  simp only [ListBlank.tail_cons, ListBlank.head_cons] at h3; nomatch h3
              | O =>
                  have hvrt : validD ((.O, d₁) :: rt₁) = true := validD_tail hv₁
                  match d₁ with
                  | 0 =>
                      rw [encD_cons_O, lb_pow_1_succ] at ht
                      change (1 : Fin 2) >> encGuardedHalf specR rt₁ = _ at ht
                      cases rt₁ with
                      | nil =>
                          have h4 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht
                          simp only [encD_nil, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h4
                          nomatch h4
                      | cons g₂ rt₂ =>
                          rcases g₂ with ⟨t₂, d₂⟩
                          cases t₂ with
                          | O => nomatch hvrt
                          | Z =>
                              have h4 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht
                              simp only [ListBlank.tail_cons, ListBlank.head_cons] at h4
                              rw [encD_head_zero_of_Z] at h4; nomatch h4
                          | W =>
                              rw [encD_cons_W_dec] at ht
                              have h4 := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.head) ht
                              simp only [ListBlank.tail_cons, ListBlank.head_cons] at h4; nomatch h4
                  | 1 =>
                      change (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rt₁ = _ at ht
                      have ht2 := (lb_cons_inj (lb_cons_inj ht).2).2
                      cases rt₁ with
                      | nil =>
                          have h5 := congrArg ListBlank.head ht2
                          rw [encD_nil, head_default, ListBlank.head_cons] at h5; nomatch h5
                      | cons g₂ rt₂ =>
                          rcases g₂ with ⟨t₂, d₂⟩
                          cases t₂ with
                          | O => nomatch hvrt
                          | Z =>
                              have h5 := congrArg ListBlank.head ht2
                              rw [encD_head_zero_of_Z, ListBlank.head_cons] at h5; nomatch h5
                          | W =>
                              have hvW : validD ((.W, d₂) :: rt₂) = true := validD_tail hvrt
                              rw [encD_cons_W_dec] at ht2
                              have ht3 := (lb_cons_inj ht2).2
                              have hdec := blD_decWD d₂ rt₂
                              have hbl : guardedStackBitLen specR xs₂ + guardedStackBitLen specR (decWD d₂ rt₂) ≤ N := by
                                have hbl1 : guardedStackBitLen specR ((.Z, 1) :: (.O, 1) :: (.W, d₂) :: rt₂) =
                                    4 + guardedStackBitLen specR ((.W, d₂) :: rt₂) := by
                                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z, blD_O]; omega
                                rw [hbl1, ← hdec] at hN; omega
                              exact encD_not_00111_shift_aux N xs₂ (decWD d₂ rt₂) hbl
                                hv₂ hnz₂ (validD_decWD hvW) (noZ1Oge2_decWD hvW) ht3.symm
                  | _ + 2 => nomatch hnz₁

private lemma decWD_inj_of_valid {w₁ w₂ : ℕ} {r₁ r₂ : List (TokR × ℕ)}
    (hv₁ : validD ((.W, w₁) :: r₁) = true) (hv₂ : validD ((.W, w₂) :: r₂) = true)
    (heq : decWD w₁ r₁ = decWD w₂ r₂) : w₁ = w₂ ∧ r₁ = r₂ := by
  cases w₁ with
  | zero =>
      cases w₂ with
      | zero => exact ⟨rfl, heq⟩
      | succ w₂' => rw [decWD, decWD] at heq; subst heq; nomatch hv₁
  | succ w₁' =>
      cases w₂ with
      | zero => rw [decWD, decWD] at heq; rw [← heq] at hv₂; nomatch hv₂
      | succ w₂' =>
          rw [decWD, decWD] at heq; cases heq; exact ⟨rfl, rfl⟩

private lemma encD_decomp_OW {f : TokR × ℕ} {xs : List (TokR × ℕ)}
    (hv : validD (f :: xs) = true) (hneZ : f.1 ≠ .Z) :
    ∃ (k : ℕ) (tail : ListBlank (Fin 2)), encGuardedHalf specR (f :: xs) = (([1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> tail) ∧
      ((tail = default ∧ ∃ d, f :: xs = [(.O, d)] ∧ k = d + 1) ∨
       (∃ r, f :: xs = (.O, k - 1) :: (.Z, 0) :: r ∧ validD r = true ∧ tail = encGuardedHalf specR r ∧
          guardedStackBitLen specR r < guardedStackBitLen specR (f :: xs) ∧ (encGuardedHalf specR r).head = 1) ∨
       (∃ d z r, f :: xs = (.O, d) :: (.Z, z + 2) :: r ∧ k = d + 1 ∧
          validD ((.Z, z) :: r) = true ∧ tail = (0 : Fin 2) >> encGuardedHalf specR ((.Z, z) :: r) ∧
          guardedStackBitLen specR ((.Z, z) :: r) < guardedStackBitLen specR (f :: xs)) ∨
       (∃ d r, f :: xs = (.O, d) :: (.Z, 1) :: r ∧ k = d + 1 ∧
          validD ((.Z, 1) :: r) = true ∧ validD r = true ∧ tail = (0 : Fin 2) >> encGuardedHalf specR r ∧
          guardedStackBitLen specR r < guardedStackBitLen specR (f :: xs)) ∨
       (∃ d w r, f :: xs = (.O, d) :: (.W, w) :: r ∧ k = d + 2 ∧
          validD ((.W, w) :: r) = true ∧
          tail = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD w r) ∧
          guardedStackBitLen specR (decWD w r) < guardedStackBitLen specR (f :: xs)) ∨
       (∃ w r, f :: xs = (.W, w) :: r ∧ k = 1 ∧
          validD ((.W, w) :: r) = true ∧
          tail = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD w r) ∧
          guardedStackBitLen specR (decWD w r) < guardedStackBitLen specR (f :: xs))) := by
  rcases f with ⟨t, d⟩
  cases t with
  | Z => exact absurd rfl hneZ
  | W =>
      have hbl := blD_decWD d xs
      refine ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD d xs),
        ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, xs, rfl, rfl, hv, rfl, by omega⟩))))⟩
      rw [encD_cons_W_dec]; rfl
  | O =>
      cases xs with
      | nil =>
          refine ⟨d + 1, default, ?_, Or.inl ⟨rfl, d, rfl, rfl⟩⟩
          conv_lhs => rw [encD_cons_O, encD_nil, ← zero_cons_default]
      | cons g rt =>
          rcases g with ⟨t₂, d₂⟩
          cases t₂ with
          | O => nomatch hv
          | W =>
              have hvW : validD ((.W, d₂) :: rt) = true := validD_tail hv
              have hbl := blD_decWD d₂ rt
              refine ⟨d + 2, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD d₂ rt),
                ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, d₂, rt, rfl, rfl, hvW, rfl, ?_⟩))))⟩
              · rw [encD_cons_O, encD_cons_W_dec]
                have hpow : (([1] : List (Fin 2)) ^ (d + 2)) +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD d₂ rt)) =
                    (([1] : List (Fin 2)) ^ (d + 1)) +> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD d₂ rt)) := by
                  rw [show d + 2 = (d + 1) + 1 by omega, list_pow_add, append_assoc_lb]; rfl
                exact hpow.symm
              · change guardedStackBitLen specR (decWD d₂ rt) < guardedFrameBitLen specR (.O, d) + guardedStackBitLen specR ((.W, d₂) :: rt)
                rw [blD_O]; omega
          | Z =>
              have hvZ : validD ((.Z, d₂) :: rt) = true := validD_tail hv
              have hvt : validD rt = true := validD_tail hvZ
              match d₂ with
              | 0 =>
                  cases rt with
                  | nil => nomatch hvZ
                  | cons g₃ rt₃ =>
                      rcases g₃ with ⟨t₃, d₃⟩
                      have hneZ3 : t₃ ≠ .Z := by intro hz; subst hz; nomatch hvZ
                      refine ⟨d + 1, encGuardedHalf specR ((t₃, d₃) :: rt₃), ?_,
                        Or.inr (Or.inl ⟨(t₃, d₃) :: rt₃, rfl, hvt, rfl, ?_, encD_head_one_of_OW hneZ3⟩)⟩
                      · rw [encD_cons_O, encD_cons_Z]; rfl
                      · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O, blD_Z]; omega
              | 1 =>
                  refine ⟨d + 1, (0 : Fin 2) >> encGuardedHalf specR rt, ?_,
                    Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rt, rfl, rfl, hvZ, hvt, rfl, ?_⟩)))⟩
                  · rw [encD_cons_O, encD_cons_Z, lb_pow_0_succ]; rfl
                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O, blD_Z]; omega
              | z' + 2 =>
                  have hvZ' : validD ((.Z, z') :: rt) = true := by
                    cases rt with
                    | nil => nomatch hvZ
                    | cons g₃ _ => rcases g₃ with ⟨t₃, _⟩; cases t₃ <;> exact hvZ
                  refine ⟨d + 1, (0 : Fin 2) >> encGuardedHalf specR ((.Z, z') :: rt), ?_,
                    Or.inr (Or.inr (Or.inl ⟨d, z', rt, rfl, rfl, hvZ', rfl, ?_⟩))⟩
                  · rw [encD_cons_O, encD_cons_Z, encD_cons_Z, lb_pow_0_succ, lb_pow_0_succ]
                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O, blD_Z]; omega

private lemma encD_Z1_not_W {k : ℕ} {r : List (TokR × ℕ)} {w : ℕ} {rw' : List (TokR × ℕ)}
    (hv_full : validD ((.O, k) :: (.Z, 1) :: r) = true)
    (hvW : validD ((.W, w) :: rw') = true)
    (heq : encGuardedHalf specR r = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD w rw')) :
    False := by
  have hvZ : validD ((.Z, 1) :: r) = true := validD_tail hv_full
  cases r with
  | nil => nomatch hvZ
  | cons g rt =>
      rcases g with ⟨t, dg⟩
      cases t with
      | Z => nomatch hvZ
      | W =>
          rw [encD_cons_W_dec] at heq
          have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) heq
          simp only [ListBlank.tail_cons, ListBlank.head_cons] at h1; nomatch h1
      | O =>
          have hvO : validD ((.O, dg) :: rt) = true := validD_tail hvZ
          match dg with
          | 0 =>
              rw [encD_cons_O, lb_pow_1_succ] at heq
              change (1 : Fin 2) >> encGuardedHalf specR rt = _ at heq
              cases rt with
              | nil =>
                  have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) heq
                  simp only [encD_nil, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h1
                  nomatch h1
              | cons g₂ rt₂ =>
                  rcases g₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | O => nomatch hvO
                  | Z =>
                      have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) heq
                      simp only [ListBlank.tail_cons, ListBlank.head_cons] at h1
                      rw [encD_head_zero_of_Z] at h1; nomatch h1
                  | W =>
                      rw [encD_cons_W_dec] at heq
                      have h2 := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.head) heq
                      simp only [ListBlank.tail_cons, ListBlank.head_cons] at h2; nomatch h2
          | 1 =>
              change (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rt = _ at heq
              have ht := (lb_cons_inj (lb_cons_inj heq).2).2
              cases rt with
              | nil =>
                  have h0 := congrArg ListBlank.head ht
                  rw [encD_nil, head_default, ListBlank.head_cons] at h0; nomatch h0
              | cons g₂ rt₂ =>
                  rcases g₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | O => nomatch hvO
                  | Z =>
                      have h0 := congrArg ListBlank.head ht
                      rw [encD_head_zero_of_Z, ListBlank.head_cons] at h0; nomatch h0
                  | W =>
                      have hvW₂ : validD ((.W, d₂) :: rt₂) = true := validD_tail hvO
                      rw [encD_cons_W_dec] at ht
                      have ht2 := (lb_cons_inj ht).2
                      exact encD_not_00111_shift_aux
                        (guardedStackBitLen specR (decWD w rw') + guardedStackBitLen specR (decWD d₂ rt₂))
                        (decWD w rw') (decWD d₂ rt₂) le_rfl
                        (validD_decWD hvW) (noZ1Oge2_decWD hvW)
                        (validD_decWD hvW₂) (noZ1Oge2_decWD hvW₂) ht2.symm
          | _ + 2 => nomatch hv_full

private lemma encD_inj_aux : ∀ (N : ℕ) (xs₁ xs₂ : List (TokR × ℕ)),
    guardedStackBitLen specR xs₁ + guardedStackBitLen specR xs₂ ≤ N →
    validD xs₁ = true → validD xs₂ = true →
    encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ → xs₁ = xs₂
  | N, [], [], _, _, _, _ => rfl
  | _, [], f :: rest, _, _, hv₂, heq => absurd heq.symm (encD_ne_default_of_valid hv₂)
  | _, f :: rest, [], _, hv₁, _, heq => absurd heq (encD_ne_default_of_valid hv₁)
  | 0, f :: _, _ :: _, hN, _, _, _ => by
      exfalso; rcases f with ⟨t, d⟩; cases t <;> simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z, blD_O, blD_W] at hN
  | N + 1, (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hN, hv₁, hv₂, heq => by
      cases t₁ with
      | Z =>
          cases t₂ with
          | Z =>
              have hr1 : r₁ ≠ [] ∧ ∃ g₁ rt₁, r₁ = g₁ :: rt₁ ∧ g₁.1 ≠ .Z := by
                cases r₁ with | nil => nomatch hv₁ | cons g₁ rt₁ => rcases g₁ with ⟨tg, dg⟩; cases tg with | Z => nomatch hv₁ | O => exact ⟨(fun h => by cases h), _, rt₁, rfl, by intro h; cases h⟩ | W => exact ⟨(fun h => by cases h), _, rt₁, rfl, by intro h; cases h⟩
              have hr2 : r₂ ≠ [] ∧ ∃ g₂ rt₂, r₂ = g₂ :: rt₂ ∧ g₂.1 ≠ .Z := by
                cases r₂ with | nil => nomatch hv₂ | cons g₂ rt₂ => rcases g₂ with ⟨tg, dg⟩; cases tg with | Z => nomatch hv₂ | O => exact ⟨(fun h => by cases h), _, rt₂, rfl, by intro h; cases h⟩ | W => exact ⟨(fun h => by cases h), _, rt₂, rfl, by intro h; cases h⟩
              obtain ⟨_, g₁, rt₁, hr₁_eq, hg₁⟩ := hr1
              obtain ⟨_, g₂, rt₂, hr₂_eq, hg₂⟩ := hr2
              rw [hr₁_eq] at heq; rw [hr₂_eq] at heq
              rw [encD_cons_Z, encD_cons_Z, ← ListBlank.cons_head_tail (encGuardedHalf specR (g₁ :: rt₁)),
                ← ListBlank.cons_head_tail (encGuardedHalf specR (g₂ :: rt₂)),
                encD_head_one_of_OW hg₁, encD_head_one_of_OW hg₂] at heq
              have ⟨hd, ht⟩ := lb_zeros_cancel (d₁ + 1) (d₂ + 1) heq
              have htail : encGuardedHalf specR r₁ = encGuardedHalf specR r₂ := by
                rw [hr₁_eq, hr₂_eq, ← ListBlank.cons_head_tail (encGuardedHalf specR (g₁ :: rt₁)),
                  ← ListBlank.cons_head_tail (encGuardedHalf specR (g₂ :: rt₂)),
                  encD_head_one_of_OW hg₁, encD_head_one_of_OW hg₂, ht]
              have hbl1 : guardedStackBitLen specR r₁ < guardedStackBitLen specR ((.Z, d₁) :: r₁) := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z]
              have hbl2 : guardedStackBitLen specR r₂ < guardedStackBitLen specR ((.Z, d₂) :: r₂) := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z]
              have hr := encD_inj_aux N r₁ r₂ (by omega) (validD_tail hv₁) (validD_tail hv₂) htail
              have hdeq : d₁ = d₂ := by omega
              rw [hdeq, hr]
          | O | W =>
              have h0 := congrArg ListBlank.head heq
              rw [encD_head_zero_of_Z, encD_head_one_of_OW (by intro h; cases h)] at h0; nomatch h0
      | O | W =>
          cases t₂ with
          | Z =>
              have h0 := congrArg ListBlank.head heq
              rw [encD_head_one_of_OW (by intro h; cases h), encD_head_zero_of_Z] at h0; nomatch h0
          | O | W =>
              obtain ⟨k₁, tail₁, hdec₁, hinfo₁⟩ := encD_decomp_OW hv₁ (by intro h; cases h)
              obtain ⟨k₂, tail₂, hdec₂, hinfo₂⟩ := encD_decomp_OW hv₂ (by intro h; cases h)
              rw [hdec₁, hdec₂] at heq
              obtain ⟨hk, ht⟩ := lb_ones_cancel k₁ k₂ heq
              subst hk
              subst ht
              rcases hinfo₁ with ⟨rfl, d₁', hx₁, rfl⟩ | ⟨rt₁, hx₁, hvt₁, rfl, hlt₁, hh₁⟩ | ⟨d₁', z₁, rt₁, hx₁, hk₁, hvZ₁, rfl, hlt₁⟩ | ⟨d₁', rt₁, hx₁, hk₁, hvZ₁, hvt₁, rfl, hlt₁⟩ | ⟨d₁', w₁, rt₁, hx₁, hk₁, hvW₁, rfl, hlt₁⟩ | ⟨w₁, rt₁, hx₁, hk₁, hvW₁, rfl, hlt₁⟩
              · -- Shape 1 vs all
                rcases hinfo₂ with ⟨_, d₂', hx₂, hk₂⟩ | ⟨rt₂, hx₂, hvt₂, ht₂, _, hh₂⟩ | ⟨_, _, rt₂, _, _, hvZ₂, ht₂, _⟩ | ⟨_, rt₂, _, _, hvZ₂, hvt₂, ht₂, _⟩ | ⟨_, _, _, _, _, _, ht₂, _⟩ | ⟨_, _, _, _, _, ht₂, _⟩
                · have hdeq : d₁' = d₂' := by omega
                  rw [hx₁, hx₂, hdeq]
                · have h0 := congrArg ListBlank.head ht₂
                  rw [head_default, hh₂] at h0; nomatch h0
                · have h1 := congrArg ListBlank.tail ht₂
                  simp only [tail_default, ListBlank.tail_cons] at h1
                  exact absurd h1.symm (encD_ne_default_of_valid hvZ₂)
                · have h0 := congrArg ListBlank.tail ht₂
                  simp only [tail_default, ListBlank.tail_cons] at h0
                  cases rt₂ with
                  | nil => nomatch hvZ₂
                  | cons _ _ => exact absurd h0.symm (encD_ne_default_of_valid hvt₂)
                · have h0 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₂
                  simp only [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h0; nomatch h0
                · have h0 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₂
                  simp only [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h0; nomatch h0
              · -- Shape 2 vs all
                rcases hinfo₂ with ⟨ht₁, _⟩ | ⟨rt₂, hx₂, hvt₂, ht₂, hlt₂, _⟩ | ⟨_, _, _, _, _, _, ht₂, _⟩ | ⟨_, _, _, _, _, _, ht₂, _⟩ | ⟨_, _, _, _, _, _, ht₂, _⟩ | ⟨_, _, _, _, _, ht₂, _⟩
                · rw [ht₁] at hh₁; rw [head_default] at hh₁; nomatch hh₁
                · have hr := encD_inj_aux N rt₁ rt₂ (by omega) hvt₁ hvt₂ ht₂
                  rw [hx₁, hx₂, hr]
                · have h0 := congrArg ListBlank.head ht₂; rw [hh₁, ListBlank.head_cons] at h0; nomatch h0
                · have h0 := congrArg ListBlank.head ht₂; rw [hh₁, ListBlank.head_cons] at h0; nomatch h0
                · have h0 := congrArg ListBlank.head ht₂; rw [hh₁, ListBlank.head_cons] at h0; nomatch h0
                · have h0 := congrArg ListBlank.head ht₂; rw [hh₁, ListBlank.head_cons] at h0; nomatch h0
              · -- Shape 3 (`DZ :: z+2`) vs all
                rcases hinfo₂ with ⟨ht₁, _⟩ | ⟨_, _, _, ht₂, _, hh₂⟩ | ⟨d₂', z₂, rt₂, hx₂, hk₂, hvZ₂, ht₂, hlt₂⟩ | ⟨d₂', rt₂, hx₂, _, hvZ₂, _, ht₂, _⟩ | ⟨_, _, _, _, _, _, ht₂, _⟩ | ⟨_, _, _, _, _, ht₂, _⟩
                · have h1 := congrArg ListBlank.tail ht₁
                  simp only [tail_default, ListBlank.tail_cons] at h1
                  exact absurd h1 (encD_ne_default_of_valid hvZ₁)
                · have h0 := congrArg ListBlank.head ht₂; rw [ListBlank.head_cons, hh₂] at h0; nomatch h0
                · have htail := (lb_cons_inj ht₂).2
                  have hr := encD_inj_aux N ((.Z, z₁) :: rt₁) ((.Z, z₂) :: rt₂) (by omega) hvZ₁ hvZ₂ htail
                  cases hr
                  have hd : d₁' = d₂' := by omega
                  rw [hx₁, hx₂, hd]
                · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₂
                  simp only [ListBlank.tail_cons] at h1
                  rw [encD_head_zero_of_Z] at h1
                  cases rt₂ with
                  | nil => nomatch hvZ₂
                  | cons g₂ _ =>
                      rcases g₂ with ⟨t₂', _⟩
                      cases t₂' with | Z => nomatch hvZ₂ | O | W => rw [encD_head_one_of_OW (by intro h; cases h)] at h1; nomatch h1
                · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₂; simp only [ListBlank.tail_cons, ListBlank.head_cons] at h1
                  rw [encD_head_zero_of_Z] at h1; nomatch h1
                · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₂; simp only [ListBlank.tail_cons, ListBlank.head_cons] at h1
                  rw [encD_head_zero_of_Z] at h1; nomatch h1
              · -- Shape 4 (`DZ :: 1`) vs all
                rcases hinfo₂ with ⟨ht₁, _⟩ | ⟨_, _, _, ht₂, _, hh₂⟩ | ⟨_, _, _, _, _, hvZ₂, ht₂, _⟩ | ⟨d₂', rt₂, hx₂, hk₂, _, hvt₂, ht₂, hlt₂⟩ | ⟨d₂', w₂, rt₂, hx₂, hk₂, hvW₂, ht₂, _⟩ | ⟨w₂, rt₂, hx₂, hk₂, hvW₂, ht₂, _⟩
                · have h0 := congrArg ListBlank.tail ht₁; simp only [tail_default, ListBlank.tail_cons] at h0
                  cases rt₁ with
                  | nil => nomatch hvZ₁
                  | cons _ _ => exact absurd h0 (encD_ne_default_of_valid hvt₁)
                · have h0 := congrArg ListBlank.head ht₂; rw [ListBlank.head_cons, hh₂] at h0; nomatch h0
                · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₂
                  simp only [ListBlank.tail_cons] at h1
                  rw [encD_head_zero_of_Z] at h1
                  cases rt₁ with
                  | nil => nomatch hvZ₁
                  | cons g₁ _ => rcases g₁ with ⟨t₁', _⟩; cases t₁' with | Z => nomatch hvZ₁ | O | W => rw [encD_head_one_of_OW (by intro h; cases h)] at h1; nomatch h1
                · have htail := (lb_cons_inj ht₂).2
                  have hr := encD_inj_aux N rt₁ rt₂ (by omega) hvt₁ hvt₂ htail
                  have hd : d₁' = d₂' := by omega
                  rw [hx₁, hx₂, hd, hr]
                · rw [hx₁] at hv₁; exact False.elim (encD_Z1_not_W hv₁ hvW₂ (lb_cons_inj ht₂).2)
                · rw [hx₁] at hv₁; exact False.elim (encD_Z1_not_W hv₁ hvW₂ (lb_cons_inj ht₂).2)
              · -- Shape 5 vs all
                rcases hinfo₂ with ⟨ht₁, _⟩ | ⟨_, _, _, ht₂, _, hh₂⟩ | ⟨_, _, _, _, _, _, ht₂, _⟩ | ⟨d₂', rt₂, hx₂, hk₂, _, _, ht₂, _⟩ | ⟨d₂', w₂, rt₂, hx₂, hk₂, hvW₂, ht₂, hlt₂⟩ | ⟨w₂, rt₂, hx₂, hk₂, hvW₂, ht₂, _⟩
                · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₁
                  simp only [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h1; nomatch h1
                · have h0 := congrArg ListBlank.head ht₂; rw [ListBlank.head_cons, hh₂] at h0; nomatch h0
                · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₂; simp only [ListBlank.tail_cons, ListBlank.head_cons] at h1
                  rw [encD_head_zero_of_Z] at h1; nomatch h1
                · rw [hx₂] at hv₂; exact False.elim (encD_Z1_not_W hv₂ hvW₁ (lb_cons_inj ht₂).2.symm)
                · have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj ht₂).2).2).2).2
                  have hdec := encD_inj_aux N (decWD w₁ rt₁) (decWD w₂ rt₂) (by omega)
                    (validD_decWD hvW₁) (validD_decWD hvW₂) htail
                  have ⟨hw, hr⟩ := decWD_inj_of_valid hvW₁ hvW₂ hdec
                  have hd : d₁' = d₂' := by omega
                  rw [hx₁, hx₂, hd, hw, hr]
                · omega
              · -- Shape 6 vs all
                rcases hinfo₂ with ⟨ht₁, _⟩ | ⟨_, _, _, ht₂, _, hh₂⟩ | ⟨_, _, _, _, _, _, ht₂, _⟩ | ⟨d₂', rt₂, hx₂, hk₂, _, _, ht₂, _⟩ | ⟨d₂', w₂, rt₂, hx₂, hk₂, hvW₂, ht₂, _⟩ | ⟨w₂, rt₂, hx₂, hk₂, hvW₂, ht₂, hlt₂⟩
                · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₁
                  simp only [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h1; nomatch h1
                · have h0 := congrArg ListBlank.head ht₂; rw [ListBlank.head_cons, hh₂] at h0; nomatch h0
                · have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht₂; simp only [ListBlank.tail_cons, ListBlank.head_cons] at h1
                  rw [encD_head_zero_of_Z] at h1; nomatch h1
                · rw [hx₂] at hv₂; exact False.elim (encD_Z1_not_W hv₂ hvW₁ (lb_cons_inj ht₂).2.symm)
                · omega
                · have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj ht₂).2).2).2).2
                  have hdec := encD_inj_aux N (decWD w₁ rt₁) (decWD w₂ rt₂) (by omega)
                    (validD_decWD hvW₁) (validD_decWD hvW₂) htail
                  have ⟨hw, hr⟩ := decWD_inj_of_valid hvW₁ hvW₂ hdec
                  rw [hx₁, hx₂, hw, hr]

private lemma encD_inj {xs₁ xs₂ : List (TokR × ℕ)}
    (hv₁ : validD xs₁ = true) (hv₂ : validD xs₂ = true)
    (heq : encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂) : xs₁ = xs₂ :=
  encD_inj_aux (guardedStackBitLen specR xs₁ + guardedStackBitLen specR xs₂)
    xs₁ xs₂ le_rfl hv₁ hv₂ heq

private lemma listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private lemma evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv₁ hv₂ heq
  have ⟨hnn₁, hvND₁, hvD₁⟩ := (evalValid_iff _).mp hv₁
  have ⟨hnn₂, hvND₂, hvD₂⟩ := (evalValid_iff _).mp hv₂
  dsimp only at hnn₁ hvND₁ hvD₁ hnn₂ hvND₂ hvD₂
  have hneL₁ : L₁ ≠ [] := by cases L₁ with | nil => nomatch hnn₁ | cons _ _ => intro h; cases h
  have hneL₂ : L₂ ≠ [] := by cases L₂ with | nil => nomatch hnn₂ | cons _ _ => intro h; cases h
  cases m₁ <;> cases m₂ <;> simp only [evalStackCfg] at heq
  · have hL := encND_inj hvND₁ hvND₂ (congrArg (fun x => x.tape.left) heq)
    have hR := encD_inj hvD₁ hvD₂ (listblank_eq_of_head_tail (congrArg (fun x => x.tape.head) heq) (congrArg (fun x => x.tape.right) heq))
    rw [hL, hR]
  · have hl := congrArg (fun x => x.tape.left.head) heq
    rw [encND_head_one hneL₁, ListBlank.head_cons] at hl; nomatch hl
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hl := congrArg (fun x => x.tape.left.head) heq
    rw [ListBlank.head_cons, encND_head_one hneL₂] at hl; nomatch hl
  · have hL := encND_inj hvND₁ hvND₂ (lb_cons_inj (congrArg (fun x => x.tape.left) heq)).2
    have hR := encD_inj hvD₁ hvD₂ (listblank_eq_of_head_tail (congrArg (fun x => x.tape.head) heq) (congrArg (fun x => x.tape.right) heq))
    rw [hL, hR]
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hL := encND_inj hvND₁ hvND₂ (listblank_eq_of_head_tail (congrArg (fun x => x.tape.head) heq) (congrArg (fun x => x.tape.left) heq))
    have hR := encD_inj hvD₁ hvD₂ (congrArg (fun x => x.tape.right) heq)
    rw [hL, hR]
  · have hh := congrArg (fun x => x.tape.head) heq
    rw [encND_head_one hneL₁, ListBlank.head_cons] at hh; nomatch hh
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hh := congrArg (fun x => x.tape.head) heq
    rw [ListBlank.head_cons, encND_head_one hneL₂] at hh; nomatch hh
  · have htL : (0 : Fin 2) >> encGuardedHalf specL L₁ = (0 : Fin 2) >> encGuardedHalf specL L₂ :=
      listblank_eq_of_head_tail (congrArg (fun x => x.tape.head) heq) (congrArg (fun x => x.tape.left) heq)
    have hL := encND_inj hvND₁ hvND₂ (lb_cons_inj htL).2
    have hR := encD_inj hvD₁ hvD₂ (congrArg (fun x => x.tape.right) heq)
    rw [hL, hR]
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hq := congrArg Cfg.q heq; nomatch hq
  · have hL := encND_inj hvND₁ hvND₂ (listblank_eq_of_head_tail (congrArg (fun x => x.tape.head) heq) (congrArg (fun x => x.tape.left) heq))
    have hR := encD_inj hvD₁ hvD₂ (lb_cons_inj (congrArg (fun x => x.tape.right) heq)).2
    rw [hL, hR]

-- Nowhere-dense side constructive `NoFactor [0, 0, 1]`

private def No001LB (t : ListBlank (Fin 2)) : Prop :=
  ∀ pos : ℕ, ¬ (t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)

private def IsNDStream (t : ListBlank (Fin 2)) : Prop :=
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

private lemma no001LB_cons0_stream {t : ListBlank (Fin 2)} (hs : IsNDStream t) (h : No001LB t) :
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

private lemma no001LB_pow10 (n : ℕ) {t : ListBlank (Fin 2)} (hs : IsNDStream t) (h : No001LB t) :
    No001LB ((([1, 0] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      have hs' : IsNDStream ((([1, 0] : List (Fin 2)) ^ n) +> t) := by
        cases n with
        | zero => exact hs
        | succ _ => exact Or.inr ⟨_, rfl⟩
      rw [lb_pow_10_succ]
      exact no001LB_cons1 (no001LB_cons0_stream hs' ih)

private lemma no001LB_pow50 (n : ℕ) {t : ListBlank (Fin 2)} (hs : IsNDStream t) (h : No001LB t) :
    No001LB ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      have hs' : IsNDStream ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ n) +> t) := by
        cases n with
        | zero => exact hs
        | succ _ => exact Or.inr ⟨_, rfl⟩
      rw [lb_pow_50_succ]
      exact no001LB_cons1 (no001LB_cons1 (no001LB_cons1 (no001LB_cons1 (no001LB_cons1 (no001LB_cons0_stream hs' ih)))))

private lemma isNDStream_encND (xs : List (TokL × ℕ)) : IsNDStream (encGuardedHalf specL xs) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact Or.inr ⟨_, by rw [encND_cons_1, lb_pow_1_succ]⟩
      | L10 => exact Or.inr ⟨_, by rw [encND_cons_10, lb_pow_10_succ]⟩
      | L50 => exact Or.inr ⟨_, by rw [encND_cons_50, lb_pow_50_succ]⟩

private lemma no001LB_encND : ∀ xs : List (TokL × ℕ), No001LB (encGuardedHalf specL xs)
  | [] => no001LB_default
  | (.L1, d) :: rs => by rw [encND_cons_1]; exact no001LB_pow1 (d + 1) (no001LB_encND rs)
  | (.L10, d) :: rs => by
      rw [encND_cons_10]
      exact no001LB_pow10 (d + 1) (isNDStream_encND rs) (no001LB_encND rs)
  | (.L50, d) :: rs => by
      rw [encND_cons_50]
      exact no001LB_pow50 (d + 1) (isNDStream_encND rs) (no001LB_encND rs)

private theorem nd_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specL s.L) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 : (encGuardedHalf specL s.L).nth pos = 0 := hmatch 0 (by decide)
  have h1 : (encGuardedHalf specL s.L).nth (pos + 1) = 0 := hmatch 1 (by decide)
  have h2 : (encGuardedHalf specL s.L).nth (pos + 2) = 1 := hmatch 2 (by decide)
  exact no001LB_encND s.L pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 6: Arithmetic, Push/Dec Validity, Encoding, Bit-Length, & `HalfUpdate`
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

private lemma zeros_pow_default : ∀ k : ℕ, (([0] : List (Fin 2)) ^ k) +> (default : ListBlank (Fin 2)) = default
  | 0 => rfl
  | k + 1 => by rw [lb_pow_0_succ, zeros_pow_default k, zero_cons_default]

private lemma divMod2_spec (n : ℕ) :
    ∃ q b, divMod2 n = (q, b) ∧ n = 2 * q + (if b then 1 else 0) := by
  induction n with
  | zero => exact ⟨0, false, rfl, rfl⟩
  | succ n ih =>
      rcases ih with ⟨q, b, hq, hn⟩
      rw [divMod2, hq]
      cases b with
      | false => exact ⟨q, true, rfl, by rw [if_pos (rfl : true = true)]; rw [if_neg Bool.false_ne_true] at hn; omega⟩
      | true => exact ⟨q + 1, false, rfl, by rw [if_neg Bool.false_ne_true]; rw [if_pos (rfl : true = true)] at hn; omega⟩

private lemma divMod3_spec (n : ℕ) :
    ∃ q r, divMod3 n = (q, r) ∧ r < 3 ∧ n = 3 * q + r := by
  induction n with
  | zero => exact ⟨0, 0, rfl, by omega, rfl⟩
  | succ n ih =>
      rcases ih with ⟨q, r, hq, hr, hn⟩
      rw [divMod3, hq]
      match r, hr with
      | 0, _ => exact ⟨q, 1, rfl, by omega, by omega⟩
      | 1, _ => exact ⟨q, 2, rfl, by omega, by omega⟩
      | 2, _ => exact ⟨q + 1, 0, rfl, by omega, by omega⟩
      | _ + 3, hr => omega

private lemma pow_1_split3 (q : ℕ) (r : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (3 * q + r)) +> t =
      (([1, 1, 1] : List (Fin 2)) ^ q) +> ((([1] : List (Fin 2)) ^ r) +> t) := by
  have h3 : ∀ k : ℕ, (([1] : List (Fin 2)) ^ (3 * k)) = ([1, 1, 1] : List (Fin 2)) ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [show 3 * (k + 1) = 3 + 3 * k by omega, list_pow_add, ih, list_pow_succ_left]; rfl
  rw [list_pow_add, h3, append_assoc_lb]

private lemma validND_notNil {xs : List (TokL × ℕ)} (hn : notNilND xs = true) : xs ≠ [] := by
  cases xs with | nil => nomatch hn | cons _ _ => intro h; cases h

-- ND primitives: `pushND10_1`, `pushND50`, `pushND1`, `repND_1_10`, `pushND_011`, `pushND_111`

private lemma validND_pushND10_1 {xs : List (TokL × ℕ)}
    (hv : validND xs = true) (hne : xs ≠ []) :
    validND (pushND10_1 xs) = true ∧ pushND10_1 xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L10 =>
          refine ⟨?_, fun h => by cases h⟩
          cases rest with
          | nil => nomatch hv
          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
      | L1 => exact ⟨hv, fun h => by cases h⟩
      | L50 => exact ⟨hv, fun h => by cases h⟩

private lemma encND_pushND10_1 (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushND10_1 xs) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL xs := by
  cases xs with
  | nil => dsimp only [pushND10_1]; rw [encND_cons_10]; rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L10 => dsimp only [pushND10_1]; rw [encND_cons_10, encND_cons_10, lb_pow_10_succ]
      | L1 => dsimp only [pushND10_1]; rw [encND_cons_10]; rfl
      | L50 => dsimp only [pushND10_1]; rw [encND_cons_10]; rfl

private lemma blND_pushND10_1 (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushND10_1 xs) = 2 + guardedStackBitLen specL xs := by
  cases xs with
  | nil => simp [pushND10_1, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_10]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L10 => simp [pushND10_1, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_10]; omega
      | L1 => simp [pushND10_1, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_10]
      | L50 => simp [pushND10_1, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_10]

private lemma huND_pushND10_1 (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushND10_1 xs) 0 2 false := by
  cases xs with
  | nil => exact Or.inl ⟨[], [(.L10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L10 =>
          refine Or.inr ⟨[], [], .L10, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
          · exact (decide_eq_false (by omega)).symm
      | L1 => exact Or.inl ⟨[], [(.L10, 0)], (.L1, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩
      | L50 => exact Or.inl ⟨[], [(.L10, 0)], (.L50, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩

private lemma validND_pushND50 (k : ℕ) {xs : List (TokL × ℕ)}
    (hv : validND xs = true) (hne : xs ≠ []) :
    validND (pushND50 k xs) = true ∧ pushND50 k xs ≠ [] := by
  cases k with
  | zero => exact ⟨hv, hne⟩
  | succ k' =>
      cases xs with
      | nil => exact absurd rfl hne
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L50 =>
              refine ⟨?_, fun h => by cases h⟩
              cases rest with
              | nil => nomatch hv
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L1 => exact ⟨hv, fun h => by cases h⟩
          | L10 => exact ⟨hv, fun h => by cases h⟩

private lemma encND_pushND50 (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushND50 k xs) =
      (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specL xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases xs with
      | nil => dsimp only [pushND50]; rw [encND_cons_50, encND_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L50 =>
              dsimp only [pushND50]
              rw [encND_cons_50, encND_cons_50,
                show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | L1 => dsimp only [pushND50]; rw [encND_cons_50]
          | L10 => dsimp only [pushND50]; rw [encND_cons_50]

private lemma blND_pushND50 (k : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushND50 k xs) = 6 * k + guardedStackBitLen specL xs := by
  cases k with
  | zero => simp [pushND50]
  | succ k' =>
      cases xs with
      | nil => simp [pushND50, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_50]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L50 => simp [pushND50, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_50]; omega
          | L1 => simp [pushND50, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_50]
          | L10 => simp [pushND50, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_50]

private lemma huND_pushND50 (k : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushND50 k xs) 0 (6 * k) false := by
  cases k with
  | zero => exact hu_id specL xs
  | succ k' =>
      cases xs with
      | nil =>
          refine Or.inl ⟨[], [(.L50, k')], [], rfl, rfl, rfl, ?_, rfl⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L50 =>
              refine Or.inr ⟨[], [], .L50, d, d + k' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · exact (decide_eq_false (by omega)).symm
          | L1 =>
              refine Or.inl ⟨[], [(.L50, k')], (.L1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          | L10 =>
              refine Or.inl ⟨[], [(.L50, k')], (.L10, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma validND_pushND1 (c : ℕ) {xs : List (TokL × ℕ)} (hv : validND xs = true) :
    validND (pushND1 c xs) = true := by
  cases c with
  | zero => exact hv
  | succ c' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushND1]
              by_cases h3 : Nat.beq (d + c' + 1) 3 = true
              · rw [h3, if_pos rfl]
                cases rest with
                | nil => rfl
                | cons g rest2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 => nomatch hv
                    | L50 => nomatch hv
                    | L10 =>
                        have ⟨hv10, hne10⟩ := validND_decND10 dg (validND_tail hv)
                        exact (validND_pushND50 1 hv10 hne10).1
              · have hf3 : Nat.beq (d + c' + 1) 3 = false := Bool.eq_false_iff.mpr h3
                rw [hf3, if_neg Bool.false_ne_true]
                cases rest with
                | nil => rfl
                | cons g rest2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 => nomatch hv
                    | L50 => nomatch hv
                    | L10 =>
                        change (!(Nat.beq (d + c' + 1) 3) && validND ((.L10, dg) :: rest2)) = true
                        rw [hf3, Bool.not_false, Bool.true_and]
                        exact validND_tail hv
          | L10 =>
              simp only [pushND1]
              by_cases h3 : Nat.beq c' 3 = true
              · rw [h3, if_pos rfl]
                have ⟨hv10, hne10⟩ := validND_decND10 d hv
                exact (validND_pushND50 1 hv10 hne10).1
              · have hf3 : Nat.beq c' 3 = false := Bool.eq_false_iff.mpr h3
                rw [hf3, if_neg Bool.false_ne_true]
                change (!(Nat.beq c' 3) && validND ((.L10, d) :: rest)) = true
                rw [hf3, Bool.not_false, Bool.true_and]
                exact hv
          | L50 =>
              simp only [pushND1]
              have ⟨hv50, hne50⟩ := validND_decND50 d hv
              have ⟨hv10, hne10⟩ := validND_pushND10_1 hv50 hne50
              cases hpush : pushND10_1 (decND50 d rest) with
              | nil => exact absurd hpush hne10
              | cons hd rt =>
                  rcases hd with ⟨tp, dp⟩
                  cases tp with
                  | L1 => cases heq : decND50 d rest with | nil => exact absurd heq hne50 | cons g _ => rw [heq] at hpush; rcases g with ⟨tg, _⟩; cases tg <;> nomatch hpush
                  | L50 => cases heq : decND50 d rest with | nil => exact absurd heq hne50 | cons g _ => rw [heq] at hpush; rcases g with ⟨tg, _⟩; cases tg <;> nomatch hpush
                  | L10 =>
                      change (!(Nat.beq (c' + 4) 3) && validND ((.L10, dp) :: rt)) = true
                      have hne3 : Nat.beq (c' + 4) 3 = false :=
                        Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
                      rw [hne3, Bool.not_false, Bool.true_and, ← hpush]
                      exact hv10

private lemma pushND50_succ_head (k : ℕ) (xs : List (TokL × ℕ)) :
    ∃ d r, pushND50 (k + 1) xs = (.L50, d) :: r := by
  cases xs with
  | nil => exact ⟨k, [], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L50 => exact ⟨d + k + 1, rest, rfl⟩
      | L1 => exact ⟨k, (.L1, d) :: rest, rfl⟩
      | L10 => exact ⟨k, (.L10, d) :: rest, rfl⟩

private lemma pushND1_ne_nil (c : ℕ) (hc : 1 ≤ c) (xs : List (TokL × ℕ)) :
    pushND1 c xs ≠ [] := by
  cases c with
  | zero => omega
  | succ c' =>
      cases xs with
      | nil => intro h; cases h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              by_cases h3 : Nat.beq (d + c' + 1) 3 = true
              · cases rest with
                | nil =>
                    have hp : pushND1 (c' + 1) [(.L1, d)] = [(.L1, 3)] := by
                      simp only [pushND1]; rw [h3, if_pos rfl]
                    rw [hp]; intro h; cases h
                | cons g rest2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 =>
                        have hp : pushND1 (c' + 1) ((.L1, d) :: (.L1, dg) :: rest2) =
                            (.L1, 3) :: (.L1, dg) :: rest2 := by
                          simp only [pushND1]; rw [h3, if_pos rfl]
                        rw [hp]; intro h; cases h
                    | L50 =>
                        have hp : pushND1 (c' + 1) ((.L1, d) :: (.L50, dg) :: rest2) =
                            (.L1, 3) :: (.L50, dg) :: rest2 := by
                          simp only [pushND1]; rw [h3, if_pos rfl]
                        rw [hp]; intro h; cases h
                    | L10 =>
                        have hp : pushND1 (c' + 1) ((.L1, d) :: (.L10, dg) :: rest2) =
                            pushND50 1 (decND10 dg rest2) := by
                          simp only [pushND1]; rw [h3, if_pos rfl]
                        obtain ⟨dp, rp, h50⟩ := pushND50_succ_head 0 (decND10 dg rest2)
                        rw [hp, h50]; intro h; cases h
              · have hp : pushND1 (c' + 1) ((.L1, d) :: rest) = (.L1, d + c' + 1) :: rest := by
                  simp only [pushND1]; rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                rw [hp]; intro h; cases h
          | L10 =>
              by_cases h3 : Nat.beq c' 3 = true
              · have hp : pushND1 (c' + 1) ((.L10, d) :: rest) = pushND50 1 (decND10 d rest) := by
                  simp only [pushND1]; rw [h3, if_pos rfl]
                obtain ⟨dp, rp, h50⟩ := pushND50_succ_head 0 (decND10 d rest)
                rw [hp, h50]; intro h; cases h
              · have hp : pushND1 (c' + 1) ((.L10, d) :: rest) = (.L1, c') :: (.L10, d) :: rest := by
                  simp only [pushND1]; rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                rw [hp]; intro h; cases h
          | L50 => simp only [pushND1]; intro h; cases h

private lemma pushND1_notHeadND10 (c : ℕ) (hc : 1 ≤ c) (xs : List (TokL × ℕ)) :
    ∀ d r, pushND1 c xs ≠ (.L10, d) :: r := by
  intro d' r'
  cases c with
  | zero => omega
  | succ c' =>
      cases xs with
      | nil => intro h; cases h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              by_cases h3 : Nat.beq (d + c' + 1) 3 = true
              · cases rest with
                | nil =>
                    have hp : pushND1 (c' + 1) [(.L1, d)] = [(.L1, 3)] := by
                      simp only [pushND1]; rw [h3, if_pos rfl]
                    rw [hp]; intro h; cases h
                | cons g rest2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 =>
                        have hp : pushND1 (c' + 1) ((.L1, d) :: (.L1, dg) :: rest2) =
                            (.L1, 3) :: (.L1, dg) :: rest2 := by
                          simp only [pushND1]; rw [h3, if_pos rfl]
                        rw [hp]; intro h; cases h
                    | L50 =>
                        have hp : pushND1 (c' + 1) ((.L1, d) :: (.L50, dg) :: rest2) =
                            (.L1, 3) :: (.L50, dg) :: rest2 := by
                          simp only [pushND1]; rw [h3, if_pos rfl]
                        rw [hp]; intro h; cases h
                    | L10 =>
                        have hp : pushND1 (c' + 1) ((.L1, d) :: (.L10, dg) :: rest2) =
                            pushND50 1 (decND10 dg rest2) := by
                          simp only [pushND1]; rw [h3, if_pos rfl]
                        obtain ⟨dp, rp, h50⟩ := pushND50_succ_head 0 (decND10 dg rest2)
                        rw [hp, h50]; intro h; cases h
              · have hp : pushND1 (c' + 1) ((.L1, d) :: rest) = (.L1, d + c' + 1) :: rest := by
                  simp only [pushND1]; rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                rw [hp]; intro h; cases h
          | L10 =>
              by_cases h3 : Nat.beq c' 3 = true
              · have hp : pushND1 (c' + 1) ((.L10, d) :: rest) = pushND50 1 (decND10 d rest) := by
                  simp only [pushND1]; rw [h3, if_pos rfl]
                obtain ⟨dp, rp, h50⟩ := pushND50_succ_head 0 (decND10 d rest)
                rw [hp, h50]; intro h; cases h
              · have hp : pushND1 (c' + 1) ((.L10, d) :: rest) = (.L1, c') :: (.L10, d) :: rest := by
                  simp only [pushND1]; rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                rw [hp]; intro h; cases h
          | L50 => simp only [pushND1]; intro h; cases h

private lemma encND_pushND1 (c : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushND1 c xs) =
      (([1] : List (Fin 2)) ^ c) +> encGuardedHalf specL xs := by
  cases c with
  | zero => rfl
  | succ c' =>
      cases xs with
      | nil => dsimp only [pushND1]; rw [encND_cons_1, encND_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushND1]
              by_cases h3 : Nat.beq (d + c' + 1) 3 = true
              · have heq3 : d + c' + 1 = 3 := Nat.eq_of_beq_eq_true h3
                rw [h3, if_pos rfl]
                cases rest with
                | nil =>
                    rw [encND_cons_1, encND_cons_1, encND_nil, ← append_assoc_lb, ← list_pow_add,
                      show 3 + 1 = (c' + 1) + (d + 1) by omega]
                | cons g rest2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 =>
                        conv_lhs => rw [encND_cons_1]
                        conv_rhs => rw [encND_cons_1]
                        rw [← append_assoc_lb, ← list_pow_add,
                          show 3 + 1 = (c' + 1) + (d + 1) by omega]
                    | L50 =>
                        conv_lhs => rw [encND_cons_1]
                        conv_rhs => rw [encND_cons_1]
                        rw [← append_assoc_lb, ← list_pow_add,
                          show 3 + 1 = (c' + 1) + (d + 1) by omega]
                    | L10 =>
                        rw [encND_pushND50, list_pow_succ_left, list_pow_zero, List.append_nil,
                          encND_cons_1, ← append_assoc_lb, ← list_pow_add,
                          show (c' + 1) + (d + 1) = 4 by omega, encND_cons_10_dec dg rest2]
                        rfl
              · rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                conv_lhs => rw [encND_cons_1]
                conv_rhs => rw [encND_cons_1]
                rw [← append_assoc_lb, ← list_pow_add, show d + c' + 1 + 1 = (c' + 1) + (d + 1) by omega]
          | L10 =>
              simp only [pushND1]
              by_cases h3 : Nat.beq c' 3 = true
              · have heq3 : c' = 3 := Nat.eq_of_beq_eq_true h3
                rw [h3, if_pos rfl, heq3, encND_pushND50, encND_cons_10_dec d rest]
                rfl
              · rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true, encND_cons_1]
          | L50 =>
              simp only [pushND1]
              rw [encND_cons_1, encND_pushND10_1, encND_cons_50_dec d rest]
              rw [show c' + 4 + 1 = (c' + 1) + 4 by omega, list_pow_add, append_assoc_lb]; rfl

private lemma blND_pushND1 (c : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushND1 c xs) = c + guardedStackBitLen specL xs := by
  cases c with
  | zero => simp [pushND1]
  | succ c' =>
      cases xs with
      | nil => simp [pushND1, guardedStackBitLen_nil, guardedStackBitLen_cons, blND_1]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushND1]
              by_cases h3 : Nat.beq (d + c' + 1) 3 = true
              · have heq3 : d + c' + 1 = 3 := Nat.eq_of_beq_eq_true h3
                rw [h3, if_pos rfl]
                cases rest with
                | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blND_1]; omega
                | cons g rest2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blND_1]; omega
                    | L50 => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blND_1]; omega
                    | L10 =>
                        rw [blND_pushND50]
                        change 6 + guardedStackBitLen specL (decND10 dg rest2) =
                          c' + 1 + (guardedFrameBitLen specL (.L1, d) + guardedStackBitLen specL ((.L10, dg) :: rest2))
                        rw [blND_1]
                        have hdec := blND_decND10 dg rest2
                        omega
              · rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blND_1]; omega
          | L10 =>
              simp only [pushND1]
              by_cases h3 : Nat.beq c' 3 = true
              · have heq3 : c' = 3 := Nat.eq_of_beq_eq_true h3
                rw [h3, if_pos rfl, heq3, blND_pushND50]
                have hdec := blND_decND10 d rest
                omega
              · rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blND_1]
          | L50 =>
              simp only [pushND1]
              change guardedFrameBitLen specL (.L1, c' + 4) + guardedStackBitLen specL (pushND10_1 (decND50 d rest)) = _
              rw [blND_1, blND_pushND10_1]
              have hdec := blND_decND50 d rest
              omega

private lemma huND_pushND1 (c : ℕ) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (pushND1 c xs) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ c + 6 ∧ (p = true → c = 0 ∨ guardedStackBitLen specL xs < guardedStackBitLen specL (pushND1 c xs)) := by
  cases c with
  | zero => exact ⟨0, 0, false, hu_id specL xs, by omega, by omega, fun h => by nomatch h⟩
  | succ c' =>
      have hbl_lt : guardedStackBitLen specL xs < guardedStackBitLen specL (pushND1 (c' + 1) xs) := by
        rw [blND_pushND1]; omega
      cases xs with
      | nil =>
          refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.L1, c')], [], rfl, rfl, rfl, ?_, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushND1]
              by_cases h3 : Nat.beq (d + c' + 1) 3 = true
              · have heq3 : d + c' + 1 = 3 := Nat.eq_of_beq_eq_true h3
                rw [h3, if_pos rfl]
                cases rest with
                | nil =>
                    refine ⟨0, c' + 1, false,
                      Or.inr ⟨[], [], .L1, d, 3, [], rfl, rfl, by decide, ?_, ?_, ?_⟩,
                      by omega, by omega, fun h => by nomatch h⟩
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                    · exact (decide_eq_false (by omega)).symm
                | cons g rest2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 =>
                        refine ⟨0, c' + 1, false,
                          Or.inr ⟨[], [], .L1, d, 3, (.L1, dg) :: rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                          by omega, by omega, fun h => by nomatch h⟩
                        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                        · exact (decide_eq_false (by omega)).symm
                    | L50 =>
                        refine ⟨0, c' + 1, false,
                          Or.inr ⟨[], [], .L1, d, 3, (.L50, dg) :: rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                          by omega, by omega, fun h => by nomatch h⟩
                        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                        · exact (decide_eq_false (by omega)).symm
                    | L10 =>
                        cases dg with
                        | zero =>
                            have hhu := hu_prepend specL [(.L1, d), (.L10, 0)] (huND_pushND50 1 rest2)
                            have hbl : guardedStackBitLen specL [(.L1, d), (.L10, 0)] = d + 3 := by
                              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                            rw [hbl] at hhu
                            exact ⟨d + 3, 6, false, by simpa [decND10] using hhu, by omega, by omega, fun h => by nomatch h⟩
                        | succ dg' =>
                            refine ⟨d + 3, 6, decide (2 ≤ dg' + 1),
                              Or.inr ⟨[(.L1, d)], [(.L50, 0)], .L10, dg' + 1, dg', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                              by omega, by omega, fun _ => Or.inr (by simpa [pushND1, h3] using hbl_lt)⟩
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                            · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
              · rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                refine ⟨0, c' + 1, false,
                  Or.inr ⟨[], [], .L1, d, d + c' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                  by omega, by omega, fun h => by nomatch h⟩
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                · exact (decide_eq_false (by omega)).symm
          | L10 =>
              simp only [pushND1]
              by_cases h3 : Nat.beq c' 3 = true
              · have heq3 : c' = 3 := Nat.eq_of_beq_eq_true h3
                rw [h3, if_pos rfl]
                cases d with
                | zero =>
                    have hhu := hu_prepend specL [(.L10, 0)] (huND_pushND50 1 rest)
                    have hbl : guardedStackBitLen specL [(.L10, 0)] = 2 := rfl
                    rw [hbl] at hhu
                    exact ⟨2, 6, false, by simpa [decND10] using hhu, by omega, by omega, fun h => by nomatch h⟩
                | succ d' =>
                    refine ⟨2, 6, decide (2 ≤ d' + 1),
                      Or.inr ⟨[], [(.L50, 0)], .L10, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                      by omega, by omega, fun _ => Or.inr (by simpa [pushND1, h3] using hbl_lt)⟩
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                    · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
              · rw [Bool.eq_false_iff.mpr h3, if_neg Bool.false_ne_true]
                refine ⟨0, c' + 1, false,
                  Or.inl ⟨[], [(.L1, c')], (.L10, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                  by omega, by omega, fun h => by nomatch h⟩
                dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          | L50 =>
              simp only [pushND1]
              cases d with
              | zero =>
                  have hhu := hu_prepend_out specL [(.L1, c' + 4)]
                    (hu_prepend specL [(.L50, 0)] (huND_pushND10_1 rest))
                  have hbl1 : guardedStackBitLen specL [(.L50, 0)] = 6 := rfl
                  have hbl2 : guardedStackBitLen specL [(.L1, c' + 4)] = c' + 5 := by
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  rw [hbl1, hbl2] at hhu
                  exact ⟨6, c' + 7, false, by simpa [decND50] using hhu, by omega, by omega, fun h => by nomatch h⟩
              | succ d' =>
                  refine ⟨6, c' + 7, decide (2 ≤ d' + 1),
                    Or.inr ⟨[], [(.L1, c' + 4), (.L10, 0)], .L50, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                    by omega, by omega, fun _ => Or.inr (by simpa [pushND1] using hbl_lt)⟩
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma validND_repND_1_10_append : ∀ (k : ℕ) {xs : List (TokL × ℕ)},
    validND xs = true → xs ≠ [] → (∀ d r, xs ≠ (.L10, d) :: r) →
    validND (repND_1_10 k ++ xs) = true ∧ repND_1_10 k ++ xs ≠ []
  | 0, xs, hv, hne, _ => ⟨hv, hne⟩
  | k + 1, xs, hv, hne, hno10 => by
      change validND ((.L1, 0) :: (.L10, 0) :: (repND_1_10 k ++ xs)) = true ∧ _
      refine ⟨?_, fun h => by cases h⟩
      cases k with
      | zero =>
          change validND ((.L1, 0) :: (.L10, 0) :: xs) = true
          cases xs with
          | nil => exact absurd rfl hne
          | cons g rt =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | L10 => exact absurd rfl (hno10 dg rt)
              | L1 => exact hv
              | L50 => exact hv
      | succ k' => exact (validND_repND_1_10_append (k' + 1) hv hne hno10).1

private lemma encND_repND_1_10_append (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (repND_1_10 k ++ xs) =
      (([1, 1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specL xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change encGuardedHalf specL ((.L1, 0) :: (.L10, 0) :: (repND_1_10 k ++ xs)) = _
      rw [encND_cons_1, encND_cons_10, ih, list_pow_succ_left, append_assoc_lb]; rfl

private lemma blND_repND_1_10 (k : ℕ) :
    guardedStackBitLen specL (repND_1_10 k) = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change guardedFrameBitLen specL (.L1, 0) +
        (guardedFrameBitLen specL (.L10, 0) + guardedStackBitLen specL (repND_1_10 k)) = 3 * (k + 1)
      rw [blND_1, blND_10, ih]; omega

private lemma lb_110_pow_shift (m : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (1 : Fin 2) >> t) =
      (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ m) +> t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (1 : Fin 2) >> t)) = _
      rw [ih]; rfl

private lemma validND_pushND_011 (isB0 : Bool) (q' : ℕ) {xs : List (TokL × ℕ)}
    (hv : validND xs = true) (hne : xs ≠ []) :
    validND (pushND_011 isB0 q' xs) = true ∧ pushND_011 isB0 q' xs ≠ [] := by
  rw [pushND_011]
  cases isB0 with
  | true =>
      have ⟨hv10, hne10⟩ := validND_pushND10_1 hv hne
      have hv_mid : validND ((.L1, 0) :: pushND10_1 xs) = true := by
        cases hpush : pushND10_1 xs with
        | nil => exact absurd hpush hne10
        | cons hd rt =>
            rcases hd with ⟨tp, dp⟩
            cases tp with
            | L1 => cases xs with | nil => exact absurd rfl hne | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> nomatch hpush
            | L50 => cases xs with | nil => exact absurd rfl hne | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> nomatch hpush
            | L10 =>
                change (!(Nat.beq 0 3) && validND ((.L10, dp) :: rt)) = true
                rw [← hpush]; exact hv10
      exact validND_repND_1_10_append q' hv_mid (fun h => by cases h) (fun _ _ h => by cases h)
  | false =>
      exact validND_repND_1_10_append q' (validND_pushND1 2 hv) (pushND1_ne_nil 2 (by omega) xs)
        (pushND1_notHeadND10 2 (by omega) xs)

private lemma encND_pushND_011 (isB0 : Bool) (q' : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushND_011 isB0 q' xs) =
      (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ q') +>
        (if isB0 then (0 : Fin 2) >> encGuardedHalf specL xs else encGuardedHalf specL xs)) := by
  rw [pushND_011, encND_repND_1_10_append]
  cases isB0 with
  | true =>
      rw [if_pos rfl, if_pos rfl, encND_cons_1, encND_pushND10_1]
      exact lb_110_pow_shift q' ((0 : Fin 2) >> encGuardedHalf specL xs)
  | false =>
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, encND_pushND1]
      exact lb_110_pow_shift q' (encGuardedHalf specL xs)

private lemma blND_pushND_011 (isB0 : Bool) (q' : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushND_011 isB0 q' xs) =
      3 * q' + (if isB0 then 3 else 2) + guardedStackBitLen specL xs := by
  rw [pushND_011, bitLen_append, blND_repND_1_10]
  cases isB0 with
  | true =>
      rw [if_pos rfl, if_pos rfl]; change _ + (guardedFrameBitLen specL (.L1, 0) + guardedStackBitLen specL (pushND10_1 xs)) = _
      rw [blND_1, blND_pushND10_1]; omega
  | false =>
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, blND_pushND1]; omega

private lemma huND_pushND_011 (isB0 : Bool) (q' : ℕ) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (pushND_011 isB0 q' xs) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 3 * q' + 8 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (pushND_011 isB0 q' xs)) := by
  rw [pushND_011]
  cases isB0 with
  | true =>
      rw [if_pos rfl]
      have hhu := hu_prepend_out specL (repND_1_10 q' ++ [(.L1, 0)]) (huND_pushND10_1 xs)
      have hbl : guardedStackBitLen specL (repND_1_10 q' ++ [(.L1, 0)]) = 3 * q' + 1 := by
        rw [bitLen_append, blND_repND_1_10]; rfl
      rw [hbl] at hhu
      refine ⟨0, 3 * q' + 3, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      simpa [List.append_assoc] using hhu
  | false =>
      rw [if_neg Bool.false_ne_true]
      have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huND_pushND1 2 xs
      have hfull := hu_prepend_out specL (repND_1_10 q') hhu
      rw [blND_repND_1_10] at hfull
      refine ⟨rd, 3 * q' + wr, p, hfull, hrd, by omega, fun _ => ?_⟩
      rw [bitLen_append, blND_repND_1_10, blND_pushND1]; omega

private lemma huND_pushND50_pushND_011 (isB0 : Bool) (q' w : ℕ) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (pushND50 (w + 1) (pushND_011 isB0 q' xs)) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 3 * q' + 6 * w + 14 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (pushND50 (w + 1) (pushND_011 isB0 q' xs))) := by
  have hbl_grow : guardedStackBitLen specL xs < guardedStackBitLen specL (pushND50 (w + 1) (pushND_011 isB0 q' xs)) := by
    rw [blND_pushND50, blND_pushND_011]; omega
  cases isB0 with
  | true =>
      have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huND_pushND_011 true q' xs
      have hpfx : pushND50 (w + 1) (pushND_011 true q' xs) = (.L50, w) :: pushND_011 true q' xs := by
        cases q' <;> rfl
      rw [hpfx]
      have hfull := hu_prepend_out specL [(.L50, w)] hhu
      have hbl : guardedStackBitLen specL [(.L50, w)] = 6 * (w + 1) := by
        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      rw [hbl] at hfull
      exact ⟨rd, 6 * (w + 1) + wr, p, hfull, hrd, by omega, fun _ => by simpa [← hpfx] using hbl_grow⟩
  | false =>
      cases q' with
      | succ q'' =>
          have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huND_pushND_011 false (q'' + 1) xs
          have hpfx : pushND50 (w + 1) (pushND_011 false (q'' + 1) xs) = (.L50, w) :: pushND_011 false (q'' + 1) xs := rfl
          rw [hpfx]
          have hfull := hu_prepend_out specL [(.L50, w)] hhu
          have hbl : guardedStackBitLen specL [(.L50, w)] = 6 * (w + 1) := by
            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          rw [hbl] at hfull
          exact ⟨rd, 6 * (w + 1) + wr, p, hfull, hrd, by omega, fun _ => by simpa [← hpfx] using hbl_grow⟩
      | zero =>
          simp only [pushND_011, repND_1_10, List.nil_append, if_neg Bool.false_ne_true]
          cases xs with
          | nil =>
              have hres : pushND50 (w + 1) (pushND1 2 []) = [(.L50, w), (.L1, 1)] := rfl
              rw [hres]
              refine ⟨0, 6 * (w + 1) + 2, false, Or.inl ⟨[], [(.L50, w), (.L1, 1)], [], rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          | cons f rest =>
              rcases f with ⟨t, d⟩
              cases t with
              | L10 =>
                  have hres : pushND50 (w + 1) (pushND1 2 ((.L10, d) :: rest)) = (.L50, w) :: (.L1, 1) :: (.L10, d) :: rest := rfl
                  rw [hres]
                  refine ⟨0, 6 * (w + 1) + 2, false, Or.inl ⟨[], [(.L50, w), (.L1, 1)], (.L10, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                    by omega, by omega, fun h => by nomatch h⟩
                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              | L50 =>
                  have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huND_pushND1 2 ((.L50, d) :: rest)
                  have hpfx : pushND50 (w + 1) (pushND1 2 ((.L50, d) :: rest)) = (.L50, w) :: pushND1 2 ((.L50, d) :: rest) := rfl
                  rw [hpfx]
                  have hfull := hu_prepend_out specL [(.L50, w)] hhu
                  have hbl : guardedStackBitLen specL [(.L50, w)] = 6 * (w + 1) := by
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  rw [hbl] at hfull
                  exact ⟨rd, 6 * (w + 1) + wr, p, hfull, hrd, by omega, fun _ => by
                    have hbl2 := blND_pushND1 2 ((.L50, d) :: rest)
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] at hbl2 ⊢; omega⟩
              | L1 =>
                  by_cases h3 : Nat.beq (d + 1 + 1) 3 = true
                  · have hd1 : d = 1 := by have := Nat.eq_of_beq_eq_true h3; omega
                    subst hd1
                    cases rest with
                    | nil =>
                        have hres : pushND50 (w + 1) (pushND1 2 [(.L1, 1)]) = [(.L50, w), (.L1, 3)] := rfl
                        rw [hres]
                        refine ⟨0, 6 * (w + 1) + 2, false,
                          Or.inr ⟨[], [(.L50, w)], .L1, 1, 3, [], rfl, rfl, by decide, ?_, ?_, ?_⟩,
                          by omega, by omega, fun h => by nomatch h⟩
                        · rfl
                        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                        · exact (decide_eq_false (by omega)).symm
                    | cons g rest2 =>
                        rcases g with ⟨tg, dg⟩
                        cases tg with
                        | L1 =>
                            have hres : pushND50 (w + 1) (pushND1 2 ((.L1, 1) :: (.L1, dg) :: rest2)) =
                                (.L50, w) :: (.L1, 3) :: (.L1, dg) :: rest2 := rfl
                            rw [hres]
                            refine ⟨0, 6 * (w + 1) + 2, false,
                              Or.inr ⟨[], [(.L50, w)], .L1, 1, 3, (.L1, dg) :: rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                              by omega, by omega, fun h => by nomatch h⟩
                            · rfl
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                            · exact (decide_eq_false (by omega)).symm
                        | L50 =>
                            have hres : pushND50 (w + 1) (pushND1 2 ((.L1, 1) :: (.L50, dg) :: rest2)) =
                                (.L50, w) :: (.L1, 3) :: (.L50, dg) :: rest2 := rfl
                            rw [hres]
                            refine ⟨0, 6 * (w + 1) + 2, false,
                              Or.inr ⟨[], [(.L50, w)], .L1, 1, 3, (.L50, dg) :: rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                              by omega, by omega, fun h => by nomatch h⟩
                            · rfl
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                            · exact (decide_eq_false (by omega)).symm
                        | L10 =>
                            have hmid : pushND50 (w + 1) (pushND1 2 ((.L1, 1) :: (.L10, dg) :: rest2)) =
                                pushND50 (w + 2) (decND10 dg rest2) := by
                              change pushND50 (w + 1) (pushND50 1 (decND10 dg rest2)) = _
                              cases decND10 dg rest2 with
                              | nil => simp [pushND50]
                              | cons h' r' => rcases h' with ⟨th, dh⟩; cases th <;> (dsimp [pushND50]; congr 1; congr 1; omega)
                            rw [hmid]
                            cases dg with
                            | zero =>
                                have hhu := hu_prepend specL [(.L1, 1), (.L10, 0)] (huND_pushND50 (w + 2) rest2)
                                have hbl : guardedStackBitLen specL [(.L1, 1), (.L10, 0)] = 4 := rfl
                                rw [hbl] at hhu
                                exact ⟨4, 6 * (w + 2), false, by simpa [decND10] using hhu, by omega, by omega, fun h => by nomatch h⟩
                            | succ dg' =>
                                have hres : pushND50 (w + 2) (decND10 (dg' + 1) rest2) = (.L50, w + 1) :: (.L10, dg') :: rest2 := rfl
                                rw [hres]
                                refine ⟨4, 6 * (w + 2), decide (2 ≤ dg' + 1),
                                  Or.inr ⟨[(.L1, 1)], [(.L50, w + 1)], .L10, dg' + 1, dg', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                  by omega, by omega, fun _ => by
                                    rw [← hres, ← hmid]; simpa [pushND_011, repND_1_10] using hbl_grow⟩
                                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                  · have hf3 : Nat.beq (d + 1 + 1) 3 = false := Bool.eq_false_iff.mpr h3
                    have hpfx : pushND50 (w + 1) (pushND1 2 ((.L1, d) :: rest)) = (.L50, w) :: (.L1, d + 2) :: rest := by
                      change pushND50 (w + 1) (if Nat.beq (d + 1 + 1) 3 = true then _ else (.L1, d + 1 + 1) :: rest) = _
                      rw [hf3, if_neg Bool.false_ne_true]; rfl
                    rw [hpfx]
                    refine ⟨0, 6 * (w + 1) + 2, false,
                      Or.inr ⟨[], [(.L50, w)], .L1, d, d + 2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                      by omega, by omega, fun h => by nomatch h⟩
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                    · exact (decide_eq_false (by omega)).symm

private lemma validND_pushND_111 (isB0 : Bool) {xs : List (TokL × ℕ)}
    (hv : validND xs = true) (hne : xs ≠ []) :
    validND (pushND_111 isB0 xs) = true ∧ pushND_111 isB0 xs ≠ [] := by
  cases isB0 with
  | true =>
      have ⟨hv10, hne10⟩ := validND_pushND10_1 hv hne
      rw [pushND_111, if_pos rfl]
      refine ⟨?_, fun h => by cases h⟩
      cases hpush : pushND10_1 xs with
      | nil => exact absurd hpush hne10
      | cons hd rt =>
          rcases hd with ⟨tp, dp⟩
          cases tp with
          | L1 => cases xs with | nil => exact absurd rfl hne | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> nomatch hpush
          | L50 => cases xs with | nil => exact absurd rfl hne | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> nomatch hpush
          | L10 =>
              change (!(Nat.beq 1 3) && validND ((.L10, dp) :: rt)) = true
              rw [← hpush]; exact hv10
  | false =>
      rw [pushND_111, if_neg Bool.false_ne_true]
      exact ⟨validND_pushND1 3 hv, pushND1_ne_nil 3 (by omega) xs⟩

private lemma encND_pushND_111 (isB0 : Bool) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushND_111 isB0 xs) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (if isB0 then (0 : Fin 2) >> encGuardedHalf specL xs else encGuardedHalf specL xs) := by
  cases isB0 with
  | true =>
      rw [pushND_111, if_pos rfl, if_pos rfl, encND_cons_1, encND_pushND10_1]
      rfl
  | false =>
      rw [pushND_111, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, encND_pushND1]
      rfl

private lemma blND_pushND_111 (isB0 : Bool) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushND_111 isB0 xs) =
      (if isB0 then 4 else 3) + guardedStackBitLen specL xs := by
  cases isB0 with
  | true =>
      rw [pushND_111, if_pos rfl, if_pos rfl]
      change guardedFrameBitLen specL (.L1, 1) + guardedStackBitLen specL (pushND10_1 xs) = _
      rw [blND_1, blND_pushND10_1]; omega
  | false =>
      rw [pushND_111, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, blND_pushND1]

private lemma huND_pushND_111 (isB0 : Bool) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (pushND_111 isB0 xs) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 9 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (pushND_111 isB0 xs)) := by
  cases isB0 with
  | true =>
      rw [pushND_111, if_pos rfl]
      have hhu := hu_prepend_out specL [(.L1, 1)] (huND_pushND10_1 xs)
      have hbl : guardedStackBitLen specL [(.L1, 1)] = 2 := rfl
      rw [hbl] at hhu
      exact ⟨0, 4, false, hhu, by omega, by omega, fun h => by nomatch h⟩
  | false =>
      rw [pushND_111, if_neg Bool.false_ne_true]
      have ⟨rd, wr, p, hhu, hrd, hwr, hp⟩ := huND_pushND1 3 xs
      exact ⟨rd, wr, p, hhu, hrd, by omega, fun h => by
        rcases hp h with h0 | hlt
        · nomatch h0
        · exact hlt⟩

-- D primitives: `pushWD1`, `pushOD`, `pushZD`, `repWO5`, `push50D`, `pushOD5_push50D`

private lemma validD_pushWD1 {xs : List (TokR × ℕ)}
    (hv : validD xs = true) (hnz : noZ1Oge2 xs = true) :
    validD (pushWD1 xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | W =>
          change validD ((.W, d + 1) :: rest) = true
          cases rest with
          | nil => rfl
          | cons g rt =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | W => nomatch hv
              | O => exact hv
              | Z =>
                  cases dg with
                  | zero =>
                      cases rt with
                      | nil => nomatch hv
                      | cons g₂ _ => rcases g₂ with ⟨t₂, _⟩; cases t₂ <;> exact hv
                  | succ dg' =>
                      cases dg' with
                      | zero =>
                          cases rt with
                          | nil => nomatch hv
                          | cons g₂ _ =>
                              rcases g₂ with ⟨t₂, d₂⟩
                              cases t₂ with
                              | Z => exact hv
                              | W => exact hv
                              | O =>
                                  cases d₂ with
                                  | zero => exact hv
                                  | succ d₂' => cases d₂' with | zero => exact hv | succ _ => nomatch hv
                      | succ _ =>
                          cases rt with
                          | nil => nomatch hv
                          | cons g₂ _ => rcases g₂ with ⟨t₂, _⟩; cases t₂ <;> exact hv
      | O => exact hv
      | Z =>
          cases d with
          | zero =>
              change validD ((.W, 0) :: (.Z, 0) :: rest) = true
              cases rest with
              | nil => nomatch hv
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | succ d' =>
              cases d' with
              | zero =>
                  cases rest with
                  | nil => nomatch hv
                  | cons g rt =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | Z => nomatch hv
                      | W => exact hv
                      | O =>
                          cases dg with
                          | zero => exact hv
                          | succ dg' => cases dg' with | zero => exact hv | succ _ => nomatch hnz
              | succ d'' =>
                  change validD ((.W, 0) :: (.Z, d'' + 2) :: rest) = true
                  cases rest with
                  | nil => nomatch hv
                  | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma pushWD1_headW (xs : List (TokR × ℕ)) :
    ∃ d r, pushWD1 xs = (.W, d) :: r := by
  cases xs with
  | nil => exact ⟨0, [], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | W => exact ⟨d + 1, rest, rfl⟩
      | O => exact ⟨0, (.O, d) :: rest, rfl⟩
      | Z => exact ⟨0, (.Z, d) :: rest, rfl⟩

private lemma encD_pushWD1 (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushWD1 xs) =
      (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specR xs := by
  cases xs with
  | nil => dsimp only [pushWD1]; rw [encD_cons_W]; rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | W => dsimp only [pushWD1]; rw [encD_cons_W, encD_cons_W, lb_pow_W_succ]
      | O => dsimp only [pushWD1]; rw [encD_cons_W]; rfl
      | Z => dsimp only [pushWD1]; rw [encD_cons_W]; rfl

private lemma blD_pushWD1 (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushWD1 xs) = 6 + guardedStackBitLen specR xs := by
  cases xs with
  | nil => simp [pushWD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_W]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | W => simp [pushWD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_W]; omega
      | O => simp [pushWD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_W]
      | Z => simp [pushWD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_W]

private lemma huD_pushWD1 (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushWD1 xs) 0 6 false := by
  cases xs with
  | nil => exact Or.inl ⟨[], [(.W, 0)], [], rfl, rfl, rfl, rfl, rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | W =>
          refine Or.inr ⟨[], [], .W, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · exact (decide_eq_false (by omega)).symm
      | O => exact Or.inl ⟨[], [(.W, 0)], (.O, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩
      | Z => exact Or.inl ⟨[], [(.W, 0)], (.Z, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩

private lemma validD_DO_head_any (d d' : ℕ) {rest : List (TokR × ℕ)}
    (hv : validD ((.O, d) :: rest) = true) : validD ((.O, d') :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons g rt =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | O => nomatch hv
      | W => exact hv
      | Z =>
          cases dg with
          | zero =>
              cases rt with
              | nil => nomatch hv
              | cons g₂ _ => rcases g₂ with ⟨t₂, _⟩; cases t₂ <;> exact hv
          | succ dg' =>
              cases dg' with
              | zero =>
                  cases rt with
                  | nil => nomatch hv
                  | cons g₂ _ =>
                      rcases g₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | Z => exact hv
                      | W => exact hv
                      | O =>
                          cases d₂ with
                          | zero => exact hv
                          | succ d₂' => cases d₂' with | zero => exact hv | succ _ => nomatch hv
              | succ _ =>
                  cases rt with
                  | nil => nomatch hv
                  | cons g₂ _ => rcases g₂ with ⟨t₂, _⟩; cases t₂ <;> exact hv

private lemma validD_pushOD (c : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (pushOD c xs) = true := by
  cases c with
  | zero => exact hv
  | succ c' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | O => exact validD_DO_head_any d (d + c' + 1) hv
          | W => exact hv
          | Z =>
              cases d with
              | zero =>
                  have hp : pushOD (c' + 1) ((.Z, 0) :: rest) = (.O, c') :: (.Z, 0) :: rest := rfl
                  rw [hp]
                  cases rest with
                  | nil => nomatch hv
                  | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
              | succ d' =>
                  cases d' with
                  | succ d'' =>
                      have hp : pushOD (c' + 1) ((.Z, d'' + 2) :: rest) = (.O, c') :: (.Z, d'' + 2) :: rest := rfl
                      rw [hp]
                      cases rest with
                      | nil => nomatch hv
                      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
                  | zero =>
                      cases rest with
                      | nil => nomatch hv
                      | cons g rt2 =>
                          rcases g with ⟨tg, dg⟩
                          cases tg with
                          | Z => nomatch hv
                          | W =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.W, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.W, dg) :: rt2 := rfl
                              rw [hp]; exact hv
                          | O =>
                              cases dg with
                              | zero =>
                                  have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 0) :: rt2) =
                                      (.O, c') :: (.Z, 1) :: (.O, 0) :: rt2 := rfl
                                  rw [hp]; exact hv
                              | succ dg' =>
                                  cases dg' with
                                  | zero =>
                                      have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 1) :: rt2) =
                                          (.O, c') :: (.Z, 1) :: (.O, 1) :: rt2 := rfl
                                      rw [hp]; exact hv
                                  | succ d₁ =>
                                      cases d₁ with
                                      | zero =>
                                          have hvO : validD ((.O, 2) :: rt2) = true := validD_tail hv
                                          have hvW := validD_pushWD1 (validD_tail hvO) (noZ1Oge2_of_O hvO)
                                          cases c' with
                                          | zero => exact hvW
                                          | succ c'' =>
                                              cases rt2 with
                                              | nil => exact hvW
                                              | cons g₂ _ => rcases g₂ with ⟨t₂, _⟩; cases t₂ <;> exact hvW
                                      | succ d₁' =>
                                          have hvO : validD ((.O, d₁' + 3) :: rt2) = true := validD_tail hv
                                          have hvO' : validD ((.O, d₁') :: rt2) = true := validD_DO_head_any (d₁' + 3) d₁' hvO
                                          have hvW := validD_pushWD1 hvO' (by rfl : noZ1Oge2 ((.O, d₁') :: rt2) = true)
                                          cases c' with
                                          | zero => exact hvW
                                          | succ c'' => exact hvW

private lemma pushOD_ge2_headO (c : ℕ) (hc : 2 ≤ c) (xs : List (TokR × ℕ)) :
    ∃ d rest, pushOD c xs = (.O, d) :: rest := by
  cases c with
  | zero => omega
  | succ c' =>
      cases c' with
      | zero => omega
      | succ c'' =>
          cases xs with
          | nil => exact ⟨c'' + 1, [], rfl⟩
          | cons f rest =>
              rcases f with ⟨t, d⟩
              cases t with
              | O => exact ⟨d + (c'' + 1) + 1, rest, rfl⟩
              | W => exact ⟨c'' + 1, (.W, d) :: rest, rfl⟩
              | Z =>
                  cases d with
                  | zero => exact ⟨c'' + 1, (.Z, 0) :: rest, rfl⟩
                  | succ d' =>
                      cases d' with
                      | succ d'' => exact ⟨c'' + 1, (.Z, d'' + 2) :: rest, rfl⟩
                      | zero =>
                          cases rest with
                          | nil => exact ⟨c'' + 1, (.Z, 1) :: [], rfl⟩
                          | cons g rt2 =>
                              rcases g with ⟨tg, dg⟩
                              cases tg with
                              | Z => exact ⟨c'' + 1, (.Z, 1) :: (.Z, dg) :: rt2, rfl⟩
                              | W => exact ⟨c'' + 1, (.Z, 1) :: (.W, dg) :: rt2, rfl⟩
                              | O =>
                                  cases dg with
                                  | zero => exact ⟨c'' + 1, (.Z, 1) :: (.O, 0) :: rt2, rfl⟩
                                  | succ dg' =>
                                      cases dg' with
                                      | zero => exact ⟨c'' + 1, (.Z, 1) :: (.O, 1) :: rt2, rfl⟩
                                      | succ d₁ => exact ⟨c'', _, rfl⟩

private lemma encD_pushOD (c : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushOD c xs) =
      (([1] : List (Fin 2)) ^ c) +> encGuardedHalf specR xs := by
  cases c with
  | zero => rfl
  | succ c' =>
      cases xs with
      | nil => dsimp only [pushOD]; rw [encD_cons_O, encD_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | O =>
              dsimp only [pushOD]
              rw [encD_cons_O, encD_cons_O,
                show d + c' + 1 + 1 = (c' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | W => dsimp only [pushOD]; rw [encD_cons_O]
          | Z =>
              cases d with
              | zero =>
                  have hp : pushOD (c' + 1) ((.Z, 0) :: rest) = (.O, c') :: (.Z, 0) :: rest := rfl
                  rw [hp, encD_cons_O]
              | succ d' =>
                  cases d' with
                  | succ d'' =>
                      have hp : pushOD (c' + 1) ((.Z, d'' + 2) :: rest) = (.O, c') :: (.Z, d'' + 2) :: rest := rfl
                      rw [hp, encD_cons_O]
                  | zero =>
                      cases rest with
                      | nil =>
                          have hp : pushOD (c' + 1) [(.Z, 1)] = [(.O, c'), (.Z, 1)] := rfl
                          rw [hp, encD_cons_O]
                      | cons g rt2 =>
                          rcases g with ⟨tg, dg⟩
                          cases tg with
                          | Z =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.Z, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.Z, dg) :: rt2 := rfl
                              rw [hp, encD_cons_O]
                          | W =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.W, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.W, dg) :: rt2 := rfl
                              rw [hp, encD_cons_O]
                          | O =>
                              cases dg with
                              | zero =>
                                  have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 0) :: rt2) =
                                      (.O, c') :: (.Z, 1) :: (.O, 0) :: rt2 := rfl
                                  rw [hp, encD_cons_O]
                              | succ dg' =>
                                  cases dg' with
                                  | zero =>
                                      have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 1) :: rt2) =
                                          (.O, c') :: (.Z, 1) :: (.O, 1) :: rt2 := rfl
                                      rw [hp, encD_cons_O]
                                  | succ d₁ =>
                                      change encGuardedHalf specR
                                        (let tail := match d₁ with | 0 => rt2 | d₁' + 1 => (.O, d₁') :: rt2
                                         let mid := pushWD1 tail
                                         match c' with | 0 => mid | c'' + 1 => (.O, c'') :: mid) = _
                                      have hmid : encGuardedHalf specR (pushWD1 (match d₁ with | 0 => rt2 | d₁' + 1 => (.O, d₁') :: rt2)) =
                                          (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                                            ((([1] : List (Fin 2)) ^ (d₁ + 3)) +> encGuardedHalf specR rt2) := by
                                        rw [encD_pushWD1]
                                        have htail : encGuardedHalf specR (match d₁ with | 0 => rt2 | d₁' + 1 => (.O, d₁') :: rt2) =
                                            (([1] : List (Fin 2)) ^ d₁) +> encGuardedHalf specR rt2 := by
                                          cases d₁ with | zero => rfl | succ d₁' => exact encD_cons_O d₁' rt2
                                        rw [htail]
                                        rw [show d₁ + 3 = 3 + d₁ by omega, list_pow_add, append_assoc_lb]; rfl
                                      rw [encD_cons_Z, encD_cons_O]
                                      change _ = (([1] : List (Fin 2)) ^ (c' + 1)) +>
                                        ((0 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁ + 3)) +> encGuardedHalf specR rt2))
                                      cases c' with
                                      | zero => exact hmid
                                      | succ c'' =>
                                          rw [encD_cons_O, hmid]
                                          conv_rhs => rw [list_pow_add, append_assoc_lb]
                                          rfl

private lemma blD_pushOD (c : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushOD c xs) = c + guardedStackBitLen specR xs := by
  cases c with
  | zero => simp [pushOD]
  | succ c' =>
      cases xs with
      | nil => simp [pushOD, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | O => simp [pushOD, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]; omega
          | W => simp [pushOD, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
          | Z =>
              cases d with
              | zero =>
                  have hp : pushOD (c' + 1) ((.Z, 0) :: rest) = (.O, c') :: (.Z, 0) :: rest := rfl
                  simp only [hp, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
              | succ d' =>
                  cases d' with
                  | succ d'' =>
                      have hp : pushOD (c' + 1) ((.Z, d'' + 2) :: rest) = (.O, c') :: (.Z, d'' + 2) :: rest := rfl
                      simp only [hp, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
                  | zero =>
                      cases rest with
                      | nil =>
                          have hp : pushOD (c' + 1) [(.Z, 1)] = [(.O, c'), (.Z, 1)] := rfl
                          simp only [hp, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
                      | cons g rt2 =>
                          rcases g with ⟨tg, dg⟩
                          cases tg with
                          | Z =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.Z, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.Z, dg) :: rt2 := rfl
                              simp only [hp, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
                          | W =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.W, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.W, dg) :: rt2 := rfl
                              simp only [hp, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
                          | O =>
                              cases dg with
                              | zero =>
                                  have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 0) :: rt2) =
                                      (.O, c') :: (.Z, 1) :: (.O, 0) :: rt2 := rfl
                                  simp only [hp, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
                              | succ dg' =>
                                  cases dg' with
                                  | zero =>
                                      have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 1) :: rt2) =
                                          (.O, c') :: (.Z, 1) :: (.O, 1) :: rt2 := rfl
                                      simp only [hp, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
                                  | succ d₁ =>
                                      cases d₁ with
                                      | zero =>
                                          have hblM := blD_pushWD1 rt2
                                          cases c' with
                                          | zero =>
                                              change guardedStackBitLen specR (pushWD1 rt2) = _
                                              rw [hblM]
                                              change _ = 1 + (guardedFrameBitLen specR (.Z, 1) + (guardedFrameBitLen specR (.O, 2) + guardedStackBitLen specR rt2))
                                              rw [blD_Z, blD_O]; omega
                                          | succ c'' =>
                                              change guardedFrameBitLen specR (.O, c'') + guardedStackBitLen specR (pushWD1 rt2) = _
                                              rw [blD_O, hblM]
                                              change _ = (c'' + 2) + (guardedFrameBitLen specR (.Z, 1) + (guardedFrameBitLen specR (.O, 2) + guardedStackBitLen specR rt2))
                                              rw [blD_Z, blD_O]; omega
                                      | succ d₁' =>
                                          have hblT : guardedStackBitLen specR ((.O, d₁') :: rt2) =
                                              (d₁' + 1) + guardedStackBitLen specR rt2 := by
                                            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O]
                                          have hblM := blD_pushWD1 ((.O, d₁') :: rt2)
                                          cases c' with
                                          | zero =>
                                              change guardedStackBitLen specR (pushWD1 ((.O, d₁') :: rt2)) = _
                                              rw [hblM, hblT]
                                              change _ = 1 + (guardedFrameBitLen specR (.Z, 1) + (guardedFrameBitLen specR (.O, d₁' + 3) + guardedStackBitLen specR rt2))
                                              rw [blD_Z, blD_O]; omega
                                          | succ c'' =>
                                              change guardedFrameBitLen specR (.O, c'') + guardedStackBitLen specR (pushWD1 ((.O, d₁') :: rt2)) = _
                                              rw [blD_O, hblM, hblT]
                                              change _ = (c'' + 2) + (guardedFrameBitLen specR (.Z, 1) + (guardedFrameBitLen specR (.O, d₁' + 3) + guardedStackBitLen specR rt2))
                                              rw [blD_Z, blD_O]; omega

private lemma huD_pushOD (c : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (pushOD c xs) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ c + 5 ∧
      (p = true → c = 0 ∨ guardedStackBitLen specR xs < guardedStackBitLen specR (pushOD c xs)) := by
  cases c with
  | zero => exact ⟨0, 0, false, hu_id specR xs, by omega, by omega, fun h => by nomatch h⟩
  | succ c' =>
      have hbl_lt : guardedStackBitLen specR xs < guardedStackBitLen specR (pushOD (c' + 1) xs) := by
        rw [blD_pushOD]; omega
      cases xs with
      | nil =>
          refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], [], rfl, rfl, rfl, ?_, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | O =>
              refine ⟨0, c' + 1, false, Or.inr ⟨[], [], .O, d, d + c' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | W =>
              refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], (.W, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | Z =>
              cases d with
              | zero =>
                  have hp : pushOD (c' + 1) ((.Z, 0) :: rest) = (.O, c') :: (.Z, 0) :: rest := rfl
                  rw [hp]
                  refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], (.Z, 0) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                    by omega, by omega, fun h => by nomatch h⟩
                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              | succ d' =>
                  cases d' with
                  | succ d'' =>
                      have hp : pushOD (c' + 1) ((.Z, d'' + 2) :: rest) = (.O, c') :: (.Z, d'' + 2) :: rest := rfl
                      rw [hp]
                      refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], (.Z, d'' + 2) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  | zero =>
                      cases rest with
                      | nil =>
                          refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], [(.Z, 1)], rfl, rfl, rfl, ?_, rfl⟩,
                            by omega, by omega, fun h => by nomatch h⟩
                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      | cons g rt2 =>
                          rcases g with ⟨tg, dg⟩
                          cases tg with
                          | Z =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.Z, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.Z, dg) :: rt2 := rfl
                              rw [hp]
                              refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], (.Z, 1) :: (.Z, dg) :: rt2, rfl, rfl, rfl, ?_, rfl⟩,
                                by omega, by omega, fun h => by nomatch h⟩
                              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          | W =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.W, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.W, dg) :: rt2 := rfl
                              rw [hp]
                              refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], (.Z, 1) :: (.W, dg) :: rt2, rfl, rfl, rfl, ?_, rfl⟩,
                                by omega, by omega, fun h => by nomatch h⟩
                              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          | O =>
                              cases dg with
                              | zero =>
                                  have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 0) :: rt2) =
                                      (.O, c') :: (.Z, 1) :: (.O, 0) :: rt2 := rfl
                                  rw [hp]
                                  refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], (.Z, 1) :: (.O, 0) :: rt2, rfl, rfl, rfl, ?_, rfl⟩,
                                    by omega, by omega, fun h => by nomatch h⟩
                                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                              | succ dg' =>
                                  cases dg' with
                                  | zero =>
                                      have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 1) :: rt2) =
                                          (.O, c') :: (.Z, 1) :: (.O, 1) :: rt2 := rfl
                                      rw [hp]
                                      refine ⟨0, c' + 1, false, Or.inl ⟨[], [(.O, c')], (.Z, 1) :: (.O, 1) :: rt2, rfl, rfl, rfl, ?_, rfl⟩,
                                        by omega, by omega, fun h => by nomatch h⟩
                                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  | succ d₁ =>
                                      have hlt' : guardedStackBitLen specR ((.Z, 1) :: (.O, d₁ + 2) :: rt2) <
                                          guardedStackBitLen specR (pushOD (c' + 1) ((.Z, 1) :: (.O, d₁ + 2) :: rt2)) := hbl_lt
                                      cases d₁ with
                                      | zero =>
                                          have hhu0 : ∃ wr0, HalfUpdate specR ((.Z, 1) :: (.O, 2) :: rt2)
                                              (pushWD1 rt2) 5 wr0 false ∧ wr0 ≤ 6 := by
                                            have hpre := hu_prepend specR [(.Z, 1), (.O, 2)] (huD_pushWD1 rt2)
                                            have hbl : guardedStackBitLen specR [(.Z, 1), (.O, 2)] = 5 := rfl
                                            rw [hbl] at hpre
                                            exact ⟨6, hpre, by omega⟩
                                          rcases hhu0 with ⟨wr0, h0, hwr0⟩
                                          cases c' with
                                          | zero => exact ⟨5, wr0, false, h0, by omega, by omega, fun h => by nomatch h⟩
                                          | succ c'' =>
                                              have hfull := hu_prepend_out specR [(.O, c'')] h0
                                              have hblO : guardedStackBitLen specR [(.O, c'')] = c'' + 1 := by
                                                dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                              rw [hblO] at hfull
                                              exact ⟨5, c'' + 1 + wr0, false, hfull, by omega, by omega, fun h => by nomatch h⟩
                                      | succ d₁' =>
                                          have hmid : pushWD1 ((.O, d₁') :: rt2) = (.W, 0) :: (.O, d₁') :: rt2 := rfl
                                          cases c' with
                                          | zero =>
                                              refine ⟨5, 6, true,
                                                Or.inr ⟨[(.Z, 1)], [(.W, 0)], .O, d₁' + 3, d₁', rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                                by omega, by omega, fun _ => Or.inr hlt'⟩
                                              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                              · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                                          | succ c'' =>
                                              refine ⟨5, c'' + 7, true,
                                                Or.inr ⟨[(.Z, 1)], [(.O, c''), (.W, 0)], .O, d₁' + 3, d₁', rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                                by omega, by omega, fun _ => Or.inr hlt'⟩
                                              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                              · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma validD_pushZD (c : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (pushZD c xs) = true := by
  cases c with
  | zero => exact hv
  | succ c' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | Z =>
              change validD ((.Z, d + c' + 1) :: rest) = true
              cases rest with
              | nil => nomatch hv
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | O => exact hv
          | W => exact hv

private lemma encD_pushZD (c : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushZD c xs) =
      (([0] : List (Fin 2)) ^ c) +> encGuardedHalf specR xs := by
  cases c with
  | zero => rfl
  | succ c' =>
      cases xs with
      | nil => dsimp only [pushZD]; rw [encD_nil, zeros_pow_default]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | Z =>
              dsimp only [pushZD]
              rw [encD_cons_Z, encD_cons_Z,
                show d + c' + 1 + 1 = (c' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | O => dsimp only [pushZD]; rw [encD_cons_Z]
          | W => dsimp only [pushZD]; rw [encD_cons_Z]

private lemma blD_pushZD_le (c : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR xs ≤ guardedStackBitLen specR (pushZD c xs) := by
  cases c with
  | zero => simp [pushZD]
  | succ c' =>
      cases xs with
      | nil => simp [pushZD]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | Z => simp [pushZD, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z]; omega
          | O => simp [pushZD, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z]
          | W => simp [pushZD, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z]

private lemma huD_pushZD (c : ℕ) (xs : List (TokR × ℕ)) :
    ∃ wr, HalfUpdate specR xs (pushZD c xs) 0 wr false ∧ wr ≤ c := by
  cases c with
  | zero => exact ⟨0, hu_id specR xs, by omega⟩
  | succ c' =>
      cases xs with
      | nil => exact ⟨0, hu_id specR [], by omega⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | Z =>
              refine ⟨c' + 1, Or.inr ⟨[], [], .Z, d, d + c' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | O =>
              refine ⟨c' + 1, Or.inl ⟨[], [(.Z, c')], (.O, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩, by omega⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | W =>
              refine ⟨c' + 1, Or.inl ⟨[], [(.Z, c')], (.W, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩, by omega⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

-- `repWO5`, `push50D`, `pushOD5_push50D`, & `r_mid = pushOD 5 (pushZD 2 d)`

private lemma validD_repWO5_append : ∀ (k : ℕ) {xs : List (TokR × ℕ)},
    validD xs = true → (∀ d r, xs ≠ (.O, d) :: r) → noZ1Oge2 xs = true →
    validD (repWO5 k ++ xs) = true
  | 0, xs, hv, _, _ => hv
  | k + 1, xs, hv, hnoO, hnz => by
      change validD ((.W, 0) :: (.O, 5) :: (repWO5 k ++ xs)) = true
      cases k with
      | zero =>
          change validD ((.W, 0) :: (.O, 5) :: xs) = true
          cases xs with
          | nil => rfl
          | cons g rt =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | W => exact hv
              | O => exact absurd rfl (hnoO dg rt)
              | Z =>
                  cases dg with
                  | zero =>
                      cases rt with
                      | nil => nomatch hv
                      | cons g₂ _ => rcases g₂ with ⟨t₂, _⟩; cases t₂ <;> exact hv
                  | succ dg' =>
                      cases dg' with
                      | zero =>
                          cases rt with
                          | nil => nomatch hv
                          | cons g₂ _ =>
                              rcases g₂ with ⟨t₂, d₂⟩
                              cases t₂ with
                              | Z => exact hv
                              | W => exact hv
                              | O =>
                                  cases d₂ with
                                  | zero => exact hv
                                  | succ d₂' => cases d₂' with | zero => exact hv | succ _ => nomatch hnz
                      | succ _ =>
                          cases rt with
                          | nil => nomatch hv
                          | cons g₂ _ => rcases g₂ with ⟨t₂, _⟩; cases t₂ <;> exact hv
      | succ k' => exact validD_repWO5_append (k' + 1) hv hnoO hnz

private lemma encD_repWO5_append (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (repWO5 k ++ xs) =
      (([1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specR xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change encGuardedHalf specR ((.W, 0) :: (.O, 5) :: (repWO5 k ++ xs)) = _
      rw [encD_cons_W, encD_cons_O, ih, list_pow_succ_left, append_assoc_lb]; rfl

private lemma blD_repWO5 (k : ℕ) :
    guardedStackBitLen specR (repWO5 k) = 12 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change guardedFrameBitLen specR (.W, 0) +
        (guardedFrameBitLen specR (.O, 5) + guardedStackBitLen specR (repWO5 k)) = 12 * (k + 1)
      rw [blD_W, blD_O, ih]; omega

private lemma validD_push50D (m : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (push50D m xs) = true := by
  cases m with
  | zero => exact hv
  | succ m' =>
      have hvO2 := validD_pushOD 2 hv
      obtain ⟨d₀, rt₀, hO2⟩ := pushOD_ge2_headO 2 (by omega) xs
      have hvW : validD (pushWD1 (pushOD 2 xs)) = true := by
        rw [hO2]; rw [hO2] at hvO2; exact hvO2
      have hres : pushWD1 (pushOD 2 xs) = (.W, 0) :: (.O, d₀) :: rt₀ := by
        rw [hO2]; rfl
      rw [push50D]
      cases m' with
      | zero =>
          change validD ((.O, 3) :: pushWD1 (pushOD 2 xs)) = true
          rw [hres]; rw [hres] at hvW; exact hvW
      | succ m'' =>
          exact validD_repWO5_append (m'' + 1) hvW
            (fun _ _ h => by rw [hres] at h; cases h)
            (by rw [hres]; rfl)

private lemma validD_pushOD5_push50D (m : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (pushOD5_push50D m xs) = true := by
  cases m with
  | zero => exact validD_pushOD 5 hv
  | succ m' =>
      have hvO2 := validD_pushOD 2 hv
      obtain ⟨d₀, rt₀, hO2⟩ := pushOD_ge2_headO 2 (by omega) xs
      have hvW : validD (pushWD1 (pushOD 2 xs)) = true := by
        rw [hO2]; rw [hO2] at hvO2; exact hvO2
      have hres : pushWD1 (pushOD 2 xs) = (.W, 0) :: (.O, d₀) :: rt₀ := by
        rw [hO2]; rfl
      rw [pushOD5_push50D]
      cases m' with
      | zero =>
          change validD ((.O, 8) :: pushWD1 (pushOD 2 xs)) = true
          rw [hres]; rw [hres] at hvW; exact hvW
      | succ m'' =>
          exact validD_repWO5_append (m'' + 1) hvW
            (fun _ _ h => by rw [hres] at h; cases h)
            (by rw [hres]; rfl)

private lemma lb_pow_w50_shift (m : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (m + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ m) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
            (1 : Fin 2) >> (1 : Fin 2) >> t)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (m + 1)) +> t) = _
      rw [ih]; rfl

private lemma encD_push50D (m : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (push50D m xs) =
      (([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ m) +> encGuardedHalf specR xs := by
  cases m with
  | zero => rfl
  | succ m' =>
      rw [push50D, List.cons_append, encD_cons_O, encD_repWO5_append, encD_pushWD1, encD_pushOD]
      exact (lb_pow_w50_shift m' (encGuardedHalf specR xs)).symm

private lemma encD_pushOD5_push50D (m : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushOD5_push50D m xs) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ m) +> encGuardedHalf specR xs) := by
  cases m with
  | zero => rw [pushOD5_push50D, encD_pushOD]; rfl
  | succ m' =>
      rw [pushOD5_push50D, List.cons_append, encD_cons_O, encD_repWO5_append, encD_pushWD1, encD_pushOD]
      have h5 : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
          ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (m' + 1)) +> encGuardedHalf specR xs) =
          (([1] : List (Fin 2)) ^ 9) +>
            ((([1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List (Fin 2)) ^ m') +>
              ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs)) := by
        rw [lb_pow_w50_shift]; rfl
      exact h5.symm

private lemma blD_push50D (m : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (push50D m xs) = 12 * m + guardedStackBitLen specR xs := by
  cases m with
  | zero => simp [push50D]
  | succ m' =>
      change guardedFrameBitLen specR (.O, 3) +
        guardedStackBitLen specR (repWO5 m' ++ pushWD1 (pushOD 2 xs)) = _
      rw [blD_O, bitLen_append, blD_repWO5, blD_pushWD1, blD_pushOD]; omega

private lemma blD_pushOD5_push50D (m : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushOD5_push50D m xs) = 12 * m + 5 + guardedStackBitLen specR xs := by
  cases m with
  | zero => rw [pushOD5_push50D, blD_pushOD]
  | succ m' =>
      change guardedFrameBitLen specR (.O, 8) +
        guardedStackBitLen specR (repWO5 m' ++ pushWD1 (pushOD 2 xs)) = _
      rw [blD_O, bitLen_append, blD_repWO5, blD_pushWD1, blD_pushOD]; omega

private lemma huD_push50D (m : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (push50D m xs) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 12 * m + 12 ∧
      (p = true → m = 0 ∨ guardedStackBitLen specR xs < guardedStackBitLen specR (push50D m xs)) := by
  cases m with
  | zero => exact ⟨0, 0, false, hu_id specR xs, by omega, by omega, fun h => by nomatch h⟩
  | succ m' =>
      have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huD_pushOD 2 xs
      obtain ⟨d₀, rt₀, hO2⟩ := pushOD_ge2_headO 2 (by omega) xs
      have hpushW : pushWD1 (pushOD 2 xs) = [(.W, 0)] ++ pushOD 2 xs := by rw [hO2]; rfl
      have hfull := hu_prepend_out specR ((.O, 3) :: repWO5 m' ++ [(.W, 0)]) hhu
      have hblPfx : guardedStackBitLen specR ((.O, 3) :: repWO5 m' ++ [(.W, 0)]) = 12 * m' + 10 := by
        have hblW : guardedStackBitLen specR [(.W, 0)] = 6 := rfl
        change guardedFrameBitLen specR (.O, 3) + guardedStackBitLen specR (repWO5 m' ++ [(.W, 0)]) = _
        rw [blD_O, bitLen_append, blD_repWO5, hblW]; omega
      rw [hblPfx] at hfull
      refine ⟨rd, 12 * m' + 10 + wr, p, ?_, hrd, by omega, fun _ => Or.inr ?_⟩
      · rw [push50D, hpushW, ← List.append_assoc]; exact hfull
      · rw [blD_push50D]; omega

private lemma huD_pushOD5_push50D (m : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (pushOD5_push50D m xs) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 12 * m + 12 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (pushOD5_push50D m xs)) := by
  cases m with
  | zero =>
      have ⟨rd, wr, p, hhu, hrd, hwr, hp⟩ := huD_pushOD 5 xs
      exact ⟨rd, wr, p, hhu, hrd, by omega, fun h => by
        rcases hp h with h0 | hlt
        · nomatch h0
        · exact hlt⟩
  | succ m' =>
      have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huD_pushOD 2 xs
      obtain ⟨d₀, rt₀, hO2⟩ := pushOD_ge2_headO 2 (by omega) xs
      have hpushW : pushWD1 (pushOD 2 xs) = [(.W, 0)] ++ pushOD 2 xs := by rw [hO2]; rfl
      have hfull := hu_prepend_out specR ((.O, 8) :: repWO5 m' ++ [(.W, 0)]) hhu
      have hblPfx : guardedStackBitLen specR ((.O, 8) :: repWO5 m' ++ [(.W, 0)]) = 12 * m' + 15 := by
        have hblW : guardedStackBitLen specR [(.W, 0)] = 6 := rfl
        change guardedFrameBitLen specR (.O, 8) + guardedStackBitLen specR (repWO5 m' ++ [(.W, 0)]) = _
        rw [blD_O, bitLen_append, blD_repWO5, hblW]; omega
      rw [hblPfx] at hfull
      refine ⟨rd, 12 * m' + 15 + wr, p, ?_, hrd, by omega, fun _ => ?_⟩
      · rw [pushOD5_push50D, hpushW, ← List.append_assoc]; exact hfull
      · rw [blD_pushOD5_push50D]; omega

private lemma huD_r_mid (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (pushOD 5 (pushZD 2 xs)) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 12 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (pushOD 5 (pushZD 2 xs))) := by
  have hlt : guardedStackBitLen specR xs < guardedStackBitLen specR (pushOD 5 (pushZD 2 xs)) := by
    rw [blD_pushOD]; have := blD_pushZD_le 2 xs; omega
  cases xs with
  | nil => exact ⟨0, 5, false, Or.inl ⟨[], [(.O, 4)], [], rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
          have hEq : pushOD 5 (pushZD 2 ((.Z, d) :: rest)) = (.O, 4) :: (.Z, d + 2) :: rest := rfl
          rw [hEq]
          refine ⟨0, 7, false, Or.inr ⟨[], [(.O, 4)], .Z, d, d + 2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun h => by nomatch h⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · exact (decide_eq_false (by omega)).symm
      | W =>
          exact ⟨0, 7, false, Or.inl ⟨[], [(.O, 4), (.Z, 1)], (.W, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
      | O =>
          cases d with
          | zero =>
              exact ⟨0, 7, false, Or.inl ⟨[], [(.O, 4), (.Z, 1)], (.O, 0) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | succ d' =>
              cases d' with
              | zero =>
                  exact ⟨0, 7, false, Or.inl ⟨[], [(.O, 4), (.Z, 1)], (.O, 1) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                    by omega, by omega, fun h => by nomatch h⟩
              | succ d₁ =>
                  have hlt' : guardedStackBitLen specR ((.O, d₁ + 2) :: rest) <
                      guardedStackBitLen specR (pushOD 5 (pushZD 2 ((.O, d₁ + 2) :: rest))) := hlt
                  have hzd : pushZD 2 ((.O, d₁ + 2) :: rest) = (.Z, 1) :: (.O, d₁ + 2) :: rest := rfl
                  rw [hzd]
                  cases d₁ with
                  | zero =>
                      have hpre := hu_prepend specR [(.O, 2)] (huD_pushWD1 rest)
                      have hbl : guardedStackBitLen specR [(.O, 2)] = 3 := rfl
                      rw [hbl] at hpre
                      have hfull := hu_prepend_out specR [(.O, 3)] hpre
                      have hblO : guardedStackBitLen specR [(.O, 3)] = 4 := rfl
                      rw [hblO] at hfull
                      exact ⟨3, 10, false, hfull, by omega, by omega, fun h => by nomatch h⟩
                  | succ d₁' =>
                      refine ⟨3, 10, true,
                        Or.inr ⟨[], [(.O, 3), (.W, 0)], .O, d₁' + 3, d₁', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                        by omega, by omega, fun _ => hlt'⟩
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma huD_push50D_r_mid (m : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (push50D m (pushOD 5 (pushZD 2 xs))) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 12 * m + 12 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (push50D m (pushOD 5 (pushZD 2 xs)))) := by
  have hlt : guardedStackBitLen specR xs < guardedStackBitLen specR (push50D m (pushOD 5 (pushZD 2 xs))) := by
    rw [blD_push50D, blD_pushOD]; have := blD_pushZD_le 2 xs; omega
  cases m with
  | zero => exact huD_r_mid xs
  | succ m' =>
      cases xs with
      | nil =>
          have hEq : push50D (m' + 1) (pushOD 5 (pushZD 2 [])) =
              ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6)]) ++ [] := by
            dsimp [push50D, pushZD, pushOD, pushWD1]
            rw [List.append_nil]
          rw [hEq]
          refine ⟨0, 12 * m' + 17, false,
            Or.inl ⟨[], ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6)]), [], rfl, rfl, rfl, ?_, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | Z =>
              have hmid : pushOD 5 (pushZD 2 ((.Z, d) :: rest)) = (.O, 4) :: (.Z, d + 2) :: rest := by
                have hzd : pushZD 2 ((.Z, d) :: rest) = (.Z, d + 2) :: rest := rfl
                rw [hzd]; rfl
              have hEq : push50D (m' + 1) (pushOD 5 (pushZD 2 ((.Z, d) :: rest))) =
                  ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6)]) ++ (.Z, d + 2) :: rest := by
                rw [hmid]; dsimp [push50D]; rw [List.append_assoc]; rfl
              rw [hEq]
              refine ⟨0, 12 * m' + 19, false,
                Or.inr ⟨[], ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6)]), .Z, d, d + 2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | W =>
              have hEq : push50D (m' + 1) (pushOD 5 (pushZD 2 ((.W, d) :: rest))) =
                  ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]) ++ (.W, d) :: rest := by
                dsimp [push50D]
                rw [List.append_assoc]; rfl
              rw [hEq]
              refine ⟨0, 12 * m' + 19, false,
                Or.inl ⟨[], ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]), (.W, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | O =>
              cases d with
              | zero =>
                  have hEq : push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, 0) :: rest))) =
                      ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]) ++ (.O, 0) :: rest := by
                    dsimp [push50D]
                    rw [List.append_assoc]; rfl
                  rw [hEq]
                  refine ⟨0, 12 * m' + 19, false,
                    Or.inl ⟨[], ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]), (.O, 0) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                    by omega, by omega, fun h => by nomatch h⟩
                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              | succ d' =>
                  cases d' with
                  | zero =>
                      have hEq : push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, 1) :: rest))) =
                          ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]) ++ (.O, 1) :: rest := by
                        dsimp [push50D]
                        rw [List.append_assoc]; rfl
                      rw [hEq]
                      refine ⟨0, 12 * m' + 19, false,
                        Or.inl ⟨[], ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]), (.O, 1) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  | succ d₁ =>
                      have hlt' : guardedStackBitLen specR ((.O, d₁ + 2) :: rest) <
                          guardedStackBitLen specR (push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, d₁ + 2) :: rest)))) := hlt
                      cases d₁ with
                      | zero =>
                          have hPfx : push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, 2) :: rest))) =
                              ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 5)]) ++ pushWD1 rest := by
                            dsimp [push50D]
                            rw [List.append_assoc]; rfl
                          rw [hPfx]
                          have hpre := hu_prepend specR [(.O, 2)] (huD_pushWD1 rest)
                          have hbl : guardedStackBitLen specR [(.O, 2)] = 3 := rfl
                          rw [hbl] at hpre
                          have hfull := hu_prepend_out specR ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 5)]) hpre
                          have hblP : guardedStackBitLen specR ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 5)]) = 12 * m' + 16 := by
                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          rw [hblP] at hfull
                          exact ⟨3, 12 * m' + 22, false, hfull, by omega, by omega, fun h => by nomatch h⟩
                      | succ d₁' =>
                          have hPfx : push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, (d₁' + 1) + 2) :: rest))) =
                              ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 5), (.W, 0)]) ++ (.O, d₁') :: rest := by
                            dsimp [push50D]
                            rw [List.append_assoc]; rfl
                          rw [hPfx]
                          refine ⟨3, 12 * m' + 22, true,
                            Or.inr ⟨[], ((.O, 3) :: repWO5 m' ++ [(.W, 0), (.O, 5), (.W, 0)]), .O, d₁' + 3, d₁', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                            by omega, by omega, fun _ => by rw [← hPfx]; exact hlt'⟩
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma huD_pushOD5_r_mid (m : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (pushOD5_push50D m (pushOD 5 (pushZD 2 xs))) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 12 * m + 22 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (pushOD5_push50D m (pushOD 5 (pushZD 2 xs)))) := by
  have hlt : guardedStackBitLen specR xs < guardedStackBitLen specR (pushOD5_push50D m (pushOD 5 (pushZD 2 xs))) := by
    rw [blD_pushOD5_push50D, blD_pushOD]; have := blD_pushZD_le 2 xs; omega
  cases m with
  | zero =>
      rw [pushOD5_push50D]
      cases xs with
      | nil =>
          exact ⟨0, 10, false, Or.inl ⟨[], [(.O, 9)], [], rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | Z =>
              refine ⟨0, 12, false, Or.inr ⟨[], [(.O, 9)], .Z, d, d + 2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | W =>
              exact ⟨0, 12, false, Or.inl ⟨[], [(.O, 9), (.Z, 1)], (.W, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | O =>
              cases d with
              | zero =>
                  exact ⟨0, 12, false, Or.inl ⟨[], [(.O, 9), (.Z, 1)], (.O, 0) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                    by omega, by omega, fun h => by nomatch h⟩
              | succ d' =>
                  cases d' with
                  | zero =>
                      exact ⟨0, 12, false, Or.inl ⟨[], [(.O, 9), (.Z, 1)], (.O, 1) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                  | succ d₁ =>
                      have hlt' : guardedStackBitLen specR ((.O, d₁ + 2) :: rest) <
                          guardedStackBitLen specR (pushOD 5 (pushOD 5 (pushZD 2 ((.O, d₁ + 2) :: rest)))) := hlt
                      cases d₁ with
                      | zero =>
                          have hpre := hu_prepend specR [(.O, 2)] (huD_pushWD1 rest)
                          have hbl : guardedStackBitLen specR [(.O, 2)] = 3 := rfl
                          rw [hbl] at hpre
                          have hfull := hu_prepend_out specR [(.O, 8)] hpre
                          have hblO : guardedStackBitLen specR [(.O, 8)] = 9 := rfl
                          rw [hblO] at hfull
                          exact ⟨3, 15, false, hfull, by omega, by omega, fun h => by nomatch h⟩
                      | succ d₁' =>
                          refine ⟨3, 15, true,
                            Or.inr ⟨[], [(.O, 8), (.W, 0)], .O, d₁' + 3, d₁', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                            by omega, by omega, fun _ => hlt'⟩
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · exact (decide_eq_true ⟨by omega, by omega⟩).symm
  | succ m' =>
      cases xs with
      | nil =>
          have hEq : pushOD5_push50D (m' + 1) (pushOD 5 (pushZD 2 [])) =
              ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6)]) ++ [] := by
            dsimp [pushOD5_push50D, pushZD, pushOD, pushWD1]
            rw [List.append_nil]
          rw [hEq]
          refine ⟨0, 12 * m' + 22, false,
            Or.inl ⟨[], ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6)]), [], rfl, rfl, rfl, ?_, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | Z =>
              have hmid : pushOD 5 (pushZD 2 ((.Z, d) :: rest)) = (.O, 4) :: (.Z, d + 2) :: rest := by
                have hzd : pushZD 2 ((.Z, d) :: rest) = (.Z, d + 2) :: rest := rfl
                rw [hzd]; rfl
              have hEq : pushOD5_push50D (m' + 1) (pushOD 5 (pushZD 2 ((.Z, d) :: rest))) =
                  ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6)]) ++ (.Z, d + 2) :: rest := by
                rw [hmid]; dsimp [pushOD5_push50D]; rw [List.append_assoc]; rfl
              rw [hEq]
              refine ⟨0, 12 * m' + 24, false,
                Or.inr ⟨[], ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6)]), .Z, d, d + 2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | W =>
              have hEq : pushOD5_push50D (m' + 1) (pushOD 5 (pushZD 2 ((.W, d) :: rest))) =
                  ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]) ++ (.W, d) :: rest := by
                dsimp [pushOD5_push50D]
                rw [List.append_assoc]; rfl
              rw [hEq]
              refine ⟨0, 12 * m' + 24, false,
                Or.inl ⟨[], ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]), (.W, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | O =>
              cases d with
              | zero =>
                  have hEq : pushOD5_push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, 0) :: rest))) =
                      ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]) ++ (.O, 0) :: rest := by
                    dsimp [pushOD5_push50D]
                    rw [List.append_assoc]; rfl
                  rw [hEq]
                  refine ⟨0, 12 * m' + 24, false,
                    Or.inl ⟨[], ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]), (.O, 0) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                    by omega, by omega, fun h => by nomatch h⟩
                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              | succ d' =>
                  cases d' with
                  | zero =>
                      have hEq : pushOD5_push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, 1) :: rest))) =
                          ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]) ++ (.O, 1) :: rest := by
                        dsimp [pushOD5_push50D]
                        rw [List.append_assoc]; rfl
                      rw [hEq]
                      refine ⟨0, 12 * m' + 24, false,
                        Or.inl ⟨[], ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 6), (.Z, 1)]), (.O, 1) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  | succ d₁ =>
                      have hlt' : guardedStackBitLen specR ((.O, d₁ + 2) :: rest) <
                          guardedStackBitLen specR (pushOD5_push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, d₁ + 2) :: rest)))) := hlt
                      cases d₁ with
                      | zero =>
                          have hPfx : pushOD5_push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, 2) :: rest))) =
                              ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 5)]) ++ pushWD1 rest := by
                            dsimp [pushOD5_push50D]
                            rw [List.append_assoc]; rfl
                          rw [hPfx]
                          have hpre := hu_prepend specR [(.O, 2)] (huD_pushWD1 rest)
                          have hbl : guardedStackBitLen specR [(.O, 2)] = 3 := rfl
                          rw [hbl] at hpre
                          have hfull := hu_prepend_out specR ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 5)]) hpre
                          have hblP : guardedStackBitLen specR ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 5)]) = 12 * m' + 21 := by
                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          rw [hblP] at hfull
                          exact ⟨3, 12 * m' + 27, false, hfull, by omega, by omega, fun h => by nomatch h⟩
                      | succ d₁' =>
                          have hPfx : pushOD5_push50D (m' + 1) (pushOD 5 (pushZD 2 ((.O, (d₁' + 1) + 2) :: rest))) =
                              ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 5), (.W, 0)]) ++ (.O, d₁') :: rest := by
                            dsimp [pushOD5_push50D]
                            rw [List.append_assoc]; rfl
                          rw [hPfx]
                          refine ⟨3, 12 * m' + 27, true,
                            Or.inr ⟨[], ((.O, 8) :: repWO5 m' ++ [(.W, 0), (.O, 5), (.W, 0)]), .O, d₁' + 3, d₁', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                            by omega, by omega, fun _ => by rw [← hPfx]; exact hlt'⟩
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_append, blD_repWO5]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · exact (decide_eq_true ⟨by omega, by omega⟩).symm

-- Check `push50D` & `pushOD5_push50D` upper bounds cleanly!
-- Wait: in `huD_push50D_r_mid` and `huD_pushOD5_r_mid`, notice `12 * m' + 22 <= 12 * (m' + 1) + 12 = 12 * m' + 24`
-- and `12 * m' + 27 <= 12 * (m' + 1) + 17 = 12 * m' + 29`!
-- Note `n = 25 + 30 * (m' + 1)` -> `wr <= 12 * (m' + 1) + 12` vs `12 * m' + 27 <= 30 * (m' + 1) + 25 + 16 = 30 * m' + 71`!

private def modeHasZeroND : StackMode → Bool
  | .mB0 | .mC0 => true
  | _ => false

private def modeHasZeroD : StackMode → Bool
  | .mD => true
  | _ => false

private lemma effC_ND_eq (m : StackMode) {ND : List (TokL × ℕ)} (hne : ND ≠ []) :
    gsEffCushionLen specL (modePfxL m) ND = if modeHasZeroND m then 1 else 0 := by
  cases m <;> (cases ND with | nil => exact absurd rfl hne | cons _ _ => rfl)

private lemma effC_D_eq_zero (m : StackMode) (hz : modeHasZeroD m = false) (D : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) D = 0 := by
  cases m <;> first | exact absurd hz (by decide) | rfl

private lemma jblu_ND_D (m₁ m₂ : StackMode)
    (ND₁ ND₂ : List (TokL × ℕ)) (D₁ D₂ : List (TokR × ℕ)) (n : ℕ)
    (hne₁ : ND₁ ≠ []) (hne₂ : ND₂ ≠ [])
    (hn : 1 ≤ n)
    (rdND wrND rdD wrD : ℕ) (pND pD : Bool)
    (huND : HalfUpdate specL ND₁ ND₂ rdND wrND pND)
    (huD : HalfUpdate specR D₁ D₂ rdD wrD pD)
    (hrd : rdND + rdD ≤ n + 16)
    (hwr : wrND + wrD ≤ n + 16)
    (hcD₁ : modeHasZeroD m₁ = true → pND = false ∧ pD = false ∧ modeIsRight m₁ ≠ modeIsRight m₂)
    (hcD₂ : modeHasZeroD m₂ = true → pD = false ∧ modeIsRight m₁ ≠ modeIsRight m₂)
    (hboth : ¬ ((pND = true ∧ ¬ ((if modeHasZeroND m₁ then 1 else 0) + guardedStackBitLen specL ND₁ <
                                  (if modeHasZeroND m₂ then 1 else 0) + guardedStackBitLen specL ND₂)) ∧
                (pD = true ∧ ¬ guardedStackBitLen specR D₁ < guardedStackBitLen specR D₂)))
    (hsame : modeIsRight m₁ = modeIsRight m₂ →
      if modeIsRight m₁ then
        (ND₂ = [] ∨ (if modeHasZeroND m₁ then 1 else 0) + guardedStackBitLen specL ND₁ ≤
          (if modeHasZeroND m₂ then 1 else 0) + guardedStackBitLen specL ND₂) ∧ pD = false
      else
        (D₂ = [] ∨ guardedStackBitLen specR D₁ ≤ guardedStackBitLen specR D₂) ∧ pND = false)
    (hpND : pND = true →
      (if modeHasZeroND m₁ then 1 else 0) + guardedStackBitLen specL ND₁ <
        (if modeHasZeroND m₂ then 1 else 0) + guardedStackBitLen specL ND₂ ∨
      (modeIsRight m₁ = false ∧ modeIsRight m₂ = true ∧
        (if modeHasZeroND m₁ then 1 else 0) + guardedStackBitLen specL ND₁ + guardedStackBitLen specR D₁ ≤
          (if modeHasZeroND m₂ then 1 else 0) + guardedStackBitLen specL ND₂ + guardedStackBitLen specR D₂))
    (hpD : pD = true →
      guardedStackBitLen specR D₁ < guardedStackBitLen specR D₂ ∨
      (modeIsRight m₁ = true ∧ modeIsRight m₂ = false ∧
        (if modeHasZeroND m₁ then 1 else 0) + guardedStackBitLen specL ND₁ + guardedStackBitLen specR D₁ ≤
          (if modeHasZeroND m₂ then 1 else 0) + guardedStackBitLen specL ND₂ + guardedStackBitLen specR D₂)) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) ND₁) (gsEffCushionLen specR (modePfxR m₁) D₁)
      (gsEffCushionLen specL (modePfxL m₂) ND₂) (gsEffCushionLen specR (modePfxR m₂) D₂)
      ND₁ ND₂ D₁ D₂ n := by
  rw [effC_ND_eq m₁ hne₁, effC_ND_eq m₂ hne₂]
  by_cases hzm₁ : modeHasZeroD m₁ = true
  · obtain ⟨hpND_f, hpD_f, hdir⟩ := hcD₁ hzm₁
    refine ⟨hn, rdND, wrND, rdD, wrD, pND, pD, huND, huD, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · intro ⟨_, ⟨hpDt, _⟩⟩; rw [hpD_f] at hpDt; nomatch hpDt
    · intro hm; exact absurd hm hdir
    · intro hp; rw [hpND_f] at hp; nomatch hp
    · intro hp; rw [hpD_f] at hp; nomatch hp
  · by_cases hzm₂ : modeHasZeroD m₂ = true
    · obtain ⟨hpD_f, hdir⟩ := hcD₂ hzm₂
      have hz₁ : modeHasZeroD m₁ = false := Bool.eq_false_iff.mpr hzm₁
      rw [effC_D_eq_zero m₁ hz₁ D₁]
      refine ⟨hn, rdND, wrND, rdD, wrD, pND, pD, huND, huD, hrd, hwr, ?_, ?_, ?_, ?_⟩
      · intro ⟨_, ⟨hpDt, _⟩⟩; rw [hpD_f] at hpDt; nomatch hpDt
      · intro hm; exact absurd hm hdir
      · intro hp
        rcases hpND hp with hlt | ⟨_, h2, _⟩
        · exact Or.inl hlt
        · cases m₂ <;> first | exact absurd hzm₂ (by decide) | exact absurd h2 (by decide)
      · intro hp; rw [hpD_f] at hp; nomatch hp
    · have hz₁ : modeHasZeroD m₁ = false := Bool.eq_false_iff.mpr hzm₁
      have hz₂ : modeHasZeroD m₂ = false := Bool.eq_false_iff.mpr hzm₂
      rw [effC_D_eq_zero m₁ hz₁ D₁, effC_D_eq_zero m₂ hz₂ D₂]
      refine ⟨hn, rdND, wrND, rdD, wrD, pND, pD, huND, huD, hrd, hwr, ?_, ?_, ?_, ?_⟩
      · simp only [Nat.zero_add]; exact hboth
      · intro hm; simpa only [Nat.zero_add] using hsame hm
      · intro hp
        rcases hpND hp with hlt | ⟨h1, h2, hle⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨h1, h2, by omega⟩
      · intro hp
        rcases hpD hp with hlt | ⟨h1, h2, hle⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨h1, h2, by omega⟩

private lemma finish_step_ND_D (m₁ m₂ : StackMode)
    (ND₁ ND₂ : List (TokL × ℕ)) (D₁ D₂ : List (TokR × ℕ)) (n : ℕ)
    (hv₂ : evalOneSidedValid guardSpec ⟨m₂, ND₂, D₂⟩ = true)
    (hjblu : UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) ND₁) (gsEffCushionLen specR (modePfxR m₁) D₁)
      (gsEffCushionLen specL (modePfxL m₂) ND₂) (gsEffCushionLen specR (modePfxR m₂) D₂)
      ND₁ ND₂ D₁ D₂ n)
    (hdirL : modeIsRight m₁ = true → modeIsRight m₂ = false →
      GSFinalStepDir target_tm (evalStackCfg ⟨m₁, ND₁, D₁⟩) n Dir.left)
    (hdirR : modeIsRight m₁ = false → modeIsRight m₂ = true →
      GSFinalStepDir target_tm (evalStackCfg ⟨m₁, ND₁, D₁⟩) n Dir.right)
    (hreach : (evalStackCfg ⟨m₁, ND₁, D₁⟩) [target_tm]⊢^{n} evalStackCfg ⟨m₂, ND₂, D₂⟩) :
    evalOneSidedValid guardSpec ⟨m₂, ND₂, D₂⟩ = true ∧
      ∃ k,
        UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
          (gsEffCushionLen specL (modePfxL m₁) ND₁) (gsEffCushionLen specR (modePfxR m₁) D₁)
          (gsEffCushionLen specL (modePfxL m₂) ND₂) (gsEffCushionLen specR (modePfxR m₂) D₂)
          ND₁ ND₂ D₁ D₂ k ∧
        (modeIsRight m₁ = true → modeIsRight m₂ = false →
          GSFinalStepDir target_tm (evalStackCfg ⟨m₁, ND₁, D₁⟩) k Dir.left) ∧
        (modeIsRight m₁ = false → modeIsRight m₂ = true →
          GSFinalStepDir target_tm (evalStackCfg ⟨m₁, ND₁, D₁⟩) k Dir.right) ∧
        ((evalStackCfg ⟨m₁, ND₁, D₁⟩) [target_tm]⊢^{k} evalStackCfg ⟨m₂, ND₂, D₂⟩) :=
  ⟨hv₂, n, hjblu, hdirL, hdirR, hreach⟩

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
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{5}}> R) := rfl
private lemma raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ = some (L <{{2}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_B1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{3}}> R) := rfl
private lemma raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ = some (L <{{0}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ = some (L <{{2}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{0}}> R) := rfl
private lemma raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{4}}> R) := rfl
private lemma raw_E0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{1}}> R) := rfl
private lemma raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ = some (L <{{3}} ((0 : Fin 2) >> R)) := rfl
private lemma raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ = none := rfl
private lemma raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ = some (L <{{2}} ((0 : Fin 2) >> R)) := rfl

private lemma tm_aux_to_main (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) [target_tm]⊢^{2} (((0 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R)) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) 2 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := step_headR (raw_E0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) 1 =
      some (((1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_0 _))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_0 _))), ⟨((1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl
private lemma tm_main_111_step (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{5} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) := step_headR (raw_E1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := step_headR (raw_E0 _ _)
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))))
private lemma tm_main_W_step (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{8} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_A0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) := step_headR (raw_E1 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := step_headR (raw_E0 _ _)
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_0 _)))))))))
private lemma tm_alt_1_step (L R : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{1} (L <{{2}} ((1 : Fin 2) >> R)) := by
  have h1 : step target_tm (((1 : Fin 2) >> L) <{{2}} R) =
      some (L <{{2}} ((1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  exact (mstep_cons h1 (mstep_0 _))
private lemma tm_alt_0_step (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{3} (((0 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R)) := by
  have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) =
      some (((1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R)) := step_headR (raw_F1 _ _)
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))))
private lemma tm_alt_5zeros (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{10} (L <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_A0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_A0 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h10 : step target_tm (((1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (L <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_0 _)))))))))))
private lemma tm_alt_1pow5 (L R : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{5} (L <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (L <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))))
private lemma tm_main_0 (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((0 : Fin 2) >> R)) [target_tm]⊢^{1} (L <{{2}} ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((0 : Fin 2) >> R)) 1 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((0 : Fin 2) >> R)) =
      some (L <{{2}} ((1 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((0 : Fin 2) >> R)) 0 =
      some (L {{1}}> ((0 : Fin 2) >> R)) :=
     (mstep_0 _)
  refine ⟨(mstep_cons h1 (mstep_0 _)), ⟨L {{1}}> ((0 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl
private lemma tm_main_1_nil (L : ListBlank (Fin 2)) :
    (L {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((default : ListBlank (Fin 2)))) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> L) {{3}}> ((default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((default : ListBlank (Fin 2)))) := raw_D0 _ _
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((default : ListBlank (Fin 2)))) := raw_A0 _ _
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))))
private lemma tm_main_1100 (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{4} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 4 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := step_headR (raw_E0 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 3 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))), ⟨((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl
private lemma tm_main_1011 (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{4} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 4 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) := step_headR (raw_A1 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R)) := step_headR (raw_F1 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 3 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))), ⟨((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl
private lemma tm_main_100 (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := step_headR (raw_A0 _ _)
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))))
private lemma tm_main_1000 (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{4} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 4 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := step_headR (raw_A0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))), ⟨((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl
private lemma tm_main_11_nil (L : ListBlank (Fin 2)) :
    (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) [target_tm]⊢^{3} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((default : ListBlank (Fin 2)))) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((default : ListBlank (Fin 2)))) := step_headR (raw_D1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((default : ListBlank (Fin 2)))) := raw_E0 _ _
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))))
private lemma tm_main_11100 (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{6} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 6 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_E1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_E0 _ _)
  have h6 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 5 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))), ⟨((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl
private lemma tm_main_110_r (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{3} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> R) := step_headR (raw_E0 _ _)
  exact (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))))
private lemma tm_main_1111_toD (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 3 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_E1 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 2 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_0 _)))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))), ⟨((1 : Fin 2) >> (1 : Fin 2) >> L) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl
private lemma tm_alt_1_nil (R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) [target_tm]⊢^{3} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) 3 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) =
      some (((default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h2 : step target_tm (((default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> R)) =
      some (((default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_C0 _ _
  have h3 : step target_tm (((default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_A0 _ _
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) 2 =
      some (((default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_0 _)))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))), ⟨((default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rfl
private lemma tm_alt_0_1_nil (R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) [target_tm]⊢^{5} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) 5 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{5}}> ((1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{5}}> ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((0 : Fin 2) >> R)) := step_headR (raw_F1 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((0 : Fin 2) >> R)) =
      some (((default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h5 : step target_tm (((default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := raw_A0 _ _
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) 4 =
      some (((default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _)))))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _)))))), ⟨((default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rfl
private lemma tm_alt_0_10_nonempty (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{5} (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 5 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R)) := step_headR (raw_F1 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 4 =
      some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _)))))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _)))))), ⟨((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl
private lemma tm_alt_0_10_empty (L : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((default : ListBlank (Fin 2)))) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((default : ListBlank (Fin 2)))) 8 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_F1 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C0 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A0 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((default : ListBlank (Fin 2)))) := step_headR (raw_D0 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((default : ListBlank (Fin 2)))) := raw_A0 _ _
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((default : ListBlank (Fin 2)))) 7 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((default : ListBlank (Fin 2)))) :=
    (mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_0 _))))))))
  refine ⟨(mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_0 _))))))))), ⟨((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((default : ListBlank (Fin 2))), hm_pre, ?_⟩⟩
  rfl

private lemma tm_halt_1010 (L R : ListBlank (Fin 2)) :
    ∃ c_h, ((L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{3} c_h) ∧
      step target_tm c_h = none := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    step_headR (raw_D0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> R)) :=
    step_headR (raw_A1 _ _)
  refine ⟨((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> R),
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))), ?_⟩
  rw [headRight_cons]; exact raw_F0 _ _

-- Shared `ListBlank` shift helpers for main/alt sweeps
private lemma lb_pow_1_last (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (d + 1)) +> t = (([1] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> t) := by
  rw [list_pow_add, append_assoc_lb]; rfl

private lemma lb_011111_shift (k : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> t) =
      (0 : Fin 2) >> ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> t)) = _
      rw [ih]; rfl

private lemma lb_011111_split (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ d) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t) = _
      rw [ih]; rfl

private lemma lb_main_011_eq (q : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1] : List (Fin 2)) ^ (q + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ q) +> t) := rfl

-- Public live inductive sweep 1: `mMain` across `[1, 1, 1]^k` (`5 * k` steps)
theorem sweep_main_111 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((([1, 1, 1] : List (Fin 2)) ^ k) +> R)) [target_tm]⊢^{5 * k}
      ((((([0, 1, 1] : List (Fin 2)) ^ k) +> L) {{1}}> R)) := by
  induction k generalizing L with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have hbody := tm_main_111_step L ((([1, 1, 1] : List (Fin 2)) ^ k) +> R)
      have htail := ih ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
      have hcomp := mstep_add hbody htail
      rw [show 5 + 5 * k = 5 * (k + 1) by omega] at hcomp
      have hpow : (([0, 1, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) =
          (([0, 1, 1] : List (Fin 2)) ^ (k + 1)) +> L := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp; exact hcomp

-- Public live inductive sweep 2: `mMain` across `W^k = [1, 0, 0, 1, 1, 1]^k` (`8 * k` steps)
theorem sweep_main_W (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> R)) [target_tm]⊢^{8 * k}
      ((((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> L) {{1}}> R)) := by
  induction k generalizing L with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have hbody := tm_main_W_step L ((([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> R)
      have htail := ih ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
      have hcomp := mstep_add hbody htail
      rw [show 8 + 8 * k = 8 * (k + 1) by omega] at hcomp
      have hpow : (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +>
          ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) =
          (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> L := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp; exact hcomp

-- Public live inductive sweep 3: `mAlt1` across `[1]^k` (`k` steps)
theorem sweep_alt_1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ k) +> L) <{{2}} R)) [target_tm]⊢^{k}
      (L <{{2}} ((([1] : List (Fin 2)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have hbody := tm_alt_1_step ((([1] : List (Fin 2)) ^ k) +> L) R
      have htail := ih ((1 : Fin 2) >> R)
      have hcomp := mstep_add hbody htail
      rw [show 1 + k = k + 1 by omega] at hcomp
      have hpow : (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> R) = (([1] : List (Fin 2)) ^ (k + 1)) +> R := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp; exact hcomp

-- Public live inductive sweep 4: `mAlt0` across `[1]^k` (`3 * k` steps)
theorem sweep_alt_0 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> L)) <{{2}} R) [target_tm]⊢^{3 * k}
      (((0 : Fin 2) >> L) <{{2}} ((([0] : List (Fin 2)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have hbody := tm_alt_0_step ((([1] : List (Fin 2)) ^ k) +> L) R
      have htail := ih ((0 : Fin 2) >> R)
      have hcomp := mstep_add hbody htail
      rw [show 3 + 3 * k = 3 * (k + 1) by omega] at hcomp
      have hpow : (([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> R) = (([0] : List (Fin 2)) ^ (k + 1)) +> R := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp; exact hcomp

private lemma tm_alt_0_50_step (L R : ListBlank (Fin 2)) :
    (((0 : Fin 2) >> ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 1) +> L)) <{{2}} R) [target_tm]⊢^{25}
      (L <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have h1 := sweep_alt_0 5 ((0 : Fin 2) >> L) R
  have h2 := tm_alt_5zeros L R
  exact mstep_add h1 h2

private lemma tm_alt_1_50_double (L R : ListBlank (Fin 2)) :
    (((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 2) +> L) <{{2}} R) [target_tm]⊢^{30}
      (L <{{2}} ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 1) +> R)) := by
  have h1 := tm_alt_1pow5 ((0 : Fin 2) >> ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 1) +> L)) R
  have h2 := tm_alt_0_50_step L ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)
  exact mstep_add h1 h2

-- Public live inductive sweep 5: `mAlt1` across `[1, 1, 1, 1, 1, 0]^(2 * k)` (`30 * k` steps)
theorem sweep_alt_50 (k : ℕ) (L R : ListBlank (Fin 2)) :
    ((((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * k)) +> L) <{{2}} R)) [target_tm]⊢^{30 * k}
      (L <{{2}} ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, list_pow_add, append_assoc_lb]
      have hbody := tm_alt_1_50_double ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * k)) +> L) R
      have htail := ih ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 1) +> R)
      have hcomp := mstep_add hbody htail
      rw [show 30 + 30 * k = 30 * (k + 1) by omega] at hcomp
      have hpow : (([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +>
          ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 1) +> R) =
          (([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> R := by
        rw [← append_assoc_lb, ← list_pow_add]
      rw [hpow] at hcomp; exact hcomp

-- ============================================================================
-- Section 8: `one_sided_word_stack_step_sound` & `one_sided_word_stack_halt_sound`
-- ============================================================================

private lemma notNilND_eq_true {xs : List (TokL × ℕ)} (hne : xs ≠ []) : notNilND xs = true := by
  cases xs with | nil => exact absurd rfl hne | cons _ _ => rfl

private lemma validND_ND10_tail_ne_nil {d : ℕ} {ls : List (TokL × ℕ)}
    (hv : validND ((.L10, d) :: ls) = true) : ls ≠ [] := by
  cases ls with | nil => nomatch hv | cons _ _ => intro h; cases h

private lemma validND_ND50_tail_ne_nil {d : ℕ} {ls : List (TokL × ℕ)}
    (hv : validND ((.L50, d) :: ls) = true) : ls ≠ [] := by
  cases ls with | nil => nomatch hv | cons _ _ => intro h; cases h

private lemma validD_DO_DZ_no_Z1Oge2 {a : ℕ} {rt : List (TokR × ℕ)}
    (hv : validD ((.O, a) :: rt) = true) :
    ∀ d₁ rt₂, rt ≠ (.Z, 1) :: (.O, d₁ + 2) :: rt₂ := by
  intro d₁ rt₂ h; rw [h] at hv; nomatch hv

private lemma validD_DZ_head_any (d d' : ℕ) {rest : List (TokR × ℕ)}
    (hv : validD ((.Z, d) :: rest) = true) : validD ((.Z, d') :: rest) = true := by
  cases rest with
  | nil => nomatch hv
  | cons g _ =>
      rcases g with ⟨tg, _⟩
      cases tg with
      | Z => nomatch hv
      | O => exact hv
      | W => exact hv

private lemma validD_DW_no_Z1Oge2 {w : ℕ} {rt : List (TokR × ℕ)}
    (hv : validD ((.W, w) :: rt) = true) :
    ∀ d₁ rt₂, rt ≠ (.Z, 1) :: (.O, d₁ + 2) :: rt₂ := by
  intro d₁ rt₂ h; rw [h] at hv; nomatch hv

private lemma huD_pushOD_no_Z1Oge2 (c : ℕ) (hc : 1 ≤ c) {rt : List (TokR × ℕ)}
    (hv : validD rt = true) (hno : ∀ d₁ rt₂, rt ≠ (.Z, 1) :: (.O, d₁ + 2) :: rt₂) :
    HalfUpdate specR rt (pushOD c rt) 0 c false := by
  cases c with
  | zero => omega
  | succ c' =>
      cases rt with
      | nil =>
          refine Or.inl ⟨[], [(.O, c')], [], rfl, rfl, rfl, ?_, rfl⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | O =>
              refine Or.inr ⟨[], [], .O, d, d + c' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | W =>
              refine Or.inl ⟨[], [(.O, c')], (.W, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | Z =>
              cases d with
              | zero =>
                  refine Or.inl ⟨[], [(.O, c')], (.Z, 0) :: rest, rfl, rfl, rfl, ?_, rfl⟩
                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              | succ d' =>
                  cases d' with
                  | succ d'' =>
                      refine Or.inl ⟨[], [(.O, c')], (.Z, d'' + 2) :: rest, rfl, rfl, rfl, ?_, rfl⟩
                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  | zero =>
                      cases rest with
                      | nil => nomatch hv
                      | cons g rt2 =>
                          rcases g with ⟨tg, dg⟩
                          cases tg with
                          | Z => nomatch hv
                          | W =>
                              refine Or.inl ⟨[], [(.O, c')], (.Z, 1) :: (.W, dg) :: rt2, rfl, rfl, rfl, ?_, rfl⟩
                              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          | O =>
                              cases dg with
                              | zero =>
                                  refine Or.inl ⟨[], [(.O, c')], (.Z, 1) :: (.O, 0) :: rt2, rfl, rfl, rfl, ?_, rfl⟩
                                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                              | succ dg' =>
                                  cases dg' with
                                  | zero =>
                                      refine Or.inl ⟨[], [(.O, c')], (.Z, 1) :: (.O, 1) :: rt2, rfl, rfl, rfl, ?_, rfl⟩
                                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  | succ d₁ => exact absurd rfl (hno d₁ rt2)

private lemma huD_DZ_pushOD1 (d₀ : ℕ) {rt : List (TokR × ℕ)}
    (hv : validD ((.Z, d₀) :: rt) = true) :
    ∃ rd wr p, HalfUpdate specR ((.Z, d₀) :: rt) (pushOD 1 (decZD d₀ rt)) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 6 ∧
      (p = true → guardedStackBitLen specR (pushOD 1 (decZD d₀ rt)) =
        guardedStackBitLen specR ((.Z, d₀) :: rt)) := by
  cases d₀ with
  | zero =>
      have hno : ∀ d₁ rt₂, rt ≠ (.Z, 1) :: (.O, d₁ + 2) :: rt₂ := by
        cases rt with
        | nil => intro _ _ h; cases h
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | Z => nomatch hv | O => intro _ _ h; cases h | W => intro _ _ h; cases h
      have hu := hu_prepend specR [(.Z, 0)] (huD_pushOD_no_Z1Oge2 1 (by omega) (validD_tail hv) hno)
      have hbl0 : guardedStackBitLen specR [(.Z, 0)] = 1 := rfl
      rw [hbl0] at hu
      exact ⟨1, 1, false, by simpa [decZD] using hu, by omega, by omega, fun h => by nomatch h⟩
  | succ d₀' =>
      cases d₀' with
      | zero =>
          refine ⟨1, 1, false,
            Or.inr ⟨[], [(.O, 0)], .Z, 1, 0, rt, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun h => by nomatch h⟩
          · rfl
          · rfl
          · exact (decide_eq_false (by omega)).symm
      | succ d₀'' =>
          cases d₀'' with
          | zero =>
              cases rt with
              | nil => nomatch hv
              | cons g rt2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | Z =>
                      have hp : pushOD 1 ((.Z, 1) :: (.Z, dg) :: rt2) =
                          (.O, 0) :: (.Z, 1) :: (.Z, dg) :: rt2 := rfl
                      change ∃ rd wr p, HalfUpdate specR ((.Z, 2) :: (.Z, dg) :: rt2)
                        (pushOD 1 ((.Z, 1) :: (.Z, dg) :: rt2)) rd wr p ∧ _
                      rw [hp]
                      refine ⟨1, 1, true,
                        Or.inr ⟨[], [(.O, 0)], .Z, 2, 1, (.Z, dg) :: rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                        by omega, by omega, fun _ => ?_⟩
                      · rfl
                      · rfl
                      · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                      · have hp2 : pushOD 1 (decZD 2 ((.Z, dg) :: rt2)) =
                            (.O, 0) :: (.Z, 1) :: (.Z, dg) :: rt2 := rfl
                        rw [hp2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  | W =>
                      have hp : pushOD 1 ((.Z, 1) :: (.W, dg) :: rt2) =
                          (.O, 0) :: (.Z, 1) :: (.W, dg) :: rt2 := rfl
                      change ∃ rd wr p, HalfUpdate specR ((.Z, 2) :: (.W, dg) :: rt2)
                        (pushOD 1 ((.Z, 1) :: (.W, dg) :: rt2)) rd wr p ∧ _
                      rw [hp]
                      refine ⟨1, 1, true,
                        Or.inr ⟨[], [(.O, 0)], .Z, 2, 1, (.W, dg) :: rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                        by omega, by omega, fun _ => ?_⟩
                      · rfl
                      · rfl
                      · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                      · have hp2 : pushOD 1 (decZD 2 ((.W, dg) :: rt2)) =
                            (.O, 0) :: (.Z, 1) :: (.W, dg) :: rt2 := rfl
                        rw [hp2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  | O =>
                      cases dg with
                      | zero =>
                          have hp : pushOD 1 ((.Z, 1) :: (.O, 0) :: rt2) =
                              (.O, 0) :: (.Z, 1) :: (.O, 0) :: rt2 := rfl
                          change ∃ rd wr p, HalfUpdate specR ((.Z, 2) :: (.O, 0) :: rt2)
                            (pushOD 1 ((.Z, 1) :: (.O, 0) :: rt2)) rd wr p ∧ _
                          rw [hp]
                          refine ⟨1, 1, true,
                            Or.inr ⟨[], [(.O, 0)], .Z, 2, 1, (.O, 0) :: rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                            by omega, by omega, fun _ => ?_⟩
                          · rfl
                          · rfl
                          · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                          · have hp2 : pushOD 1 (decZD 2 ((.O, 0) :: rt2)) =
                                (.O, 0) :: (.Z, 1) :: (.O, 0) :: rt2 := rfl
                            rw [hp2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      | succ dg' =>
                          cases dg' with
                          | zero =>
                              have hp : pushOD 1 ((.Z, 1) :: (.O, 1) :: rt2) =
                                  (.O, 0) :: (.Z, 1) :: (.O, 1) :: rt2 := rfl
                              change ∃ rd wr p, HalfUpdate specR ((.Z, 2) :: (.O, 1) :: rt2)
                                (pushOD 1 ((.Z, 1) :: (.O, 1) :: rt2)) rd wr p ∧ _
                              rw [hp]
                              refine ⟨1, 1, true,
                                Or.inr ⟨[], [(.O, 0)], .Z, 2, 1, (.O, 1) :: rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                by omega, by omega, fun _ => ?_⟩
                              · rfl
                              · rfl
                              · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                              · have hp2 : pushOD 1 (decZD 2 ((.O, 1) :: rt2)) =
                                    (.O, 0) :: (.Z, 1) :: (.O, 1) :: rt2 := rfl
                                rw [hp2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          | succ d₁ =>
                              change ∃ rd wr p, HalfUpdate specR ((.Z, 2) :: (.O, d₁ + 2) :: rt2)
                                (pushWD1 (match d₁ with | 0 => rt2 | d₁' + 1 => (.O, d₁') :: rt2)) rd wr p ∧ _
                              cases d₁ with
                              | zero =>
                                  have hu := hu_prepend specR [(.Z, 2), (.O, 2)] (huD_pushWD1 rt2)
                                  have hbl : guardedStackBitLen specR [(.Z, 2), (.O, 2)] = 6 := rfl
                                  rw [hbl] at hu
                                  exact ⟨6, 6, false, hu, by omega, by omega, fun h => by nomatch h⟩
                              | succ d₁' =>
                                  refine ⟨6, 6, true,
                                    Or.inr ⟨[(.Z, 2)], [(.W, 0)], .O, d₁' + 3, d₁', rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                    by omega, by omega, fun _ => ?_⟩
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                                  · have hp2 : pushOD 1 (decZD 2 ((.O, d₁' + 3) :: rt2)) =
                                        (.W, 0) :: (.O, d₁') :: rt2 := rfl
                                    rw [hp2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | succ k =>
              have hp : pushOD 1 ((.Z, k + 2) :: rt) = (.O, 0) :: (.Z, k + 2) :: rt := rfl
              change ∃ rd wr p, HalfUpdate specR ((.Z, k + 3) :: rt)
                (pushOD 1 ((.Z, k + 2) :: rt)) rd wr p ∧ _
              rw [hp]
              refine ⟨1, 1, true,
                Or.inr ⟨[], [(.O, 0)], .Z, k + 3, k + 2, rt, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun _ => ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact (decide_eq_true ⟨by omega, by omega⟩).symm
              · have hp2 : pushOD 1 (decZD (k + 3) rt) = (.O, 0) :: (.Z, k + 2) :: rt := rfl
                rw [hp2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma huD_pushOD1_DZ_peel (a k z : ℕ) (hk : 2 ≤ k) (rt2 : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR ((.O, a) :: (.Z, z + k) :: rt2) (pushOD 1 ((.Z, z) :: rt2)) rd wr p ∧
      rd ≤ a + k + 6 ∧ wr ≤ 6 ∧
      (p = true → guardedStackBitLen specR (pushOD 1 ((.Z, z) :: rt2)) + (a + k) =
        guardedStackBitLen specR ((.O, a) :: (.Z, z + k) :: rt2)) := by
  cases z with
  | zero =>
      have hp : pushOD 1 ((.Z, 0) :: rt2) = (.O, 0) :: (.Z, 0) :: rt2 := rfl
      rw [hp]
      refine ⟨a + 1 + k, 1, true,
        Or.inr ⟨[(.O, a)], [(.O, 0)], .Z, 0 + k, 0, rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · exact (decide_eq_true ⟨by omega, by omega⟩).symm
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
  | succ z' =>
      cases z' with
      | zero =>
          cases rt2 with
          | nil =>
              have hp : pushOD 1 [(.Z, 1)] = [(.O, 0), (.Z, 1)] := rfl
              rw [hp]
              refine ⟨a + 1 + k, 1, decide (2 ≤ 1 + k),
                Or.inr ⟨[(.O, a)], [(.O, 0)], .Z, 1 + k, 1, [], rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun _ => ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | cons g rt3 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | Z =>
                  have hp : pushOD 1 ((.Z, 1) :: (.Z, dg) :: rt3) =
                      (.O, 0) :: (.Z, 1) :: (.Z, dg) :: rt3 := rfl
                  rw [hp]
                  refine ⟨a + 1 + k, 1, true,
                    Or.inr ⟨[(.O, a)], [(.O, 0)], .Z, 1 + k, 1, (.Z, dg) :: rt3, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                    by omega, by omega, fun _ => ?_⟩
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              | W =>
                  have hp : pushOD 1 ((.Z, 1) :: (.W, dg) :: rt3) =
                      (.O, 0) :: (.Z, 1) :: (.W, dg) :: rt3 := rfl
                  rw [hp]
                  refine ⟨a + 1 + k, 1, true,
                    Or.inr ⟨[(.O, a)], [(.O, 0)], .Z, 1 + k, 1, (.W, dg) :: rt3, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                    by omega, by omega, fun _ => ?_⟩
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              | O =>
                  cases dg with
                  | zero =>
                      have hp : pushOD 1 ((.Z, 1) :: (.O, 0) :: rt3) =
                          (.O, 0) :: (.Z, 1) :: (.O, 0) :: rt3 := rfl
                      rw [hp]
                      refine ⟨a + 1 + k, 1, true,
                        Or.inr ⟨[(.O, a)], [(.O, 0)], .Z, 1 + k, 1, (.O, 0) :: rt3, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                        by omega, by omega, fun _ => ?_⟩
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  | succ dg' =>
                      cases dg' with
                      | zero =>
                          have hp : pushOD 1 ((.Z, 1) :: (.O, 1) :: rt3) =
                              (.O, 0) :: (.Z, 1) :: (.O, 1) :: rt3 := rfl
                          rw [hp]
                          refine ⟨a + 1 + k, 1, true,
                            Or.inr ⟨[(.O, a)], [(.O, 0)], .Z, 1 + k, 1, (.O, 1) :: rt3, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                            by omega, by omega, fun _ => ?_⟩
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      | succ d₁ =>
                          change ∃ rd wr p, HalfUpdate specR ((.O, a) :: (.Z, 1 + k) :: (.O, d₁ + 2) :: rt3)
                            (pushWD1 (match d₁ with | 0 => rt3 | d₁' + 1 => (.O, d₁') :: rt3)) rd wr p ∧ _
                          cases d₁ with
                          | zero =>
                              have hu := hu_prepend specR [(.O, a), (.Z, 1 + k), (.O, 2)] (huD_pushWD1 rt3)
                              have hbl : guardedStackBitLen specR [(.O, a), (.Z, 1 + k), (.O, 2)] = a + k + 6 := by
                                dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                              rw [hbl] at hu
                              exact ⟨a + k + 6, 6, false, hu, by omega, by omega, fun h => by nomatch h⟩
                          | succ d₁' =>
                              refine ⟨a + k + 6, 6, true,
                                Or.inr ⟨[(.O, a), (.Z, 1 + k)], [(.W, 0)], .O, d₁' + 3, d₁', rt3, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                by omega, by omega, fun _ => ?_⟩
                              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                              · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                              · have hp2 : pushOD 1 ((.Z, 1) :: (.O, d₁' + 3) :: rt3) = (.W, 0) :: (.O, d₁') :: rt3 := rfl
                                rw [hp2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | succ z'' =>
          have hp : pushOD 1 ((.Z, z'' + 2) :: rt2) = (.O, 0) :: (.Z, z'' + 2) :: rt2 := rfl
          rw [hp]
          refine ⟨a + 1 + k, 1, true,
            Or.inr ⟨[(.O, a)], [(.O, 0)], .Z, (z'' + 2) + k, z'' + 2, rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun _ => ?_⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · exact (decide_eq_true ⟨by omega, by omega⟩).symm
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma huD_pushOD1_pushZD (c : ℕ) (hc : 1 ≤ c) (d : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR d (pushOD 1 (pushZD c d)) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ c + 6 ∧
      (p = true → guardedStackBitLen specR d < guardedStackBitLen specR (pushOD 1 (pushZD c d))) := by
  have hlt : guardedStackBitLen specR d < guardedStackBitLen specR (pushOD 1 (pushZD c d)) := by
    rw [blD_pushOD]; have := blD_pushZD_le c d; omega
  cases d with
  | nil =>
      cases c with
      | zero => omega
      | succ c' => exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
  | cons f rest =>
      rcases f with ⟨t, df⟩
      cases c with
      | zero => omega
      | succ c' =>
          cases t with
          | Z =>
              have hzd : pushZD (c' + 1) ((.Z, df) :: rest) = (.Z, df + c' + 1) :: rest := rfl
              rw [hzd]
              by_cases h1 : df + c' + 1 = 1
              · have hdf : df = 0 := by omega
                have hc0 : c' = 0 := by omega
                subst hdf; subst hc0
                cases rest with
                | nil =>
                    exact ⟨0, 2, false,
                      Or.inr ⟨[], [(.O, 0)], .Z, 0, 1, [], rfl, rfl, by decide, rfl, rfl, (decide_eq_false (by omega)).symm⟩,
                      by omega, by omega, fun h => by nomatch h⟩
                | cons g rt2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | Z =>
                        have hp : pushOD 1 ((.Z, 1) :: (.Z, dg) :: rt2) = (.O, 0) :: (.Z, 1) :: (.Z, dg) :: rt2 := rfl
                        rw [hp]
                        refine ⟨0, 2, false,
                          Or.inr ⟨[], [(.O, 0)], .Z, 0, 1, (.Z, dg) :: rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                          by omega, by omega, fun h => by nomatch h⟩
                        · rfl
                        · rfl
                        · exact (decide_eq_false (by omega)).symm
                    | W =>
                        have hp : pushOD 1 ((.Z, 1) :: (.W, dg) :: rt2) = (.O, 0) :: (.Z, 1) :: (.W, dg) :: rt2 := rfl
                        rw [hp]
                        refine ⟨0, 2, false,
                          Or.inr ⟨[], [(.O, 0)], .Z, 0, 1, (.W, dg) :: rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                          by omega, by omega, fun h => by nomatch h⟩
                        · rfl
                        · rfl
                        · exact (decide_eq_false (by omega)).symm
                    | O =>
                        cases dg with
                        | zero =>
                            have hp : pushOD 1 ((.Z, 1) :: (.O, 0) :: rt2) = (.O, 0) :: (.Z, 1) :: (.O, 0) :: rt2 := rfl
                            rw [hp]
                            refine ⟨0, 2, false,
                              Or.inr ⟨[], [(.O, 0)], .Z, 0, 1, (.O, 0) :: rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                              by omega, by omega, fun h => by nomatch h⟩
                            · rfl
                            · rfl
                            · exact (decide_eq_false (by omega)).symm
                        | succ dg' =>
                            cases dg' with
                            | zero =>
                                have hp : pushOD 1 ((.Z, 1) :: (.O, 1) :: rt2) = (.O, 0) :: (.Z, 1) :: (.O, 1) :: rt2 := rfl
                                rw [hp]
                                refine ⟨0, 2, false,
                                  Or.inr ⟨[], [(.O, 0)], .Z, 0, 1, (.O, 1) :: rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                  by omega, by omega, fun h => by nomatch h⟩
                                · rfl
                                · rfl
                                · exact (decide_eq_false (by omega)).symm
                            | succ d₁ =>
                                change ∃ rd wr p, HalfUpdate specR ((.Z, 0) :: (.O, d₁ + 2) :: rt2)
                                  (pushWD1 (match d₁ with | 0 => rt2 | d₁' + 1 => (.O, d₁') :: rt2)) rd wr p ∧ _
                                cases d₁ with
                                | zero =>
                                    have hu := hu_prepend specR [(.Z, 0), (.O, 2)] (huD_pushWD1 rt2)
                                    have hbl : guardedStackBitLen specR [(.Z, 0), (.O, 2)] = 4 := rfl
                                    rw [hbl] at hu
                                    exact ⟨4, 6, false, hu, by omega, by omega, fun h => by nomatch h⟩
                                | succ d₁' =>
                                    refine ⟨4, 6, true,
                                      Or.inr ⟨[(.Z, 0)], [(.W, 0)], .O, d₁' + 3, d₁', rt2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                      by omega, by omega, fun _ => ?_⟩
                                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                    · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                                    · have hp2 : pushOD 1 ((.Z, 0 + 0 + 1) :: (.O, d₁' + 1 + 1 + 1) :: rt2) =
                                          (.W, 0) :: (.O, d₁') :: rt2 := rfl
                                      rw [hp2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · have hp : pushOD 1 ((.Z, df + c' + 1) :: rest) = (.O, 0) :: (.Z, df + c' + 1) :: rest := by
                  cases hz : df + c' + 1 with
                  | zero => omega
                  | succ m => cases m with | zero => omega | succ _ => rfl
                rw [hp]
                refine ⟨0, c' + 2, false,
                  Or.inr ⟨[], [(.O, 0)], .Z, df, df + c' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                  by omega, by omega, fun h => by nomatch h⟩
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                · exact (decide_eq_false (by omega)).symm
          | W =>
              have hzd : pushZD (c' + 1) ((.W, df) :: rest) = (.Z, c') :: (.W, df) :: rest := rfl
              rw [hzd]
              have hp : pushOD 1 ((.Z, c') :: (.W, df) :: rest) = (.O, 0) :: (.Z, c') :: (.W, df) :: rest := by
                cases c' with | zero => rfl | succ m => cases m <;> rfl
              rw [hp]
              refine ⟨0, c' + 2, false,
                Or.inl ⟨[], [(.O, 0), (.Z, c')], (.W, df) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | O =>
              have hzd : pushZD (c' + 1) ((.O, df) :: rest) = (.Z, c') :: (.O, df) :: rest := rfl
              rw [hzd]
              cases c' with
              | zero =>
                  exact ⟨0, 2, false,
                    Or.inl ⟨[], [(.O, 0), (.Z, 0)], (.O, df) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                    by omega, by omega, fun h => by nomatch h⟩
              | succ c'' =>
                  cases c'' with
                  | zero =>
                      cases df with
                      | zero =>
                          exact ⟨0, 3, false,
                            Or.inl ⟨[], [(.O, 0), (.Z, 1)], (.O, 0) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                            by omega, by omega, fun h => by nomatch h⟩
                      | succ df' =>
                          cases df' with
                          | zero =>
                              exact ⟨0, 3, false,
                                Or.inl ⟨[], [(.O, 0), (.Z, 1)], (.O, 1) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                                by omega, by omega, fun h => by nomatch h⟩
                          | succ d₁ =>
                              change ∃ rd wr p, HalfUpdate specR ((.O, d₁ + 2) :: rest)
                                (pushWD1 (match d₁ with | 0 => rest | d₁' + 1 => (.O, d₁') :: rest)) rd wr p ∧ _
                              cases d₁ with
                              | zero =>
                                  have hu := hu_prepend specR [(.O, 2)] (huD_pushWD1 rest)
                                  have hbl : guardedStackBitLen specR [(.O, 2)] = 3 := rfl
                                  rw [hbl] at hu
                                  exact ⟨3, 6, false, hu, by omega, by omega, fun h => by nomatch h⟩
                              | succ d₁' =>
                                  refine ⟨3, 6, true,
                                    Or.inr ⟨[], [(.W, 0)], .O, d₁' + 3, d₁', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                                    by omega, by omega, fun _ => ?_⟩
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                                  · have hp2 : pushOD 1 ((.Z, 0 + 1) :: (.O, d₁' + 3) :: rest) =
                                        pushWD1 ((.O, d₁') :: rest) := rfl
                                    rw [hp2, blD_pushWD1]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  | succ k =>
                      refine ⟨0, k + 4, false,
                        Or.inl ⟨[], [(.O, 0), (.Z, k + 2)], (.O, df) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma huD_DO_DW_pushOD (a c w : ℕ) (hc : 1 ≤ c) (hc4 : c ≤ 4)
    {rt2 : List (TokR × ℕ)} (hvW : validD ((.W, w) :: rt2) = true)
    (pfx : List (TokR × ℕ)) (hpfx : pfx = [] ∨ pfx = [(.O, 0), (.Z, 0)]) :
    ∃ rd wr p, HalfUpdate specR ((.O, a) :: (.W, w) :: rt2) (pfx ++ pushOD c (decWD w rt2)) rd wr p ∧
      rd ≤ a + 7 ∧ wr ≤ guardedStackBitLen specR pfx + c + 6 ∧
      (p = true → guardedStackBitLen specR (pfx ++ pushOD c (decWD w rt2)) + (a + 7 - (guardedStackBitLen specR pfx + c)) =
        guardedStackBitLen specR ((.O, a) :: (.W, w) :: rt2) ∧ guardedStackBitLen specR pfx + c ≤ a + 7) := by
  have hv2 : validD rt2 = true := validD_tail hvW
  have hno := validD_DW_no_Z1Oge2 hvW
  cases w with
  | zero =>
      have hu := hu_prepend specR [(.O, a), (.W, 0)]
        (hu_prepend_out specR pfx (huD_pushOD_no_Z1Oge2 c hc hv2 hno))
      have hbl : guardedStackBitLen specR [(.O, a), (.W, 0)] = a + 7 := by
        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      rw [hbl] at hu
      exact ⟨a + 7 + 0, guardedStackBitLen specR pfx + c, false, by simpa [decWD] using hu,
        by omega, by omega, fun h => by nomatch h⟩
  | succ w' =>
      have hc' : pushOD c (decWD (w' + 1) rt2) = (.O, c - 1) :: (.W, w') :: rt2 := by
        cases c with | zero => omega | succ cp => rfl
      rw [hc']
      have hbl_pfx : guardedStackBitLen specR (pfx ++ [(.O, c - 1)]) = guardedStackBitLen specR pfx + c := by
        rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      refine ⟨a + 7, guardedStackBitLen specR pfx + c, decide (1 ≤ w'),
        Or.inr ⟨[(.O, a)], pfx ++ [(.O, c - 1)], .W, w' + 1, w', rt2, rfl, ?_, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => ?_⟩
      · rw [List.append_assoc]; rfl
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · rw [hbl_pfx, show w' - (w' + 1) = 0 by omega, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
      · rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
        rcases hpfx with rfl | rfl <;> (dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at *; omega)

private lemma validD_pfx_pushOD (c : ℕ) {xs : List (TokR × ℕ)} (hc : 1 ≤ c) (hv : validD xs = true) :
    validD ([(.O, 0), (.Z, 0)] ++ pushOD c xs) = true := by
  have hvO := validD_pushOD c hv
  cases c with
  | zero => omega
  | succ c' =>
      cases xs with
      | nil => exact hvO
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | O =>
              have hp : pushOD (c' + 1) ((.O, d) :: rest) = (.O, d + c' + 1) :: rest := rfl
              rw [hp]; rw [hp] at hvO; exact hvO
          | W =>
              have hp : pushOD (c' + 1) ((.W, d) :: rest) = (.O, c') :: (.W, d) :: rest := rfl
              rw [hp]; rw [hp] at hvO; exact hvO
          | Z =>
              cases d with
              | zero =>
                  have hp : pushOD (c' + 1) ((.Z, 0) :: rest) = (.O, c') :: (.Z, 0) :: rest := rfl
                  rw [hp]; rw [hp] at hvO; exact hvO
              | succ d' =>
                  cases d' with
                  | succ d'' =>
                      have hp : pushOD (c' + 1) ((.Z, d'' + 2) :: rest) = (.O, c') :: (.Z, d'' + 2) :: rest := rfl
                      rw [hp]; rw [hp] at hvO; exact hvO
                  | zero =>
                      cases rest with
                      | nil => exact hvO
                      | cons g rt2 =>
                          rcases g with ⟨tg, dg⟩
                          cases tg with
                          | Z =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.Z, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.Z, dg) :: rt2 := rfl
                              rw [hp]; rw [hp] at hvO; exact hvO
                          | W =>
                              have hp : pushOD (c' + 1) ((.Z, 1) :: (.W, dg) :: rt2) =
                                  (.O, c') :: (.Z, 1) :: (.W, dg) :: rt2 := rfl
                              rw [hp]; rw [hp] at hvO; exact hvO
                          | O =>
                              cases dg with
                              | zero =>
                                  have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 0) :: rt2) =
                                      (.O, c') :: (.Z, 1) :: (.O, 0) :: rt2 := rfl
                                  rw [hp]; rw [hp] at hvO; exact hvO
                              | succ dg' =>
                                  cases dg' with
                                  | zero =>
                                      have hp : pushOD (c' + 1) ((.Z, 1) :: (.O, 1) :: rt2) =
                                          (.O, c') :: (.Z, 1) :: (.O, 1) :: rt2 := rfl
                                      rw [hp]; rw [hp] at hvO; exact hvO
                                  | succ d₁ =>
                                      cases d₁ with
                                      | zero =>
                                          cases c' with
                                          | zero =>
                                              have hp : pushOD 1 ((.Z, 1) :: (.O, 2) :: rt2) = pushWD1 rt2 := rfl
                                              obtain ⟨dw, rw_, hW⟩ := pushWD1_headW rt2
                                              rw [hp, hW]; rw [hp, hW] at hvO; exact hvO
                                          | succ c'' =>
                                              have hp : pushOD (c'' + 2) ((.Z, 1) :: (.O, 2) :: rt2) =
                                                  (.O, c'') :: pushWD1 rt2 := rfl
                                              rw [hp]; rw [hp] at hvO; exact hvO
                                      | succ d₁' =>
                                          cases c' with
                                          | zero =>
                                              have hp : pushOD 1 ((.Z, 1) :: (.O, d₁' + 3) :: rt2) =
                                                  pushWD1 ((.O, d₁') :: rt2) := rfl
                                              obtain ⟨dw, rw_, hW⟩ := pushWD1_headW ((.O, d₁') :: rt2)
                                              rw [hp, hW]; rw [hp, hW] at hvO; exact hvO
                                          | succ c'' =>
                                              have hp : pushOD (c'' + 2) ((.Z, 1) :: (.O, d₁' + 3) :: rt2) =
                                                  (.O, c'') :: pushWD1 ((.O, d₁') :: rt2) := rfl
                                              rw [hp]; rw [hp] at hvO; exact hvO

private lemma huD_DO_DZ0_DO_ge2 (a : ℕ) {rt3 : List (TokR × ℕ)}
    (hv : validD ((.O, a + 2) :: rt3) = true) :
    HalfUpdate specR ((.O, 0) :: (.Z, 0) :: (.O, a + 2) :: rt3)
      (pushZD 1 (pushOD (a + 1) rt3)) 4 1 true ∧
      pushOD (a + 1) rt3 = (.O, a) :: rt3 := by
  have hno := validD_DO_DZ_no_Z1Oge2 hv
  have hv3 := validD_tail hv
  have hp : pushOD (a + 1) rt3 = (.O, a) :: rt3 := by
    cases rt3 with
    | nil => rfl
    | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t with
        | O => nomatch hv
        | W => rfl
        | Z =>
            cases d with
            | zero => rfl
            | succ d' =>
                cases d' with
                | succ _ => rfl
                | zero =>
                    cases rest with
                    | nil => nomatch hv3
                    | cons g rt2 =>
                        rcases g with ⟨tg, dg⟩
                        cases tg with
                        | Z => rfl
                        | W => rfl
                        | O =>
                            cases dg with
                            | zero => rfl
                            | succ dg' => cases dg' with | zero => rfl | succ d₁ => exact absurd rfl (hno d₁ rt2)
  refine ⟨?_, hp⟩
  rw [hp]
  refine Or.inr ⟨[(.O, 0), (.Z, 0)], [(.Z, 0)], .O, a + 2, a, rt3, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
  · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma validD_pushZD1_pushOD (c : ℕ) {xs : List (TokR × ℕ)} (_hc : 1 ≤ c) (hv : validD xs = true) :
    validD (pushZD 1 (pushOD c xs)) = true :=
  validD_pushZD 1 (validD_pushOD c hv)

private lemma huD_DO0_DZ0_DO0_DW (w : ℕ) {rt4 : List (TokR × ℕ)}
    (hvW : validD ((.W, w) :: rt4) = true) :
    ∃ wr p, HalfUpdate specR ((.O, 0) :: (.Z, 0) :: (.O, 0) :: (.W, w) :: rt4)
      (pushZD 3 (pushOD 3 (decWD w rt4))) 9 wr p ∧
      wr ≤ 12 ∧
      (p = true → guardedStackBitLen specR (pushZD 3 (pushOD 3 (decWD w rt4))) + 3 =
        guardedStackBitLen specR ((.O, 0) :: (.Z, 0) :: (.O, 0) :: (.W, w) :: rt4)) := by
  have hv4 := validD_tail hvW
  have hno := validD_DW_no_Z1Oge2 hvW
  cases w with
  | zero =>
      obtain ⟨d_o, rt_o, ho⟩ := pushOD_ge2_headO 3 (by omega) rt4
      have hzd : pushZD 3 (pushOD 3 (decWD 0 rt4)) = [(.Z, 2)] ++ pushOD 3 rt4 := by
        change pushZD 3 (pushOD 3 rt4) = _
        rw [ho]; rfl
      rw [hzd]
      have hu := hu_prepend specR [(.O, 0), (.Z, 0), (.O, 0), (.W, 0)]
        (hu_prepend_out specR [(.Z, 2)] (huD_pushOD_no_Z1Oge2 3 (by omega) hv4 hno))
      have hbl : guardedStackBitLen specR [(.O, 0), (.Z, 0), (.O, 0), (.W, 0)] = 9 := rfl
      have hbl2 : guardedStackBitLen specR [(.Z, 2)] = 3 := rfl
      rw [hbl, hbl2] at hu
      exact ⟨6, false, hu, by omega, fun h => by nomatch h⟩
  | succ w' =>
      have hres : pushZD 3 (pushOD 3 (decWD (w' + 1) rt4)) =
          (.Z, 2) :: (.O, 2) :: (.W, w') :: rt4 := rfl
      rw [hres]
      refine ⟨6, decide (1 ≤ w'),
        Or.inr ⟨[(.O, 0), (.Z, 0), (.O, 0)], [(.Z, 2), (.O, 2)], .W, w' + 1, w', rt4, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, fun _ => ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · rw [show w' - (w' + 1) = 0 by omega]; rfl
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma huND_pushND50_pushND1 (d₀ : ℕ) (isB0 : Bool) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (if isB0 then pushND50 (d₀ + 1) xs else pushND50 d₀ (pushND1 5 xs)) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 6 * d₀ + 11 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL
        (if isB0 then pushND50 (d₀ + 1) xs else pushND50 d₀ (pushND1 5 xs))) := by
  cases isB0 with
  | true => exact ⟨0, 6 * (d₀ + 1), false, huND_pushND50 (d₀ + 1) xs, by omega, by omega, fun h => by nomatch h⟩
  | false =>
      have ⟨rd, wr, p, hhu, hrd, hwr, hp⟩ := huND_pushND1 5 xs
      cases d₀ with
      | zero =>
          exact ⟨rd, wr, p, hhu, hrd, by omega, fun h => by
            rcases hp h with h0 | hlt
            · nomatch h0
            · exact hlt⟩
      | succ d₀' =>
          have hno : pushND50 (d₀' + 1) (pushND1 5 xs) = (.L50, d₀') :: pushND1 5 xs := by
            cases xs with
            | nil => rfl
            | cons f rest =>
                rcases f with ⟨t, d⟩
                cases t with
                | L1 =>
                    have hne3 : Nat.beq (d + 4 + 1) 3 = false :=
                      Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
                    dsimp only [pushND1]
                    rw [hne3, if_neg Bool.false_ne_true]; rfl
                | L10 =>
                    have hne3 : Nat.beq 4 3 = false := rfl
                    dsimp only [pushND1]
                    rw [hne3, if_neg Bool.false_ne_true]; rfl
                | L50 => rfl
          rw [if_neg Bool.false_ne_true, hno]
          have hfull := hu_prepend_out specL [(.L50, d₀')] hhu
          have hbl : guardedStackBitLen specL [(.L50, d₀')] = 6 * (d₀' + 1) := by
            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          rw [hbl] at hfull
          refine ⟨rd, 6 * (d₀' + 1) + wr, p, hfull, hrd, by omega, fun _ => ?_⟩
          rw [← hno, blND_pushND50, blND_pushND1]; omega

private lemma huND_mA0_ND10_empty (d₀ : ℕ) {ls : List (TokL × ℕ)}
    (hv : validND ((.L10, d₀) :: ls) = true) :
    let ls_rem := decND10 d₀ ls
    ∃ rd wr p, HalfUpdate specL ((.L10, d₀) :: ls) (pushND_111 false (pushND1 1 ls_rem)) rd wr p ∧
      rd ≤ 8 ∧ wr ≤ 11 ∧
      (p = true → 1 + guardedStackBitLen specL ((.L10, d₀) :: ls) <
        guardedStackBitLen specL (pushND_111 false (pushND1 1 ls_rem))) := by
  intro ls_rem
  have hlt : 1 + guardedStackBitLen specL ((.L10, d₀) :: ls) <
      guardedStackBitLen specL (pushND_111 false (pushND1 1 ls_rem)) := by
    rw [blND_pushND_111, if_neg Bool.false_ne_true, blND_pushND1]
    cases d₀ with
    | zero =>
        dsimp only [ls_rem, decND10]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [blND_10]; omega
    | succ d' =>
        dsimp only [ls_rem, decND10]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blND_10]; omega
  cases d₀ with
  | zero =>
      dsimp only [ls_rem, decND10] at hlt ⊢
      cases ls with
      | nil => nomatch hv
      | cons g rt =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | L10 => nomatch hv
          | L1 =>
              have heq_ln : pushND1 3 (pushND1 1 ((.L1, dg) :: rt)) = pushND1 4 ((.L1, dg) :: rt) := by
                cases dg with
                | zero =>
                    cases rt with
                    | nil => rfl
                    | cons h2 _ => rcases h2 with ⟨th2, _⟩; cases th2 <;> rfl
                | succ dg' =>
                    cases dg' with
                    | zero =>
                        cases rt with
                        | nil => rfl
                        | cons h2 _ => rcases h2 with ⟨th2, _⟩; cases th2 <;> rfl
                    | succ dg'' =>
                        cases dg'' with
                        | zero =>
                            cases rt with
                            | nil => rfl
                            | cons h2 rt_sub =>
                                rcases h2 with ⟨th2, dg2⟩
                                cases th2 with
                                | L1 => rfl
                                | L50 => rfl
                                | L10 =>
                                    cases dg2 with
                                    | succ _ => rfl
                                    | zero =>
                                        cases rt_sub with
                                        | nil => nomatch hv
                                        | cons h3 _ =>
                                            rcases h3 with ⟨th3, _⟩
                                            cases th3 with
                                            | L10 => nomatch hv
                                            | L1 => rfl
                                            | L50 => rfl
                        | succ _ => rfl
              have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huND_pushND1 4 ((.L1, dg) :: rt)
              have hfull := hu_prepend specL [(.L10, 0)] hhu
              have hbl : guardedStackBitLen specL [(.L10, 0)] = 2 := rfl
              rw [hbl] at hfull
              refine ⟨2 + rd, wr, p, ?_, by omega, by omega, fun _ => hlt⟩
              simpa [pushND_111, heq_ln] using hfull
          | L50 =>
              have hpush1 : pushND1 1 ((.L50, dg) :: rt) = (.L1, 4) :: pushND10_1 (decND50 dg rt) := rfl
              have hpush4 : pushND1 3 (pushND1 1 ((.L50, dg) :: rt)) = (.L1, 7) :: pushND10_1 (decND50 dg rt) := by
                rw [hpush1]; rfl
              rw [pushND_111, if_neg Bool.false_ne_true, hpush4]
              cases dg with
              | zero =>
                  have hu := hu_prepend specL [(.L10, 0), (.L50, 0)]
                    (hu_prepend_out specL [(.L1, 7)] (huND_pushND10_1 rt))
                  have hbl : guardedStackBitLen specL [(.L10, 0), (.L50, 0)] = 8 := rfl
                  have hbl2 : guardedStackBitLen specL [(.L1, 7)] = 8 := rfl
                  rw [hbl, hbl2] at hu
                  exact ⟨8, 10, false, by simpa [decND50] using hu, by omega, by omega, fun h => by nomatch h⟩
              | succ dg' =>
                  refine ⟨8, 10, decide (2 ≤ dg' + 1),
                    Or.inr ⟨[(.L10, 0)], [(.L1, 7), (.L10, 0)], .L50, dg' + 1, dg', rt, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                    by omega, by omega, fun _ => by simpa [pushND_111, hpush4] using hlt⟩
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  | succ d' =>
      dsimp only [ls_rem, decND10] at hlt ⊢
      cases d' with
      | zero =>
          have hln : pushND_111 false (pushND1 1 ((.L10, 0) :: ls)) = pushND50 1 ls := rfl
          have hfull := hu_prepend specL [(.L10, 1)] (huND_pushND50 1 ls)
          have hbl : guardedStackBitLen specL [(.L10, 1)] = 4 := rfl
          rw [hbl] at hfull
          exact ⟨4, 6, false, by simpa [hln] using hfull, by omega, by omega, fun h => by nomatch h⟩
      | succ d'' =>
          have hln : pushND_111 false (pushND1 1 ((.L10, d'' + 1) :: ls)) = (.L50, 0) :: (.L10, d'') :: ls := rfl
          change ∃ rd wr p, HalfUpdate specL ((.L10, d'' + 2) :: ls) _ rd wr p ∧ _
          rw [hln]
          refine ⟨4, 6, true,
            Or.inr ⟨[], [(.L50, 0)], .L10, d'' + 2, d'', ls, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun _ => by simpa [hln] using hlt⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma evalStackCfg_main_eq (isB0 : Bool) (nd : List (TokL × ℕ)) (d : List (TokR × ℕ)) :
    evalStackCfg ⟨if isB0 then .mB0 else .mB1, nd, d⟩ =
      (((if isB0 then (0 : Fin 2) >> encGuardedHalf specL nd else encGuardedHalf specL nd)) {{1}}> encGuardedHalf specR d) := by
  cases isB0 <;> rfl

private lemma evalStackCfg_alt_eq (isA0 : Bool) (nd : List (TokL × ℕ)) (d : List (TokR × ℕ)) :
    evalStackCfg ⟨if isA0 then .mC0 else .mC1, nd, d⟩ =
      (((if isA0 then (0 : Fin 2) >> encGuardedHalf specL nd else encGuardedHalf specL nd)) <{{2}} encGuardedHalf specR d) := by
  cases isA0 <;> rfl

private lemma modeHasZeroND_mM (b : Bool) : modeHasZeroND (if b then .mB0 else .mB1) = b := by
  cases b <;> rfl
private lemma modeHasZeroND_mA (b : Bool) : modeHasZeroND (if b then .mC0 else .mC1) = b := by
  cases b <;> rfl
private lemma modeHasZeroD_mM (b : Bool) : modeHasZeroD (if b then .mB0 else .mB1) = false := by
  cases b <;> rfl
private lemma modeHasZeroD_mA (b : Bool) : modeHasZeroD (if b then .mC0 else .mC1) = false := by
  cases b <;> rfl
private lemma modeIsRight_mM (b : Bool) : modeIsRight (if b then .mB0 else .mB1) = true := by
  cases b <;> rfl
private lemma modeIsRight_mA (b : Bool) : modeIsRight (if b then .mC0 else .mC1) = false := by
  cases b <;> rfl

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

private lemma step_sound_aux (nd : List (TokL × ℕ)) (d : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hne : nd ≠ []) (hvND : validND nd = true) (hvD : validD d = true)
    (hs : stepStack ⟨.mD, nd, d⟩ = some s') :
    StepSoundProp ⟨.mD, nd, d⟩ s' := by
  dsimp only [StepSoundProp]
  dsimp only [stepStack] at hs; cases Option.some.inj hs
  have hv2 : evalOneSidedValid guardSpec ⟨.mB0, nd, d⟩ = true :=
    (evalValid_iff _).mpr ⟨notNilND_eq_true hne, hvND, hvD⟩
  refine finish_step_ND_D .mD .mB0 nd nd d d 2 hv2 ?_ (fun h _ => by nomatch h) (fun _ _ => by simp only [evalStackCfg]; rw [← ListBlank.cons_head_tail (encGuardedHalf specL nd), encND_head_one hne]; exact (tm_aux_to_main ((encGuardedHalf specL nd).tail) (encGuardedHalf specR d)).2)
    (by simp only [evalStackCfg]; rw [← ListBlank.cons_head_tail (encGuardedHalf specL nd), encND_head_one hne]; exact (tm_aux_to_main ((encGuardedHalf specL nd).tail) (encGuardedHalf specR d)).1)
  · refine jblu_ND_D .mD .mB0 nd nd d d 2 hne hne (by omega) 0 0 0 0 false false
      (hu_id specL nd) (hu_id specR d) (by omega) (by omega)
      (fun _ => ⟨rfl, rfl, by decide⟩) (fun h => by nomatch h) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
      (fun hm => by nomatch hm) (fun hf => by nomatch hf) (fun hf => by nomatch hf)

private lemma step_sound_main (isB0 : Bool) (nd : List (TokL × ℕ)) (d : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hne : nd ≠ []) (hvND : validND nd = true) (hvD : validD d = true)
    (hs : stepMain isB0 nd d = some s') :
    StepSoundProp ⟨if isB0 then .mB0 else .mB1, nd, d⟩ s' := by
  dsimp only [StepSoundProp]
  set mM : StackMode := if isB0 then .mB0 else .mB1
  set mA : StackMode := if isB0 then .mC0 else .mC1
  have hmR_M : modeIsRight mM = true := modeIsRight_mM isB0
  have hmR_A : modeIsRight mA = false := modeIsRight_mA isB0
  have hzc_M : modeHasZeroND mM = isB0 := modeHasZeroND_mM isB0
  have hzc_A : modeHasZeroND mA = isB0 := modeHasZeroND_mA isB0
  have hzd_M : modeHasZeroD mM = false := modeHasZeroD_mM isB0
  have hzd_A : modeHasZeroD mA = false := modeHasZeroD_mA isB0
  set L_in := (if isB0 then (0 : Fin 2) >> encGuardedHalf specL nd else encGuardedHalf specL nd)
  have hL_in_eq : (if isB0 then (0 : Fin 2) >> encGuardedHalf specL nd else encGuardedHalf specL nd) = L_in := rfl
  cases d with
  | nil =>
      dsimp only [stepMain] at hs; cases Option.some.inj hs
      have hv2 : evalOneSidedValid guardSpec ⟨mA, nd, [(.O, 0)]⟩ = true :=
        (evalValid_iff _).mpr ⟨notNilND_eq_true hne, hvND, rfl⟩
      have htm := tm_main_0 L_in default
      refine finish_step_ND_D mM mA nd nd [] [(.O, 0)] 1 hv2 ?_
        (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq, encD_nil]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
        (by dsimp only [mM, mA]; simp only [evalStackCfg_main_eq, evalStackCfg_alt_eq, hL_in_eq, encD_nil, encD_cons_O]; exact htm.1)
      · refine jblu_ND_D mM mA nd nd [] [(.O, 0)] 1 hne hne (by omega) 0 0 0 1 false false
          (hu_id specL nd) (Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
          (by omega) (by omega)
          (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by rw [hzd_A] at h; nomatch h)
          (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
          (fun hm => by rw [hmR_M, hmR_A] at hm; nomatch hm)
          (fun hf => by nomatch hf) (fun hf => by nomatch hf)
  | cons fD rt =>
      rcases fD with ⟨tD, d₀⟩
      cases tD with
      | Z =>
          dsimp only [stepMain] at hs; cases Option.some.inj hs
          have hv2 : evalOneSidedValid guardSpec ⟨mA, nd, pushOD 1 (decZD d₀ rt)⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne, hvND, validD_pushOD 1 (validD_decZD hvD)⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_DZ_pushOD1 d₀ hvD
          have htm := tm_main_0 L_in (encGuardedHalf specR (decZD d₀ rt))
          refine finish_step_ND_D mM mA nd nd ((.Z, d₀) :: rt) (pushOD 1 (decZD d₀ rt)) 1 hv2 ?_
            (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_Z_dec d₀ rt]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
            (by dsimp only [mM, mA]; simp only [evalStackCfg_main_eq, evalStackCfg_alt_eq, hL_in_eq]; rw [encD_cons_Z_dec d₀ rt, encD_pushOD]; exact htm.1)
          · refine jblu_ND_D mM mA nd nd ((.Z, d₀) :: rt) (pushOD 1 (decZD d₀ rt)) 1 hne hne (by omega)
              0 0 rdD wrD false pD (hu_id specL nd) huD (by omega) (by omega)
              (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by rw [hzd_A] at h; nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
              (fun hm => by rw [hmR_M, hmR_A] at hm; nomatch hm)
              (fun hf => by nomatch hf)
              (fun hp => Or.inr ⟨hmR_M, hmR_A, by rw [hzc_M, hzc_A, hpD hp]⟩)
      | W =>
          dsimp only [stepMain] at hs; cases Option.some.inj hs
          have hv_rt : validD rt = true := validD_tail hvD
          have ⟨hne1, hv1⟩ : (if isB0 then pushND50 (d₀ + 1) nd else pushND50 d₀ (pushND1 5 nd)) ≠ [] ∧
              validND (if isB0 then pushND50 (d₀ + 1) nd else pushND50 d₀ (pushND1 5 nd)) = true := by
            cases isB0 with
            | true => have ⟨hv5, hne5⟩ := validND_pushND50 (d₀ + 1) hvND hne; exact ⟨hne5, hv5⟩
            | false => have ⟨hv5, hne5⟩ := validND_pushND50 d₀ (validND_pushND1 5 hvND) (pushND1_ne_nil 5 (by omega) nd); exact ⟨hne5, hv5⟩
          have hv2 : evalOneSidedValid guardSpec
              ⟨.mB0, if isB0 then pushND50 (d₀ + 1) nd else pushND50 d₀ (pushND1 5 nd), rt⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, hv_rt⟩
          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, hpND⟩ := huND_pushND50_pushND1 d₀ isB0 nd
          have hbl_grow : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd ≤
              (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL
                (if isB0 then pushND50 (d₀ + 1) nd else pushND50 d₀ (pushND1 5 nd)) := by
            rw [hzc_M]; change (if isB0 then 1 else 0) + guardedStackBitLen specL nd ≤ 1 + _
            cases isB0 with
            | true => simp only [ite_true]; rw [blND_pushND50]; omega
            | false => simp only [Bool.false_eq_true, ite_false]; rw [blND_pushND50, blND_pushND1]; omega
          refine finish_step_ND_D mM .mB0 nd _ ((.W, d₀) :: rt) rt (8 * (d₀ + 1)) hv2 ?_
            (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
          · refine jblu_ND_D mM .mB0 nd _ ((.W, d₀) :: rt) rt (8 * (d₀ + 1)) hne hne1 (by omega)
              rdND wrND (6 * (d₀ + 1)) 0 pND false huND
              (by simpa [blD_W] using hu_pop_head specR (.W, d₀) rt)
              (by omega) (by omega)
              (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
              (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
              (fun _ => by rw [hmR_M]; exact ⟨Or.inr hbl_grow, rfl⟩)
              (fun hp => Or.inl (by
                rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; have := hpND hp
                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega))
              (fun hf => by nomatch hf)
          · have hsw := sweep_main_W (d₀ + 1) L_in (encGuardedHalf specR rt)
            dsimp only [mM]
            rw [evalStackCfg_main_eq]
            simp only [evalStackCfg, hL_in_eq]
            rw [encD_cons_W]
            cases isB0 with
            | true =>
                dsimp only [L_in] at hsw ⊢
                simp only [ite_true] at hsw ⊢
                rw [encND_pushND50]
                rw [lb_011111_shift] at hsw
                exact hsw
            | false =>
                dsimp only [L_in] at hsw ⊢
                simp only [Bool.false_eq_true, ite_false] at hsw ⊢
                rw [encND_pushND50, encND_pushND1]
                rw [show (([1] : List (Fin 2)) ^ 5) +> encGuardedHalf specL nd =
                  (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL nd from rfl]
                rw [lb_011111_split] at hsw
                exact hsw
      | O =>
          match d₀ with
          | 0 =>
              cases rt with
              | nil =>
                  dsimp only [stepMain] at hs; cases Option.some.inj hs
                  have ⟨hv1, hne1⟩ := validND_pushND_111 isB0 hvND hne
                  have hv2 : evalOneSidedValid guardSpec ⟨.mB1, pushND_111 isB0 nd, []⟩ = true :=
                    (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, rfl⟩
                  have ⟨rdND, wrND, pND, huND, hrdND, hwrND, hpND⟩ := huND_pushND_111 isB0 nd
                  have hbl_grow : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd ≤
                      (if modeHasZeroND .mB1 then 1 else 0) + guardedStackBitLen specL (pushND_111 isB0 nd) := by
                    rw [hzc_M, blND_pushND_111]; rw [show (if modeHasZeroND .mB1 then 1 else 0) = 0 from rfl]
                    cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                  refine finish_step_ND_D mM .mB1 nd _ [(.O, 0)] [] 3 hv2 ?_
                    (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
                  · refine jblu_ND_D mM .mB1 nd _ [(.O, 0)] [] 3 hne hne1 (by omega)
                      rdND wrND 1 0 pND false huND (by simpa [blD_O] using hu_pop_head specR (.O, 0) [])
                      (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                      (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                      (fun _ => by rw [hmR_M]; exact ⟨Or.inr hbl_grow, rfl⟩)
                      (fun hp => Or.inl (by rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 0 + _; rw [blND_pushND_111]; cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega))
                      (fun hf => by nomatch hf)
                  · dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq, encD_cons_O, encD_nil, encND_pushND_111]
                    exact tm_main_1_nil L_in
              | cons f1 rt2 =>
                  rcases f1 with ⟨t1, z⟩
                  cases t1 with
                  | O => nomatch hvD
                  | W =>
                      dsimp only [stepMain] at hs; cases Option.some.inj hs
                      have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                      have hvW : validD ((.W, z) :: rt2) = true := validD_tail hvD
                      have hv2 : evalOneSidedValid guardSpec ⟨.mC0, pushND_011 isB0 0 nd, pushOD 4 (decWD z rt2)⟩ = true :=
                        (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pushOD 4 (validD_decWD hvW)⟩
                      have ⟨rdND, wrND, pND, huND, hrdND, hwrND, hpND⟩ := huND_pushND_011 isB0 0 nd
                      have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_DO_DW_pushOD 0 4 z (by omega) (by omega) hvW [] (Or.inl rfl)
                      have hbl_pfx : guardedStackBitLen specR ([] : List (TokR × ℕ)) = 0 := rfl
                      rw [hbl_pfx] at hwrD
                      have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                          (if modeHasZeroND .mC0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                        rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                        cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                      have htm := tm_main_1100 L_in ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD z rt2))
                      refine finish_step_ND_D mM .mC0 nd _ ((.O, 0) :: (.W, z) :: rt2) (pushOD 4 (decWD z rt2)) 4 hv2 ?_
                        (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_cons_W_dec z rt2]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                        (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_cons_W_dec z rt2, encND_pushND_011, encD_pushOD]; exact htm.1)
                      · refine jblu_ND_D mM .mC0 nd _ _ _ 4 hne hne1 (by omega) rdND wrND rdD wrD pND pD huND huD
                          (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                          (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                          (fun _ => Or.inl hblND_lt)
                          (fun hp => Or.inr ⟨hmR_M, rfl, by
                            have ⟨hbd, _⟩ := hpD hp; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hbd ⊢
                            rw [hzc_M, blND_pushND_011, show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
                  | Z =>
                      match z with
                      | 0 =>
                          have hvZ0 : validD ((.Z, 0) :: rt2) = true := validD_tail hvD
                          cases rt2 with
                          | nil => nomatch hvZ0
                          | cons f2 rt3 =>
                              rcases f2 with ⟨t2, a⟩
                              cases t2 with
                              | Z => nomatch hvZ0
                              | W => dsimp only [stepMain] at hs; nomatch hs
                              | O =>
                                  match a with
                                  | 0 =>
                                      cases rt3 with
                                      | nil => dsimp only [stepMain] at hs; nomatch hs
                                      | cons f3 rt4 =>
                                          rcases f3 with ⟨t3, w⟩
                                          cases t3 with
                                          | O => nomatch validD_tail hvZ0
                                          | Z => dsimp only [stepMain] at hs; nomatch hs
                                          | W =>
                                              dsimp only [stepMain] at hs; cases Option.some.inj hs
                                              have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                                              have hvW : validD ((.W, w) :: rt4) = true := validD_tail (validD_tail hvZ0)
                                              have hv2 : evalOneSidedValid guardSpec
                                                  ⟨.mC0, pushND_011 isB0 0 nd, pushZD 3 (pushOD 3 (decWD w rt4))⟩ = true :=
                                                (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pushZD 3 (validD_pushOD 3 (validD_decWD hvW))⟩
                                              have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 0 nd
                                              have ⟨wrD, pD, huD, hwrD, hpD⟩ := huD_DO0_DZ0_DO0_DW w hvW
                                              have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                                                  (if modeHasZeroND .mC0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                                                rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                                                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                                              have htm := tm_main_1011 L_in ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD w rt4))
                                              refine finish_step_ND_D mM .mC0 nd _ _ _ 4 hv2 ?_
                                                (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, encD_cons_O, encD_cons_W_dec w rt4]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                                                (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, encD_cons_O, encD_cons_W_dec w rt4, encND_pushND_011, encD_pushZD, encD_pushOD]; exact htm.1)
                                              · refine jblu_ND_D mM .mC0 nd _ _ _ 4 hne hne1 (by omega) rdND wrND 9 wrD pND pD huND huD
                                                  (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                                                  (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                                                  (fun _ => Or.inl hblND_lt)
                                                  (fun hp => Or.inr ⟨hmR_M, rfl, by
                                                    have hbd := hpD hp
                                                    rw [hzc_M, blND_pushND_011]; rw [show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl]
                                                    cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
                                  | 1 =>
                                      dsimp only [stepMain] at hs; cases Option.some.inj hs
                                      have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                                      have hv3 : validD rt3 = true := validD_tail (validD_tail hvZ0)
                                      have hv2 : evalOneSidedValid guardSpec ⟨.mC0, pushND_011 isB0 0 nd, pushZD 1 rt3⟩ = true :=
                                        (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pushZD 1 hv3⟩
                                      have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 0 nd
                                      have ⟨wrD, huD, hwrD⟩ := huD_pushZD 1 rt3
                                      have huDf := hu_prepend specR [(.O, 0), (.Z, 0), (.O, 1)] huD
                                      have hblP : guardedStackBitLen specR [(.O, 0), (.Z, 0), (.O, 1)] = 4 := rfl
                                      rw [hblP] at huDf
                                      have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                                          (if modeHasZeroND .mC0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                                        rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                                        cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                                      have htm := tm_main_1011 L_in (encGuardedHalf specR rt3)
                                      refine finish_step_ND_D mM .mC0 nd _ _ _ 4 hv2 ?_
                                        (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, encD_cons_O]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                                        (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, encD_cons_O, encND_pushND_011, encD_pushZD]; exact htm.1)
                                      · refine jblu_ND_D mM .mC0 nd _ _ _ 4 hne hne1 (by omega) rdND wrND (4 + 0) wrD pND false huND huDf
                                          (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                                          (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                                          (fun _ => Or.inl hblND_lt) (fun hf => by nomatch hf)
                                  | a' + 2 =>
                                      dsimp only [stepMain] at hs; cases Option.some.inj hs
                                      have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                                      have hvO : validD ((.O, a' + 2) :: rt3) = true := validD_tail hvZ0
                                      have hv3 : validD rt3 = true := validD_tail hvO
                                      have hv2 : evalOneSidedValid guardSpec
                                          ⟨.mC0, pushND_011 isB0 0 nd, pushZD 1 (pushOD (a' + 1) rt3)⟩ = true :=
                                        (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pushZD1_pushOD (a' + 1) (by omega) hv3⟩
                                      have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 0 nd
                                      have ⟨huD, hp_eq⟩ := huD_DO_DZ0_DO_ge2 a' hvO
                                      have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                                          (if modeHasZeroND .mC0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                                        rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                                        cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                                      have htm := tm_main_1011 L_in ((([1] : List (Fin 2)) ^ (a' + 1)) +> encGuardedHalf specR rt3)
                                      refine finish_step_ND_D mM .mC0 nd _ _ _ 4 hv2 ?_
                                        (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, encD_cons_O]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                                        (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, encD_cons_O, encND_pushND_011, encD_pushZD, encD_pushOD]; exact htm.1)
                                      · refine jblu_ND_D mM .mC0 nd _ _ _ 4 hne hne1 (by omega) rdND wrND 4 1 pND true huND huD
                                          (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                                          (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                                          (fun _ => Or.inl hblND_lt)
                                          (fun _ => Or.inr ⟨hmR_M, rfl, by
                                            have hbl3 : guardedStackBitLen specR (pushZD 1 (pushOD (a' + 1) rt3)) + 3 =
                                                guardedStackBitLen specR ((.O, 0) :: (.Z, 0) :: (.O, a' + 2) :: rt3) := by
                                              rw [hp_eq]
                                              change guardedFrameBitLen specR (.Z, 0) +
                                                  (guardedFrameBitLen specR (.O, a') + guardedStackBitLen specR rt3) + 3 =
                                                guardedFrameBitLen specR (.O, 0) +
                                                  (guardedFrameBitLen specR (.Z, 0) +
                                                    (guardedFrameBitLen specR (.O, a' + 2) + guardedStackBitLen specR rt3))
                                              simp only [blD_O, blD_Z]; omega
                                            rw [hzc_M, blND_pushND_011, show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl]
                                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
                      | 1 =>
                          dsimp only [stepMain] at hs; cases Option.some.inj hs
                          have ⟨hv1, hne1⟩ := validND_pushND_111 isB0 hvND hne
                          have hv2 : evalOneSidedValid guardSpec ⟨.mB1, pushND_111 isB0 nd, rt2⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_tail (validD_tail hvD)⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_111 isB0 nd
                          have hbl_grow : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd ≤
                              (if modeHasZeroND .mB1 then 1 else 0) + guardedStackBitLen specL (pushND_111 isB0 nd) := by
                            rw [hzc_M, blND_pushND_111]; rw [show (if modeHasZeroND .mB1 then 1 else 0) = 0 from rfl]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          refine finish_step_ND_D mM .mB1 nd _ ((.O, 0) :: (.Z, 1) :: rt2) rt2 3 hv2 ?_
                            (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
                          · refine jblu_ND_D mM .mB1 nd _ _ rt2 3 hne hne1 (by omega) rdND wrND 3 0 pND false huND
                              (Or.inl ⟨[(.O, 0), (.Z, 1)], [], rt2, rfl, rfl, rfl, rfl, rfl⟩)
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                              (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => by rw [hmR_M]; exact ⟨Or.inr hbl_grow, rfl⟩)
                              (fun _ => Or.inl (by rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 0 + _; rw [blND_pushND_111]; cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega))
                              (fun hf => by nomatch hf)
                          · dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq, encD_cons_O, encD_cons_Z, encND_pushND_111]
                            exact tm_main_100 L_in (encGuardedHalf specR rt2)
                      | 2 =>
                          dsimp only [stepMain] at hs; cases Option.some.inj hs
                          have ⟨hv1, hne1⟩ := validND_pushND_111 isB0 hvND hne
                          have hv2 : evalOneSidedValid guardSpec ⟨.mC1, pushND_111 isB0 nd, pushOD 1 rt2⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pushOD 1 (validD_tail (validD_tail hvD))⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_111 isB0 nd
                          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushOD 1 rt2
                          have huDf := hu_prepend specR [(.O, 0), (.Z, 2)] huD
                          have hblP : guardedStackBitLen specR [(.O, 0), (.Z, 2)] = 4 := rfl
                          rw [hblP] at huDf
                          have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                              (if modeHasZeroND .mC1 then 1 else 0) + guardedStackBitLen specL (pushND_111 isB0 nd) := by
                            rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 0 + _; rw [blND_pushND_111]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          have htm := tm_main_1000 L_in (encGuardedHalf specR rt2)
                          refine finish_step_ND_D mM .mC1 nd _ _ _ 4 hv2 ?_
                            (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_cons_Z]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                            (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, encND_pushND_111, encD_pushOD]; exact htm.1)
                          · refine jblu_ND_D mM .mC1 nd _ _ _ 4 hne hne1 (by omega) rdND wrND (4 + rdD) wrD pND pD huND huDf
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                              (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                              (fun _ => Or.inl hblND_lt)
                              (fun _ => Or.inr ⟨hmR_M, rfl, by
                                rw [hzc_M, blND_pushND_111, blD_pushOD]; rw [show (if modeHasZeroND .mC1 then 1 else 0) = 0 from rfl]
                                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_O, blD_Z]
                                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
                      | z' + 3 =>
                          dsimp only [stepMain] at hs; cases Option.some.inj hs
                          have ⟨hv1, hne1⟩ := validND_pushND_111 isB0 hvND hne
                          have hv2 : evalOneSidedValid guardSpec
                              ⟨.mC1, pushND_111 isB0 nd, pushOD 1 ((.Z, z') :: rt2)⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pushOD 1 (validD_DZ_head_any (z' + 3) z' (validD_tail hvD))⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_111 isB0 nd
                          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD1_DZ_peel 0 3 z' (by omega) rt2
                          have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                              (if modeHasZeroND .mC1 then 1 else 0) + guardedStackBitLen specL (pushND_111 isB0 nd) := by
                            rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 0 + _; rw [blND_pushND_111]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          have hpowZ : (([0] : List (Fin 2)) ^ (z' + 4)) +> encGuardedHalf specR rt2 =
                              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (z' + 1)) +> encGuardedHalf specR rt2) := by
                            rw [show z' + 4 = 3 + (z' + 1) by omega, list_pow_add, append_assoc_lb]; rfl
                          have htm := tm_main_1000 L_in ((([0] : List (Fin 2)) ^ (z' + 1)) +> encGuardedHalf specR rt2)
                          refine finish_step_ND_D mM .mC1 nd _ _ _ 4 hv2 ?_
                            (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, hpowZ]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                            (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, hpowZ, encND_pushND_111, encD_pushOD, encD_cons_Z]; exact htm.1)
                          · refine jblu_ND_D mM .mC1 nd _ _ _ 4 hne hne1 (by omega) rdND wrND rdD wrD pND pD huND huD
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                              (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                              (fun _ => Or.inl hblND_lt)
                              (fun hp => Or.inr ⟨hmR_M, rfl, by
                                have hbd := hpD hp
                                rw [hzc_M, blND_pushND_111]; rw [show (if modeHasZeroND .mC1 then 1 else 0) = 0 from rfl]
                                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
          | 1 =>
              cases rt with
              | nil =>
                  dsimp only [stepMain] at hs; cases Option.some.inj hs
                  have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                  have hv2 : evalOneSidedValid guardSpec ⟨.mB0, pushND_011 isB0 0 nd, []⟩ = true :=
                    (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, rfl⟩
                  have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 0 nd
                  have hbl_grow : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd ≤
                      (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                    rw [hzc_M, blND_pushND_011]; rw [show (if modeHasZeroND .mB0 then 1 else 0) = 1 from rfl]
                    cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                  refine finish_step_ND_D mM .mB0 nd _ [(.O, 1)] [] 3 hv2 ?_ (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
                  · refine jblu_ND_D mM .mB0 nd _ [(.O, 1)] [] 3 hne hne1 (by omega) rdND wrND 2 0 pND false huND
                      (by simpa [blD_O] using hu_pop_head specR (.O, 1) [])
                      (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                      (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => by rw [hmR_M]; exact ⟨Or.inr hbl_grow, rfl⟩)
                      (fun _ => Or.inl (by rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]; cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega))
                      (fun hf => by nomatch hf)
                  · dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq, encD_cons_O, encD_nil, encND_pushND_011]
                    exact tm_main_11_nil L_in
              | cons f1 rt2 =>
                  rcases f1 with ⟨t1, z⟩
                  cases t1 with
                  | O => nomatch hvD
                  | W =>
                      dsimp only [stepMain] at hs; cases Option.some.inj hs
                      have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                      have hvW : validD ((.W, z) :: rt2) = true := validD_tail hvD
                      have hv2 : evalOneSidedValid guardSpec
                          ⟨.mC0, pushND_011 isB0 0 nd, [(.O, 0), (.Z, 0)] ++ pushOD 3 (decWD z rt2)⟩ = true :=
                        (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pfx_pushOD 3 (by omega) (validD_decWD hvW)⟩
                      have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 0 nd
                      have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_DO_DW_pushOD 1 3 z (by omega) (by omega) hvW
                        [(.O, 0), (.Z, 0)] (Or.inr rfl)
                      have hbl_pfx : guardedStackBitLen specR [(.O, 0), (.Z, 0)] = 2 := rfl
                      rw [hbl_pfx] at hwrD
                      have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                          (if modeHasZeroND .mC0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                        rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                        cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                      have htm := tm_main_11100 L_in ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD z rt2))
                      refine finish_step_ND_D mM .mC0 nd _ ((.O, 1) :: (.W, z) :: rt2) _ 6 hv2 ?_
                        (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_cons_W_dec z rt2]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                        (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq, List.cons_append, List.nil_append]; rw [encD_cons_O, encD_cons_W_dec z rt2, encND_pushND_011, encD_cons_O, encD_cons_Z, encD_pushOD]; exact htm.1)
                      · refine jblu_ND_D mM .mC0 nd _ _ _ 6 hne hne1 (by omega) rdND wrND rdD wrD pND pD huND huD
                          (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                          (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                          (fun _ => Or.inl hblND_lt)
                          (fun hp => Or.inr ⟨hmR_M, rfl, by
                            have ⟨hbd, _⟩ := hpD hp; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hbd ⊢
                            rw [hzc_M, blND_pushND_011, show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
                  | Z =>
                      match z with
                      | 0 =>
                          dsimp only [stepMain] at hs; cases Option.some.inj hs
                          have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                          have hv2 : evalOneSidedValid guardSpec ⟨.mB0, pushND_011 isB0 0 nd, rt2⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_tail (validD_tail hvD)⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 0 nd
                          have hbl_grow : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd ≤
                              (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                            rw [hzc_M, blND_pushND_011]; rw [show (if modeHasZeroND .mB0 then 1 else 0) = 1 from rfl]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          refine finish_step_ND_D mM .mB0 nd _ ((.O, 1) :: (.Z, 0) :: rt2) rt2 3 hv2 ?_ (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
                          · refine jblu_ND_D mM .mB0 nd _ _ rt2 3 hne hne1 (by omega) rdND wrND 3 0 pND false huND
                              (Or.inl ⟨[(.O, 1), (.Z, 0)], [], rt2, rfl, rfl, rfl, rfl, rfl⟩)
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                              (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => by rw [hmR_M]; exact ⟨Or.inr hbl_grow, rfl⟩)
                              (fun _ => Or.inl (by rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]; cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega))
                              (fun hf => by nomatch hf)
                          · dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq, encD_cons_O, encD_cons_Z, encND_pushND_011]
                            exact tm_main_110_r L_in (encGuardedHalf specR rt2)
                      | 1 =>
                          dsimp only [stepMain] at hs; cases Option.some.inj hs
                          have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                          have hv2 : evalOneSidedValid guardSpec ⟨.mB0, pushND_011 isB0 0 nd, (.Z, 0) :: rt2⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_DZ_head_any 1 0 (validD_tail hvD)⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 0 nd
                          have hbl_grow : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd ≤
                              (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                            rw [hzc_M, blND_pushND_011]; rw [show (if modeHasZeroND .mB0 then 1 else 0) = 1 from rfl]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          refine finish_step_ND_D mM .mB0 nd _ _ _ 3 hv2 ?_ (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
                          · refine jblu_ND_D mM .mB0 nd _ _ _ 3 hne hne1 (by omega) rdND wrND 3 0 pND false huND
                              (Or.inr ⟨[(.O, 1)], [], .Z, 1, 0, rt2, rfl, rfl, by decide, rfl, rfl, rfl⟩)
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                              (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => by rw [hmR_M]; exact ⟨Or.inr hbl_grow, rfl⟩)
                              (fun _ => Or.inl (by rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]; cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega))
                              (fun hf => by nomatch hf)
                          · dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq, encD_cons_O, encD_cons_Z, encND_pushND_011]
                            exact tm_main_110_r L_in ((0 : Fin 2) >> encGuardedHalf specR rt2)
                      | z' + 2 =>
                          dsimp only [stepMain] at hs; cases Option.some.inj hs
                          have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 0 hvND hne
                          have hv2 : evalOneSidedValid guardSpec
                              ⟨.mC0, pushND_011 isB0 0 nd, pushOD 1 ((.Z, z') :: rt2)⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pushOD 1 (validD_DZ_head_any (z' + 2) z' (validD_tail hvD))⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 0 nd
                          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD1_DZ_peel 1 2 z' (by omega) rt2
                          have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                              (if modeHasZeroND .mC0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 0 nd) := by
                            rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          have hpowZ : (([0] : List (Fin 2)) ^ (z' + 3)) +> encGuardedHalf specR rt2 =
                              (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (z' + 1)) +> encGuardedHalf specR rt2) := by
                            rw [show z' + 3 = 2 + (z' + 1) by omega, list_pow_add, append_assoc_lb]; rfl
                          have htm := tm_main_1100 L_in ((([0] : List (Fin 2)) ^ (z' + 1)) +> encGuardedHalf specR rt2)
                          refine finish_step_ND_D mM .mC0 nd _ _ _ 4 hv2 ?_
                            (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, hpowZ]; exact htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                            (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_cons_Z, hpowZ, encND_pushND_011, encD_pushOD, encD_cons_Z]; exact htm.1)
                          · refine jblu_ND_D mM .mC0 nd _ _ _ 4 hne hne1 (by omega) rdND wrND rdD wrD pND pD huND huD
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                              (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                              (fun _ => Or.inl hblND_lt)
                              (fun hp => Or.inr ⟨hmR_M, rfl, by
                                have hbd := hpD hp
                                rw [hzc_M, blND_pushND_011]; rw [show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl]
                                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
          | d₀' + 2 =>
              cases rt with
              | cons f1 rt2 =>
                  rcases f1 with ⟨t1, w⟩
                  cases t1 with
                  | O => nomatch hvD
                  | W =>
                      obtain ⟨q, r, hq, hr, hpd⟩ := divMod3_spec (d₀' + 1)
                      have hvW : validD ((.W, w) :: rt2) = true := validD_tail hvD
                      cases r with
                      | zero =>
                          dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                          have hq1 : 1 ≤ q := by omega
                          have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 q hvND hne
                          have hv2 : evalOneSidedValid guardSpec
                              ⟨.mC0, pushND_011 isB0 q nd, [(.O, 0), (.Z, 0)] ++ pushOD 3 (decWD w rt2)⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pfx_pushOD 3 (by omega) (validD_decWD hvW)⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 q nd
                          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_DO_DW_pushOD (d₀' + 2) 3 w (by omega) (by omega) hvW
                            [(.O, 0), (.Z, 0)] (Or.inr rfl)
                          have hbl_pfx : guardedStackBitLen specR [(.O, 0), (.Z, 0)] = 2 := rfl
                          rw [hbl_pfx] at hwrD
                          have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                              (if modeHasZeroND .mC0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 q nd) := by
                            rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          have hsplit : (([1] : List (Fin 2)) ^ (d₀' + 3)) +> encGuardedHalf specR ((.W, w) :: rt2) =
                              (([1, 1, 1] : List (Fin 2)) ^ q) +>
                                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                  encGuardedHalf specR (decWD w rt2)) := by
                            rw [encD_cons_W_dec w rt2, show d₀' + 3 = 3 * q + 2 by omega, pow_1_split3]
                            rfl
                          have hsw := sweep_main_111 q L_in ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD w rt2))
                          have htm := tm_main_11100 ((([0, 1, 1] : List (Fin 2)) ^ q) +> L_in) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD w rt2))
                          refine finish_step_ND_D mM .mC0 nd _ _ _ (5 * q + 6) hv2 ?_
                            (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, hsplit]; exact gsDir_add (by omega) hsw htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                            (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq, List.cons_append, List.nil_append]; rw [encD_cons_O, hsplit, encND_pushND_011, encD_cons_O, encD_cons_Z, encD_pushOD]; exact mstep_add hsw htm.1)
                          · refine jblu_ND_D mM .mC0 nd _ _ _ (5 * q + 6) hne hne1 (by omega) rdND wrND rdD wrD pND pD huND huD
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                              (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                              (fun _ => Or.inl hblND_lt)
                              (fun hp => Or.inr ⟨hmR_M, rfl, by
                                have ⟨hbd, _⟩ := hpD hp; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hbd ⊢
                                rw [hzc_M, blND_pushND_011, show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl]
                                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
                      | succ r₁ =>
                          cases r₁ with
                          | zero =>
                              dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                              have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 q hvND hne
                              have ⟨hv5, hne5⟩ := validND_pushND50 (w + 1) hv1 hne1
                              have hv2 : evalOneSidedValid guardSpec
                                  ⟨.mB0, pushND50 (w + 1) (pushND_011 isB0 q nd), rt2⟩ = true :=
                                (evalValid_iff _).mpr ⟨notNilND_eq_true hne5, hv5, validD_tail hvW⟩
                              have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND50_pushND_011 isB0 q w nd
                              have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                                  (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL (pushND50 (w + 1) (pushND_011 isB0 q nd)) := by
                                rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _
                                rw [blND_pushND50, blND_pushND_011]
                                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                              have hsplit : (([1] : List (Fin 2)) ^ (d₀' + 3)) +> encGuardedHalf specR ((.W, w) :: rt2) =
                                  (([1, 1, 1] : List (Fin 2)) ^ (q + 1)) +>
                                    ((([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (w + 1)) +> encGuardedHalf specR rt2) := by
                                rw [encD_cons_W, show d₀' + 3 = 3 * (q + 1) + 0 by omega, pow_1_split3]; rfl
                              have hsw1 := sweep_main_111 (q + 1) L_in ((([1, 0, 0, 1, 1, 1] : List (Fin 2)) ^ (w + 1)) +> encGuardedHalf specR rt2)
                              have hsw2 := sweep_main_W (w + 1) ((([0, 1, 1] : List (Fin 2)) ^ (q + 1)) +> L_in) (encGuardedHalf specR rt2)
                              refine finish_step_ND_D mM .mB0 nd _ _ rt2 (5 * q + 13 + 8 * w) hv2 ?_ (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
                              · refine jblu_ND_D mM .mB0 nd _ _ rt2 (5 * q + 13 + 8 * w) hne hne5 (by omega)
                                  rdND wrND (d₀' + 3 + 6 * (w + 1)) 0 pND false huND
                                  (Or.inl ⟨[(.O, d₀' + 2), (.W, w)], [], rt2, rfl, rfl,
                                    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, rfl, rfl⟩)
                                  (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                                  (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => by rw [hmR_M]; exact ⟨Or.inr (Nat.le_of_lt hblND_lt), rfl⟩)
                                  (fun _ => Or.inl hblND_lt) (fun hf => by nomatch hf)
                              · have hcomp := mstep_add hsw1 hsw2
                                rw [show 5 * (q + 1) + 8 * (w + 1) = 5 * q + 13 + 8 * w by omega] at hcomp
                                dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]
                                rw [encD_cons_O, hsplit, encND_pushND50, encND_pushND_011]
                                simpa only [L_in, lb_main_011_eq, lb_011111_shift] using hcomp
                          | succ r₂ =>
                              cases r₂ with
                              | zero =>
                                  dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                                  have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 (q + 1) hvND hne
                                  have hv2 : evalOneSidedValid guardSpec
                                      ⟨.mC0, pushND_011 isB0 (q + 1) nd, pushOD 4 (decWD w rt2)⟩ = true :=
                                    (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_pushOD 4 (validD_decWD hvW)⟩
                                  have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 (q + 1) nd
                                  have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_DO_DW_pushOD (d₀' + 2) 4 w (by omega) (by omega) hvW [] (Or.inl rfl)
                                  have hbl_pfx : guardedStackBitLen specR ([] : List (TokR × ℕ)) = 0 := rfl
                                  rw [hbl_pfx] at hwrD
                                  have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                                      (if modeHasZeroND .mC0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 (q + 1) nd) := by
                                    rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                                    cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                                  have hsplit : (([1] : List (Fin 2)) ^ (d₀' + 3)) +> encGuardedHalf specR ((.W, w) :: rt2) =
                                      (([1, 1, 1] : List (Fin 2)) ^ (q + 1)) +>
                                        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                          encGuardedHalf specR (decWD w rt2)) := by
                                    rw [encD_cons_W_dec w rt2, show d₀' + 3 = 3 * (q + 1) + 1 by omega, pow_1_split3]
                                    rfl
                                  have hsw := sweep_main_111 (q + 1) L_in ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD w rt2))
                                  have htm := tm_main_1100 ((([0, 1, 1] : List (Fin 2)) ^ (q + 1)) +> L_in) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD w rt2))
                                  refine finish_step_ND_D mM .mC0 nd _ _ _ (5 * q + 9) hv2 ?_
                                    (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, hsplit, show 5 * q + 9 = 5 * (q + 1) + 4 by omega]; exact gsDir_add (by omega) hsw htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                                    (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, hsplit, encND_pushND_011, encD_pushOD, show 5 * q + 9 = 5 * (q + 1) + 4 by omega]; exact mstep_add hsw htm.1)
                                  · refine jblu_ND_D mM .mC0 nd _ _ _ (5 * q + 9) hne hne1 (by omega) rdND wrND rdD wrD pND pD huND huD
                                      (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                                      (fun ⟨⟨_, hnl⟩, _⟩ => hnl (by omega)) (fun hm => by rw [hmR_M] at hm; nomatch hm)
                                      (fun _ => Or.inl hblND_lt)
                                      (fun hp => Or.inr ⟨hmR_M, rfl, by
                                        have ⟨hbd, _⟩ := hpD hp; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hbd ⊢
                                        rw [hzc_M, blND_pushND_011, show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl]
                                        cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega⟩)
                              | succ _ => omega
                  | Z =>
                      obtain ⟨q, r, hq, hr, hpd⟩ := divMod3_spec d₀'
                      have hvR : validD ((.Z, w) :: rt2) = true := validD_tail hvD
                      cases r with
                      | zero =>
                          dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                          have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 q hvND hne
                          have hv2 : evalOneSidedValid guardSpec ⟨.mB0, pushND_011 isB0 q nd, (.Z, w) :: rt2⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, hvR⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 q nd
                          have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                              (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 q nd) := by
                            rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          refine finish_step_ND_D mM .mB0 nd _ ((.O, d₀' + 2) :: (.Z, w) :: rt2) ((.Z, w) :: rt2) (5 * (q + 1)) hv2 ?_
                            (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
                          · refine jblu_ND_D mM .mB0 nd _ _ _ (5 * (q + 1)) hne hne1 (by omega) rdND wrND (d₀' + 3) 0 pND false huND
                              (by simpa [blD_O] using hu_pop_head specR (.O, d₀' + 2) ((.Z, w) :: rt2))
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                              (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => by rw [hmR_M]; exact ⟨Or.inr (Nat.le_of_lt hblND_lt), rfl⟩)
                              (fun _ => Or.inl hblND_lt) (fun hf => by nomatch hf)
                          · have hsw := sweep_main_111 (q + 1) L_in (encGuardedHalf specR ((.Z, w) :: rt2))
                            have hnil : ([] : List (Fin 2)) +> encGuardedHalf specR ((.Z, w) :: rt2) =
                                encGuardedHalf specR ((.Z, w) :: rt2) := rfl
                            dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]
                            rw [encD_cons_O, show d₀' + 3 = 3 * (q + 1) + 0 by omega, pow_1_split3, list_pow_zero, hnil, encND_pushND_011]
                            simpa only [L_in, lb_main_011_eq] using hsw
                      | succ r₁ =>
                          cases r₁ with
                          | zero =>
                              dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                              have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 q hvND hne
                              have hv2 : evalOneSidedValid guardSpec
                                  ⟨.mD, pushND_011 isB0 q nd, (.O, 0) :: (.Z, w) :: rt2⟩ = true :=
                                (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_DO_head_any (d₀' + 2) 0 hvD⟩
                              have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 q nd
                              have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                                  (if modeHasZeroND .mD then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 q nd) := by
                                rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 0 + _; rw [blND_pushND_011]
                                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                              have hsplit : (([1] : List (Fin 2)) ^ (d₀' + 3)) +> encGuardedHalf specR ((.Z, w) :: rt2) =
                                  (([1, 1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.Z, w) :: rt2)) := by
                                rw [show d₀' + 3 = 3 * q + 4 by omega, pow_1_split3]; rfl
                              have hsw := sweep_main_111 q L_in ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.Z, w) :: rt2))
                              have htm := tm_main_1111_toD ((([0, 1, 1] : List (Fin 2)) ^ q) +> L_in) (encGuardedHalf specR ((.Z, w) :: rt2))
                              refine finish_step_ND_D mM .mD nd _ _ _ (5 * q + 3) hv2 ?_
                                (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, hsplit]; exact gsDir_add (by omega) hsw htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                                (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, hsplit, encND_pushND_011, encD_cons_O]; exact mstep_add hsw htm.1)
                              · refine jblu_ND_D mM .mD nd _ _ _ (5 * q + 3) hne hne1 (by omega) rdND wrND (d₀' + 3) 1 pND false huND
                                  (Or.inl ⟨[(.O, d₀' + 2)], [(.O, 0)], (.Z, w) :: rt2, rfl, rfl,
                                    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, rfl, rfl⟩)
                                  (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h)
                                  (fun _ => ⟨rfl, by rw [hmR_M]; decide⟩) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                  (fun hm => by rw [hmR_M] at hm; exact absurd hm (by decide))
                                  (fun _ => Or.inl hblND_lt) (fun hf => by nomatch hf)
                          | succ r₂ =>
                              cases r₂ with
                              | zero =>
                                  dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                                  have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 q hvND hne
                                  have hv2 : evalOneSidedValid guardSpec
                                      ⟨.mD, pushND_011 isB0 q nd, (.O, 1) :: (.Z, w) :: rt2⟩ = true :=
                                    (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, validD_DO_head_any (d₀' + 2) 1 hvD⟩
                                  have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 q nd
                                  have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                                      (if modeHasZeroND .mD then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 q nd) := by
                                    rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 0 + _; rw [blND_pushND_011]
                                    cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                                  have hsplit : (([1] : List (Fin 2)) ^ (d₀' + 3)) +> encGuardedHalf specR ((.Z, w) :: rt2) =
                                      (([1, 1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.Z, w) :: rt2)) := by
                                    rw [show d₀' + 3 = 3 * q + 5 by omega, pow_1_split3]; rfl
                                  have hsw := sweep_main_111 q L_in ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.Z, w) :: rt2))
                                  have htm := tm_main_1111_toD ((([0, 1, 1] : List (Fin 2)) ^ q) +> L_in) ((1 : Fin 2) >> encGuardedHalf specR ((.Z, w) :: rt2))
                                  refine finish_step_ND_D mM .mD nd _ _ _ (5 * q + 3) hv2 ?_
                                    (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, hsplit]; exact gsDir_add (by omega) hsw htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                                    (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, hsplit, encND_pushND_011, encD_cons_O]; exact mstep_add hsw htm.1)
                                  · refine jblu_ND_D mM .mD nd _ _ _ (5 * q + 3) hne hne1 (by omega) rdND wrND (d₀' + 3) 2 pND false huND
                                      (Or.inl ⟨[(.O, d₀' + 2)], [(.O, 1)], (.Z, w) :: rt2, rfl, rfl,
                                        by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, rfl, rfl⟩)
                                      (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h)
                                      (fun _ => ⟨rfl, by rw [hmR_M]; decide⟩) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                      (fun hm => by rw [hmR_M] at hm; exact absurd hm (by decide))
                                      (fun _ => Or.inl hblND_lt) (fun hf => by nomatch hf)
                              | succ _ => omega
              | nil =>
                  obtain ⟨q, r, hq, hr, hpd⟩ := divMod3_spec d₀'
                  cases r with
                  | zero =>
                      dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                      have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 q hvND hne
                      have hv2 : evalOneSidedValid guardSpec ⟨.mB0, pushND_011 isB0 q nd, []⟩ = true :=
                        (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, rfl⟩
                      have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 q nd
                      have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                          (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 q nd) := by
                        rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 1 + _; rw [blND_pushND_011]
                        cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                      refine finish_step_ND_D mM .mB0 nd _ [(.O, d₀' + 2)] [] (5 * (q + 1)) hv2 ?_ (fun _ h => by nomatch h) (fun h _ => by rw [hmR_M] at h; nomatch h) ?_
                      · refine jblu_ND_D mM .mB0 nd _ _ [] (5 * (q + 1)) hne hne1 (by omega) rdND wrND (d₀' + 3) 0 pND false huND
                          (by simpa [blD_O] using hu_pop_head specR (.O, d₀' + 2) [])
                          (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h) (fun h => by nomatch h)
                          (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => by rw [hmR_M]; exact ⟨Or.inr (Nat.le_of_lt hblND_lt), rfl⟩)
                          (fun _ => Or.inl hblND_lt) (fun hf => by nomatch hf)
                      · have hsw := sweep_main_111 (q + 1) L_in default
                        have hnil : ([] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = default := rfl
                        dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]
                        rw [encD_cons_O, encD_nil, show d₀' + 3 = 3 * (q + 1) + 0 by omega, pow_1_split3, list_pow_zero, hnil, encND_pushND_011]
                        simpa only [L_in, lb_main_011_eq] using hsw
                  | succ r₁ =>
                      cases r₁ with
                      | zero =>
                          dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                          have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 q hvND hne
                          have hv2 : evalOneSidedValid guardSpec ⟨.mD, pushND_011 isB0 q nd, [(.O, 0)]⟩ = true :=
                            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, rfl⟩
                          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 q nd
                          have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                              (if modeHasZeroND .mD then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 q nd) := by
                            rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 0 + _; rw [blND_pushND_011]
                            cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                          have hsplit : (([1] : List (Fin 2)) ^ (d₀' + 3)) +> (default : ListBlank (Fin 2)) =
                              (([1, 1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) := by
                            rw [show d₀' + 3 = 3 * q + 4 by omega, pow_1_split3]; rfl
                          have hsw := sweep_main_111 q L_in ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))
                          have htm := tm_main_1111_toD ((([0, 1, 1] : List (Fin 2)) ^ q) +> L_in) (default : ListBlank (Fin 2))
                          refine finish_step_ND_D mM .mD nd _ [(.O, d₀' + 2)] [(.O, 0)] (5 * q + 3) hv2 ?_
                            (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_nil, hsplit]; exact gsDir_add (by omega) hsw htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                            (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_nil, hsplit, encND_pushND_011, encD_cons_O, encD_nil]; exact mstep_add hsw htm.1)
                          · refine jblu_ND_D mM .mD nd _ _ _ (5 * q + 3) hne hne1 (by omega) rdND wrND (d₀' + 3) 1 pND false huND
                              (Or.inl ⟨[(.O, d₀' + 2)], [(.O, 0)], [], rfl, rfl,
                                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, rfl, rfl⟩)
                              (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h)
                              (fun _ => ⟨rfl, by rw [hmR_M]; decide⟩) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                              (fun hm => by rw [hmR_M] at hm; exact absurd hm (by decide))
                              (fun _ => Or.inl hblND_lt) (fun hf => by nomatch hf)
                      | succ r₂ =>
                          cases r₂ with
                          | zero =>
                              dsimp only [stepMain] at hs; rw [hq] at hs; dsimp only at hs; cases Option.some.inj hs
                              have ⟨hv1, hne1⟩ := validND_pushND_011 isB0 q hvND hne
                              have hv2 : evalOneSidedValid guardSpec ⟨.mD, pushND_011 isB0 q nd, [(.O, 1)]⟩ = true :=
                                (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, hv1, rfl⟩
                              have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND_011 isB0 q nd
                              have hblND_lt : (if modeHasZeroND mM then 1 else 0) + guardedStackBitLen specL nd <
                                  (if modeHasZeroND .mD then 1 else 0) + guardedStackBitLen specL (pushND_011 isB0 q nd) := by
                                rw [hzc_M]; change (if isB0 then 1 else 0) + _ < 0 + _; rw [blND_pushND_011]
                                cases isB0 with | true => simp only [ite_true] at *; omega | false => simp only [Bool.false_eq_true, ite_false] at *; omega
                              have hsplit : (([1] : List (Fin 2)) ^ (d₀' + 3)) +> (default : ListBlank (Fin 2)) =
                                  (([1, 1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) := by
                                rw [show d₀' + 3 = 3 * q + 5 by omega, pow_1_split3]; rfl
                              have hsw := sweep_main_111 q L_in ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))
                              have htm := tm_main_1111_toD ((([0, 1, 1] : List (Fin 2)) ^ q) +> L_in) ((1 : Fin 2) >> (default : ListBlank (Fin 2)))
                              refine finish_step_ND_D mM .mD nd _ [(.O, d₀' + 2)] [(.O, 1)] (5 * q + 3) hv2 ?_
                                (fun _ _ => by dsimp only [mM]; simp only [evalStackCfg_main_eq, hL_in_eq]; rw [encD_cons_O, encD_nil, hsplit]; exact gsDir_add (by omega) hsw htm.2) (fun h _ => by rw [hmR_M] at h; nomatch h)
                                (by dsimp only [mM]; rw [evalStackCfg_main_eq]; simp only [evalStackCfg, hL_in_eq]; rw [encD_cons_O, encD_nil, hsplit, encND_pushND_011, encD_cons_O, encD_nil]; exact mstep_add hsw htm.1)
                              · refine jblu_ND_D mM .mD nd _ _ _ (5 * q + 3) hne hne1 (by omega) rdND wrND (d₀' + 3) 2 pND false huND
                                  (Or.inl ⟨[(.O, d₀' + 2)], [(.O, 1)], [], rfl, rfl,
                                    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, rfl, rfl⟩)
                                  (by omega) (by omega) (fun h => by rw [hzd_M] at h; nomatch h)
                                  (fun _ => ⟨rfl, by rw [hmR_M]; decide⟩) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                  (fun hm => by rw [hmR_M] at hm; exact absurd hm (by decide))
                                  (fun _ => Or.inl hblND_lt) (fun hf => by nomatch hf)
                          | succ _ => omega

private lemma step_sound_alt1 (t : TokL) (d₀ : ℕ) (ls : List (TokL × ℕ)) (d : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvND : validND ((t, d₀) :: ls) = true) (hvD : validD d = true)
    (hs : stepStack ⟨.mC1, (t, d₀) :: ls, d⟩ = some s') :
    StepSoundProp ⟨.mC1, (t, d₀) :: ls, d⟩ s' := by
  dsimp only [StepSoundProp]
  have hne : (t, d₀) :: ls ≠ [] := fun h => by cases h
  cases t with
  | L1 =>
      cases ls with
      | nil =>
          dsimp only [stepStack] at hs; cases Option.some.inj hs
          have hne1 : ([(.L1, 0)] : List (TokL × ℕ)) ≠ [] := fun h => by cases h
          have hv2 : evalOneSidedValid guardSpec ⟨.mB1, [(.L1, 0)], pushOD (d₀ + 2) d⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, rfl, validD_pushOD (d₀ + 2) hvD⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD (d₀ + 2) d
          have hblD_lt : pD = true → guardedStackBitLen specR d < guardedStackBitLen specR (pushOD (d₀ + 2) d) :=
            fun hp => by
              rcases hpD hp with h0 | hlt
              · omega
              · exact hlt
          have hsw := sweep_alt_1 d₀ ((1 : Fin 2) >> (default : ListBlank (Fin 2))) (encGuardedHalf specR d)
          have htm := tm_alt_1_nil ((([1] : List (Fin 2)) ^ d₀) +> encGuardedHalf specR d)
          have hlb : encGuardedHalf specL [(.L1, d₀)] = (([1] : List (Fin 2)) ^ d₀) +> ((1 : Fin 2) >> (default : ListBlank (Fin 2))) := by
            rw [encND_cons_1, encND_nil, lb_pow_1_last]
          have hlb2 : (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d₀) +> encGuardedHalf specR d) =
              (([1] : List (Fin 2)) ^ (d₀ + 2)) +> encGuardedHalf specR d := by
            rw [show d₀ + 2 = 2 + d₀ by omega, list_pow_add, append_assoc_lb]; rfl
          refine finish_step_ND_D .mC1 .mB1 [(.L1, d₀)] [(.L1, 0)] d (pushOD (d₀ + 2) d) (d₀ + 3) hv2 ?_
            (fun h _ => by nomatch h) (fun _ _ => by simp only [evalStackCfg]; rw [hlb]; exact gsDir_add (by omega) hsw htm.2)
            (by simp only [evalStackCfg]; rw [hlb, encND_cons_1, encND_nil, encD_pushOD, ← hlb2]; exact mstep_add hsw htm.1)
          · refine jblu_ND_D .mC1 .mB1 _ _ d _ (d₀ + 3) hne hne1 (by omega) (d₀ + 1) 1 rdD wrD false pD
              (Or.inl ⟨[(.L1, d₀)], [(.L1, 0)], [], rfl, rfl,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl, rfl⟩)
              huD (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => by nomatch hm)
              (fun hf => by nomatch hf) (fun hp => Or.inl (hblD_lt hp))
      | cons g ls2 =>
          rcases g with ⟨tg, e⟩
          cases tg with
          | L1 => nomatch hvND
          | L50 => nomatch hvND
          | L10 =>
              have hve : validND ((.L10, e) :: ls2) = true := validND_tail hvND
              cases e with
              | zero =>
                  dsimp only [stepStack] at hs; cases Option.some.inj hs
                  have hne1 : ls2 ≠ [] := validND_ND10_tail_ne_nil hve
                  have hv2 : evalOneSidedValid guardSpec ⟨.mC0, ls2, pushOD (d₀ + 2) d⟩ = true :=
                    (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, validND_tail hve, validD_pushOD (d₀ + 2) hvD⟩
                  have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD (d₀ + 2) d
                  have hblD_lt : pD = true → guardedStackBitLen specR d < guardedStackBitLen specR (pushOD (d₀ + 2) d) :=
                    fun hp => by
                      rcases hpD hp with h0 | hlt
                      · omega
                      · exact hlt
                  have hsw := sweep_alt_1 (d₀ + 2) ((0 : Fin 2) >> encGuardedHalf specL ls2) (encGuardedHalf specR d)
                  have hlb : encGuardedHalf specL ((.L1, d₀) :: (.L10, 0) :: ls2) =
                      (([1] : List (Fin 2)) ^ (d₀ + 2)) +> ((0 : Fin 2) >> encGuardedHalf specL ls2) := by
                    rw [encND_cons_1, encND_cons_10, show d₀ + 2 = (d₀ + 1) + 1 by omega, list_pow_add [1] (d₀ + 1) 1, append_assoc_lb]
                    rfl
                  refine finish_step_ND_D .mC1 .mC0 _ ls2 d (pushOD (d₀ + 2) d) (d₀ + 2) hv2 ?_
                    (fun h _ => by nomatch h) (fun _ h => by nomatch h) ?_
                  · refine jblu_ND_D .mC1 .mC0 _ ls2 d _ (d₀ + 2) hne hne1 (by omega) (d₀ + 3) 0 rdD wrD false pD
                      (Or.inl ⟨[(.L1, d₀), (.L10, 0)], [], ls2, rfl, rfl,
                        by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl, rfl⟩)
                      huD (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
                      (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by rw [blD_pushOD]; omega), rfl⟩)
                      (fun hf => by nomatch hf) (fun hp => Or.inl (hblD_lt hp))
                  · simp only [evalStackCfg]; rw [hlb, encD_pushOD]; exact hsw
              | succ e' =>
                  dsimp only [stepStack] at hs; cases Option.some.inj hs
                  set ls_rem : List (TokL × ℕ) := decND10 e' ls2
                  have hve' : validND ((.L10, e') :: ls2) = true := by
                    cases ls2 with
                    | nil => nomatch hve
                    | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hve
                  have ⟨hv_rem, hne_rem⟩ := validND_decND10 e' hve'
                  have hne1 : pushND1 1 ls_rem ≠ [] := pushND1_ne_nil 1 (by omega) ls_rem
                  have hv2 : evalOneSidedValid guardSpec
                      ⟨.mB1, pushND1 1 ls_rem, [(.O, 0), (.Z, 0)] ++ pushOD (d₀ + 2) d⟩ = true :=
                    (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, validND_pushND1 1 hv_rem,
                      validD_pfx_pushOD (d₀ + 2) (by omega) hvD⟩
                  have hhuND : ∃ rdND wrND pND, HalfUpdate specL ((.L1, d₀) :: (.L10, e' + 1) :: ls2)
                      (pushND1 1 ls_rem) rdND wrND pND ∧ rdND ≤ d₀ + 11 ∧ wrND ≤ 7 ∧
                      (pND = true → guardedStackBitLen specL (pushND1 1 ls_rem) + (d₀ + 4) =
                        guardedStackBitLen specL ((.L1, d₀) :: (.L10, e' + 1) :: ls2)) := by
                    dsimp only [ls_rem, decND10]
                    cases e' with
                    | zero =>
                        have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huND_pushND1 1 ls2
                        have hfull := hu_prepend specL [(.L1, d₀), (.L10, 1)] hhu
                        have hbl : guardedStackBitLen specL [(.L1, d₀), (.L10, 1)] = d₀ + 5 := by
                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                        rw [hbl] at hfull
                        refine ⟨d₀ + 5 + rd, wr, p, hfull, by omega, by omega, fun _ => ?_⟩
                        change guardedStackBitLen specL (pushND1 1 ls2) + (d₀ + 4) = _
                        rw [blND_pushND1]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                    | succ e'' =>
                        change ∃ rdND wrND pND, HalfUpdate specL ((.L1, d₀) :: (.L10, e'' + 2) :: ls2)
                          (pushND1 1 ((.L10, e'') :: ls2)) rdND wrND pND ∧ _
                        have hres : pushND1 1 ((.L10, e'') :: ls2) = (.L1, 0) :: (.L10, e'') :: ls2 := rfl
                        rw [hres]
                        refine ⟨d₀ + 5, 1, true,
                          Or.inr ⟨[(.L1, d₀)], [(.L1, 0)], .L10, e'' + 2, e'', ls2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                          by omega, by omega, fun _ => ?_⟩
                        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                        · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  obtain ⟨rdND, wrND, pND, huND, hrdND, hwrND, hpND⟩ := hhuND
                  have ⟨rdD, wrD, pD, huD0, hrdD, hwrD, hpD⟩ := huD_pushOD (d₀ + 2) d
                  have huD := hu_prepend_out specR [(.O, 0), (.Z, 0)] huD0
                  have hblP : guardedStackBitLen specR [(.O, 0), (.Z, 0)] = 2 := rfl
                  rw [hblP] at huD
                  have hblD_lt : pD = true → guardedStackBitLen specR d < guardedStackBitLen specR ([(.O, 0), (.Z, 0)] ++ pushOD (d₀ + 2) d) := by
                    intro hp; rw [bitLen_append, hblP]; have : guardedStackBitLen specR d < guardedStackBitLen specR (pushOD (d₀ + 2) d) := by
                      rcases hpD hp with h0 | hlt
                      · omega
                      · exact hlt
                    omega
                  have hsw := sweep_alt_1 (d₀ + 2) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ls_rem) (encGuardedHalf specR d)
                  have htm := tm_alt_0_10_nonempty (encGuardedHalf specL ls_rem) ((([1] : List (Fin 2)) ^ (d₀ + 2)) +> encGuardedHalf specR d)
                  have hlb : encGuardedHalf specL ((.L1, d₀) :: (.L10, e' + 1) :: ls2) =
                      (([1] : List (Fin 2)) ^ (d₀ + 2)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ls_rem) := by
                    have hdec : decND10 (e' + 1) ls2 = (.L10, e') :: ls2 := rfl
                    rw [encND_cons_1, encND_cons_10_dec (e' + 1) ls2, hdec, encND_cons_10_dec e' ls2,
                      show d₀ + 2 = (d₀ + 1) + 1 by omega, list_pow_add [1] (d₀ + 1) 1, append_assoc_lb]
                    rfl
                  refine finish_step_ND_D .mC1 .mB1 _ (pushND1 1 ls_rem) d _ (d₀ + 7) hv2 ?_
                    (fun h _ => by nomatch h) (fun _ _ => by simp only [evalStackCfg]; rw [hlb, show d₀ + 7 = (d₀ + 2) + 5 by omega]; exact gsDir_add (by omega) hsw htm.2)
                    (by simp only [evalStackCfg, List.cons_append, List.nil_append]; rw [hlb, encND_pushND1, encD_cons_O, encD_cons_Z, encD_pushOD, show d₀ + 7 = (d₀ + 2) + 5 by omega]; exact mstep_add hsw htm.1)
                  · refine jblu_ND_D .mC1 .mB1 _ (pushND1 1 ls_rem) d _ (d₀ + 7) hne hne1 (by omega) rdND wrND rdD (2 + wrD) pND pD huND huD
                      (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
                      (fun ⟨_, ⟨hpDt, hnl⟩⟩ => hnl (hblD_lt hpDt)) (fun hm => by nomatch hm)
                      (fun hp => Or.inr ⟨rfl, rfl, by
                        have hbe := hpND hp
                        rw [show (if modeHasZeroND .mC1 then 1 else 0) = 0 from rfl,
                          show (if modeHasZeroND .mB1 then 1 else 0) = 0 from rfl,
                          bitLen_append, hblP, blD_pushOD]; omega⟩)
                      (fun hp => Or.inl (hblD_lt hp))
  | L10 =>
      have hne_ls : ls ≠ [] := validND_ND10_tail_ne_nil hvND
      cases d₀ with
      | zero =>
          dsimp only [stepStack] at hs; cases Option.some.inj hs
          have hv2 : evalOneSidedValid guardSpec ⟨.mC0, ls, pushOD 1 d⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne_ls, validND_tail hvND, validD_pushOD 1 hvD⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD 1 d
          have hblD_lt : pD = true → guardedStackBitLen specR d < guardedStackBitLen specR (pushOD 1 d) :=
            fun hp => by
              rcases hpD hp with h0 | hlt
              · omega
              · exact hlt
          have htm := tm_alt_1_step ((0 : Fin 2) >> encGuardedHalf specL ls) (encGuardedHalf specR d)
          refine finish_step_ND_D .mC1 .mC0 ((.L10, 0) :: ls) ls d (pushOD 1 d) 1 hv2 ?_
            (fun h _ => by nomatch h) (fun _ h => by nomatch h) ?_
          · refine jblu_ND_D .mC1 .mC0 _ ls d _ 1 hne hne_ls (by omega) 2 0 rdD wrD false pD
              (Or.inl ⟨[(.L10, 0)], [], ls, rfl, rfl, rfl, rfl, rfl⟩)
              huD (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by rw [blD_pushOD]; omega), rfl⟩)
              (fun hf => by nomatch hf) (fun hp => Or.inl (hblD_lt hp))
          · simp only [evalStackCfg]; rw [encND_cons_10, encD_pushOD]; exact htm
      | succ d' =>
          dsimp only [stepStack] at hs; cases Option.some.inj hs
          set ls_rem : List (TokL × ℕ) := decND10 d' ls
          have hvd' : validND ((.L10, d') :: ls) = true := by
            cases ls with
            | nil => nomatch hvND
            | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hvND
          have ⟨hv_rem, _⟩ := validND_decND10 d' hvd'
          have hne1 : pushND1 1 ls_rem ≠ [] := pushND1_ne_nil 1 (by omega) ls_rem
          have hv2 : evalOneSidedValid guardSpec
              ⟨.mB1, pushND1 1 ls_rem, [(.O, 0), (.Z, 0)] ++ pushOD 1 d⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne1, validND_pushND1 1 hv_rem, validD_pfx_pushOD 1 (by omega) hvD⟩
          have hhuND : ∃ rdND wrND pND, HalfUpdate specL ((.L10, d' + 1) :: ls) (pushND1 1 ls_rem) rdND wrND pND ∧
              rdND ≤ 10 ∧ wrND ≤ 7 ∧
              (pND = true → guardedStackBitLen specL (pushND1 1 ls_rem) + 3 =
                guardedStackBitLen specL ((.L10, d' + 1) :: ls)) := by
            dsimp only [ls_rem, decND10]
            cases d' with
            | zero =>
                have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huND_pushND1 1 ls
                have hfull := hu_prepend specL [(.L10, 1)] hhu
                have hbl : guardedStackBitLen specL [(.L10, 1)] = 4 := rfl
                rw [hbl] at hfull
                refine ⟨4 + rd, wr, p, hfull, by omega, by omega, fun _ => ?_⟩
                change guardedStackBitLen specL (pushND1 1 ls) + 3 = _
                rw [blND_pushND1]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            | succ d'' =>
                have hres : pushND1 1 ((.L10, d'') :: ls) = (.L1, 0) :: (.L10, d'') :: ls := rfl
                change ∃ rdND wrND pND, HalfUpdate specL ((.L10, d'' + 2) :: ls)
                  (pushND1 1 ((.L10, d'') :: ls)) rdND wrND pND ∧ _
                rw [hres]
                refine ⟨4, 1, true,
                  Or.inr ⟨[], [(.L1, 0)], .L10, d'' + 2, d'', ls, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                  by omega, by omega, fun _ => ?_⟩
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                · exact (decide_eq_true ⟨by omega, by omega⟩).symm
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          obtain ⟨rdND, wrND, pND, huND, hrdND, hwrND, hpND⟩ := hhuND
          have ⟨rdD, wrD, pD, huD0, hrdD, hwrD, hpD⟩ := huD_pushOD 1 d
          have huD := hu_prepend_out specR [(.O, 0), (.Z, 0)] huD0
          have hblP : guardedStackBitLen specR [(.O, 0), (.Z, 0)] = 2 := rfl
          rw [hblP] at huD
          have hblD_lt : pD = true → guardedStackBitLen specR d < guardedStackBitLen specR ([(.O, 0), (.Z, 0)] ++ pushOD 1 d) := by
            intro hp; rw [bitLen_append, hblP]; have : guardedStackBitLen specR d < guardedStackBitLen specR (pushOD 1 d) := by
              rcases hpD hp with h0 | hlt
              · omega
              · exact hlt
            omega
          have h1 := tm_alt_1_step ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ls_rem) (encGuardedHalf specR d)
          have h2 := tm_alt_0_10_nonempty (encGuardedHalf specL ls_rem) ((1 : Fin 2) >> encGuardedHalf specR d)
          have hlb : encGuardedHalf specL ((.L10, d' + 1) :: ls) =
              (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ls_rem := by
            rw [encND_cons_10_dec (d' + 1) ls, decND10, encND_cons_10_dec d' ls]
          refine finish_step_ND_D .mC1 .mB1 _ (pushND1 1 ls_rem) d _ 6 hv2 ?_
            (fun h _ => by nomatch h) (fun _ _ => by simp only [evalStackCfg]; rw [hlb]; exact gsDir_add (by omega) h1 h2.2)
            (by simp only [evalStackCfg, List.cons_append, List.nil_append]; rw [hlb, encND_pushND1, encD_cons_O, encD_cons_Z, encD_pushOD]; exact mstep_add h1 h2.1)
          · refine jblu_ND_D .mC1 .mB1 _ (pushND1 1 ls_rem) d _ 6 hne hne1 (by omega) rdND wrND rdD (2 + wrD) pND pD huND huD
              (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨_, ⟨hpDt, hnl⟩⟩ => hnl (hblD_lt hpDt)) (fun hm => by nomatch hm)
              (fun hp => Or.inr ⟨rfl, rfl, by
                have hbe := hpND hp
                rw [show (if modeHasZeroND .mC1 then 1 else 0) = 0 from rfl,
                  show (if modeHasZeroND .mB1 then 1 else 0) = 0 from rfl,
                  bitLen_append, hblP, blD_pushOD]; omega⟩)
              (fun hp => Or.inl (hblD_lt hp))
  | L50 =>
      have hne_ls : ls ≠ [] := validND_ND50_tail_ne_nil hvND
      have hv_ls : validND ls = true := validND_tail hvND
      obtain ⟨q, rem, hq, hd0⟩ := divMod2_spec d₀
      cases rem with
      | true =>
          dsimp only [stepStack] at hs; rw [hq] at hs; dsimp only at hs; simp only [ite_true] at hs; cases Option.some.inj hs
          simp only [ite_true] at hd0
          have hv2 : evalOneSidedValid guardSpec ⟨.mC1, ls, push50D (q + 1) d⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne_ls, hv_ls, validD_push50D (q + 1) hvD⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_push50D (q + 1) d
          have hblD_lt : pD = true → guardedStackBitLen specR d < guardedStackBitLen specR (push50D (q + 1) d) :=
            fun hp => by
              rcases hpD hp with h0 | hlt
              · omega
              · exact hlt
          have hsw := sweep_alt_50 (q + 1) (encGuardedHalf specL ls) (encGuardedHalf specR d)
          refine finish_step_ND_D .mC1 .mC1 ((.L50, d₀) :: ls) ls d (push50D (q + 1) d) (30 * (q + 1)) hv2 ?_
            (fun h _ => by nomatch h) (fun _ h => by nomatch h) ?_
          · refine jblu_ND_D .mC1 .mC1 _ ls d _ (30 * (q + 1)) hne hne_ls (by omega)
              (6 * (d₀ + 1)) 0 rdD wrD false pD
              (by simpa [blND_50] using hu_pop_head specL (.L50, d₀) ls) huD
              (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by rw [blD_push50D]; omega), rfl⟩)
              (fun hf => by nomatch hf) (fun hp => Or.inl (hblD_lt hp))
          · simp only [evalStackCfg]
            rw [encND_cons_50, show d₀ + 1 = 2 * (q + 1) by omega, encD_push50D]
            exact hsw
      | false =>
          dsimp only [stepStack] at hs; rw [hq] at hs; dsimp only at hs; simp only [Bool.false_eq_true, ite_false] at hs; cases Option.some.inj hs
          simp only [Bool.false_eq_true, ite_false] at hd0
          have hv2 : evalOneSidedValid guardSpec ⟨.mC0, ls, pushOD5_push50D q d⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne_ls, hv_ls, validD_pushOD5_push50D q hvD⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD5_push50D q d
          have hsw := sweep_alt_50 q ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 1) +> encGuardedHalf specL ls) (encGuardedHalf specR d)
          have htm := tm_alt_1pow5 ((0 : Fin 2) >> encGuardedHalf specL ls) ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specR d)
          have hlb : encGuardedHalf specL ((.L50, d₀) :: ls) =
              (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * q)) +> ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 1) +> encGuardedHalf specL ls) := by
            rw [encND_cons_50, show d₀ + 1 = 2 * q + 1 by omega, list_pow_add, append_assoc_lb]
          refine finish_step_ND_D .mC1 .mC0 ((.L50, d₀) :: ls) ls d (pushOD5_push50D q d) (30 * q + 5) hv2 ?_
            (fun h _ => by nomatch h) (fun _ h => by nomatch h) ?_
          · refine jblu_ND_D .mC1 .mC0 _ ls d _ (30 * q + 5) hne hne_ls (by omega)
              (6 * (d₀ + 1)) 0 rdD wrD false pD
              (by simpa [blND_50] using hu_pop_head specL (.L50, d₀) ls) huD
              (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by rw [blD_pushOD5_push50D]; omega), rfl⟩)
              (fun hf => by nomatch hf) (fun hp => Or.inl (hpD hp))
          · simp only [evalStackCfg]
            rw [hlb, encD_pushOD5_push50D]
            exact mstep_add hsw htm

private lemma step_sound_alt0 (t : TokL) (d₀ : ℕ) (ls : List (TokL × ℕ)) (d : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvND : validND ((t, d₀) :: ls) = true) (hvD : validD d = true)
    (hs : stepStack ⟨.mC0, (t, d₀) :: ls, d⟩ = some s') :
    StepSoundProp ⟨.mC0, (t, d₀) :: ls, d⟩ s' := by
  dsimp only [StepSoundProp]
  have hne : (t, d₀) :: ls ≠ [] := fun h => by cases h
  cases t with
  | L1 =>
      cases ls with
      | nil =>
          dsimp only [stepStack] at hs; cases Option.some.inj hs
          have hne1 : ([(.L1, 0)] : List (TokL × ℕ)) ≠ [] := fun h => by cases h
          have hv2 : evalOneSidedValid guardSpec ⟨.mB1, [(.L1, 0)], pushOD 1 (pushZD (d₀ + 1) d)⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, rfl, validD_pushOD 1 (validD_pushZD (d₀ + 1) hvD)⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD1_pushZD (d₀ + 1) (by omega) d
          have hsw := sweep_alt_0 d₀ ((1 : Fin 2) >> (default : ListBlank (Fin 2))) (encGuardedHalf specR d)
          have htm := tm_alt_0_1_nil ((([0] : List (Fin 2)) ^ d₀) +> encGuardedHalf specR d)
          have hlb : encGuardedHalf specL [(.L1, d₀)] = (([1] : List (Fin 2)) ^ d₀) +> ((1 : Fin 2) >> (default : ListBlank (Fin 2))) := by
            rw [encND_cons_1, encND_nil, lb_pow_1_last]
          have hlb2 : (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d₀) +> encGuardedHalf specR d) =
              (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₀ + 1)) +> encGuardedHalf specR d) := by
            rw [show d₀ + 1 = 1 + d₀ by omega, list_pow_add, append_assoc_lb]; rfl
          have hpow1 : (([1] : List (Fin 2)) ^ 1) +> ((([0] : List (Fin 2)) ^ (d₀ + 1)) +> encGuardedHalf specR d) =
              (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₀ + 1)) +> encGuardedHalf specR d) := rfl
          refine finish_step_ND_D .mC0 .mB1 [(.L1, d₀)] [(.L1, 0)] d _ (3 * (d₀ + 1) + 2) hv2 ?_
            (fun h _ => by nomatch h) (fun _ _ => by simp only [evalStackCfg]; rw [hlb, show 3 * (d₀ + 1) + 2 = 3 * d₀ + 5 by omega]; exact gsDir_add (by omega) hsw htm.2)
            (by simp only [evalStackCfg]; rw [hlb, encND_cons_1, encND_nil, encD_pushOD, encD_pushZD, hpow1, ← hlb2, show 3 * (d₀ + 1) + 2 = 3 * d₀ + 5 by omega]; exact mstep_add hsw htm.1)
          · refine jblu_ND_D .mC0 .mB1 _ _ d _ (3 * (d₀ + 1) + 2) hne hne1 (by omega) (d₀ + 1) 1 rdD wrD false pD
              (Or.inl ⟨[(.L1, d₀)], [(.L1, 0)], [], rfl, rfl,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl, rfl⟩)
              huD (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => by nomatch hm)
              (fun hf => by nomatch hf) (fun hp => Or.inl (hpD hp))
      | cons g ls2 =>
          dsimp only [stepStack] at hs; cases Option.some.inj hs
          have hne_ls : g :: ls2 ≠ [] := fun h => by cases h
          have hv2 : evalOneSidedValid guardSpec ⟨.mC0, g :: ls2, pushZD (d₀ + 1) d⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, validND_tail hvND, validD_pushZD (d₀ + 1) hvD⟩
          have ⟨wrD, huD, hwrD⟩ := huD_pushZD (d₀ + 1) d
          have hsw := sweep_alt_0 (d₀ + 1) (encGuardedHalf specL (g :: ls2)) (encGuardedHalf specR d)
          refine finish_step_ND_D .mC0 .mC0 _ (g :: ls2) d (pushZD (d₀ + 1) d) (3 * (d₀ + 1)) hv2 ?_
            (fun h _ => by nomatch h) (fun _ h => by nomatch h) ?_
          · refine jblu_ND_D .mC0 .mC0 _ _ d _ (3 * (d₀ + 1)) hne hne_ls (by omega) (d₀ + 1) 0 0 wrD false false
              (Or.inl ⟨[(.L1, d₀)], [], g :: ls2, rfl, rfl,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl, rfl⟩)
              huD (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (blD_pushZD_le (d₀ + 1) d), rfl⟩)
              (fun hf => by nomatch hf) (fun hf => by nomatch hf)
          · simp only [evalStackCfg]; rw [encND_cons_1, encD_pushZD]; exact hsw
  | L10 =>
      set ls_rem : List (TokL × ℕ) := decND10 d₀ ls
      have ⟨hv_rem, _⟩ := validND_decND10 d₀ hvND
      set ln := pushND1 1 ls_rem
      cases d with
      | nil =>
          dsimp only [stepStack] at hs; cases Option.some.inj hs
          have hv1 : validND (pushND_111 false ln) = true ∧ pushND_111 false ln ≠ [] :=
            validND_pushND_111 false (validND_pushND1 1 hv_rem) (pushND1_ne_nil 1 (by omega) ls_rem)
          have hv2 : evalOneSidedValid guardSpec ⟨.mB1, pushND_111 false ln, []⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hv1.2, hv1.1, rfl⟩
          have ⟨rdND, wrND, pND, huND, hrdND, hwrND, hpND⟩ := huND_mA0_ND10_empty d₀ hvND
          have htm := tm_alt_0_10_empty (encGuardedHalf specL ls_rem)
          have hlb : encGuardedHalf specL ((.L10, d₀) :: ls) =
              (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ls_rem := by
            rw [encND_cons_10_dec d₀ ls]
          refine finish_step_ND_D .mC0 .mB1 _ _ [] [] 8 hv2 ?_
            (fun h _ => by nomatch h) (fun _ _ => by simp only [evalStackCfg]; rw [hlb, encD_nil]; exact htm.2)
            (by simp only [evalStackCfg]; rw [hlb, encD_nil, encND_pushND_111, if_neg Bool.false_ne_true, encND_pushND1]; exact htm.1)
          · refine jblu_ND_D .mC0 .mB1 _ _ [] [] 8 hne hv1.2 (by omega) rdND wrND 0 0 pND false huND (hu_id specR [])
              (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => by nomatch hm)
              (fun hp => Or.inl (by
                have hlt := hpND hp
                rw [show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl,
                  show (if modeHasZeroND .mB1 then 1 else 0) = 0 from rfl]
                cases d₀ <;> (dsimp only [decND10] at hlt ⊢; omega)))
              (fun hf => by nomatch hf)
      | cons fD rtD =>
          dsimp only [stepStack] at hs; cases Option.some.inj hs
          have hne_ln : ln ≠ [] := pushND1_ne_nil 1 (by omega) ls_rem
          have hv2 : evalOneSidedValid guardSpec
              ⟨.mB1, ln, pushOD 1 (pushZD 1 (fD :: rtD))⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne_ln, validND_pushND1 1 hv_rem, validD_pushOD 1 (validD_pushZD 1 hvD)⟩
          have hhuND : ∃ rdND wrND pND, HalfUpdate specL ((.L10, d₀) :: ls) ln rdND wrND pND ∧
              rdND ≤ 8 ∧ wrND ≤ 7 ∧
              (pND = true → guardedStackBitLen specL ln + 1 = guardedStackBitLen specL ((.L10, d₀) :: ls)) := by
            dsimp only [ln, ls_rem, decND10]
            cases d₀ with
            | zero =>
                have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huND_pushND1 1 ls
                have hfull := hu_prepend specL [(.L10, 0)] hhu
                have hbl : guardedStackBitLen specL [(.L10, 0)] = 2 := rfl
                rw [hbl] at hfull
                refine ⟨2 + rd, wr, p, hfull, by omega, by omega, fun _ => ?_⟩
                change guardedStackBitLen specL (pushND1 1 ls) + 1 = _
                rw [blND_pushND1]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
            | succ d' =>
                have hres : pushND1 1 ((.L10, d') :: ls) = (.L1, 0) :: (.L10, d') :: ls := rfl
                change ∃ rdND wrND pND, HalfUpdate specL ((.L10, d' + 1) :: ls) (pushND1 1 ((.L10, d') :: ls)) rdND wrND pND ∧ _
                rw [hres]
                refine ⟨2, 1, decide (1 ≤ d'),
                  Or.inr ⟨[], [(.L1, 0)], .L10, d' + 1, d', ls, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                  by omega, by omega, fun _ => ?_⟩
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, by omega⟩, fun h => by omega⟩
                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          obtain ⟨rdND, wrND, pND, huND, hrdND, hwrND, hpND⟩ := hhuND
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD1_pushZD 1 (by omega) (fD :: rtD)
          have hblD_lt := hpD
          have htm := tm_alt_0_10_nonempty (encGuardedHalf specL ls_rem) (encGuardedHalf specR (fD :: rtD))
          have hlb : encGuardedHalf specL ((.L10, d₀) :: ls) =
              (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ls_rem := by
            rw [encND_cons_10_dec d₀ ls]
          refine finish_step_ND_D .mC0 .mB1 _ ln (fD :: rtD) _ 5 hv2 ?_
            (fun h _ => by nomatch h) (fun _ _ => by simp only [evalStackCfg]; rw [hlb]; exact htm.2)
            (by simp only [evalStackCfg]; rw [hlb, encND_pushND1, encD_pushOD, encD_pushZD]; exact htm.1)
          · refine jblu_ND_D .mC0 .mB1 _ ln (fD :: rtD) _ 5 hne hne_ln (by omega) rdND wrND rdD wrD pND pD huND huD
              (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨_, ⟨hpDt, hnl⟩⟩ => hnl (hblD_lt hpDt)) (fun hm => by nomatch hm)
              (fun hp => Or.inr ⟨rfl, rfl, by
                have hbe := hpND hp
                have hbd : guardedStackBitLen specR (fD :: rtD) + 2 ≤ guardedStackBitLen specR (pushOD 1 (pushZD 1 (fD :: rtD))) := by
                  rw [blD_pushOD]; have := blD_pushZD_le 1 (fD :: rtD)
                  cases fD with | mk t _ => cases t <;> (dsimp only [pushZD] at *; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_Z] at *; omega)
                rw [show (if modeHasZeroND .mC0 then 1 else 0) = 1 from rfl,
                  show (if modeHasZeroND .mB1 then 1 else 0) = 0 from rfl]
                cases d₀ <;> (dsimp only [ln, ls_rem, decND10] at hbe ⊢; omega)⟩)
              (fun hp => Or.inl (hpD hp))
  | L50 =>
      have hne_ls : ls ≠ [] := validND_ND50_tail_ne_nil hvND
      have hv_ls : validND ls = true := validND_tail hvND
      obtain ⟨q, rem, hq, hd0⟩ := divMod2_spec d₀
      set r_mid := pushOD 5 (pushZD 2 d)
      have hv_mid : validD r_mid = true := validD_pushOD 5 (validD_pushZD 2 hvD)
      have henc_mid : encGuardedHalf specR r_mid =
          (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR d := by
        rw [encD_pushOD, encD_pushZD]; rfl
      cases rem with
      | true =>
          dsimp only [stepStack] at hs; rw [hq] at hs; dsimp only at hs; simp only [ite_true] at hs; cases Option.some.inj hs
          simp only [ite_true] at hd0
          have hv2 : evalOneSidedValid guardSpec ⟨.mC0, ls, pushOD5_push50D q r_mid⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne_ls, hv_ls, validD_pushOD5_push50D q hv_mid⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushOD5_r_mid q d
          have h1 := tm_alt_0_50_step ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * q + 1)) +> encGuardedHalf specL ls) (encGuardedHalf specR d)
          rw [← henc_mid] at h1
          have h2 := sweep_alt_50 q ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 1) +> encGuardedHalf specL ls) (encGuardedHalf specR r_mid)
          have hpow2 : (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * q)) +>
              ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 1) +> encGuardedHalf specL ls) =
              (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * q + 1)) +> encGuardedHalf specL ls := by
            rw [← append_assoc_lb, ← list_pow_add]
          rw [hpow2] at h2
          have h3 := tm_alt_1pow5 ((0 : Fin 2) >> encGuardedHalf specL ls) ((([1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specR r_mid)
          have hlb : encGuardedHalf specL ((.L50, d₀) :: ls) =
              (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 1) +>
                ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * q + 1)) +> encGuardedHalf specL ls) := by
            rw [encND_cons_50, show d₀ + 1 = 1 + (2 * q + 1) by omega, list_pow_add, append_assoc_lb]
          refine finish_step_ND_D .mC0 .mC0 ((.L50, d₀) :: ls) ls d (pushOD5_push50D q r_mid) (30 * q + 30) hv2 ?_
            (fun h _ => by nomatch h) (fun _ h => by nomatch h) ?_
          · refine jblu_ND_D .mC0 .mC0 _ ls d _ (30 * q + 30) hne hne_ls (by omega)
              (6 * (d₀ + 1)) 0 rdD wrD false pD
              (by simpa [blND_50] using hu_pop_head specL (.L50, d₀) ls) huD
              (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by rw [blD_pushOD5_push50D, blD_pushOD]; have := blD_pushZD_le 2 d; omega), rfl⟩)
              (fun hf => by nomatch hf) (fun hp => Or.inl (hpD hp))
          · simp only [evalStackCfg]
            rw [hlb, encD_pushOD5_push50D]
            have hcomp := mstep_add h1 (mstep_add h2 h3)
            rw [show 25 + (30 * q + 5) = 30 * q + 30 by omega] at hcomp
            exact hcomp
      | false =>
          dsimp only [stepStack] at hs; rw [hq] at hs; dsimp only at hs; simp only [Bool.false_eq_true, ite_false] at hs; cases Option.some.inj hs
          simp only [Bool.false_eq_true, ite_false] at hd0
          have hv2 : evalOneSidedValid guardSpec ⟨.mC1, ls, push50D q r_mid⟩ = true :=
            (evalValid_iff _).mpr ⟨notNilND_eq_true hne_ls, hv_ls, validD_push50D q hv_mid⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_push50D_r_mid q d
          have h1 := tm_alt_0_50_step ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * q)) +> encGuardedHalf specL ls) (encGuardedHalf specR d)
          rw [← henc_mid] at h1
          have h2 := sweep_alt_50 q (encGuardedHalf specL ls) (encGuardedHalf specR r_mid)
          have hlb : encGuardedHalf specL ((.L50, d₀) :: ls) =
              (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 1) +>
                ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * q)) +> encGuardedHalf specL ls) := by
            rw [encND_cons_50, show d₀ + 1 = 1 + 2 * q by omega, list_pow_add, append_assoc_lb]
          refine finish_step_ND_D .mC0 .mC1 ((.L50, d₀) :: ls) ls d (push50D q r_mid) (25 + 30 * q) hv2 ?_
            (fun h _ => by nomatch h) (fun _ h => by nomatch h) ?_
          · refine jblu_ND_D .mC0 .mC1 _ ls d _ (25 + 30 * q) hne hne_ls (by omega)
              (6 * (d₀ + 1)) 0 rdD wrD false pD
              (by simpa [blND_50] using hu_pop_head specL (.L50, d₀) ls) huD
              (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by rw [blD_push50D, blD_pushOD]; have := blD_pushZD_le 2 d; omega), rfl⟩)
              (fun hf => by nomatch hf) (fun hp => Or.inl (hpD hp))
          · simp only [evalStackCfg]
            rw [hlb, encD_push50D]
            exact mstep_add h1 h2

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
  rcases s with ⟨m, L, R⟩
  have ⟨hnn, hvND, hvD⟩ := (evalValid_iff _).mp hv
  dsimp only at hnn hvND hvD
  have hne : L ≠ [] := validND_notNil hnn
  cases m with
  | mD => exact step_sound_aux L R s' hne hvND hvD hs
  | mB1 => exact step_sound_main false L R s' hne hvND hvD hs
  | mB0 => exact step_sound_main true L R s' hne hvND hvD hs
  | mC1 =>
      cases L with
      | nil => exact absurd rfl hne
      | cons f rest => exact step_sound_alt1 f.1 f.2 rest R s' hvND hvD hs
  | mC0 =>
      cases L with
      | nil => exact absurd rfl hne
      | cons f rest => exact step_sound_alt0 f.1 f.2 rest R s' hvND hvD hs

private theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true →
      stepStack s = none →
      ∃ n_h c_h, n_h ≤ 64 ∧
        ((evalStackCfg s) [target_tm]⊢^{n_h} c_h) ∧
        (step target_tm c_h).isNone = true := by
  intro s hv hs
  rcases s with ⟨m, L, R⟩
  have ⟨hnn, hvND, hvD⟩ := (evalValid_iff _).mp hv
  dsimp only at hnn hvND hvD
  have hne : L ≠ [] := validND_notNil hnn
  have hmain_halt : ∀ (isB0 : Bool), stepMain isB0 L R = none →
      ∃ n_h c_h, n_h ≤ 64 ∧
        ((evalStackCfg ⟨if isB0 then .mB0 else .mB1, L, R⟩) [target_tm]⊢^{n_h} c_h) ∧
        (step target_tm c_h).isNone = true := by
    intro isB0 hms
    set L_in := (if isB0 then (0 : Fin 2) >> encGuardedHalf specL L else encGuardedHalf specL L)
    have hL_in_eq : (if isB0 then (0 : Fin 2) >> encGuardedHalf specL L else encGuardedHalf specL L) = L_in := rfl
    cases R with
    | nil => dsimp only [stepMain] at hms; nomatch hms
    | cons fD rt =>
        rcases fD with ⟨tD, d₀⟩
        cases tD with
        | Z => dsimp only [stepMain] at hms; nomatch hms
        | W => dsimp only [stepMain] at hms; nomatch hms
        | O =>
            cases d₀ with
            | zero =>
                cases rt with
                | nil => dsimp only [stepMain] at hms; nomatch hms
                | cons f1 rt2 =>
                    rcases f1 with ⟨t1, z⟩
                    cases t1 with
                    | O => nomatch hvD
                    | W => dsimp only [stepMain] at hms; nomatch hms
                    | Z =>
                        cases z with
                        | zero =>
                            have hvZ0 : validD ((.Z, 0) :: rt2) = true := validD_tail hvD
                            cases rt2 with
                            | nil => nomatch hvZ0
                            | cons f2 rt3 =>
                                rcases f2 with ⟨t2, a⟩
                                cases t2 with
                                | Z => nomatch hvZ0
                                | W =>
                                    have ⟨c_h, hstep, hnone⟩ := tm_halt_1010 (L_in) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decWD a rt3))
                                    refine ⟨3, c_h, by omega, ?_, by rw [hnone]; rfl⟩
                                    simp only [evalStackCfg_main_eq, hL_in_eq]
                                    rw [encD_cons_O, encD_cons_Z, encD_cons_W_dec a rt3]
                                    exact hstep
                                | O =>
                                    cases a with
                                    | zero =>
                                        cases rt3 with
                                        | nil =>
                                            have ⟨c_h, hstep, hnone⟩ := tm_halt_1010 (L_in) (default)
                                            refine ⟨3, c_h, by omega, ?_, by rw [hnone]; rfl⟩
                                            have h1010 : encGuardedHalf specR [(.O, 0), (.Z, 0), (.O, 0)] =
                                                (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default := by
                                              conv_lhs => rw [encD_cons_O, encD_cons_Z, encD_cons_O, encD_nil, ← zero_cons_default]
                                              rfl
                                            simp only [evalStackCfg_main_eq, hL_in_eq, h1010]
                                            exact hstep
                                        | cons f3 rt4 =>
                                            rcases f3 with ⟨t3, z3⟩
                                            cases t3 with
                                            | O => nomatch validD_tail hvZ0
                                            | W => dsimp only [stepMain] at hms; nomatch hms
                                            | Z =>
                                                have ⟨c_h, hstep, hnone⟩ := tm_halt_1010 (L_in) (encGuardedHalf specR (decZD z3 rt4))
                                                refine ⟨3, c_h, by omega, ?_, by rw [hnone]; rfl⟩
                                                simp only [evalStackCfg_main_eq, hL_in_eq]
                                                rw [encD_cons_O, encD_cons_Z, encD_cons_O, encD_cons_Z_dec z3 rt4]
                                                exact hstep
                                    | succ a' => cases a' <;> (dsimp only [stepMain] at hms; nomatch hms)
                        | succ z' =>
                            cases z' with
                            | zero => dsimp only [stepMain] at hms; nomatch hms
                            | succ z'' => cases z'' <;> (dsimp only [stepMain] at hms; nomatch hms)
            | succ d₀' =>
                cases d₀' with
                | zero =>
                    cases rt with
                    | nil => dsimp only [stepMain] at hms; nomatch hms
                    | cons f1 _ =>
                        rcases f1 with ⟨t1, z1⟩
                        cases t1 with
                        | O => nomatch hvD
                        | W => dsimp only [stepMain] at hms; nomatch hms
                        | Z =>
                            cases z1 with
                            | zero => dsimp only [stepMain] at hms; nomatch hms
                            | succ z1' => cases z1' <;> (dsimp only [stepMain] at hms; nomatch hms)
                | succ d₀'' =>
                    cases rt with
                    | nil =>
                        obtain ⟨_, r, hq, hr, _⟩ := divMod3_spec d₀''
                        cases r with
                        | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms
                        | succ r1 => cases r1 with | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms | succ r2 => cases r2 with | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms | succ _ => omega
                    | cons f1 _ =>
                        rcases f1 with ⟨t1, _⟩
                        cases t1 with
                        | O => nomatch hvD
                        | W =>
                            obtain ⟨_, r, hq, hr, _⟩ := divMod3_spec (d₀'' + 1)
                            cases r with
                            | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms
                            | succ r1 => cases r1 with | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms | succ r2 => cases r2 with | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms | succ _ => omega
                        | Z =>
                            obtain ⟨_, r, hq, hr, _⟩ := divMod3_spec d₀''
                            cases r with
                            | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms
                            | succ r1 => cases r1 with | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms | succ r2 => cases r2 with | zero => dsimp only [stepMain] at hms; rw [hq] at hms; dsimp only at hms; nomatch hms | succ _ => omega
  cases m with
  | mD => dsimp only [stepStack] at hs; nomatch hs
  | mB1 => exact hmain_halt false hs
  | mB0 => exact hmain_halt true hs
  | mC1 =>
      cases L with
      | nil => exact absurd rfl hne
      | cons f ls =>
          rcases f with ⟨t, d₀⟩
          cases t with
          | L10 => cases d₀ <;> (dsimp only [stepStack] at hs; nomatch hs)
          | L50 =>
              obtain ⟨_, rem, hq, _⟩ := divMod2_spec d₀
              cases rem with
              | true => dsimp only [stepStack] at hs; rw [hq] at hs; dsimp only at hs; simp only [ite_true] at hs; nomatch hs
              | false => dsimp only [stepStack] at hs; rw [hq] at hs; dsimp only at hs; simp only [Bool.false_eq_true, ite_false] at hs; nomatch hs
          | L1 =>
              cases ls with
              | nil => dsimp only [stepStack] at hs; nomatch hs
              | cons g _ =>
                  rcases g with ⟨tg, e⟩
                  cases tg with
                  | L1 => nomatch hvND
                  | L50 => nomatch hvND
                  | L10 => cases e <;> (dsimp only [stepStack] at hs; nomatch hs)
  | mC0 =>
      cases L with
      | nil => exact absurd rfl hne
      | cons f ls =>
          rcases f with ⟨t, d₀⟩
          cases t with
          | L1 => cases ls <;> (dsimp only [stepStack] at hs; nomatch hs)
          | L10 => cases R <;> (dsimp only [stepStack] at hs; nomatch hs)
          | L50 =>
              obtain ⟨_, rem, hq, _⟩ := divMod2_spec d₀
              cases rem with
              | true => dsimp only [stepStack] at hs; rw [hq] at hs; dsimp only at hs; simp only [ite_true] at hs; nomatch hs
              | false => dsimp only [stepStack] at hs; rw [hq] at hs; dsimp only at hs; simp only [Bool.false_eq_true, ite_false] at hs; nomatch hs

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
  refine ⟨[.mB1, .mB0, .mC1, .mC0, .mD], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.L1, .L10, .L50], [.Z, .O, .W],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L10 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | L50 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
  · intro t
    cases t with
    | Z =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | O =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | W =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩

private lemma audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mB1 => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mB0 => exact ⟨1, [0], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mC1 => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mC0 => exact ⟨2, [0], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mD => exact ⟨3, [], [0], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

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
  exact ⟨merged_ND hvL, merged_D hvR, noAdjStride0_ND s.L, noAdjStride0_D s.R,
    noTripleCommute_ND hvL, noTripleCommute_D hvR, noAdjNonPrim_ND hvL, noAdjNonPrim_D hvR,
    no3Distinct_ND s.L, no3Distinct_D s.R, anchored_ND hvL, anchored_D hvR⟩

private lemma audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m <;> (intro h; cases h)

private def depthND : ℕ → List (TokL × ℕ)
  | 0 => [(.L1, 0)]
  | k + 1 => (.L1, 0) :: (.L10, 0) :: depthND k

private lemma validND_depthND : ∀ k : ℕ, validND (depthND k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => validND_depthND (k + 1)

private lemma notNilND_depthND : ∀ k : ℕ, notNilND (depthND k) = true
  | 0 => rfl
  | _ + 1 => rfl

private lemma length_depthND : ∀ k : ℕ, (depthND k).length = 2 * k + 1
  | 0 => rfl
  | k + 1 => by change (depthND k).length + 2 = 2 * (k + 1) + 1; rw [length_depthND k]; omega

private lemma audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mB1, depthND D, []⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨notNilND_depthND D, validND_depthND D, rfl⟩, ?_⟩
  change D ≤ (depthND D).length + 0; rw [length_depthND D]; omega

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
  refine ⟨fun D => ⟨.mB1, [(.L1, 0)], [(.W, D)]⟩, fun D => ?_⟩
  dsimp only
  have hv0 : evalOneSidedValid guardSpec ⟨.mB1, [(.L1, 0)], [(.W, D)]⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, rfl, rfl⟩
  have hne1 : pushND50 D (pushND1 5 [(.L1, 0)]) ≠ [] :=
    (validND_pushND50 D (validND_pushND1 5 rfl) (pushND1_ne_nil 5 (by omega) _)).2
  have ⟨rdND, wrND, pND, huND, hrdND, hwrND, _⟩ := huND_pushND50_pushND1 D false [(.L1, 0)]
  have hbl_lt : (if modeHasZeroND .mB1 then 1 else 0) + guardedStackBitLen specL [(.L1, 0)] <
      (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL (pushND50 D (pushND1 5 [(.L1, 0)])) := by
    dsimp only [modeHasZeroND]
    simp only [Bool.false_eq_true, ite_true, ite_false]
    rw [blND_pushND50, blND_pushND1]; omega
  have hbl_grow : (if modeHasZeroND .mB1 then 1 else 0) + guardedStackBitLen specL [(.L1, 0)] ≤
      (if modeHasZeroND .mB0 then 1 else 0) + guardedStackBitLen specL (pushND50 D (pushND1 5 [(.L1, 0)])) :=
    Nat.le_of_lt hbl_lt
  refine ⟨hv0, ⟨.mB0, pushND50 D (pushND1 5 [(.L1, 0)]), []⟩, 8 * (D + 1), rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact jblu_ND_D .mB1 .mB0 [(.L1, 0)] (pushND50 D (pushND1 5 [(.L1, 0)])) [(.W, D)] [] (8 * (D + 1))
      (fun h => by cases h) hne1 (by omega) rdND wrND (6 * (D + 1)) 0 pND false huND
      (by simpa [blD_W] using hu_pop_head specR (.W, D) [])
      (by omega) (by omega) (fun h => by nomatch h) (fun h => by nomatch h)
      (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
      (fun _ => ⟨Or.inr hbl_grow, rfl⟩)
      (fun _ => Or.inl hbl_lt)
      (fun hf => by nomatch hf)
  · intro h1 h2; rw [show modeIsRight .mB1 = modeIsRight .mB0 from rfl] at h1; rw [h1] at h2; nomatch h2
  · intro h1 h2; rw [show modeIsRight .mB1 = modeIsRight .mB0 from rfl] at h1; rw [h1] at h2; nomatch h2
  · have hsw := sweep_main_W (D + 1) (encGuardedHalf specL [(.L1, 0)]) default
    simp only [evalStackCfg]
    rw [encD_cons_W, encD_nil, encND_pushND50, encND_pushND1]
    rw [show (([1] : List (Fin 2)) ^ 5) +> encGuardedHalf specL [(.L1, 0)] =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL [(.L1, 0)] from rfl]
    rw [lb_011111_split] at hsw; exact hsw
  · right
    refine ⟨[(.W, D)], [], [], rfl, rfl, ?_⟩
    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [blD_W]; omega

private def modeEq : StackMode → StackMode → Bool
  | .mB1, .mB1 | .mB0, .mB0 | .mC1, .mC1 | .mC0, .mC0 | .mD, .mD => true
  | _, _ => false

private lemma modeEq_eq {a b : StackMode} (h : modeEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

private def tokLEq : TokL → TokL → Bool
  | .L1, .L1 | .L10, .L10 | .L50, .L50 => true
  | _, _ => false

private lemma tokLEq_eq {a b : TokL} (h : tokLEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

private def tokREq : TokR → TokR → Bool
  | .Z, .Z | .O, .O | .W, .W => true
  | _, _ => false

private lemma tokREq_eq {a b : TokR} (h : tokREq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

private def listEq {α : Type*} (eq : α → α → Bool) : List (α × ℕ) → List (α × ℕ) → Bool
  | [], [] => true
  | (a₁, n₁) :: xs₁, (a₂, n₂) :: xs₂ => eq a₁ a₂ && Nat.beq n₁ n₂ && listEq eq xs₁ xs₂
  | _, _ => false

private lemma listEq_eq {α : Type*} {eq : α → α → Bool}
    (heq : ∀ {x y}, eq x y = true → x = y) :
    ∀ {xs ys : List (α × ℕ)}, listEq eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (a₁, n₁) :: xs₁, (a₂, n₂) :: xs₂, h => by
      simp only [listEq, Bool.and_eq_true] at h
      rcases h with ⟨⟨ha, hn⟩, hrest⟩
      rw [heq ha, Nat.eq_of_beq_eq_true hn, listEq_eq heq hrest]
  | [], _ :: _, h => by nomatch h
  | _ :: _, [], h => by nomatch h

private def stEq (a b : GuardedStackState StackMode TokL TokR) : Bool :=
  modeEq a.mode b.mode && listEq tokLEq a.L b.L && listEq tokREq a.R b.R

private lemma stEq_eq {a b : GuardedStackState StackMode TokL TokR} (h : stEq a b = true) : a = b := by
  rcases a with ⟨ma, La, Ra⟩; rcases b with ⟨mb, Lb, Rb⟩
  simp only [stEq, Bool.and_eq_true] at h
  rcases h with ⟨⟨hm, hL⟩, hR⟩
  rw [modeEq_eq hm, listEq_eq tokLEq_eq hL, listEq_eq tokREq_eq hR]

private lemma iter_step_eq (n : ℕ) (s target : GuardedStackState StackMode TokL TokR)
    (h : (match iterGuardedStack stepStack n s with | some s' => stEq s' target | none => false) = true) :
    iterGuardedStack stepStack n s = some target := by
  cases hi : iterGuardedStack stepStack n s with
  | none => rw [hi] at h; nomatch h
  | some s' => rw [hi] at h; exact congrArg some (stEq_eq h)

private lemma step_eq (s target : GuardedStackState StackMode TokL TokR)
    (h : (match stepStack s with | some s' => stEq s' target | none => false) = true) :
    stepStack s = some target := by
  cases hs : stepStack s with
  | none => rw [hs] at h; nomatch h
  | some s' => rw [hs] at h; exact congrArg some (stEq_eq h)

private lemma iter_add (a b : ℕ) (s s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (h1 : iterGuardedStack stepStack a s = some s₁)
    (h2 : iterGuardedStack stepStack b s₁ = some s₂) :
    iterGuardedStack stepStack (a + b) s = some s₂ := by
  induction a generalizing s with
  | zero => cases Option.some.inj h1; simpa using h2
  | succ a ih =>
      rw [Nat.succ_add]
      rw [GuardedStack.iterGuardedStack_succ] at h1 ⊢
      cases hf : stepStack s with
      | none => rw [hf] at h1; nomatch h1
      | some sm => rw [hf] at h1; exact ih sm h1

private def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 0)], []⟩
private def st_1 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0)], [(.O, 0)]⟩
private def st_3 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 2)], []⟩
private def st_4 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 2)], [(.O, 0)]⟩
private def st_8 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0)]⟩
private def st_16 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 8)], []⟩
private def st_50 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 6), (.O, 5)]⟩
private def st_56 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 0)], [(.O, 12), (.Z, 4), (.O, 5)]⟩
private def st_68 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 7), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0)]⟩
private def st_100 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 6), (.Z, 4), (.O, 3)]⟩
private def st_150 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 2)], [(.Z, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 6), (.Z, 4), (.O, 5), (.W, 0), (.O, 0)]⟩
private def st_200 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 3)], [(.W, 0), (.O, 8), (.W, 0), (.O, 6), (.Z, 0), (.O, 6), (.Z, 4), (.O, 5), (.W, 0), (.O, 0)]⟩
private def st_250 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 19), (.O, 6), (.Z, 5), (.O, 1)]⟩
private def st_300 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 6), (.O, 11), (.Z, 13), (.O, 6), (.Z, 5), (.O, 1)]⟩
private def st_350 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 0)], [(.O, 15), (.Z, 6), (.O, 15), (.Z, 4), (.O, 3), (.Z, 3), (.O, 6), (.Z, 5), (.O, 1)]⟩
private def st_400 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 3), (.O, 23), (.Z, 4), (.O, 3), (.Z, 3), (.O, 6), (.Z, 5), (.O, 1)]⟩
private def st_450 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 4), (.O, 36), (.Z, 4), (.O, 3), (.Z, 3), (.O, 6), (.Z, 5), (.O, 1)]⟩
private def st_500 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 1), (.O, 0)]⟩
private def st_550 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 0), (.O, 3), (.Z, 7), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_600 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 8)], [(.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_650 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 4), (.O, 10), (.W, 0), (.O, 0), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_700 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.W, 0), (.O, 2), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_750 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 3), (.W, 1), (.O, 0), (.Z, 4), (.O, 2), (.W, 0), (.O, 2), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_800 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 9), (.Z, 0), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_850 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 7), (.O, 4), (.Z, 4), (.O, 12), (.Z, 4), (.O, 12), (.Z, 7), (.O, 9), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 0), (.O, 17), (.Z, 4), (.O, 12), (.Z, 7), (.O, 9), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_950 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 13), (.O, 6), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1000 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 4), (.O, 3), (.Z, 0), (.O, 2), (.W, 0), (.O, 3), (.Z, 10), (.O, 6), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1050 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 10), (.O, 8), (.Z, 10), (.O, 6), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1100 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 2)], [(.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 5), (.Z, 10), (.O, 6), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1150 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 3), (.Z, 0), (.O, 6), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1200 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 5), (.O, 4), (.Z, 10), (.O, 5), (.W, 0), (.O, 9), (.Z, 4), (.O, 14), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1250 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 0), (.O, 5), (.W, 0), (.O, 9), (.Z, 4), (.O, 14), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1300 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 7), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 14)], [(.O, 0), (.Z, 16), (.O, 14), (.Z, 4), (.O, 14), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1350 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 12)], [(.O, 0), (.Z, 4), (.O, 3), (.Z, 3), (.O, 6), (.Z, 4), (.O, 3), (.Z, 7), (.O, 14), (.Z, 4), (.O, 14), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1400 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 0), (.O, 16), (.Z, 4), (.O, 3), (.Z, 7), (.O, 14), (.Z, 4), (.O, 14), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1450 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 7), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 2), (.O, 22), (.Z, 4), (.O, 3), (.Z, 7), (.O, 14), (.Z, 4), (.O, 14), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1500 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 2), (.O, 3), (.Z, 7), (.O, 14), (.Z, 4), (.O, 14), (.Z, 4), (.O, 20), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1550 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 25), (.Z, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 16), (.O, 3)]⟩
private def st_1600 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 3), (.Z, 4), (.O, 3)]⟩
private def st_1650 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 18), (.Z, 4), (.O, 6), (.Z, 13), (.O, 5), (.W, 0), (.O, 0)]⟩
private def st_1700 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 18), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 7), (.O, 5), (.W, 0), (.O, 0)]⟩
private def st_1750 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 3), (.Z, 19), (.O, 15), (.Z, 7), (.O, 8), (.W, 0), (.O, 0), (.Z, 4), (.O, 5), (.W, 0), (.O, 0)]⟩
private def st_1800 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 16), (.O, 15), (.Z, 7), (.O, 8), (.W, 0), (.O, 0), (.Z, 4), (.O, 5), (.W, 0), (.O, 0)]⟩
private def st_1850 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.W, 0), (.O, 2), (.W, 0), (.O, 0), (.Z, 7), (.O, 15), (.Z, 7), (.O, 8), (.W, 0), (.O, 0), (.Z, 4), (.O, 5), (.W, 0), (.O, 0)]⟩
private def st_1900 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 4), (.O, 2), (.W, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 4), (.O, 5), (.W, 0), (.O, 0)]⟩
private def st_1950 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L1, 21), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2000 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 2), (.W, 1), (.O, 6), (.Z, 19), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2050 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 10), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2100 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 13), (.O, 3), (.Z, 16), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2150 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 0)], [(.O, 0), (.Z, 2), (.O, 6), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 16), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2200 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2250 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 9), (.Z, 6), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2300 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 2)], [(.Z, 0), (.O, 4), (.Z, 4), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2350 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 4), (.O, 2), (.W, 0), (.O, 5), (.Z, 4), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2400 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 1), (.O, 0), (.Z, 3), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2450 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 4), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 10), (.O, 6), (.Z, 13), (.O, 2), (.W, 0), (.O, 6), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2500 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 1), (.O, 0), (.Z, 9), (.O, 6), (.Z, 13), (.O, 2), (.W, 0), (.O, 6), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2550 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 14)], [(.W, 1), (.O, 11), (.Z, 13), (.O, 2), (.W, 0), (.O, 6), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2600 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.O, 10), (.W, 0), (.O, 6), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2650 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 3), (.Z, 3), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 6), (.Z, 5), (.O, 7), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2700 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 14)], [(.O, 0), (.Z, 0), (.O, 6), (.Z, 4), (.O, 6), (.Z, 5), (.O, 7), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2750 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 6)], [(.O, 0), (.Z, 4), (.O, 25), (.W, 0), (.O, 3), (.Z, 5), (.O, 4), (.Z, 4), (.O, 6), (.Z, 5), (.O, 7), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2800 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 6), (.O, 9), (.Z, 0), (.O, 4), (.Z, 4), (.O, 6), (.Z, 5), (.O, 7), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2850 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 15), (.Z, 7), (.O, 12), (.Z, 7), (.O, 11), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2900 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.W, 0), (.O, 0), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 8), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_2950 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 4), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 4), (.O, 9), (.Z, 4), (.O, 14), (.W, 1), (.O, 5), (.W, 0), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 8), (.Z, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3000 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 15), (.Z, 2), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3050 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 8), (.W, 0), (.O, 0), (.Z, 4), (.O, 2), (.W, 0), (.O, 5), (.W, 0), (.O, 3), (.Z, 4), (.O, 15), (.Z, 2), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3100 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 10), (.Z, 4), (.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 13), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3150 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 8), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3200 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 4), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 12), (.Z, 4), (.O, 3), (.Z, 2), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3250 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 6), (.O, 2), (.W, 0), (.O, 11), (.W, 1), (.O, 0), (.Z, 4), (.O, 12), (.Z, 4), (.O, 3), (.Z, 2), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3300 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 2), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3350 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], []⟩
private def st_3400 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.W, 0), (.O, 17), (.W, 0), (.O, 0)]⟩
private def st_3441 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.W, 3), (.O, 17), (.W, 0), (.O, 0)]⟩
private def st_3442 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 2), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 17), (.W, 0), (.O, 0)]⟩
private def st_3450 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3500 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], []⟩
private def st_3550 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], []⟩
private def st_3600 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3650 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 7), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3700 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0)]⟩
private def st_3750 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3800 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3850 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_3950 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 7), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4000 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 18), (.O, 3), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4050 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 15), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 6), (.Z, 4), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 16), (.O, 3), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4100 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 4), (.O, 6), (.Z, 4), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 16), (.O, 3), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4150 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 1), (.O, 6), (.Z, 4), (.O, 6), (.Z, 4), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 16), (.O, 3), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4200 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 1), (.O, 0), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4250 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 0), (.O, 8), (.W, 0), (.O, 6), (.Z, 4), (.O, 15), (.Z, 7), (.O, 9), (.Z, 13), (.O, 9), (.Z, 4), (.O, 5), (.W, 1), (.O, 0), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4300 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 20), (.W, 0), (.O, 6), (.Z, 4), (.O, 3), (.Z, 7), (.O, 9), (.Z, 4), (.O, 5), (.W, 1), (.O, 0), (.Z, 4), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4350 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 8), (.W, 1), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4400 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4450 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4500 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 0), (.O, 9), (.Z, 4), (.O, 2), (.W, 0), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4550 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0)]⟩
private def st_4600 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4650 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 5), (.W, 0), (.O, 6), (.Z, 4), (.O, 15), (.Z, 16), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 8), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4700 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 7), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 0), (.Z, 7), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 8), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4750 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4800 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4850 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_4950 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5000 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 9), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5050 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 7), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 6), (.Z, 7), (.O, 14), (.W, 0), (.O, 6), (.Z, 10), (.O, 12), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5100 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 0)], [(.O, 12), (.Z, 5), (.O, 4), (.Z, 4), (.O, 12), (.Z, 7), (.O, 2), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 10), (.O, 12), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5150 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 1), (.O, 0), (.Z, 6), (.O, 2), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 10), (.O, 12), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5200 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 0), (.O, 9), (.Z, 6), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 13), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 10), (.O, 12), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5250 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 2)], [(.Z, 7), (.O, 4), (.Z, 4), (.O, 13), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 10), (.O, 12), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5300 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 5), (.Z, 4), (.O, 13), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 10), (.O, 12), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5350 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 3), (.O, 13), (.W, 0), (.O, 11), (.W, 0), (.O, 6), (.Z, 10), (.O, 12), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5400 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 16), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 16), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5450 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 7), (.Z, 4), (.O, 12), (.Z, 7), (.O, 11), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5500 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 7), (.Z, 7), (.O, 9), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5550 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 6), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5600 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 10), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 12), (.Z, 4), (.O, 12), (.Z, 4), (.O, 12), (.Z, 4), (.O, 15)]⟩
private def st_5650 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 0), (.O, 12)]⟩
private def st_5700 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 1), (.O, 17), (.W, 0), (.O, 0)]⟩
private def st_5750 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 0)]⟩
private def st_5800 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 0)]⟩
private def st_5850 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 0), (.O, 6), (.Z, 4), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_5950 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 3), (.Z, 16), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6000 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 3), (.Z, 16), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6050 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 9), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.Z, 10), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6100 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 0), (.O, 3), (.Z, 4), (.O, 18), (.Z, 4), (.O, 12), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 9), (.Z, 7), (.O, 9), (.Z, 7), (.O, 9), (.Z, 7), (.O, 3), (.Z, 10), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6150 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 11), (.W, 1), (.O, 6), (.Z, 7), (.O, 9), (.Z, 7), (.O, 9), (.Z, 7), (.O, 9), (.Z, 7), (.O, 3), (.Z, 10), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6200 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 14), (.W, 0), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 8), (.W, 0), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 6), (.Z, 7), (.O, 9), (.Z, 7), (.O, 3), (.Z, 10), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6250 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 3), (.Z, 10), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6300 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6350 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 6), (.O, 2), (.W, 0), (.O, 2), (.W, 1), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6400 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6450 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6500 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6550 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6600 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6650 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 0)]⟩
private def st_6700 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 0), (.O, 6), (.Z, 4), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6750 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 0), (.O, 2), (.W, 0), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6800 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6850 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_6950 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7000 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], []⟩
private def st_7050 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7100 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7150 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7200 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7250 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7300 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7350 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 15), (.Z, 4), (.O, 15), (.Z, 16), (.O, 3), (.Z, 4), (.O, 8), (.W, 1), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 8), (.W, 1), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7450 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7500 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0)]⟩
private def st_7550 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7600 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7650 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7700 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7750 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7800 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7850 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_7950 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8000 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0)]⟩
private def st_8050 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8100 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8150 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8200 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8250 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8300 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 14), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8350 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8400 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8450 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8500 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8550 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8600 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8650 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8700 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 18), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 6), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8750 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 30), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8800 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 30), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 0)]⟩
private def st_8850 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 30), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 30), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_8950 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 3), (.Z, 4), (.O, 9), (.Z, 10), (.O, 15), (.Z, 28), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9000 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 12), (.Z, 4), (.O, 5), (.W, 0), (.O, 8), (.W, 1), (.O, 12), (.Z, 28), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9050 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 20), (.W, 0), (.O, 0), (.Z, 19), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9100 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 5), (.W, 0), (.O, 14), (.W, 0), (.O, 2), (.W, 0), (.O, 0), (.Z, 10), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9150 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 1), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9200 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9250 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 0)]⟩
private def st_9300 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9350 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 1), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9400 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0)]⟩
private def st_9450 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9500 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9550 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9600 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9650 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9700 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9750 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9800 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9850 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 17), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9900 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_9950 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10000 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10050 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3)]⟩
private def st_10100 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10150 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 21), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10200 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 21), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10250 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 21), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10300 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 21), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10350 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 21), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10400 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], []⟩
private def st_10450 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10500 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10550 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10600 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10650 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10700 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10750 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10800 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10850 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0)]⟩
private def st_10900 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_10950 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11000 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11050 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11100 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 5), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11150 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11200 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 15), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11250 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 15), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 18), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11300 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.Z, 0), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 2), (.W, 0), (.O, 9), (.Z, 19), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11350 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 3), (.Z, 10), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11400 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 10), (.O, 3), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11450 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 12), (.Z, 10), (.O, 3), (.Z, 16), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11500 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 11), (.W, 1), (.O, 0), (.Z, 16), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11550 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 12), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 13), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11600 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 7), (.O, 6), (.Z, 4), (.O, 3), (.Z, 4), (.O, 18), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11650 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 12), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 4), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 18), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11700 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 8)], [(.O, 6), (.Z, 10), (.O, 6), (.Z, 13), (.O, 2), (.W, 0), (.O, 3), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11750 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 9), (.O, 6), (.Z, 13), (.O, 2), (.W, 0), (.O, 3), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11800 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 14)], [(.O, 11), (.Z, 13), (.O, 2), (.W, 0), (.O, 3), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11850 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.Z, 0), (.O, 10), (.W, 0), (.O, 3), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.Z, 0), (.O, 3), (.Z, 3), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 6), (.Z, 5), (.O, 4), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_11950 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 9), (.L10, 0), (.L1, 14)], [(.Z, 0), (.O, 0), (.Z, 0), (.O, 6), (.Z, 4), (.O, 6), (.Z, 5), (.O, 4), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12000 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 9)], [(.W, 0), (.O, 22), (.W, 0), (.O, 3), (.Z, 5), (.O, 4), (.Z, 4), (.O, 6), (.Z, 5), (.O, 4), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12050 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 7), (.O, 9), (.Z, 0), (.O, 4), (.Z, 4), (.O, 6), (.Z, 5), (.O, 4), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12100 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 7), (.O, 12), (.Z, 7), (.O, 8), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12150 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 5), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12200 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 2)], [(.O, 6), (.Z, 4), (.O, 9), (.Z, 4), (.O, 14), (.W, 1), (.O, 5), (.W, 0), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 5), (.Z, 10), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12250 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 15), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 2), (.W, 0), (.O, 5), (.W, 0), (.O, 6), (.Z, 6), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12300 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 2), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 2)], [(.O, 0), (.Z, 3), (.O, 15), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12350 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 1), (.O, 2), (.W, 0), (.O, 5), (.W, 0), (.O, 9), (.Z, 4), (.O, 23), (.Z, 7), (.O, 14), (.W, 0), (.O, 11), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12400 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 12), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 0), (.Z, 0), (.O, 14), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12450 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 9), (.Z, 10), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 16), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12500 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 1), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.W, 0), (.O, 3), (.Z, 7), (.O, 2), (.W, 0), (.O, 3), (.Z, 7), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 16), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12550 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 8)], [(.O, 9), (.Z, 10), (.O, 2), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 4), (.O, 2), (.W, 1), (.O, 3), (.Z, 7), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 16), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12600 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.O, 11), (.W, 3), (.O, 3), (.Z, 7), (.O, 9), (.Z, 4), (.O, 3), (.Z, 4), (.O, 9), (.Z, 10), (.O, 3), (.Z, 4), (.O, 16), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12650 : GuardedStackState StackMode TokL TokR := ⟨.mC1, [(.L1, 1), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L50, 2), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.W, 0), (.O, 6), (.Z, 10), (.O, 3), (.Z, 4), (.O, 16), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12700 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 16), (.W, 1), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12750 : GuardedStackState StackMode TokL TokR := ⟨.mB1, [(.L1, 4), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.O, 0), (.Z, 13), (.O, 4), (.W, 0), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12800 : GuardedStackState StackMode TokL TokR := ⟨.mB0, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.O, 6), (.Z, 4), (.O, 11), (.W, 0), (.O, 2), (.W, 0), (.O, 3), (.Z, 16), (.O, 11), (.W, 1), (.O, 1), (.W, 0), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12850 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L10, 0), (.L50, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.Z, 0), (.O, 12), (.Z, 4), (.O, 9), (.Z, 4), (.O, 6), (.Z, 7), (.O, 2), (.W, 0), (.O, 0), (.Z, 10), (.O, 11), (.W, 1), (.O, 1), (.W, 0), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12900 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 15), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.O, 5), (.W, 0), (.O, 3), (.Z, 4), (.O, 2), (.W, 2), (.O, 0), (.Z, 10), (.O, 11), (.W, 1), (.O, 1), (.W, 0), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12913 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L50, 3), (.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 15), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.O, 3), (.Z, 7), (.O, 11), (.W, 1), (.O, 1), (.W, 0), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩
private def st_12914 : GuardedStackState StackMode TokL TokR := ⟨.mC0, [(.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 15), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], [(.O, 8), (.W, 0), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 11), (.W, 1), (.O, 1), (.W, 0), (.O, 15), (.Z, 4), (.O, 3), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 5), (.W, 0), (.O, 0), (.Z, 7), (.O, 3), (.Z, 4), (.O, 2), (.W, 0), (.O, 0), (.Z, 4), (.O, 6), (.Z, 4), (.O, 3), (.Z, 10), (.O, 3), (.Z, 4), (.O, 9), (.Z, 7), (.O, 8), (.W, 0), (.O, 3), (.Z, 4), (.O, 3), (.Z, 13), (.O, 14), (.W, 1), (.O, 0), (.Z, 4), (.O, 20), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 2), (.W, 0), (.O, 0)]⟩

private theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨1, by decide, ?_⟩
  have h1 : step target_tm (init []) = some (evalStackCfg s₀) := by
    simp only [evalStackCfg, s₀, encND_cons_1, encND_nil, encD_nil]
    exact raw_A0 default default
  exact mstep_cons h1 (mstep_0 _)

private lemma reach_0 : iterGuardedStack stepStack 0 s₀ = some s₀ := rfl
private lemma ck_1 : iterGuardedStack stepStack 1 s₀ = some st_1 :=
  iter_step_eq 1 s₀ st_1 rfl
private lemma reach_1 : iterGuardedStack stepStack 1 s₀ = some st_1 := ck_1
private lemma ck_3 : iterGuardedStack stepStack 2 st_1 = some st_3 :=
  iter_step_eq 2 st_1 st_3 rfl
private lemma reach_3 : iterGuardedStack stepStack 3 s₀ = some st_3 :=
  iter_add 1 2 s₀ st_1 st_3 reach_1 ck_3
private lemma ck_4 : iterGuardedStack stepStack 1 st_3 = some st_4 :=
  iter_step_eq 1 st_3 st_4 rfl
private lemma reach_4 : iterGuardedStack stepStack 4 s₀ = some st_4 :=
  iter_add 3 1 s₀ st_3 st_4 reach_3 ck_4
private lemma ck_8 : iterGuardedStack stepStack 4 st_4 = some st_8 :=
  iter_step_eq 4 st_4 st_8 rfl
private lemma reach_8 : iterGuardedStack stepStack 8 s₀ = some st_8 :=
  iter_add 4 4 s₀ st_4 st_8 reach_4 ck_8
private lemma ck_16 : iterGuardedStack stepStack 8 st_8 = some st_16 :=
  iter_step_eq 8 st_8 st_16 rfl
private lemma reach_16 : iterGuardedStack stepStack 16 s₀ = some st_16 :=
  iter_add 8 8 s₀ st_8 st_16 reach_8 ck_16
private lemma ck_50 : iterGuardedStack stepStack 34 st_16 = some st_50 :=
  iter_step_eq 34 st_16 st_50 rfl
private lemma reach_50 : iterGuardedStack stepStack 50 s₀ = some st_50 :=
  iter_add 16 34 s₀ st_16 st_50 reach_16 ck_50
private lemma ck_56 : iterGuardedStack stepStack 6 st_50 = some st_56 :=
  iter_step_eq 6 st_50 st_56 rfl
private lemma reach_56 : iterGuardedStack stepStack 56 s₀ = some st_56 :=
  iter_add 50 6 s₀ st_50 st_56 reach_50 ck_56
private lemma ck_68 : iterGuardedStack stepStack 12 st_56 = some st_68 :=
  iter_step_eq 12 st_56 st_68 rfl
private lemma reach_68 : iterGuardedStack stepStack 68 s₀ = some st_68 :=
  iter_add 56 12 s₀ st_56 st_68 reach_56 ck_68
private lemma ck_100 : iterGuardedStack stepStack 32 st_68 = some st_100 :=
  iter_step_eq 32 st_68 st_100 rfl
private lemma reach_100 : iterGuardedStack stepStack 100 s₀ = some st_100 :=
  iter_add 68 32 s₀ st_68 st_100 reach_68 ck_100
private lemma ck_150 : iterGuardedStack stepStack 50 st_100 = some st_150 :=
  iter_step_eq 50 st_100 st_150 rfl
private lemma reach_150 : iterGuardedStack stepStack 150 s₀ = some st_150 :=
  iter_add 100 50 s₀ st_100 st_150 reach_100 ck_150
private lemma ck_200 : iterGuardedStack stepStack 50 st_150 = some st_200 :=
  iter_step_eq 50 st_150 st_200 rfl
private lemma reach_200 : iterGuardedStack stepStack 200 s₀ = some st_200 :=
  iter_add 150 50 s₀ st_150 st_200 reach_150 ck_200
private lemma ck_250 : iterGuardedStack stepStack 50 st_200 = some st_250 :=
  iter_step_eq 50 st_200 st_250 rfl
private lemma reach_250 : iterGuardedStack stepStack 250 s₀ = some st_250 :=
  iter_add 200 50 s₀ st_200 st_250 reach_200 ck_250
private lemma ck_300 : iterGuardedStack stepStack 50 st_250 = some st_300 :=
  iter_step_eq 50 st_250 st_300 rfl
private lemma reach_300 : iterGuardedStack stepStack 300 s₀ = some st_300 :=
  iter_add 250 50 s₀ st_250 st_300 reach_250 ck_300
private lemma ck_350 : iterGuardedStack stepStack 50 st_300 = some st_350 :=
  iter_step_eq 50 st_300 st_350 rfl
private lemma reach_350 : iterGuardedStack stepStack 350 s₀ = some st_350 :=
  iter_add 300 50 s₀ st_300 st_350 reach_300 ck_350
private lemma ck_400 : iterGuardedStack stepStack 50 st_350 = some st_400 :=
  iter_step_eq 50 st_350 st_400 rfl
private lemma reach_400 : iterGuardedStack stepStack 400 s₀ = some st_400 :=
  iter_add 350 50 s₀ st_350 st_400 reach_350 ck_400
private lemma ck_450 : iterGuardedStack stepStack 50 st_400 = some st_450 :=
  iter_step_eq 50 st_400 st_450 rfl
private lemma reach_450 : iterGuardedStack stepStack 450 s₀ = some st_450 :=
  iter_add 400 50 s₀ st_400 st_450 reach_400 ck_450
private lemma ck_500 : iterGuardedStack stepStack 50 st_450 = some st_500 :=
  iter_step_eq 50 st_450 st_500 rfl
private lemma reach_500 : iterGuardedStack stepStack 500 s₀ = some st_500 :=
  iter_add 450 50 s₀ st_450 st_500 reach_450 ck_500
private lemma ck_550 : iterGuardedStack stepStack 50 st_500 = some st_550 :=
  iter_step_eq 50 st_500 st_550 rfl
private lemma reach_550 : iterGuardedStack stepStack 550 s₀ = some st_550 :=
  iter_add 500 50 s₀ st_500 st_550 reach_500 ck_550
private lemma ck_600 : iterGuardedStack stepStack 50 st_550 = some st_600 :=
  iter_step_eq 50 st_550 st_600 rfl
private lemma reach_600 : iterGuardedStack stepStack 600 s₀ = some st_600 :=
  iter_add 550 50 s₀ st_550 st_600 reach_550 ck_600
private lemma ck_650 : iterGuardedStack stepStack 50 st_600 = some st_650 :=
  iter_step_eq 50 st_600 st_650 rfl
private lemma reach_650 : iterGuardedStack stepStack 650 s₀ = some st_650 :=
  iter_add 600 50 s₀ st_600 st_650 reach_600 ck_650
private lemma ck_700 : iterGuardedStack stepStack 50 st_650 = some st_700 :=
  iter_step_eq 50 st_650 st_700 rfl
private lemma reach_700 : iterGuardedStack stepStack 700 s₀ = some st_700 :=
  iter_add 650 50 s₀ st_650 st_700 reach_650 ck_700
private lemma ck_750 : iterGuardedStack stepStack 50 st_700 = some st_750 :=
  iter_step_eq 50 st_700 st_750 rfl
private lemma reach_750 : iterGuardedStack stepStack 750 s₀ = some st_750 :=
  iter_add 700 50 s₀ st_700 st_750 reach_700 ck_750
private lemma ck_800 : iterGuardedStack stepStack 50 st_750 = some st_800 :=
  iter_step_eq 50 st_750 st_800 rfl
private lemma reach_800 : iterGuardedStack stepStack 800 s₀ = some st_800 :=
  iter_add 750 50 s₀ st_750 st_800 reach_750 ck_800
private lemma ck_850 : iterGuardedStack stepStack 50 st_800 = some st_850 :=
  iter_step_eq 50 st_800 st_850 rfl
private lemma reach_850 : iterGuardedStack stepStack 850 s₀ = some st_850 :=
  iter_add 800 50 s₀ st_800 st_850 reach_800 ck_850
private lemma ck_900 : iterGuardedStack stepStack 50 st_850 = some st_900 :=
  iter_step_eq 50 st_850 st_900 rfl
private lemma reach_900 : iterGuardedStack stepStack 900 s₀ = some st_900 :=
  iter_add 850 50 s₀ st_850 st_900 reach_850 ck_900
private lemma ck_950 : iterGuardedStack stepStack 50 st_900 = some st_950 :=
  iter_step_eq 50 st_900 st_950 rfl
private lemma reach_950 : iterGuardedStack stepStack 950 s₀ = some st_950 :=
  iter_add 900 50 s₀ st_900 st_950 reach_900 ck_950
private lemma ck_1000 : iterGuardedStack stepStack 50 st_950 = some st_1000 :=
  iter_step_eq 50 st_950 st_1000 rfl
private lemma reach_1000 : iterGuardedStack stepStack 1000 s₀ = some st_1000 :=
  iter_add 950 50 s₀ st_950 st_1000 reach_950 ck_1000
private lemma ck_1050 : iterGuardedStack stepStack 50 st_1000 = some st_1050 :=
  iter_step_eq 50 st_1000 st_1050 rfl
private lemma reach_1050 : iterGuardedStack stepStack 1050 s₀ = some st_1050 :=
  iter_add 1000 50 s₀ st_1000 st_1050 reach_1000 ck_1050
private lemma ck_1100 : iterGuardedStack stepStack 50 st_1050 = some st_1100 :=
  iter_step_eq 50 st_1050 st_1100 rfl
private lemma reach_1100 : iterGuardedStack stepStack 1100 s₀ = some st_1100 :=
  iter_add 1050 50 s₀ st_1050 st_1100 reach_1050 ck_1100
private lemma ck_1150 : iterGuardedStack stepStack 50 st_1100 = some st_1150 :=
  iter_step_eq 50 st_1100 st_1150 rfl
private lemma reach_1150 : iterGuardedStack stepStack 1150 s₀ = some st_1150 :=
  iter_add 1100 50 s₀ st_1100 st_1150 reach_1100 ck_1150
private lemma ck_1200 : iterGuardedStack stepStack 50 st_1150 = some st_1200 :=
  iter_step_eq 50 st_1150 st_1200 rfl
private lemma reach_1200 : iterGuardedStack stepStack 1200 s₀ = some st_1200 :=
  iter_add 1150 50 s₀ st_1150 st_1200 reach_1150 ck_1200
private lemma ck_1250 : iterGuardedStack stepStack 50 st_1200 = some st_1250 :=
  iter_step_eq 50 st_1200 st_1250 rfl
private lemma reach_1250 : iterGuardedStack stepStack 1250 s₀ = some st_1250 :=
  iter_add 1200 50 s₀ st_1200 st_1250 reach_1200 ck_1250
private lemma ck_1300 : iterGuardedStack stepStack 50 st_1250 = some st_1300 :=
  iter_step_eq 50 st_1250 st_1300 rfl
private lemma reach_1300 : iterGuardedStack stepStack 1300 s₀ = some st_1300 :=
  iter_add 1250 50 s₀ st_1250 st_1300 reach_1250 ck_1300
private lemma ck_1350 : iterGuardedStack stepStack 50 st_1300 = some st_1350 :=
  iter_step_eq 50 st_1300 st_1350 rfl
private lemma reach_1350 : iterGuardedStack stepStack 1350 s₀ = some st_1350 :=
  iter_add 1300 50 s₀ st_1300 st_1350 reach_1300 ck_1350
private lemma ck_1400 : iterGuardedStack stepStack 50 st_1350 = some st_1400 :=
  iter_step_eq 50 st_1350 st_1400 rfl
private lemma reach_1400 : iterGuardedStack stepStack 1400 s₀ = some st_1400 :=
  iter_add 1350 50 s₀ st_1350 st_1400 reach_1350 ck_1400
private lemma ck_1450 : iterGuardedStack stepStack 50 st_1400 = some st_1450 :=
  iter_step_eq 50 st_1400 st_1450 rfl
private lemma reach_1450 : iterGuardedStack stepStack 1450 s₀ = some st_1450 :=
  iter_add 1400 50 s₀ st_1400 st_1450 reach_1400 ck_1450
private lemma ck_1500 : iterGuardedStack stepStack 50 st_1450 = some st_1500 :=
  iter_step_eq 50 st_1450 st_1500 rfl
private lemma reach_1500 : iterGuardedStack stepStack 1500 s₀ = some st_1500 :=
  iter_add 1450 50 s₀ st_1450 st_1500 reach_1450 ck_1500
private lemma ck_1550 : iterGuardedStack stepStack 50 st_1500 = some st_1550 :=
  iter_step_eq 50 st_1500 st_1550 rfl
private lemma reach_1550 : iterGuardedStack stepStack 1550 s₀ = some st_1550 :=
  iter_add 1500 50 s₀ st_1500 st_1550 reach_1500 ck_1550
private lemma ck_1600 : iterGuardedStack stepStack 50 st_1550 = some st_1600 :=
  iter_step_eq 50 st_1550 st_1600 rfl
private lemma reach_1600 : iterGuardedStack stepStack 1600 s₀ = some st_1600 :=
  iter_add 1550 50 s₀ st_1550 st_1600 reach_1550 ck_1600
private lemma ck_1650 : iterGuardedStack stepStack 50 st_1600 = some st_1650 :=
  iter_step_eq 50 st_1600 st_1650 rfl
private lemma reach_1650 : iterGuardedStack stepStack 1650 s₀ = some st_1650 :=
  iter_add 1600 50 s₀ st_1600 st_1650 reach_1600 ck_1650
private lemma ck_1700 : iterGuardedStack stepStack 50 st_1650 = some st_1700 :=
  iter_step_eq 50 st_1650 st_1700 rfl
private lemma reach_1700 : iterGuardedStack stepStack 1700 s₀ = some st_1700 :=
  iter_add 1650 50 s₀ st_1650 st_1700 reach_1650 ck_1700
private lemma ck_1750 : iterGuardedStack stepStack 50 st_1700 = some st_1750 :=
  iter_step_eq 50 st_1700 st_1750 rfl
private lemma reach_1750 : iterGuardedStack stepStack 1750 s₀ = some st_1750 :=
  iter_add 1700 50 s₀ st_1700 st_1750 reach_1700 ck_1750
private lemma ck_1800 : iterGuardedStack stepStack 50 st_1750 = some st_1800 :=
  iter_step_eq 50 st_1750 st_1800 rfl
private lemma reach_1800 : iterGuardedStack stepStack 1800 s₀ = some st_1800 :=
  iter_add 1750 50 s₀ st_1750 st_1800 reach_1750 ck_1800
private lemma ck_1850 : iterGuardedStack stepStack 50 st_1800 = some st_1850 :=
  iter_step_eq 50 st_1800 st_1850 rfl
private lemma reach_1850 : iterGuardedStack stepStack 1850 s₀ = some st_1850 :=
  iter_add 1800 50 s₀ st_1800 st_1850 reach_1800 ck_1850
private lemma ck_1900 : iterGuardedStack stepStack 50 st_1850 = some st_1900 :=
  iter_step_eq 50 st_1850 st_1900 rfl
private lemma reach_1900 : iterGuardedStack stepStack 1900 s₀ = some st_1900 :=
  iter_add 1850 50 s₀ st_1850 st_1900 reach_1850 ck_1900
private lemma ck_1950 : iterGuardedStack stepStack 50 st_1900 = some st_1950 :=
  iter_step_eq 50 st_1900 st_1950 rfl
private lemma reach_1950 : iterGuardedStack stepStack 1950 s₀ = some st_1950 :=
  iter_add 1900 50 s₀ st_1900 st_1950 reach_1900 ck_1950
private lemma ck_2000 : iterGuardedStack stepStack 50 st_1950 = some st_2000 :=
  iter_step_eq 50 st_1950 st_2000 rfl
private lemma reach_2000 : iterGuardedStack stepStack 2000 s₀ = some st_2000 :=
  iter_add 1950 50 s₀ st_1950 st_2000 reach_1950 ck_2000
private lemma ck_2050 : iterGuardedStack stepStack 50 st_2000 = some st_2050 :=
  iter_step_eq 50 st_2000 st_2050 rfl
private lemma reach_2050 : iterGuardedStack stepStack 2050 s₀ = some st_2050 :=
  iter_add 2000 50 s₀ st_2000 st_2050 reach_2000 ck_2050
private lemma ck_2100 : iterGuardedStack stepStack 50 st_2050 = some st_2100 :=
  iter_step_eq 50 st_2050 st_2100 rfl
private lemma reach_2100 : iterGuardedStack stepStack 2100 s₀ = some st_2100 :=
  iter_add 2050 50 s₀ st_2050 st_2100 reach_2050 ck_2100
private lemma ck_2150 : iterGuardedStack stepStack 50 st_2100 = some st_2150 :=
  iter_step_eq 50 st_2100 st_2150 rfl
private lemma reach_2150 : iterGuardedStack stepStack 2150 s₀ = some st_2150 :=
  iter_add 2100 50 s₀ st_2100 st_2150 reach_2100 ck_2150
private lemma ck_2200 : iterGuardedStack stepStack 50 st_2150 = some st_2200 :=
  iter_step_eq 50 st_2150 st_2200 rfl
private lemma reach_2200 : iterGuardedStack stepStack 2200 s₀ = some st_2200 :=
  iter_add 2150 50 s₀ st_2150 st_2200 reach_2150 ck_2200
private lemma ck_2250 : iterGuardedStack stepStack 50 st_2200 = some st_2250 :=
  iter_step_eq 50 st_2200 st_2250 rfl
private lemma reach_2250 : iterGuardedStack stepStack 2250 s₀ = some st_2250 :=
  iter_add 2200 50 s₀ st_2200 st_2250 reach_2200 ck_2250
private lemma ck_2300 : iterGuardedStack stepStack 50 st_2250 = some st_2300 :=
  iter_step_eq 50 st_2250 st_2300 rfl
private lemma reach_2300 : iterGuardedStack stepStack 2300 s₀ = some st_2300 :=
  iter_add 2250 50 s₀ st_2250 st_2300 reach_2250 ck_2300
private lemma ck_2350 : iterGuardedStack stepStack 50 st_2300 = some st_2350 :=
  iter_step_eq 50 st_2300 st_2350 rfl
private lemma reach_2350 : iterGuardedStack stepStack 2350 s₀ = some st_2350 :=
  iter_add 2300 50 s₀ st_2300 st_2350 reach_2300 ck_2350
private lemma ck_2400 : iterGuardedStack stepStack 50 st_2350 = some st_2400 :=
  iter_step_eq 50 st_2350 st_2400 rfl
private lemma reach_2400 : iterGuardedStack stepStack 2400 s₀ = some st_2400 :=
  iter_add 2350 50 s₀ st_2350 st_2400 reach_2350 ck_2400
private lemma ck_2450 : iterGuardedStack stepStack 50 st_2400 = some st_2450 :=
  iter_step_eq 50 st_2400 st_2450 rfl
private lemma reach_2450 : iterGuardedStack stepStack 2450 s₀ = some st_2450 :=
  iter_add 2400 50 s₀ st_2400 st_2450 reach_2400 ck_2450
private lemma ck_2500 : iterGuardedStack stepStack 50 st_2450 = some st_2500 :=
  iter_step_eq 50 st_2450 st_2500 rfl
private lemma reach_2500 : iterGuardedStack stepStack 2500 s₀ = some st_2500 :=
  iter_add 2450 50 s₀ st_2450 st_2500 reach_2450 ck_2500
private lemma ck_2550 : iterGuardedStack stepStack 50 st_2500 = some st_2550 :=
  iter_step_eq 50 st_2500 st_2550 rfl
private lemma reach_2550 : iterGuardedStack stepStack 2550 s₀ = some st_2550 :=
  iter_add 2500 50 s₀ st_2500 st_2550 reach_2500 ck_2550
private lemma ck_2600 : iterGuardedStack stepStack 50 st_2550 = some st_2600 :=
  iter_step_eq 50 st_2550 st_2600 rfl
private lemma reach_2600 : iterGuardedStack stepStack 2600 s₀ = some st_2600 :=
  iter_add 2550 50 s₀ st_2550 st_2600 reach_2550 ck_2600
private lemma ck_2650 : iterGuardedStack stepStack 50 st_2600 = some st_2650 :=
  iter_step_eq 50 st_2600 st_2650 rfl
private lemma reach_2650 : iterGuardedStack stepStack 2650 s₀ = some st_2650 :=
  iter_add 2600 50 s₀ st_2600 st_2650 reach_2600 ck_2650
private lemma ck_2700 : iterGuardedStack stepStack 50 st_2650 = some st_2700 :=
  iter_step_eq 50 st_2650 st_2700 rfl
private lemma reach_2700 : iterGuardedStack stepStack 2700 s₀ = some st_2700 :=
  iter_add 2650 50 s₀ st_2650 st_2700 reach_2650 ck_2700
private lemma ck_2750 : iterGuardedStack stepStack 50 st_2700 = some st_2750 :=
  iter_step_eq 50 st_2700 st_2750 rfl
private lemma reach_2750 : iterGuardedStack stepStack 2750 s₀ = some st_2750 :=
  iter_add 2700 50 s₀ st_2700 st_2750 reach_2700 ck_2750
private lemma ck_2800 : iterGuardedStack stepStack 50 st_2750 = some st_2800 :=
  iter_step_eq 50 st_2750 st_2800 rfl
private lemma reach_2800 : iterGuardedStack stepStack 2800 s₀ = some st_2800 :=
  iter_add 2750 50 s₀ st_2750 st_2800 reach_2750 ck_2800
private lemma ck_2850 : iterGuardedStack stepStack 50 st_2800 = some st_2850 :=
  iter_step_eq 50 st_2800 st_2850 rfl
private lemma reach_2850 : iterGuardedStack stepStack 2850 s₀ = some st_2850 :=
  iter_add 2800 50 s₀ st_2800 st_2850 reach_2800 ck_2850
private lemma ck_2900 : iterGuardedStack stepStack 50 st_2850 = some st_2900 :=
  iter_step_eq 50 st_2850 st_2900 rfl
private lemma reach_2900 : iterGuardedStack stepStack 2900 s₀ = some st_2900 :=
  iter_add 2850 50 s₀ st_2850 st_2900 reach_2850 ck_2900
private lemma ck_2950 : iterGuardedStack stepStack 50 st_2900 = some st_2950 :=
  iter_step_eq 50 st_2900 st_2950 rfl
private lemma reach_2950 : iterGuardedStack stepStack 2950 s₀ = some st_2950 :=
  iter_add 2900 50 s₀ st_2900 st_2950 reach_2900 ck_2950
private lemma ck_3000 : iterGuardedStack stepStack 50 st_2950 = some st_3000 :=
  iter_step_eq 50 st_2950 st_3000 rfl
private lemma reach_3000 : iterGuardedStack stepStack 3000 s₀ = some st_3000 :=
  iter_add 2950 50 s₀ st_2950 st_3000 reach_2950 ck_3000
private lemma ck_3050 : iterGuardedStack stepStack 50 st_3000 = some st_3050 :=
  iter_step_eq 50 st_3000 st_3050 rfl
private lemma reach_3050 : iterGuardedStack stepStack 3050 s₀ = some st_3050 :=
  iter_add 3000 50 s₀ st_3000 st_3050 reach_3000 ck_3050
private lemma ck_3100 : iterGuardedStack stepStack 50 st_3050 = some st_3100 :=
  iter_step_eq 50 st_3050 st_3100 rfl
private lemma reach_3100 : iterGuardedStack stepStack 3100 s₀ = some st_3100 :=
  iter_add 3050 50 s₀ st_3050 st_3100 reach_3050 ck_3100
private lemma ck_3150 : iterGuardedStack stepStack 50 st_3100 = some st_3150 :=
  iter_step_eq 50 st_3100 st_3150 rfl
private lemma reach_3150 : iterGuardedStack stepStack 3150 s₀ = some st_3150 :=
  iter_add 3100 50 s₀ st_3100 st_3150 reach_3100 ck_3150
private lemma ck_3200 : iterGuardedStack stepStack 50 st_3150 = some st_3200 :=
  iter_step_eq 50 st_3150 st_3200 rfl
private lemma reach_3200 : iterGuardedStack stepStack 3200 s₀ = some st_3200 :=
  iter_add 3150 50 s₀ st_3150 st_3200 reach_3150 ck_3200
private lemma ck_3250 : iterGuardedStack stepStack 50 st_3200 = some st_3250 :=
  iter_step_eq 50 st_3200 st_3250 rfl
private lemma reach_3250 : iterGuardedStack stepStack 3250 s₀ = some st_3250 :=
  iter_add 3200 50 s₀ st_3200 st_3250 reach_3200 ck_3250
private lemma ck_3300 : iterGuardedStack stepStack 50 st_3250 = some st_3300 :=
  iter_step_eq 50 st_3250 st_3300 rfl
private lemma reach_3300 : iterGuardedStack stepStack 3300 s₀ = some st_3300 :=
  iter_add 3250 50 s₀ st_3250 st_3300 reach_3250 ck_3300
private lemma ck_3350 : iterGuardedStack stepStack 50 st_3300 = some st_3350 :=
  iter_step_eq 50 st_3300 st_3350 rfl
private lemma reach_3350 : iterGuardedStack stepStack 3350 s₀ = some st_3350 :=
  iter_add 3300 50 s₀ st_3300 st_3350 reach_3300 ck_3350
private lemma ck_3400 : iterGuardedStack stepStack 50 st_3350 = some st_3400 :=
  iter_step_eq 50 st_3350 st_3400 rfl
private lemma reach_3400 : iterGuardedStack stepStack 3400 s₀ = some st_3400 :=
  iter_add 3350 50 s₀ st_3350 st_3400 reach_3350 ck_3400
private lemma ck_3441 : iterGuardedStack stepStack 41 st_3400 = some st_3441 :=
  iter_step_eq 41 st_3400 st_3441 rfl
private lemma reach_3441 : iterGuardedStack stepStack 3441 s₀ = some st_3441 :=
  iter_add 3400 41 s₀ st_3400 st_3441 reach_3400 ck_3441
private lemma ck_3442 : iterGuardedStack stepStack 1 st_3441 = some st_3442 :=
  iter_step_eq 1 st_3441 st_3442 rfl
private lemma reach_3442 : iterGuardedStack stepStack 3442 s₀ = some st_3442 :=
  iter_add 3441 1 s₀ st_3441 st_3442 reach_3441 ck_3442
private lemma ck_3450 : iterGuardedStack stepStack 8 st_3442 = some st_3450 :=
  iter_step_eq 8 st_3442 st_3450 rfl
private lemma reach_3450 : iterGuardedStack stepStack 3450 s₀ = some st_3450 :=
  iter_add 3442 8 s₀ st_3442 st_3450 reach_3442 ck_3450
private lemma ck_3500 : iterGuardedStack stepStack 50 st_3450 = some st_3500 :=
  iter_step_eq 50 st_3450 st_3500 rfl
private lemma reach_3500 : iterGuardedStack stepStack 3500 s₀ = some st_3500 :=
  iter_add 3450 50 s₀ st_3450 st_3500 reach_3450 ck_3500
private lemma ck_3550 : iterGuardedStack stepStack 50 st_3500 = some st_3550 :=
  iter_step_eq 50 st_3500 st_3550 rfl
private lemma reach_3550 : iterGuardedStack stepStack 3550 s₀ = some st_3550 :=
  iter_add 3500 50 s₀ st_3500 st_3550 reach_3500 ck_3550
private lemma ck_3600 : iterGuardedStack stepStack 50 st_3550 = some st_3600 :=
  iter_step_eq 50 st_3550 st_3600 rfl
private lemma reach_3600 : iterGuardedStack stepStack 3600 s₀ = some st_3600 :=
  iter_add 3550 50 s₀ st_3550 st_3600 reach_3550 ck_3600
private lemma ck_3650 : iterGuardedStack stepStack 50 st_3600 = some st_3650 :=
  iter_step_eq 50 st_3600 st_3650 rfl
private lemma reach_3650 : iterGuardedStack stepStack 3650 s₀ = some st_3650 :=
  iter_add 3600 50 s₀ st_3600 st_3650 reach_3600 ck_3650
private lemma ck_3700 : iterGuardedStack stepStack 50 st_3650 = some st_3700 :=
  iter_step_eq 50 st_3650 st_3700 rfl
private lemma reach_3700 : iterGuardedStack stepStack 3700 s₀ = some st_3700 :=
  iter_add 3650 50 s₀ st_3650 st_3700 reach_3650 ck_3700
private lemma ck_3750 : iterGuardedStack stepStack 50 st_3700 = some st_3750 :=
  iter_step_eq 50 st_3700 st_3750 rfl
private lemma reach_3750 : iterGuardedStack stepStack 3750 s₀ = some st_3750 :=
  iter_add 3700 50 s₀ st_3700 st_3750 reach_3700 ck_3750
private lemma ck_3800 : iterGuardedStack stepStack 50 st_3750 = some st_3800 :=
  iter_step_eq 50 st_3750 st_3800 rfl
private lemma reach_3800 : iterGuardedStack stepStack 3800 s₀ = some st_3800 :=
  iter_add 3750 50 s₀ st_3750 st_3800 reach_3750 ck_3800
private lemma ck_3850 : iterGuardedStack stepStack 50 st_3800 = some st_3850 :=
  iter_step_eq 50 st_3800 st_3850 rfl
private lemma reach_3850 : iterGuardedStack stepStack 3850 s₀ = some st_3850 :=
  iter_add 3800 50 s₀ st_3800 st_3850 reach_3800 ck_3850
private lemma ck_3900 : iterGuardedStack stepStack 50 st_3850 = some st_3900 :=
  iter_step_eq 50 st_3850 st_3900 rfl
private lemma reach_3900 : iterGuardedStack stepStack 3900 s₀ = some st_3900 :=
  iter_add 3850 50 s₀ st_3850 st_3900 reach_3850 ck_3900
private lemma ck_3950 : iterGuardedStack stepStack 50 st_3900 = some st_3950 :=
  iter_step_eq 50 st_3900 st_3950 rfl
private lemma reach_3950 : iterGuardedStack stepStack 3950 s₀ = some st_3950 :=
  iter_add 3900 50 s₀ st_3900 st_3950 reach_3900 ck_3950
private lemma ck_4000 : iterGuardedStack stepStack 50 st_3950 = some st_4000 :=
  iter_step_eq 50 st_3950 st_4000 rfl
private lemma reach_4000 : iterGuardedStack stepStack 4000 s₀ = some st_4000 :=
  iter_add 3950 50 s₀ st_3950 st_4000 reach_3950 ck_4000
private lemma ck_4050 : iterGuardedStack stepStack 50 st_4000 = some st_4050 :=
  iter_step_eq 50 st_4000 st_4050 rfl
private lemma reach_4050 : iterGuardedStack stepStack 4050 s₀ = some st_4050 :=
  iter_add 4000 50 s₀ st_4000 st_4050 reach_4000 ck_4050
private lemma ck_4100 : iterGuardedStack stepStack 50 st_4050 = some st_4100 :=
  iter_step_eq 50 st_4050 st_4100 rfl
private lemma reach_4100 : iterGuardedStack stepStack 4100 s₀ = some st_4100 :=
  iter_add 4050 50 s₀ st_4050 st_4100 reach_4050 ck_4100
private lemma ck_4150 : iterGuardedStack stepStack 50 st_4100 = some st_4150 :=
  iter_step_eq 50 st_4100 st_4150 rfl
private lemma reach_4150 : iterGuardedStack stepStack 4150 s₀ = some st_4150 :=
  iter_add 4100 50 s₀ st_4100 st_4150 reach_4100 ck_4150
private lemma ck_4200 : iterGuardedStack stepStack 50 st_4150 = some st_4200 :=
  iter_step_eq 50 st_4150 st_4200 rfl
private lemma reach_4200 : iterGuardedStack stepStack 4200 s₀ = some st_4200 :=
  iter_add 4150 50 s₀ st_4150 st_4200 reach_4150 ck_4200
private lemma ck_4250 : iterGuardedStack stepStack 50 st_4200 = some st_4250 :=
  iter_step_eq 50 st_4200 st_4250 rfl
private lemma reach_4250 : iterGuardedStack stepStack 4250 s₀ = some st_4250 :=
  iter_add 4200 50 s₀ st_4200 st_4250 reach_4200 ck_4250
private lemma ck_4300 : iterGuardedStack stepStack 50 st_4250 = some st_4300 :=
  iter_step_eq 50 st_4250 st_4300 rfl
private lemma reach_4300 : iterGuardedStack stepStack 4300 s₀ = some st_4300 :=
  iter_add 4250 50 s₀ st_4250 st_4300 reach_4250 ck_4300
private lemma ck_4350 : iterGuardedStack stepStack 50 st_4300 = some st_4350 :=
  iter_step_eq 50 st_4300 st_4350 rfl
private lemma reach_4350 : iterGuardedStack stepStack 4350 s₀ = some st_4350 :=
  iter_add 4300 50 s₀ st_4300 st_4350 reach_4300 ck_4350
private lemma ck_4400 : iterGuardedStack stepStack 50 st_4350 = some st_4400 :=
  iter_step_eq 50 st_4350 st_4400 rfl
private lemma reach_4400 : iterGuardedStack stepStack 4400 s₀ = some st_4400 :=
  iter_add 4350 50 s₀ st_4350 st_4400 reach_4350 ck_4400
private lemma ck_4450 : iterGuardedStack stepStack 50 st_4400 = some st_4450 :=
  iter_step_eq 50 st_4400 st_4450 rfl
private lemma reach_4450 : iterGuardedStack stepStack 4450 s₀ = some st_4450 :=
  iter_add 4400 50 s₀ st_4400 st_4450 reach_4400 ck_4450
private lemma ck_4500 : iterGuardedStack stepStack 50 st_4450 = some st_4500 :=
  iter_step_eq 50 st_4450 st_4500 rfl
private lemma reach_4500 : iterGuardedStack stepStack 4500 s₀ = some st_4500 :=
  iter_add 4450 50 s₀ st_4450 st_4500 reach_4450 ck_4500
private lemma ck_4550 : iterGuardedStack stepStack 50 st_4500 = some st_4550 :=
  iter_step_eq 50 st_4500 st_4550 rfl
private lemma reach_4550 : iterGuardedStack stepStack 4550 s₀ = some st_4550 :=
  iter_add 4500 50 s₀ st_4500 st_4550 reach_4500 ck_4550
private lemma ck_4600 : iterGuardedStack stepStack 50 st_4550 = some st_4600 :=
  iter_step_eq 50 st_4550 st_4600 rfl
private lemma reach_4600 : iterGuardedStack stepStack 4600 s₀ = some st_4600 :=
  iter_add 4550 50 s₀ st_4550 st_4600 reach_4550 ck_4600
private lemma ck_4650 : iterGuardedStack stepStack 50 st_4600 = some st_4650 :=
  iter_step_eq 50 st_4600 st_4650 rfl
private lemma reach_4650 : iterGuardedStack stepStack 4650 s₀ = some st_4650 :=
  iter_add 4600 50 s₀ st_4600 st_4650 reach_4600 ck_4650
private lemma ck_4700 : iterGuardedStack stepStack 50 st_4650 = some st_4700 :=
  iter_step_eq 50 st_4650 st_4700 rfl
private lemma reach_4700 : iterGuardedStack stepStack 4700 s₀ = some st_4700 :=
  iter_add 4650 50 s₀ st_4650 st_4700 reach_4650 ck_4700
private lemma ck_4750 : iterGuardedStack stepStack 50 st_4700 = some st_4750 :=
  iter_step_eq 50 st_4700 st_4750 rfl
private lemma reach_4750 : iterGuardedStack stepStack 4750 s₀ = some st_4750 :=
  iter_add 4700 50 s₀ st_4700 st_4750 reach_4700 ck_4750
private lemma ck_4800 : iterGuardedStack stepStack 50 st_4750 = some st_4800 :=
  iter_step_eq 50 st_4750 st_4800 rfl
private lemma reach_4800 : iterGuardedStack stepStack 4800 s₀ = some st_4800 :=
  iter_add 4750 50 s₀ st_4750 st_4800 reach_4750 ck_4800
private lemma ck_4850 : iterGuardedStack stepStack 50 st_4800 = some st_4850 :=
  iter_step_eq 50 st_4800 st_4850 rfl
private lemma reach_4850 : iterGuardedStack stepStack 4850 s₀ = some st_4850 :=
  iter_add 4800 50 s₀ st_4800 st_4850 reach_4800 ck_4850
private lemma ck_4900 : iterGuardedStack stepStack 50 st_4850 = some st_4900 :=
  iter_step_eq 50 st_4850 st_4900 rfl
private lemma reach_4900 : iterGuardedStack stepStack 4900 s₀ = some st_4900 :=
  iter_add 4850 50 s₀ st_4850 st_4900 reach_4850 ck_4900
private lemma ck_4950 : iterGuardedStack stepStack 50 st_4900 = some st_4950 :=
  iter_step_eq 50 st_4900 st_4950 rfl
private lemma reach_4950 : iterGuardedStack stepStack 4950 s₀ = some st_4950 :=
  iter_add 4900 50 s₀ st_4900 st_4950 reach_4900 ck_4950
private lemma ck_5000 : iterGuardedStack stepStack 50 st_4950 = some st_5000 :=
  iter_step_eq 50 st_4950 st_5000 rfl
private lemma reach_5000 : iterGuardedStack stepStack 5000 s₀ = some st_5000 :=
  iter_add 4950 50 s₀ st_4950 st_5000 reach_4950 ck_5000
private lemma ck_5050 : iterGuardedStack stepStack 50 st_5000 = some st_5050 :=
  iter_step_eq 50 st_5000 st_5050 rfl
private lemma reach_5050 : iterGuardedStack stepStack 5050 s₀ = some st_5050 :=
  iter_add 5000 50 s₀ st_5000 st_5050 reach_5000 ck_5050
private lemma ck_5100 : iterGuardedStack stepStack 50 st_5050 = some st_5100 :=
  iter_step_eq 50 st_5050 st_5100 rfl
private lemma reach_5100 : iterGuardedStack stepStack 5100 s₀ = some st_5100 :=
  iter_add 5050 50 s₀ st_5050 st_5100 reach_5050 ck_5100
private lemma ck_5150 : iterGuardedStack stepStack 50 st_5100 = some st_5150 :=
  iter_step_eq 50 st_5100 st_5150 rfl
private lemma reach_5150 : iterGuardedStack stepStack 5150 s₀ = some st_5150 :=
  iter_add 5100 50 s₀ st_5100 st_5150 reach_5100 ck_5150
private lemma ck_5200 : iterGuardedStack stepStack 50 st_5150 = some st_5200 :=
  iter_step_eq 50 st_5150 st_5200 rfl
private lemma reach_5200 : iterGuardedStack stepStack 5200 s₀ = some st_5200 :=
  iter_add 5150 50 s₀ st_5150 st_5200 reach_5150 ck_5200
private lemma ck_5250 : iterGuardedStack stepStack 50 st_5200 = some st_5250 :=
  iter_step_eq 50 st_5200 st_5250 rfl
private lemma reach_5250 : iterGuardedStack stepStack 5250 s₀ = some st_5250 :=
  iter_add 5200 50 s₀ st_5200 st_5250 reach_5200 ck_5250
private lemma ck_5300 : iterGuardedStack stepStack 50 st_5250 = some st_5300 :=
  iter_step_eq 50 st_5250 st_5300 rfl
private lemma reach_5300 : iterGuardedStack stepStack 5300 s₀ = some st_5300 :=
  iter_add 5250 50 s₀ st_5250 st_5300 reach_5250 ck_5300
private lemma ck_5350 : iterGuardedStack stepStack 50 st_5300 = some st_5350 :=
  iter_step_eq 50 st_5300 st_5350 rfl
private lemma reach_5350 : iterGuardedStack stepStack 5350 s₀ = some st_5350 :=
  iter_add 5300 50 s₀ st_5300 st_5350 reach_5300 ck_5350
private lemma ck_5400 : iterGuardedStack stepStack 50 st_5350 = some st_5400 :=
  iter_step_eq 50 st_5350 st_5400 rfl
private lemma reach_5400 : iterGuardedStack stepStack 5400 s₀ = some st_5400 :=
  iter_add 5350 50 s₀ st_5350 st_5400 reach_5350 ck_5400
private lemma ck_5450 : iterGuardedStack stepStack 50 st_5400 = some st_5450 :=
  iter_step_eq 50 st_5400 st_5450 rfl
private lemma reach_5450 : iterGuardedStack stepStack 5450 s₀ = some st_5450 :=
  iter_add 5400 50 s₀ st_5400 st_5450 reach_5400 ck_5450
private lemma ck_5500 : iterGuardedStack stepStack 50 st_5450 = some st_5500 :=
  iter_step_eq 50 st_5450 st_5500 rfl
private lemma reach_5500 : iterGuardedStack stepStack 5500 s₀ = some st_5500 :=
  iter_add 5450 50 s₀ st_5450 st_5500 reach_5450 ck_5500
private lemma ck_5550 : iterGuardedStack stepStack 50 st_5500 = some st_5550 :=
  iter_step_eq 50 st_5500 st_5550 rfl
private lemma reach_5550 : iterGuardedStack stepStack 5550 s₀ = some st_5550 :=
  iter_add 5500 50 s₀ st_5500 st_5550 reach_5500 ck_5550
private lemma ck_5600 : iterGuardedStack stepStack 50 st_5550 = some st_5600 :=
  iter_step_eq 50 st_5550 st_5600 rfl
private lemma reach_5600 : iterGuardedStack stepStack 5600 s₀ = some st_5600 :=
  iter_add 5550 50 s₀ st_5550 st_5600 reach_5550 ck_5600
private lemma ck_5650 : iterGuardedStack stepStack 50 st_5600 = some st_5650 :=
  iter_step_eq 50 st_5600 st_5650 rfl
private lemma reach_5650 : iterGuardedStack stepStack 5650 s₀ = some st_5650 :=
  iter_add 5600 50 s₀ st_5600 st_5650 reach_5600 ck_5650
private lemma ck_5700 : iterGuardedStack stepStack 50 st_5650 = some st_5700 :=
  iter_step_eq 50 st_5650 st_5700 rfl
private lemma reach_5700 : iterGuardedStack stepStack 5700 s₀ = some st_5700 :=
  iter_add 5650 50 s₀ st_5650 st_5700 reach_5650 ck_5700
private lemma ck_5750 : iterGuardedStack stepStack 50 st_5700 = some st_5750 :=
  iter_step_eq 50 st_5700 st_5750 rfl
private lemma reach_5750 : iterGuardedStack stepStack 5750 s₀ = some st_5750 :=
  iter_add 5700 50 s₀ st_5700 st_5750 reach_5700 ck_5750
private lemma ck_5800 : iterGuardedStack stepStack 50 st_5750 = some st_5800 :=
  iter_step_eq 50 st_5750 st_5800 rfl
private lemma reach_5800 : iterGuardedStack stepStack 5800 s₀ = some st_5800 :=
  iter_add 5750 50 s₀ st_5750 st_5800 reach_5750 ck_5800
private lemma ck_5850 : iterGuardedStack stepStack 50 st_5800 = some st_5850 :=
  iter_step_eq 50 st_5800 st_5850 rfl
private lemma reach_5850 : iterGuardedStack stepStack 5850 s₀ = some st_5850 :=
  iter_add 5800 50 s₀ st_5800 st_5850 reach_5800 ck_5850
private lemma ck_5900 : iterGuardedStack stepStack 50 st_5850 = some st_5900 :=
  iter_step_eq 50 st_5850 st_5900 rfl
private lemma reach_5900 : iterGuardedStack stepStack 5900 s₀ = some st_5900 :=
  iter_add 5850 50 s₀ st_5850 st_5900 reach_5850 ck_5900
private lemma ck_5950 : iterGuardedStack stepStack 50 st_5900 = some st_5950 :=
  iter_step_eq 50 st_5900 st_5950 rfl
private lemma reach_5950 : iterGuardedStack stepStack 5950 s₀ = some st_5950 :=
  iter_add 5900 50 s₀ st_5900 st_5950 reach_5900 ck_5950
private lemma ck_6000 : iterGuardedStack stepStack 50 st_5950 = some st_6000 :=
  iter_step_eq 50 st_5950 st_6000 rfl
private lemma reach_6000 : iterGuardedStack stepStack 6000 s₀ = some st_6000 :=
  iter_add 5950 50 s₀ st_5950 st_6000 reach_5950 ck_6000
private lemma ck_6050 : iterGuardedStack stepStack 50 st_6000 = some st_6050 :=
  iter_step_eq 50 st_6000 st_6050 rfl
private lemma reach_6050 : iterGuardedStack stepStack 6050 s₀ = some st_6050 :=
  iter_add 6000 50 s₀ st_6000 st_6050 reach_6000 ck_6050
private lemma ck_6100 : iterGuardedStack stepStack 50 st_6050 = some st_6100 :=
  iter_step_eq 50 st_6050 st_6100 rfl
private lemma reach_6100 : iterGuardedStack stepStack 6100 s₀ = some st_6100 :=
  iter_add 6050 50 s₀ st_6050 st_6100 reach_6050 ck_6100
private lemma ck_6150 : iterGuardedStack stepStack 50 st_6100 = some st_6150 :=
  iter_step_eq 50 st_6100 st_6150 rfl
private lemma reach_6150 : iterGuardedStack stepStack 6150 s₀ = some st_6150 :=
  iter_add 6100 50 s₀ st_6100 st_6150 reach_6100 ck_6150
private lemma ck_6200 : iterGuardedStack stepStack 50 st_6150 = some st_6200 :=
  iter_step_eq 50 st_6150 st_6200 rfl
private lemma reach_6200 : iterGuardedStack stepStack 6200 s₀ = some st_6200 :=
  iter_add 6150 50 s₀ st_6150 st_6200 reach_6150 ck_6200
private lemma ck_6250 : iterGuardedStack stepStack 50 st_6200 = some st_6250 :=
  iter_step_eq 50 st_6200 st_6250 rfl
private lemma reach_6250 : iterGuardedStack stepStack 6250 s₀ = some st_6250 :=
  iter_add 6200 50 s₀ st_6200 st_6250 reach_6200 ck_6250
private lemma ck_6300 : iterGuardedStack stepStack 50 st_6250 = some st_6300 :=
  iter_step_eq 50 st_6250 st_6300 rfl
private lemma reach_6300 : iterGuardedStack stepStack 6300 s₀ = some st_6300 :=
  iter_add 6250 50 s₀ st_6250 st_6300 reach_6250 ck_6300
private lemma ck_6350 : iterGuardedStack stepStack 50 st_6300 = some st_6350 :=
  iter_step_eq 50 st_6300 st_6350 rfl
private lemma reach_6350 : iterGuardedStack stepStack 6350 s₀ = some st_6350 :=
  iter_add 6300 50 s₀ st_6300 st_6350 reach_6300 ck_6350
private lemma ck_6400 : iterGuardedStack stepStack 50 st_6350 = some st_6400 :=
  iter_step_eq 50 st_6350 st_6400 rfl
private lemma reach_6400 : iterGuardedStack stepStack 6400 s₀ = some st_6400 :=
  iter_add 6350 50 s₀ st_6350 st_6400 reach_6350 ck_6400
private lemma ck_6450 : iterGuardedStack stepStack 50 st_6400 = some st_6450 :=
  iter_step_eq 50 st_6400 st_6450 rfl
private lemma reach_6450 : iterGuardedStack stepStack 6450 s₀ = some st_6450 :=
  iter_add 6400 50 s₀ st_6400 st_6450 reach_6400 ck_6450
private lemma ck_6500 : iterGuardedStack stepStack 50 st_6450 = some st_6500 :=
  iter_step_eq 50 st_6450 st_6500 rfl
private lemma reach_6500 : iterGuardedStack stepStack 6500 s₀ = some st_6500 :=
  iter_add 6450 50 s₀ st_6450 st_6500 reach_6450 ck_6500
private lemma ck_6550 : iterGuardedStack stepStack 50 st_6500 = some st_6550 :=
  iter_step_eq 50 st_6500 st_6550 rfl
private lemma reach_6550 : iterGuardedStack stepStack 6550 s₀ = some st_6550 :=
  iter_add 6500 50 s₀ st_6500 st_6550 reach_6500 ck_6550
private lemma ck_6600 : iterGuardedStack stepStack 50 st_6550 = some st_6600 :=
  iter_step_eq 50 st_6550 st_6600 rfl
private lemma reach_6600 : iterGuardedStack stepStack 6600 s₀ = some st_6600 :=
  iter_add 6550 50 s₀ st_6550 st_6600 reach_6550 ck_6600
private lemma ck_6650 : iterGuardedStack stepStack 50 st_6600 = some st_6650 :=
  iter_step_eq 50 st_6600 st_6650 rfl
private lemma reach_6650 : iterGuardedStack stepStack 6650 s₀ = some st_6650 :=
  iter_add 6600 50 s₀ st_6600 st_6650 reach_6600 ck_6650
private lemma ck_6700 : iterGuardedStack stepStack 50 st_6650 = some st_6700 :=
  iter_step_eq 50 st_6650 st_6700 rfl
private lemma reach_6700 : iterGuardedStack stepStack 6700 s₀ = some st_6700 :=
  iter_add 6650 50 s₀ st_6650 st_6700 reach_6650 ck_6700
private lemma ck_6750 : iterGuardedStack stepStack 50 st_6700 = some st_6750 :=
  iter_step_eq 50 st_6700 st_6750 rfl
private lemma reach_6750 : iterGuardedStack stepStack 6750 s₀ = some st_6750 :=
  iter_add 6700 50 s₀ st_6700 st_6750 reach_6700 ck_6750
private lemma ck_6800 : iterGuardedStack stepStack 50 st_6750 = some st_6800 :=
  iter_step_eq 50 st_6750 st_6800 rfl
private lemma reach_6800 : iterGuardedStack stepStack 6800 s₀ = some st_6800 :=
  iter_add 6750 50 s₀ st_6750 st_6800 reach_6750 ck_6800
private lemma ck_6850 : iterGuardedStack stepStack 50 st_6800 = some st_6850 :=
  iter_step_eq 50 st_6800 st_6850 rfl
private lemma reach_6850 : iterGuardedStack stepStack 6850 s₀ = some st_6850 :=
  iter_add 6800 50 s₀ st_6800 st_6850 reach_6800 ck_6850
private lemma ck_6900 : iterGuardedStack stepStack 50 st_6850 = some st_6900 :=
  iter_step_eq 50 st_6850 st_6900 rfl
private lemma reach_6900 : iterGuardedStack stepStack 6900 s₀ = some st_6900 :=
  iter_add 6850 50 s₀ st_6850 st_6900 reach_6850 ck_6900
private lemma ck_6950 : iterGuardedStack stepStack 50 st_6900 = some st_6950 :=
  iter_step_eq 50 st_6900 st_6950 rfl
private lemma reach_6950 : iterGuardedStack stepStack 6950 s₀ = some st_6950 :=
  iter_add 6900 50 s₀ st_6900 st_6950 reach_6900 ck_6950
private lemma ck_7000 : iterGuardedStack stepStack 50 st_6950 = some st_7000 :=
  iter_step_eq 50 st_6950 st_7000 rfl
private lemma reach_7000 : iterGuardedStack stepStack 7000 s₀ = some st_7000 :=
  iter_add 6950 50 s₀ st_6950 st_7000 reach_6950 ck_7000
private lemma ck_7050 : iterGuardedStack stepStack 50 st_7000 = some st_7050 :=
  iter_step_eq 50 st_7000 st_7050 rfl
private lemma reach_7050 : iterGuardedStack stepStack 7050 s₀ = some st_7050 :=
  iter_add 7000 50 s₀ st_7000 st_7050 reach_7000 ck_7050
private lemma ck_7100 : iterGuardedStack stepStack 50 st_7050 = some st_7100 :=
  iter_step_eq 50 st_7050 st_7100 rfl
private lemma reach_7100 : iterGuardedStack stepStack 7100 s₀ = some st_7100 :=
  iter_add 7050 50 s₀ st_7050 st_7100 reach_7050 ck_7100
private lemma ck_7150 : iterGuardedStack stepStack 50 st_7100 = some st_7150 :=
  iter_step_eq 50 st_7100 st_7150 rfl
private lemma reach_7150 : iterGuardedStack stepStack 7150 s₀ = some st_7150 :=
  iter_add 7100 50 s₀ st_7100 st_7150 reach_7100 ck_7150
private lemma ck_7200 : iterGuardedStack stepStack 50 st_7150 = some st_7200 :=
  iter_step_eq 50 st_7150 st_7200 rfl
private lemma reach_7200 : iterGuardedStack stepStack 7200 s₀ = some st_7200 :=
  iter_add 7150 50 s₀ st_7150 st_7200 reach_7150 ck_7200
private lemma ck_7250 : iterGuardedStack stepStack 50 st_7200 = some st_7250 :=
  iter_step_eq 50 st_7200 st_7250 rfl
private lemma reach_7250 : iterGuardedStack stepStack 7250 s₀ = some st_7250 :=
  iter_add 7200 50 s₀ st_7200 st_7250 reach_7200 ck_7250
private lemma ck_7300 : iterGuardedStack stepStack 50 st_7250 = some st_7300 :=
  iter_step_eq 50 st_7250 st_7300 rfl
private lemma reach_7300 : iterGuardedStack stepStack 7300 s₀ = some st_7300 :=
  iter_add 7250 50 s₀ st_7250 st_7300 reach_7250 ck_7300
private lemma ck_7350 : iterGuardedStack stepStack 50 st_7300 = some st_7350 :=
  iter_step_eq 50 st_7300 st_7350 rfl
private lemma reach_7350 : iterGuardedStack stepStack 7350 s₀ = some st_7350 :=
  iter_add 7300 50 s₀ st_7300 st_7350 reach_7300 ck_7350
private lemma ck_7400 : iterGuardedStack stepStack 50 st_7350 = some st_7400 :=
  iter_step_eq 50 st_7350 st_7400 rfl
private lemma reach_7400 : iterGuardedStack stepStack 7400 s₀ = some st_7400 :=
  iter_add 7350 50 s₀ st_7350 st_7400 reach_7350 ck_7400
private lemma ck_7450 : iterGuardedStack stepStack 50 st_7400 = some st_7450 :=
  iter_step_eq 50 st_7400 st_7450 rfl
private lemma reach_7450 : iterGuardedStack stepStack 7450 s₀ = some st_7450 :=
  iter_add 7400 50 s₀ st_7400 st_7450 reach_7400 ck_7450
private lemma ck_7500 : iterGuardedStack stepStack 50 st_7450 = some st_7500 :=
  iter_step_eq 50 st_7450 st_7500 rfl
private lemma reach_7500 : iterGuardedStack stepStack 7500 s₀ = some st_7500 :=
  iter_add 7450 50 s₀ st_7450 st_7500 reach_7450 ck_7500
private lemma ck_7550 : iterGuardedStack stepStack 50 st_7500 = some st_7550 :=
  iter_step_eq 50 st_7500 st_7550 rfl
private lemma reach_7550 : iterGuardedStack stepStack 7550 s₀ = some st_7550 :=
  iter_add 7500 50 s₀ st_7500 st_7550 reach_7500 ck_7550
private lemma ck_7600 : iterGuardedStack stepStack 50 st_7550 = some st_7600 :=
  iter_step_eq 50 st_7550 st_7600 rfl
private lemma reach_7600 : iterGuardedStack stepStack 7600 s₀ = some st_7600 :=
  iter_add 7550 50 s₀ st_7550 st_7600 reach_7550 ck_7600
private lemma ck_7650 : iterGuardedStack stepStack 50 st_7600 = some st_7650 :=
  iter_step_eq 50 st_7600 st_7650 rfl
private lemma reach_7650 : iterGuardedStack stepStack 7650 s₀ = some st_7650 :=
  iter_add 7600 50 s₀ st_7600 st_7650 reach_7600 ck_7650
private lemma ck_7700 : iterGuardedStack stepStack 50 st_7650 = some st_7700 :=
  iter_step_eq 50 st_7650 st_7700 rfl
private lemma reach_7700 : iterGuardedStack stepStack 7700 s₀ = some st_7700 :=
  iter_add 7650 50 s₀ st_7650 st_7700 reach_7650 ck_7700
private lemma ck_7750 : iterGuardedStack stepStack 50 st_7700 = some st_7750 :=
  iter_step_eq 50 st_7700 st_7750 rfl
private lemma reach_7750 : iterGuardedStack stepStack 7750 s₀ = some st_7750 :=
  iter_add 7700 50 s₀ st_7700 st_7750 reach_7700 ck_7750
private lemma ck_7800 : iterGuardedStack stepStack 50 st_7750 = some st_7800 :=
  iter_step_eq 50 st_7750 st_7800 rfl
private lemma reach_7800 : iterGuardedStack stepStack 7800 s₀ = some st_7800 :=
  iter_add 7750 50 s₀ st_7750 st_7800 reach_7750 ck_7800
private lemma ck_7850 : iterGuardedStack stepStack 50 st_7800 = some st_7850 :=
  iter_step_eq 50 st_7800 st_7850 rfl
private lemma reach_7850 : iterGuardedStack stepStack 7850 s₀ = some st_7850 :=
  iter_add 7800 50 s₀ st_7800 st_7850 reach_7800 ck_7850
private lemma ck_7900 : iterGuardedStack stepStack 50 st_7850 = some st_7900 :=
  iter_step_eq 50 st_7850 st_7900 rfl
private lemma reach_7900 : iterGuardedStack stepStack 7900 s₀ = some st_7900 :=
  iter_add 7850 50 s₀ st_7850 st_7900 reach_7850 ck_7900
private lemma ck_7950 : iterGuardedStack stepStack 50 st_7900 = some st_7950 :=
  iter_step_eq 50 st_7900 st_7950 rfl
private lemma reach_7950 : iterGuardedStack stepStack 7950 s₀ = some st_7950 :=
  iter_add 7900 50 s₀ st_7900 st_7950 reach_7900 ck_7950
private lemma ck_8000 : iterGuardedStack stepStack 50 st_7950 = some st_8000 :=
  iter_step_eq 50 st_7950 st_8000 rfl
private lemma reach_8000 : iterGuardedStack stepStack 8000 s₀ = some st_8000 :=
  iter_add 7950 50 s₀ st_7950 st_8000 reach_7950 ck_8000
private lemma ck_8050 : iterGuardedStack stepStack 50 st_8000 = some st_8050 :=
  iter_step_eq 50 st_8000 st_8050 rfl
private lemma reach_8050 : iterGuardedStack stepStack 8050 s₀ = some st_8050 :=
  iter_add 8000 50 s₀ st_8000 st_8050 reach_8000 ck_8050
private lemma ck_8100 : iterGuardedStack stepStack 50 st_8050 = some st_8100 :=
  iter_step_eq 50 st_8050 st_8100 rfl
private lemma reach_8100 : iterGuardedStack stepStack 8100 s₀ = some st_8100 :=
  iter_add 8050 50 s₀ st_8050 st_8100 reach_8050 ck_8100
private lemma ck_8150 : iterGuardedStack stepStack 50 st_8100 = some st_8150 :=
  iter_step_eq 50 st_8100 st_8150 rfl
private lemma reach_8150 : iterGuardedStack stepStack 8150 s₀ = some st_8150 :=
  iter_add 8100 50 s₀ st_8100 st_8150 reach_8100 ck_8150
private lemma ck_8200 : iterGuardedStack stepStack 50 st_8150 = some st_8200 :=
  iter_step_eq 50 st_8150 st_8200 rfl
private lemma reach_8200 : iterGuardedStack stepStack 8200 s₀ = some st_8200 :=
  iter_add 8150 50 s₀ st_8150 st_8200 reach_8150 ck_8200
private lemma ck_8250 : iterGuardedStack stepStack 50 st_8200 = some st_8250 :=
  iter_step_eq 50 st_8200 st_8250 rfl
private lemma reach_8250 : iterGuardedStack stepStack 8250 s₀ = some st_8250 :=
  iter_add 8200 50 s₀ st_8200 st_8250 reach_8200 ck_8250
private lemma ck_8300 : iterGuardedStack stepStack 50 st_8250 = some st_8300 :=
  iter_step_eq 50 st_8250 st_8300 rfl
private lemma reach_8300 : iterGuardedStack stepStack 8300 s₀ = some st_8300 :=
  iter_add 8250 50 s₀ st_8250 st_8300 reach_8250 ck_8300
private lemma ck_8350 : iterGuardedStack stepStack 50 st_8300 = some st_8350 :=
  iter_step_eq 50 st_8300 st_8350 rfl
private lemma reach_8350 : iterGuardedStack stepStack 8350 s₀ = some st_8350 :=
  iter_add 8300 50 s₀ st_8300 st_8350 reach_8300 ck_8350
private lemma ck_8400 : iterGuardedStack stepStack 50 st_8350 = some st_8400 :=
  iter_step_eq 50 st_8350 st_8400 rfl
private lemma reach_8400 : iterGuardedStack stepStack 8400 s₀ = some st_8400 :=
  iter_add 8350 50 s₀ st_8350 st_8400 reach_8350 ck_8400
private lemma ck_8450 : iterGuardedStack stepStack 50 st_8400 = some st_8450 :=
  iter_step_eq 50 st_8400 st_8450 rfl
private lemma reach_8450 : iterGuardedStack stepStack 8450 s₀ = some st_8450 :=
  iter_add 8400 50 s₀ st_8400 st_8450 reach_8400 ck_8450
private lemma ck_8500 : iterGuardedStack stepStack 50 st_8450 = some st_8500 :=
  iter_step_eq 50 st_8450 st_8500 rfl
private lemma reach_8500 : iterGuardedStack stepStack 8500 s₀ = some st_8500 :=
  iter_add 8450 50 s₀ st_8450 st_8500 reach_8450 ck_8500
private lemma ck_8550 : iterGuardedStack stepStack 50 st_8500 = some st_8550 :=
  iter_step_eq 50 st_8500 st_8550 rfl
private lemma reach_8550 : iterGuardedStack stepStack 8550 s₀ = some st_8550 :=
  iter_add 8500 50 s₀ st_8500 st_8550 reach_8500 ck_8550
private lemma ck_8600 : iterGuardedStack stepStack 50 st_8550 = some st_8600 :=
  iter_step_eq 50 st_8550 st_8600 rfl
private lemma reach_8600 : iterGuardedStack stepStack 8600 s₀ = some st_8600 :=
  iter_add 8550 50 s₀ st_8550 st_8600 reach_8550 ck_8600
private lemma ck_8650 : iterGuardedStack stepStack 50 st_8600 = some st_8650 :=
  iter_step_eq 50 st_8600 st_8650 rfl
private lemma reach_8650 : iterGuardedStack stepStack 8650 s₀ = some st_8650 :=
  iter_add 8600 50 s₀ st_8600 st_8650 reach_8600 ck_8650
private lemma ck_8700 : iterGuardedStack stepStack 50 st_8650 = some st_8700 :=
  iter_step_eq 50 st_8650 st_8700 rfl
private lemma reach_8700 : iterGuardedStack stepStack 8700 s₀ = some st_8700 :=
  iter_add 8650 50 s₀ st_8650 st_8700 reach_8650 ck_8700
private lemma ck_8750 : iterGuardedStack stepStack 50 st_8700 = some st_8750 :=
  iter_step_eq 50 st_8700 st_8750 rfl
private lemma reach_8750 : iterGuardedStack stepStack 8750 s₀ = some st_8750 :=
  iter_add 8700 50 s₀ st_8700 st_8750 reach_8700 ck_8750
private lemma ck_8800 : iterGuardedStack stepStack 50 st_8750 = some st_8800 :=
  iter_step_eq 50 st_8750 st_8800 rfl
private lemma reach_8800 : iterGuardedStack stepStack 8800 s₀ = some st_8800 :=
  iter_add 8750 50 s₀ st_8750 st_8800 reach_8750 ck_8800
private lemma ck_8850 : iterGuardedStack stepStack 50 st_8800 = some st_8850 :=
  iter_step_eq 50 st_8800 st_8850 rfl
private lemma reach_8850 : iterGuardedStack stepStack 8850 s₀ = some st_8850 :=
  iter_add 8800 50 s₀ st_8800 st_8850 reach_8800 ck_8850
private lemma ck_8900 : iterGuardedStack stepStack 50 st_8850 = some st_8900 :=
  iter_step_eq 50 st_8850 st_8900 rfl
private lemma reach_8900 : iterGuardedStack stepStack 8900 s₀ = some st_8900 :=
  iter_add 8850 50 s₀ st_8850 st_8900 reach_8850 ck_8900
private lemma ck_8950 : iterGuardedStack stepStack 50 st_8900 = some st_8950 :=
  iter_step_eq 50 st_8900 st_8950 rfl
private lemma reach_8950 : iterGuardedStack stepStack 8950 s₀ = some st_8950 :=
  iter_add 8900 50 s₀ st_8900 st_8950 reach_8900 ck_8950
private lemma ck_9000 : iterGuardedStack stepStack 50 st_8950 = some st_9000 :=
  iter_step_eq 50 st_8950 st_9000 rfl
private lemma reach_9000 : iterGuardedStack stepStack 9000 s₀ = some st_9000 :=
  iter_add 8950 50 s₀ st_8950 st_9000 reach_8950 ck_9000
private lemma ck_9050 : iterGuardedStack stepStack 50 st_9000 = some st_9050 :=
  iter_step_eq 50 st_9000 st_9050 rfl
private lemma reach_9050 : iterGuardedStack stepStack 9050 s₀ = some st_9050 :=
  iter_add 9000 50 s₀ st_9000 st_9050 reach_9000 ck_9050
private lemma ck_9100 : iterGuardedStack stepStack 50 st_9050 = some st_9100 :=
  iter_step_eq 50 st_9050 st_9100 rfl
private lemma reach_9100 : iterGuardedStack stepStack 9100 s₀ = some st_9100 :=
  iter_add 9050 50 s₀ st_9050 st_9100 reach_9050 ck_9100
private lemma ck_9150 : iterGuardedStack stepStack 50 st_9100 = some st_9150 :=
  iter_step_eq 50 st_9100 st_9150 rfl
private lemma reach_9150 : iterGuardedStack stepStack 9150 s₀ = some st_9150 :=
  iter_add 9100 50 s₀ st_9100 st_9150 reach_9100 ck_9150
private lemma ck_9200 : iterGuardedStack stepStack 50 st_9150 = some st_9200 :=
  iter_step_eq 50 st_9150 st_9200 rfl
private lemma reach_9200 : iterGuardedStack stepStack 9200 s₀ = some st_9200 :=
  iter_add 9150 50 s₀ st_9150 st_9200 reach_9150 ck_9200
private lemma ck_9250 : iterGuardedStack stepStack 50 st_9200 = some st_9250 :=
  iter_step_eq 50 st_9200 st_9250 rfl
private lemma reach_9250 : iterGuardedStack stepStack 9250 s₀ = some st_9250 :=
  iter_add 9200 50 s₀ st_9200 st_9250 reach_9200 ck_9250
private lemma ck_9300 : iterGuardedStack stepStack 50 st_9250 = some st_9300 :=
  iter_step_eq 50 st_9250 st_9300 rfl
private lemma reach_9300 : iterGuardedStack stepStack 9300 s₀ = some st_9300 :=
  iter_add 9250 50 s₀ st_9250 st_9300 reach_9250 ck_9300
private lemma ck_9350 : iterGuardedStack stepStack 50 st_9300 = some st_9350 :=
  iter_step_eq 50 st_9300 st_9350 rfl
private lemma reach_9350 : iterGuardedStack stepStack 9350 s₀ = some st_9350 :=
  iter_add 9300 50 s₀ st_9300 st_9350 reach_9300 ck_9350
private lemma ck_9400 : iterGuardedStack stepStack 50 st_9350 = some st_9400 :=
  iter_step_eq 50 st_9350 st_9400 rfl
private lemma reach_9400 : iterGuardedStack stepStack 9400 s₀ = some st_9400 :=
  iter_add 9350 50 s₀ st_9350 st_9400 reach_9350 ck_9400
private lemma ck_9450 : iterGuardedStack stepStack 50 st_9400 = some st_9450 :=
  iter_step_eq 50 st_9400 st_9450 rfl
private lemma reach_9450 : iterGuardedStack stepStack 9450 s₀ = some st_9450 :=
  iter_add 9400 50 s₀ st_9400 st_9450 reach_9400 ck_9450
private lemma ck_9500 : iterGuardedStack stepStack 50 st_9450 = some st_9500 :=
  iter_step_eq 50 st_9450 st_9500 rfl
private lemma reach_9500 : iterGuardedStack stepStack 9500 s₀ = some st_9500 :=
  iter_add 9450 50 s₀ st_9450 st_9500 reach_9450 ck_9500
private lemma ck_9550 : iterGuardedStack stepStack 50 st_9500 = some st_9550 :=
  iter_step_eq 50 st_9500 st_9550 rfl
private lemma reach_9550 : iterGuardedStack stepStack 9550 s₀ = some st_9550 :=
  iter_add 9500 50 s₀ st_9500 st_9550 reach_9500 ck_9550
private lemma ck_9600 : iterGuardedStack stepStack 50 st_9550 = some st_9600 :=
  iter_step_eq 50 st_9550 st_9600 rfl
private lemma reach_9600 : iterGuardedStack stepStack 9600 s₀ = some st_9600 :=
  iter_add 9550 50 s₀ st_9550 st_9600 reach_9550 ck_9600
private lemma ck_9650 : iterGuardedStack stepStack 50 st_9600 = some st_9650 :=
  iter_step_eq 50 st_9600 st_9650 rfl
private lemma reach_9650 : iterGuardedStack stepStack 9650 s₀ = some st_9650 :=
  iter_add 9600 50 s₀ st_9600 st_9650 reach_9600 ck_9650
private lemma ck_9700 : iterGuardedStack stepStack 50 st_9650 = some st_9700 :=
  iter_step_eq 50 st_9650 st_9700 rfl
private lemma reach_9700 : iterGuardedStack stepStack 9700 s₀ = some st_9700 :=
  iter_add 9650 50 s₀ st_9650 st_9700 reach_9650 ck_9700
private lemma ck_9750 : iterGuardedStack stepStack 50 st_9700 = some st_9750 :=
  iter_step_eq 50 st_9700 st_9750 rfl
private lemma reach_9750 : iterGuardedStack stepStack 9750 s₀ = some st_9750 :=
  iter_add 9700 50 s₀ st_9700 st_9750 reach_9700 ck_9750
private lemma ck_9800 : iterGuardedStack stepStack 50 st_9750 = some st_9800 :=
  iter_step_eq 50 st_9750 st_9800 rfl
private lemma reach_9800 : iterGuardedStack stepStack 9800 s₀ = some st_9800 :=
  iter_add 9750 50 s₀ st_9750 st_9800 reach_9750 ck_9800
private lemma ck_9850 : iterGuardedStack stepStack 50 st_9800 = some st_9850 :=
  iter_step_eq 50 st_9800 st_9850 rfl
private lemma reach_9850 : iterGuardedStack stepStack 9850 s₀ = some st_9850 :=
  iter_add 9800 50 s₀ st_9800 st_9850 reach_9800 ck_9850
private lemma ck_9900 : iterGuardedStack stepStack 50 st_9850 = some st_9900 :=
  iter_step_eq 50 st_9850 st_9900 rfl
private lemma reach_9900 : iterGuardedStack stepStack 9900 s₀ = some st_9900 :=
  iter_add 9850 50 s₀ st_9850 st_9900 reach_9850 ck_9900
private lemma ck_9950 : iterGuardedStack stepStack 50 st_9900 = some st_9950 :=
  iter_step_eq 50 st_9900 st_9950 rfl
private lemma reach_9950 : iterGuardedStack stepStack 9950 s₀ = some st_9950 :=
  iter_add 9900 50 s₀ st_9900 st_9950 reach_9900 ck_9950
private lemma ck_10000 : iterGuardedStack stepStack 50 st_9950 = some st_10000 :=
  iter_step_eq 50 st_9950 st_10000 rfl
private lemma reach_10000 : iterGuardedStack stepStack 10000 s₀ = some st_10000 :=
  iter_add 9950 50 s₀ st_9950 st_10000 reach_9950 ck_10000
private lemma ck_10050 : iterGuardedStack stepStack 50 st_10000 = some st_10050 :=
  iter_step_eq 50 st_10000 st_10050 rfl
private lemma reach_10050 : iterGuardedStack stepStack 10050 s₀ = some st_10050 :=
  iter_add 10000 50 s₀ st_10000 st_10050 reach_10000 ck_10050
private lemma ck_10100 : iterGuardedStack stepStack 50 st_10050 = some st_10100 :=
  iter_step_eq 50 st_10050 st_10100 rfl
private lemma reach_10100 : iterGuardedStack stepStack 10100 s₀ = some st_10100 :=
  iter_add 10050 50 s₀ st_10050 st_10100 reach_10050 ck_10100
private lemma ck_10150 : iterGuardedStack stepStack 50 st_10100 = some st_10150 :=
  iter_step_eq 50 st_10100 st_10150 rfl
private lemma reach_10150 : iterGuardedStack stepStack 10150 s₀ = some st_10150 :=
  iter_add 10100 50 s₀ st_10100 st_10150 reach_10100 ck_10150
private lemma ck_10200 : iterGuardedStack stepStack 50 st_10150 = some st_10200 :=
  iter_step_eq 50 st_10150 st_10200 rfl
private lemma reach_10200 : iterGuardedStack stepStack 10200 s₀ = some st_10200 :=
  iter_add 10150 50 s₀ st_10150 st_10200 reach_10150 ck_10200
private lemma ck_10250 : iterGuardedStack stepStack 50 st_10200 = some st_10250 :=
  iter_step_eq 50 st_10200 st_10250 rfl
private lemma reach_10250 : iterGuardedStack stepStack 10250 s₀ = some st_10250 :=
  iter_add 10200 50 s₀ st_10200 st_10250 reach_10200 ck_10250
private lemma ck_10300 : iterGuardedStack stepStack 50 st_10250 = some st_10300 :=
  iter_step_eq 50 st_10250 st_10300 rfl
private lemma reach_10300 : iterGuardedStack stepStack 10300 s₀ = some st_10300 :=
  iter_add 10250 50 s₀ st_10250 st_10300 reach_10250 ck_10300
private lemma ck_10350 : iterGuardedStack stepStack 50 st_10300 = some st_10350 :=
  iter_step_eq 50 st_10300 st_10350 rfl
private lemma reach_10350 : iterGuardedStack stepStack 10350 s₀ = some st_10350 :=
  iter_add 10300 50 s₀ st_10300 st_10350 reach_10300 ck_10350
private lemma ck_10400 : iterGuardedStack stepStack 50 st_10350 = some st_10400 :=
  iter_step_eq 50 st_10350 st_10400 rfl
private lemma reach_10400 : iterGuardedStack stepStack 10400 s₀ = some st_10400 :=
  iter_add 10350 50 s₀ st_10350 st_10400 reach_10350 ck_10400
private lemma ck_10450 : iterGuardedStack stepStack 50 st_10400 = some st_10450 :=
  iter_step_eq 50 st_10400 st_10450 rfl
private lemma reach_10450 : iterGuardedStack stepStack 10450 s₀ = some st_10450 :=
  iter_add 10400 50 s₀ st_10400 st_10450 reach_10400 ck_10450
private lemma ck_10500 : iterGuardedStack stepStack 50 st_10450 = some st_10500 :=
  iter_step_eq 50 st_10450 st_10500 rfl
private lemma reach_10500 : iterGuardedStack stepStack 10500 s₀ = some st_10500 :=
  iter_add 10450 50 s₀ st_10450 st_10500 reach_10450 ck_10500
private lemma ck_10550 : iterGuardedStack stepStack 50 st_10500 = some st_10550 :=
  iter_step_eq 50 st_10500 st_10550 rfl
private lemma reach_10550 : iterGuardedStack stepStack 10550 s₀ = some st_10550 :=
  iter_add 10500 50 s₀ st_10500 st_10550 reach_10500 ck_10550
private lemma ck_10600 : iterGuardedStack stepStack 50 st_10550 = some st_10600 :=
  iter_step_eq 50 st_10550 st_10600 rfl
private lemma reach_10600 : iterGuardedStack stepStack 10600 s₀ = some st_10600 :=
  iter_add 10550 50 s₀ st_10550 st_10600 reach_10550 ck_10600
private lemma ck_10650 : iterGuardedStack stepStack 50 st_10600 = some st_10650 :=
  iter_step_eq 50 st_10600 st_10650 rfl
private lemma reach_10650 : iterGuardedStack stepStack 10650 s₀ = some st_10650 :=
  iter_add 10600 50 s₀ st_10600 st_10650 reach_10600 ck_10650
private lemma ck_10700 : iterGuardedStack stepStack 50 st_10650 = some st_10700 :=
  iter_step_eq 50 st_10650 st_10700 rfl
private lemma reach_10700 : iterGuardedStack stepStack 10700 s₀ = some st_10700 :=
  iter_add 10650 50 s₀ st_10650 st_10700 reach_10650 ck_10700
private lemma ck_10750 : iterGuardedStack stepStack 50 st_10700 = some st_10750 :=
  iter_step_eq 50 st_10700 st_10750 rfl
private lemma reach_10750 : iterGuardedStack stepStack 10750 s₀ = some st_10750 :=
  iter_add 10700 50 s₀ st_10700 st_10750 reach_10700 ck_10750
private lemma ck_10800 : iterGuardedStack stepStack 50 st_10750 = some st_10800 :=
  iter_step_eq 50 st_10750 st_10800 rfl
private lemma reach_10800 : iterGuardedStack stepStack 10800 s₀ = some st_10800 :=
  iter_add 10750 50 s₀ st_10750 st_10800 reach_10750 ck_10800
private lemma ck_10850 : iterGuardedStack stepStack 50 st_10800 = some st_10850 :=
  iter_step_eq 50 st_10800 st_10850 rfl
private lemma reach_10850 : iterGuardedStack stepStack 10850 s₀ = some st_10850 :=
  iter_add 10800 50 s₀ st_10800 st_10850 reach_10800 ck_10850
private lemma ck_10900 : iterGuardedStack stepStack 50 st_10850 = some st_10900 :=
  iter_step_eq 50 st_10850 st_10900 rfl
private lemma reach_10900 : iterGuardedStack stepStack 10900 s₀ = some st_10900 :=
  iter_add 10850 50 s₀ st_10850 st_10900 reach_10850 ck_10900
private lemma ck_10950 : iterGuardedStack stepStack 50 st_10900 = some st_10950 :=
  iter_step_eq 50 st_10900 st_10950 rfl
private lemma reach_10950 : iterGuardedStack stepStack 10950 s₀ = some st_10950 :=
  iter_add 10900 50 s₀ st_10900 st_10950 reach_10900 ck_10950
private lemma ck_11000 : iterGuardedStack stepStack 50 st_10950 = some st_11000 :=
  iter_step_eq 50 st_10950 st_11000 rfl
private lemma reach_11000 : iterGuardedStack stepStack 11000 s₀ = some st_11000 :=
  iter_add 10950 50 s₀ st_10950 st_11000 reach_10950 ck_11000
private lemma ck_11050 : iterGuardedStack stepStack 50 st_11000 = some st_11050 :=
  iter_step_eq 50 st_11000 st_11050 rfl
private lemma reach_11050 : iterGuardedStack stepStack 11050 s₀ = some st_11050 :=
  iter_add 11000 50 s₀ st_11000 st_11050 reach_11000 ck_11050
private lemma ck_11100 : iterGuardedStack stepStack 50 st_11050 = some st_11100 :=
  iter_step_eq 50 st_11050 st_11100 rfl
private lemma reach_11100 : iterGuardedStack stepStack 11100 s₀ = some st_11100 :=
  iter_add 11050 50 s₀ st_11050 st_11100 reach_11050 ck_11100
private lemma ck_11150 : iterGuardedStack stepStack 50 st_11100 = some st_11150 :=
  iter_step_eq 50 st_11100 st_11150 rfl
private lemma reach_11150 : iterGuardedStack stepStack 11150 s₀ = some st_11150 :=
  iter_add 11100 50 s₀ st_11100 st_11150 reach_11100 ck_11150
private lemma ck_11200 : iterGuardedStack stepStack 50 st_11150 = some st_11200 :=
  iter_step_eq 50 st_11150 st_11200 rfl
private lemma reach_11200 : iterGuardedStack stepStack 11200 s₀ = some st_11200 :=
  iter_add 11150 50 s₀ st_11150 st_11200 reach_11150 ck_11200
private lemma ck_11250 : iterGuardedStack stepStack 50 st_11200 = some st_11250 :=
  iter_step_eq 50 st_11200 st_11250 rfl
private lemma reach_11250 : iterGuardedStack stepStack 11250 s₀ = some st_11250 :=
  iter_add 11200 50 s₀ st_11200 st_11250 reach_11200 ck_11250
private lemma ck_11300 : iterGuardedStack stepStack 50 st_11250 = some st_11300 :=
  iter_step_eq 50 st_11250 st_11300 rfl
private lemma reach_11300 : iterGuardedStack stepStack 11300 s₀ = some st_11300 :=
  iter_add 11250 50 s₀ st_11250 st_11300 reach_11250 ck_11300
private lemma ck_11350 : iterGuardedStack stepStack 50 st_11300 = some st_11350 :=
  iter_step_eq 50 st_11300 st_11350 rfl
private lemma reach_11350 : iterGuardedStack stepStack 11350 s₀ = some st_11350 :=
  iter_add 11300 50 s₀ st_11300 st_11350 reach_11300 ck_11350
private lemma ck_11400 : iterGuardedStack stepStack 50 st_11350 = some st_11400 :=
  iter_step_eq 50 st_11350 st_11400 rfl
private lemma reach_11400 : iterGuardedStack stepStack 11400 s₀ = some st_11400 :=
  iter_add 11350 50 s₀ st_11350 st_11400 reach_11350 ck_11400
private lemma ck_11450 : iterGuardedStack stepStack 50 st_11400 = some st_11450 :=
  iter_step_eq 50 st_11400 st_11450 rfl
private lemma reach_11450 : iterGuardedStack stepStack 11450 s₀ = some st_11450 :=
  iter_add 11400 50 s₀ st_11400 st_11450 reach_11400 ck_11450
private lemma ck_11500 : iterGuardedStack stepStack 50 st_11450 = some st_11500 :=
  iter_step_eq 50 st_11450 st_11500 rfl
private lemma reach_11500 : iterGuardedStack stepStack 11500 s₀ = some st_11500 :=
  iter_add 11450 50 s₀ st_11450 st_11500 reach_11450 ck_11500
private lemma ck_11550 : iterGuardedStack stepStack 50 st_11500 = some st_11550 :=
  iter_step_eq 50 st_11500 st_11550 rfl
private lemma reach_11550 : iterGuardedStack stepStack 11550 s₀ = some st_11550 :=
  iter_add 11500 50 s₀ st_11500 st_11550 reach_11500 ck_11550
private lemma ck_11600 : iterGuardedStack stepStack 50 st_11550 = some st_11600 :=
  iter_step_eq 50 st_11550 st_11600 rfl
private lemma reach_11600 : iterGuardedStack stepStack 11600 s₀ = some st_11600 :=
  iter_add 11550 50 s₀ st_11550 st_11600 reach_11550 ck_11600
private lemma ck_11650 : iterGuardedStack stepStack 50 st_11600 = some st_11650 :=
  iter_step_eq 50 st_11600 st_11650 rfl
private lemma reach_11650 : iterGuardedStack stepStack 11650 s₀ = some st_11650 :=
  iter_add 11600 50 s₀ st_11600 st_11650 reach_11600 ck_11650
private lemma ck_11700 : iterGuardedStack stepStack 50 st_11650 = some st_11700 :=
  iter_step_eq 50 st_11650 st_11700 rfl
private lemma reach_11700 : iterGuardedStack stepStack 11700 s₀ = some st_11700 :=
  iter_add 11650 50 s₀ st_11650 st_11700 reach_11650 ck_11700
private lemma ck_11750 : iterGuardedStack stepStack 50 st_11700 = some st_11750 :=
  iter_step_eq 50 st_11700 st_11750 rfl
private lemma reach_11750 : iterGuardedStack stepStack 11750 s₀ = some st_11750 :=
  iter_add 11700 50 s₀ st_11700 st_11750 reach_11700 ck_11750
private lemma ck_11800 : iterGuardedStack stepStack 50 st_11750 = some st_11800 :=
  iter_step_eq 50 st_11750 st_11800 rfl
private lemma reach_11800 : iterGuardedStack stepStack 11800 s₀ = some st_11800 :=
  iter_add 11750 50 s₀ st_11750 st_11800 reach_11750 ck_11800
private lemma ck_11850 : iterGuardedStack stepStack 50 st_11800 = some st_11850 :=
  iter_step_eq 50 st_11800 st_11850 rfl
private lemma reach_11850 : iterGuardedStack stepStack 11850 s₀ = some st_11850 :=
  iter_add 11800 50 s₀ st_11800 st_11850 reach_11800 ck_11850
private lemma ck_11900 : iterGuardedStack stepStack 50 st_11850 = some st_11900 :=
  iter_step_eq 50 st_11850 st_11900 rfl
private lemma reach_11900 : iterGuardedStack stepStack 11900 s₀ = some st_11900 :=
  iter_add 11850 50 s₀ st_11850 st_11900 reach_11850 ck_11900
private lemma ck_11950 : iterGuardedStack stepStack 50 st_11900 = some st_11950 :=
  iter_step_eq 50 st_11900 st_11950 rfl
private lemma reach_11950 : iterGuardedStack stepStack 11950 s₀ = some st_11950 :=
  iter_add 11900 50 s₀ st_11900 st_11950 reach_11900 ck_11950
private lemma ck_12000 : iterGuardedStack stepStack 50 st_11950 = some st_12000 :=
  iter_step_eq 50 st_11950 st_12000 rfl
private lemma reach_12000 : iterGuardedStack stepStack 12000 s₀ = some st_12000 :=
  iter_add 11950 50 s₀ st_11950 st_12000 reach_11950 ck_12000
private lemma ck_12050 : iterGuardedStack stepStack 50 st_12000 = some st_12050 :=
  iter_step_eq 50 st_12000 st_12050 rfl
private lemma reach_12050 : iterGuardedStack stepStack 12050 s₀ = some st_12050 :=
  iter_add 12000 50 s₀ st_12000 st_12050 reach_12000 ck_12050
private lemma ck_12100 : iterGuardedStack stepStack 50 st_12050 = some st_12100 :=
  iter_step_eq 50 st_12050 st_12100 rfl
private lemma reach_12100 : iterGuardedStack stepStack 12100 s₀ = some st_12100 :=
  iter_add 12050 50 s₀ st_12050 st_12100 reach_12050 ck_12100
private lemma ck_12150 : iterGuardedStack stepStack 50 st_12100 = some st_12150 :=
  iter_step_eq 50 st_12100 st_12150 rfl
private lemma reach_12150 : iterGuardedStack stepStack 12150 s₀ = some st_12150 :=
  iter_add 12100 50 s₀ st_12100 st_12150 reach_12100 ck_12150
private lemma ck_12200 : iterGuardedStack stepStack 50 st_12150 = some st_12200 :=
  iter_step_eq 50 st_12150 st_12200 rfl
private lemma reach_12200 : iterGuardedStack stepStack 12200 s₀ = some st_12200 :=
  iter_add 12150 50 s₀ st_12150 st_12200 reach_12150 ck_12200
private lemma ck_12250 : iterGuardedStack stepStack 50 st_12200 = some st_12250 :=
  iter_step_eq 50 st_12200 st_12250 rfl
private lemma reach_12250 : iterGuardedStack stepStack 12250 s₀ = some st_12250 :=
  iter_add 12200 50 s₀ st_12200 st_12250 reach_12200 ck_12250
private lemma ck_12300 : iterGuardedStack stepStack 50 st_12250 = some st_12300 :=
  iter_step_eq 50 st_12250 st_12300 rfl
private lemma reach_12300 : iterGuardedStack stepStack 12300 s₀ = some st_12300 :=
  iter_add 12250 50 s₀ st_12250 st_12300 reach_12250 ck_12300
private lemma ck_12350 : iterGuardedStack stepStack 50 st_12300 = some st_12350 :=
  iter_step_eq 50 st_12300 st_12350 rfl
private lemma reach_12350 : iterGuardedStack stepStack 12350 s₀ = some st_12350 :=
  iter_add 12300 50 s₀ st_12300 st_12350 reach_12300 ck_12350
private lemma ck_12400 : iterGuardedStack stepStack 50 st_12350 = some st_12400 :=
  iter_step_eq 50 st_12350 st_12400 rfl
private lemma reach_12400 : iterGuardedStack stepStack 12400 s₀ = some st_12400 :=
  iter_add 12350 50 s₀ st_12350 st_12400 reach_12350 ck_12400
private lemma ck_12450 : iterGuardedStack stepStack 50 st_12400 = some st_12450 :=
  iter_step_eq 50 st_12400 st_12450 rfl
private lemma reach_12450 : iterGuardedStack stepStack 12450 s₀ = some st_12450 :=
  iter_add 12400 50 s₀ st_12400 st_12450 reach_12400 ck_12450
private lemma ck_12500 : iterGuardedStack stepStack 50 st_12450 = some st_12500 :=
  iter_step_eq 50 st_12450 st_12500 rfl
private lemma reach_12500 : iterGuardedStack stepStack 12500 s₀ = some st_12500 :=
  iter_add 12450 50 s₀ st_12450 st_12500 reach_12450 ck_12500
private lemma ck_12550 : iterGuardedStack stepStack 50 st_12500 = some st_12550 :=
  iter_step_eq 50 st_12500 st_12550 rfl
private lemma reach_12550 : iterGuardedStack stepStack 12550 s₀ = some st_12550 :=
  iter_add 12500 50 s₀ st_12500 st_12550 reach_12500 ck_12550
private lemma ck_12600 : iterGuardedStack stepStack 50 st_12550 = some st_12600 :=
  iter_step_eq 50 st_12550 st_12600 rfl
private lemma reach_12600 : iterGuardedStack stepStack 12600 s₀ = some st_12600 :=
  iter_add 12550 50 s₀ st_12550 st_12600 reach_12550 ck_12600
private lemma ck_12650 : iterGuardedStack stepStack 50 st_12600 = some st_12650 :=
  iter_step_eq 50 st_12600 st_12650 rfl
private lemma reach_12650 : iterGuardedStack stepStack 12650 s₀ = some st_12650 :=
  iter_add 12600 50 s₀ st_12600 st_12650 reach_12600 ck_12650
private lemma ck_12700 : iterGuardedStack stepStack 50 st_12650 = some st_12700 :=
  iter_step_eq 50 st_12650 st_12700 rfl
private lemma reach_12700 : iterGuardedStack stepStack 12700 s₀ = some st_12700 :=
  iter_add 12650 50 s₀ st_12650 st_12700 reach_12650 ck_12700
private lemma ck_12750 : iterGuardedStack stepStack 50 st_12700 = some st_12750 :=
  iter_step_eq 50 st_12700 st_12750 rfl
private lemma reach_12750 : iterGuardedStack stepStack 12750 s₀ = some st_12750 :=
  iter_add 12700 50 s₀ st_12700 st_12750 reach_12700 ck_12750
private lemma ck_12800 : iterGuardedStack stepStack 50 st_12750 = some st_12800 :=
  iter_step_eq 50 st_12750 st_12800 rfl
private lemma reach_12800 : iterGuardedStack stepStack 12800 s₀ = some st_12800 :=
  iter_add 12750 50 s₀ st_12750 st_12800 reach_12750 ck_12800
private lemma ck_12850 : iterGuardedStack stepStack 50 st_12800 = some st_12850 :=
  iter_step_eq 50 st_12800 st_12850 rfl
private lemma reach_12850 : iterGuardedStack stepStack 12850 s₀ = some st_12850 :=
  iter_add 12800 50 s₀ st_12800 st_12850 reach_12800 ck_12850
private lemma ck_12900 : iterGuardedStack stepStack 50 st_12850 = some st_12900 :=
  iter_step_eq 50 st_12850 st_12900 rfl
private lemma reach_12900 : iterGuardedStack stepStack 12900 s₀ = some st_12900 :=
  iter_add 12850 50 s₀ st_12850 st_12900 reach_12850 ck_12900
private lemma ck_12913 : iterGuardedStack stepStack 13 st_12900 = some st_12913 :=
  iter_step_eq 13 st_12900 st_12913 rfl
private lemma reach_12913 : iterGuardedStack stepStack 12913 s₀ = some st_12913 :=
  iter_add 12900 13 s₀ st_12900 st_12913 reach_12900 ck_12913
private lemma ck_12914 : iterGuardedStack stepStack 1 st_12913 = some st_12914 :=
  iter_step_eq 1 st_12913 st_12914 rfl
private lemma reach_12914 : iterGuardedStack stepStack 12914 s₀ = some st_12914 :=
  iter_add 12913 1 s₀ st_12913 st_12914 reach_12913 ck_12914

private lemma orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have hbl1 : guardedTotalBitLen specL specR st_16 = 13 := rfl
  have hbl2 : guardedTotalBitLen specL specR st_56 = 25 := rfl
  have hlen : st_16.L.length + st_16.R.length = 3 := rfl
  exact ⟨16, 56, st_16, st_56, by omega, by omega, by omega,
    reach_16, reach_56, by omega, by omega, by omega⟩

private lemma orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.L.length ∧
       12 ≤ guardedStackBitLen specL s_nd1.L ∧
       guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L) := by
  have hlen : st_16.L.length = 3 := rfl
  have hbl1 : guardedStackBitLen specL st_16.L = 13 := rfl
  have hbl2 : guardedStackBitLen specL st_68.L = 25 := rfl
  exact ⟨16, 68, st_16, st_68, by omega, by omega, by omega,
    reach_16, reach_68, by omega, by omega, by omega⟩

private lemma orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L50, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨12913, st_12913, st_12914, by omega, reach_12913, step_eq st_12913 st_12914 rfl,
    3, [(.L1, 9), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 15), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L50, 0), (.L1, 0), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 20)], rfl, by omega, ⟨(.L50, 3), rfl⟩⟩

private lemma orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.W, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨3441, st_3441, st_3442, by omega, reach_3441, step_eq st_3441 st_3442 rfl,
    3, [(.O, 17), (.W, 0), (.O, 0)], rfl, by omega, ⟨(.W, 3), rfl⟩⟩

private lemma orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mB1 => exact ⟨0, s₀, by omega, reach_0, rfl⟩
  | mC1 => exact ⟨1, st_1, by omega, reach_1, rfl⟩
  | mB0 => exact ⟨3, st_3, by omega, reach_3, rfl⟩
  | mC0 => exact ⟨4, st_4, by omega, reach_4, rfl⟩
  | mD => exact ⟨8, st_8, by omega, reach_8, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L50, .W,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    nd_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_ND ((evalValid_iff s).mp hv).2.1⟩,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_D ((evalValid_iff s).mp hv).2.2⟩,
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
  load_rle_machine% "1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` admits a verified `HasOneSidedWordStackReduction`. -/
theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target :=
  target_eq_target_tm ▸ has_one_sided_word_stack_reduction_tm

end BusyBeaver.M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_HHH0LC
