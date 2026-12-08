/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC.PriorGuarded

/-!
# Busy Beaver Machine `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# Machine (`1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`) — Official One-Sided Word-Stack Reduction

Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm` (`Option B`)
with ZERO dependency on `PriorGuarded` or `set_option`:
- **3 nullary control modes (`StackMode`, `3 ≤ 6`):** `mDL` (`<{{3}}`), `mAR` (`{{0}}>`),
  `mFR` (`1 >> L {{5}}>`), eliminating 3 raw TM control states (`B = 1`, `C = 2`, `E = 4`;
  witness `q_elim = 1`).
- **Left-side word-stack alphabet (`TokL`, `2 ≤ 5`, nowhere-dense `NoFactor [0, 0, 1]`):**
  `L01 = [0, 1]` (designated `tL`), `L1 = [1]`. All `stride = 1, offset = 1, base = []`.
- **Right-side word-stack alphabet (`TokR`, `3 ≤ 5`, dense binary):**
  `R0 = [0]`, `R1 = [1]`, `R001 = [0, 0, 1]` (designated `tR`). All `stride = 1, offset = 1, base = []`.
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47` on `.leftSide`):**
  every structural invariant is purely local (`winOkL`, `winOkR`, `tailOkR`).
- **Bilateral `PopsTop` multi-cell sweeps on the real blank-tape orbit:**
  - `orbit_word_sweep_L` (`tL = .L01`, `d = 4 ≥ 3`): `k_orbL = 70` (`mDL → mDL`).
  - `orbit_word_sweep_R` (`tR = .R001`, `d = 3 ≥ 3`): `k_orbR = 307` (`mFR → mFR`).
- **Exact halting exit-gate soundness (`step_none_halts`):** `n_h = 1 ≤ 64`.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- ============================================================================

inductive StackMode
  | mDL
  | mAR
  | mFR
  deriving DecidableEq, Repr

inductive TokL
  | L01
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | R001
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL (_ : StackMode) (_ : List (TokL × WordStackCountTag)) : Bool := true

def headOkR (_ : StackMode) (_ : List (TokR × WordStackCountTag)) : Bool := true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L01, _), (.L01, _), _ => false
  | (.L1, _), (.L1, _), _ => false
  | _, _, _ => true

def tailOkL (_ : TokL × WordStackCountTag) : Bool := true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R0, _), (.R0, _), _ => false
  | (.R1, _), (.R1, _), _ => false
  | (.R001, _), (.R001, _), _ => false
  | (.R0, (c, _)), (.R1, _), _ => c.val == 0
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.R0, _) => false
  | _ => true

def trivialDfaL : OneSidedWordStackDfa StackMode TokL TokR 0 where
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
  dfa := .leftSide trivialDfaL

-- ----- Isolated `stepStack` subtree (ZERO reference to `guardSpec` helpers) -----

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, L => (.L1, n) :: L

def pushL01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.L01, d) :: rest => (.L01, d + n + 1) :: rest
  | n + 1, L => (.L01, n) :: L

def rep101List : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L1, 0) :: (.L01, 0) :: rep101List k

def push101Rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, L => rep101List n ++ pushL1 1 (pushL01 1 L)

def pushR001 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.R001, d) :: rest => (.R001, d + n + 1) :: rest
  | n + 1, R => (.R001, n) :: R

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, R => (.R1, n) :: R

def pushR0Raw : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _, [] => []
  | n + 1, (.R0, d) :: rest => (.R0, d + n + 1) :: rest
  | n + 1, R => (.R0, n) :: R

def decR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R1, d) :: rest

def decR001 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R001, d) :: rest

def decL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L1, d) :: rest

def pushR0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _, [] => []
  | n + 1, (.R001, d) :: rest => (.R0, n) :: (.R001, d) :: rest
  | 1, (.R1, d) :: rest => (.R0, 0) :: (.R1, d) :: rest
  | n + 2, (.R1, d) :: rest => pushR0Raw n (pushR001 1 (decR1 d rest))
  | n + 1, (.R0, d) :: (.R1, d₁) :: rest2 =>
      pushR0Raw (d + n) (pushR001 1 (decR1 d₁ rest2))
  | n + 1, (.R0, d) :: rest => (.R0, d + n + 1) :: rest

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mDL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 0)], s.R⟩
      | (.L01, d) :: rest => some ⟨.mDL, rest, pushR1 (2 * (d + 1)) s.R⟩
      | (.L1, d) :: rest => some ⟨.mFR, decL1 d rest, s.R⟩
  | .mFR =>
      match s.R with
      | [] => some ⟨.mDL, s.L, [(.R1, 3)]⟩
      | (.R1, d) :: rest => some ⟨.mDL, s.L, pushR0 2 (decR1 d rest)⟩
      | (.R001, d) :: rest => some ⟨.mFR, push101Rep (d + 1) s.L, rest⟩
      | (.R0, 0) :: (.R1, d₂) :: rest2 =>
          some ⟨.mDL, s.L, pushR1 2 (pushR0 1 (decR1 d₂ rest2))⟩
      | (.R0, 0) :: (.R001, d₂) :: rest2 =>
          some ⟨.mDL, s.L, pushR1 5 (decR001 d₂ rest2)⟩
      | (.R0, 1) :: (.R001, d₂) :: rest2 =>
          some ⟨.mDL, s.L, pushR1 4 (pushR0 1 (pushR1 1 (decR001 d₂ rest2)))⟩
      | (.R0, 2) :: rest =>
          some ⟨.mDL, s.L, pushR1 4 rest⟩
      | (.R0, d + 3) :: rest =>
          some ⟨.mDL, s.L, pushR1 4 ((.R0, d) :: rest)⟩
      | (.R0, _) :: _ => none
  | .mAR =>
      match s.R with
      | [] => some ⟨.mDL, pushL1 2 s.L, [(.R1, 1)]⟩
      | (.R1, d) :: rest => some ⟨.mAR, pushL1 (d + 1) s.L, rest⟩
      | (.R001, d) :: rest => some ⟨.mDL, pushL1 2 s.L, pushR0 1 (decR001 d rest)⟩
      | (.R0, 0) :: (.R001, d₂) :: rest2 =>
          some ⟨.mFR, push101Rep d₂ (pushL1 3 s.L), rest2⟩
      | (.R0, 1) :: (.R001, d₂) :: rest2 =>
          some ⟨.mDL, pushL1 2 s.L, pushR1 3 (decR001 d₂ rest2)⟩
      | (.R0, 2) :: (.R001, d₂) :: rest2 =>
          some ⟨.mDL, pushL1 2 s.L, pushR1 2 (pushR0 1 (pushR1 1 (decR001 d₂ rest2)))⟩
      | (.R0, 3) :: rest =>
          some ⟨.mDL, pushL1 2 s.L, pushR1 2 rest⟩
      | (.R0, d + 4) :: rest =>
          some ⟨.mDL, pushL1 2 s.L, pushR1 2 ((.R0, d) :: rest)⟩
      | (.R0, _) :: _ => none

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L01 => [0, 1]
    | .L1 => [1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0 => [0]
    | .R1 => [1]
    | .R001 => [0, 0, 1]
  stride _ := 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mDL => false
  | .mAR => true
  | .mFR => true

def modePfxL : StackMode → List (Fin 2)
  | .mFR => [1]
  | _ => []

def modePfxR (_ : StackMode) : List (Fin 2) := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mDL => l <{{3}} r
  | .mAR => l {{0}}> r
  | .mFR => ((1 : Fin 2) >> l) {{5}}> r

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Structural Validity Mirrors & `ListBlank` / `^` Algebra
-- ============================================================================

private def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [_] => true
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false
  | _ :: f :: rest => validL (f :: rest)

private def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, _)] => true
  | [(.R001, _)] => true
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R001, _) :: (.R001, _) :: _ => false
  | (.R0, d₁) :: (.R1, d₂) :: rest => (d₁ == 0) && validR ((.R1, d₂) :: rest)
  | _ :: f :: rest => validR (f :: rest)

private theorem validL_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validL (f :: rest) = true → validL rest = true
  | _, [], _ => rfl
  | (.L01, _), (.L01, _) :: _, hv => by nomatch hv
  | (.L1, _), (.L1, _) :: _, hv => by nomatch hv
  | (.L01, _), (.L1, _) :: _, hv => hv
  | (.L1, _), (.L01, _) :: _, hv => hv

private theorem validR_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validR (f :: rest) = true → validR rest = true
  | _, [], _ => rfl
  | (.R0, _), (.R0, _) :: _, hv => by nomatch hv
  | (.R1, _), (.R1, _) :: _, hv => by nomatch hv
  | (.R001, _), (.R001, _) :: _, hv => by nomatch hv
  | (.R0, _), (.R1, _) :: _, hv => (Bool.and_eq_true _ _ |>.mp hv).2
  | (.R0, _), (.R001, _) :: _, hv => hv
  | (.R1, _), (.R0, _) :: _, hv => hv
  | (.R1, _), (.R001, _) :: _, hv => hv
  | (.R001, _), (.R0, _) :: _, hv => hv
  | (.R001, _), (.R1, _) :: _, hv => hv

private theorem min4_eq_zero_iff (d : ℕ) : (min d 4 == 0) = (d == 0) := by
  cases d with
  | zero => rfl
  | succ n =>
      change (min (n + 1) 4 == 0) = false
      have hpos : 0 < min (n + 1) 4 := by omega
      exact beq_false_of_ne (by omega)

private theorem winOkR_eq (t₁ t₂ : TokR) (d₁ d₂ : ℕ)
    (opt : Option (TokR × WordStackCountTag)) :
    winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt =
      match t₁, t₂ with
      | .R0, .R0 => false
      | .R1, .R1 => false
      | .R001, .R001 => false
      | .R0, .R1 => d₁ == 0
      | _, _ => true := by
  cases t₁ <;> cases t₂ <;> first | rfl | exact min4_eq_zero_iff d₁

private theorem checkWinL_eq : ∀ L : List (TokL × ℕ),
    checkWordStackWindows winOkL L = validL L
  | [] => rfl
  | [_] => rfl
  | [(.L01, _), (.L01, _)] => rfl
  | [(.L01, _), (.L1, _)] => rfl
  | [(.L1, _), (.L01, _)] => rfl
  | [(.L1, _), (.L1, _)] => rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinL_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change (winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [ih]
      cases t₁ <;> cases t₂ <;> rfl

private theorem checkTailL_eq : ∀ L : List (TokL × ℕ),
    checkWordStackTail tailOkL L = true
  | [] => rfl
  | [_] => rfl
  | _ :: f :: rest => checkTailL_eq (f :: rest)

private theorem checkWinTailR_eq : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows winOkR R && checkWordStackTail tailOkR R) = validR R
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      change (winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
        tailOkR (t₂, tagWordStackCount d₂)) = validR [(t₁, d₁), (t₂, d₂)]
      rw [winOkR_eq]
      cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkR_eq]
      cases t₁ <;> cases t₂ <;> rfl

private theorem evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = (validL s.L && validR s.R) := by
  have hL := checkWinL_eq s.L
  have htL := checkTailL_eq s.L
  have hR := checkWinTailR_eq s.R
  have hdfa : evalOneSidedDfa trivialDfaL s.mode s.L s.R = true := rfl
  change (true && true &&
    checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R &&
    checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R &&
    evalOneSidedDfa trivialDfaL s.mode s.L s.R) = (validL s.L && validR s.R)
  rw [hL, htL, hdfa, ← hR]
  cases validL s.L <;> cases checkWordStackWindows winOkR s.R <;> cases checkWordStackTail tailOkR s.R <;> rfl

private theorem evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ validL s.L = true ∧ validR s.R = true := by
  rw [evalOneSidedValid_eq, Bool.and_eq_true]

-- Basic `ListBlank` and `^` algebra

private theorem head_default : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem tail_default : (default : ListBlank (Fin 2)).tail = default := rfl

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

private theorem default_nth (n : ℕ) : (default : ListBlank (Fin 2)).nth n = 0 := by
  induction n with
  | zero => rw [ListBlank.nth_zero, head_default]
  | succ _ ih => rw [ListBlank.nth_succ, tail_default]; exact ih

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
private theorem lb_pow_001_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ d) +> t) := rfl

private theorem zeros_pow_default (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih => rw [list_pow_succ_left, append_assoc_lb, ih]; exact zero_cons_default

private theorem lb_cons_inj {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ := by
  have h1 := congrArg ListBlank.head h
  have h2 := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private theorem encL_nil : encGuardedHalf specL [] = default := rfl
private theorem encR_nil : encGuardedHalf specR [] = default := rfl

private theorem encL_cons_L01 (d : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: L) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL L := by
  change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL L = _
  rw [Nat.one_mul]

private theorem encL_cons_L1 (d : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: L) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL L := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL L = _
  rw [Nat.one_mul]

private theorem encR_cons_R0 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: R) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR R := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR R = _
  rw [Nat.one_mul]

private theorem encR_cons_R1 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: R) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR R := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR R = _
  rw [Nat.one_mul]

private theorem encR_cons_R001 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R001, d) :: R) =
      (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR R := by
  change (([0, 0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR R = _
  rw [Nat.one_mul]

private theorem blL_L01 (d : ℕ) : guardedFrameBitLen specL (.L01, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega
private theorem blL_L1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem blR_R0 (d : ℕ) : guardedFrameBitLen specR (.R0, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem blR_R1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem blR_R001 (d : ℕ) : guardedFrameBitLen specR (.R001, d) = 3 * (d + 1) := by
  change 3 * (1 * d + 1) = 3 * (d + 1); omega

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

private theorem merged_L : ∀ {L : List (TokL × ℕ)}, validL L = true → GuardedMergedFrames specL L
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_L (validL_tail hv)⟩
      intro _ heq
      subst heq
      cases t₁ <;> nomatch hv

private theorem merged_R : ∀ {R : List (TokR × ℕ)}, validR R = true → GuardedMergedFrames specR R
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_R (validR_tail hv)⟩
      intro _ heq
      subst heq
      cases t₁ <;> nomatch hv

private theorem noAdjStride0_L : ∀ L : List (TokL × ℕ), NoAdjStride0 specL L
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_L (f :: rest)⟩

private theorem noAdjStride0_R : ∀ R : List (TokR × ℕ), NoAdjStride0 specR R
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_R (f :: rest)⟩

private theorem noTripleCommute_L : ∀ {L : List (TokL × ℕ)}, validL L = true → NoTripleCommute specL L
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_L (validL_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | L01 =>
          cases t₂ with
          | L01 => nomatch hv
          | L1 => exact absurd h12 (by decide)
      | L1 =>
          cases t₂ with
          | L01 => exact absurd h12 (by decide)
          | L1 => nomatch hv

private theorem noTripleCommute_R : ∀ {R : List (TokR × ℕ)}, validR R = true → NoTripleCommute specR R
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
          | R1 => exact absurd h12 (by decide)
          | R001 => exact absurd h12 (by decide)
      | R1 =>
          cases t₂ with
          | R0 => exact absurd h12 (by decide)
          | R1 => nomatch hv
          | R001 => exact absurd h12 (by decide)
      | R001 =>
          cases t₂ with
          | R0 => exact absurd h12 (by decide)
          | R1 => exact absurd h12 (by decide)
          | R001 => nomatch hv

private theorem no3Distinct_L : ∀ L : List (TokL × ℕ), No3DistinctNonPrimGe2 specL L
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private theorem no3Distinct_R : ∀ R : List (TokR × ℕ), No3DistinctNonPrimGe2 specR R
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private theorem anchored_L : ∀ {L : List (TokL × ℕ)}, validL L = true → GuardedAnchoredFrames specL L
  | [], _ => trivial
  | [(t, _)], _ => by
      cases t with
      | L01 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
      | L1 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | _ :: f :: rest, hv => by
      change GuardedAnchoredFrames specL (f :: rest)
      exact anchored_L (validL_tail hv)

private theorem anchored_R : ∀ {R : List (TokR × ℕ)}, validR R = true → GuardedAnchoredFrames specR R
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | R0 => nomatch hv
      | R1 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
      | R001 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | _ :: f :: rest, hv => by
      change GuardedAnchoredFrames specR (f :: rest)
      exact anchored_R (validR_tail hv)

-- Cyclic-shift contradiction helpers for `NoAdjNonPrimRawNonComm`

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

private theorem getElem_pow001 (n i : ℕ) (hi : i < 3 * n) :
    (([0, 0, 1] : List (Fin 2)) ^ n)[i]? = some (if i % 3 = 2 then (1 : Fin 2) else 0) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | i + 3 =>
          change (([0, 0, 1] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 3) % 3 = i % 3 by omega]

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

-- Helper: rotation preserves proper-power-ness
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

-- Pair 1: `([0,1]^(a+1)) ++ ([1]^(b+1))`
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
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp] at hr
    rw [← hr, h0]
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
    · rw [Nat.mod_eq_of_lt hwrap, hget _ hwrap, if_neg (by omega)] at hr2
      nomatch hr2
    · have h2dvd : 2 ∣ u.length := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp_even) hdvd
      have hbe : 1 ≤ b := by omega
      have h_u2 : u[u.length - 2]? = some 1 := by
        rw [hget (u.length - 2) (by omega), if_neg (by omega)]
      have hr3 := rot_getElem hp (i := u.length - 2) (by omega) hrot
      rw [h_u2, show (u.length - 2 + p) % u.length = p - 2 by
        have : u.length - 2 + p = (p - 2) + u.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
        hget (p - 2) (by omega), if_pos (by omega)] at hr3
      have hp2e : (p - 2) % 2 = 0 := by omega
      rw [if_pos hp2e] at hr3; nomatch hr3
  · rw [if_neg h2] at hp_zero; nomatch hp_zero

-- Pair 2: `([1]^(a+1)) ++ ([0,1]^(b+1))`
private theorem not_pp_1_01 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_01_1 b a)

-- Pair 3: `[0] ++ [1]^(b+1)` (`a = 0` forced by `winOkR` for `R0 :: R1`!)
private theorem not_pp_0_1_one (b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ 1 ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([0] : List (Fin 2)) ^ 1 ++ ([1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 1 + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have h0 : u[0]? = some 0 := rfl
  have hp1_val : u[p]? = some 1 := by
    rw [List.getElem?_append_right (by change 1 ≤ p; omega)]
    exact getElem_pow_bit 1 (b + 1) (p - 1) (by omega)
  have hr := rot_getElem hp (i := 0) (by omega) hrot
  rw [Nat.zero_add, Nat.mod_eq_of_lt hp, h0, hp1_val] at hr
  nomatch hr

-- Pair 4: `[1]^(a+1) ++ [0]^(b+1)`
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
  · rw [Nat.mod_eq_of_lt hwrap, hget (a + p) hwrap, if_neg (by omega)] at hra
    nomatch hra
  · have hu1 : u[u.length - 1]? = some 0 := by
      rw [hget (u.length - 1) (by omega), if_neg (by omega)]
    have hr2 := rot_getElem hp (i := u.length - 1) (by omega) hrot
    rw [hu1, show (u.length - 1 + p) % u.length = p - 1 by
      have : u.length - 1 + p = (p - 1) + u.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
      hget (p - 1) (by omega), if_pos (by omega)] at hr2
    nomatch hr2

-- Pair 5: `[0,0,1]^(a+1) ++ [0]^(b+1)`
private theorem not_pp_001_0 (a b : ℕ) :
    gsIsProperPower (([0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 3 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 3 * (a + 1) then (if i % 3 = 2 then (1 : Fin 2) else 0) else 0) := by
    intro i hi
    by_cases hlt : i < 3 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 3; omega),
        getElem_pow001 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 3 ≤ i; omega),
        list_pow_length, getElem_pow_bit 0 (b + 1) _ (by change i - (a + 1) * 3 < b + 1; omega), if_neg hlt]
  have h_last1 : u[3 * (a + 1) - 1]? = some 1 := by
    rw [hget (3 * (a + 1) - 1) (by omega), if_pos (by omega)]
    have : (3 * (a + 1) - 1) % 3 = 2 := by omega
    rw [if_pos this]
  have h_last1_p3 : u[(3 * (a + 1) - 1 + 3) % u.length]? = some 0 := by
    by_cases hlt : 3 * (a + 1) + 2 < u.length
    · rw [show 3 * (a + 1) - 1 + 3 = 3 * (a + 1) + 2 by omega,
        Nat.mod_eq_of_lt hlt, hget _ hlt, if_neg (by omega)]
    · have hmod : (3 * (a + 1) - 1 + 3) % u.length = 2 - (b + 1) := by
        have : 3 * (a + 1) - 1 + 3 = (2 - (b + 1)) + u.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hget (2 - (b + 1)) (by omega), if_pos (by omega)]
      have : (2 - (b + 1)) % 3 ≠ 2 := by omega
      rw [if_neg this]
  set j := (3 * (a + 1) - 1 + p) % u.length
  have hj_lt : j < u.length := Nat.mod_lt _ (by omega)
  have hj_ne : j ≠ 3 * (a + 1) - 1 := by
    intro heq
    by_cases hwrap : 3 * (a + 1) - 1 + p < u.length
    · have hj : j = 3 * (a + 1) - 1 + p := Nat.mod_eq_of_lt hwrap
      omega
    · have hj : j = 3 * (a + 1) - 1 + p - u.length := by
        change (3 * (a + 1) - 1 + p) % u.length = _
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hj1 : u[j]? = some 1 := by
    have hr := rot_getElem hp (i := 3 * (a + 1) - 1) (by omega) hrot
    rw [h_last1] at hr; exact hr.symm
  rw [hget j hj_lt] at hj1
  have hj_in : j < 3 * (a + 1) := by
    by_cases hlt : j < 3 * (a + 1)
    · exact hlt
    · rw [if_neg hlt] at hj1; nomatch hj1
  rw [if_pos hj_in] at hj1
  have hj_mod : j % 3 = 2 := by
    by_cases hm : j % 3 = 2
    · exact hm
    · rw [if_neg hm] at hj1; nomatch hj1
  have hjp3_1 : u[(j + 3) % u.length]? = some 1 := by
    rw [Nat.mod_eq_of_lt (by omega), hget (j + 3) (by omega), if_pos (by omega)]
    have : (j + 3) % 3 = 2 := by omega
    rw [if_pos this]
  have hjp3_0 : u[(j + 3) % u.length]? = some 0 := by
    have hr := rot_getElem hp (i := (3 * (a + 1) - 1 + 3) % u.length) (Nat.mod_lt _ (by omega)) hrot
    rw [h_last1_p3] at hr
    have heq_idx : ((3 * (a + 1) - 1 + 3) % u.length + p) % u.length = (j + 3) % u.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod j 3, show j % u.length = (3 * (a + 1) - 1 + p) % u.length from Nat.mod_mod _ _,
        ← Nat.add_mod]
      congr 1; omega
    rw [heq_idx] at hr; exact hr.symm
  rw [hjp3_1] at hjp3_0; nomatch hjp3_0

-- Pair 6: `[0]^(a+1) ++ [0,0,1]^(b+1)`
private theorem not_pp_0_001 (a b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_001_0 b a)

-- Pair 7: `[0,0,1]^(a+1) ++ [1]^(b+1)`
private theorem not_pp_001_1 (a b : ℕ) :
    gsIsProperPower (([0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 3 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 3 * (a + 1) then (if i % 3 = 2 then (1 : Fin 2) else 0) else 1) := by
    intro i hi
    by_cases hlt : i < 3 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 3; omega),
        getElem_pow001 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 3 ≤ i; omega),
        list_pow_length, getElem_pow_bit 1 (b + 1) _ (by change i - (a + 1) * 3 < b + 1; omega), if_neg hlt]
  have hi0_1 : u[3 * (a + 1) - 1]? = some 1 := by
    rw [hget (3 * (a + 1) - 1) (by omega), if_pos (by omega)]
    have : (3 * (a + 1) - 1) % 3 = 2 := by omega
    rw [if_pos this]
  have hi0_prev : u[3 * (a + 1) - 2]? = some 0 := by
    rw [hget (3 * (a + 1) - 2) (by omega), if_pos (by omega)]
    have : (3 * (a + 1) - 2) % 3 ≠ 2 := by omega
    rw [if_neg this]
  have hi0_next : u[3 * (a + 1)]? = some 1 := by
    rw [hget (3 * (a + 1)) (by omega), if_neg (by omega)]
  set j := (3 * (a + 1) - 1 + p) % u.length
  have hj_lt : j < u.length := Nat.mod_lt _ (by omega)
  have hj_ne : j ≠ 3 * (a + 1) - 1 := by
    intro heq
    by_cases hwrap : 3 * (a + 1) - 1 + p < u.length
    · have hj : j = 3 * (a + 1) - 1 + p := Nat.mod_eq_of_lt hwrap
      omega
    · have hj : j = 3 * (a + 1) - 1 + p - u.length := by
        change (3 * (a + 1) - 1 + p) % u.length = _
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hj_1 : u[j]? = some 1 := by
    have hr := rot_getElem hp (i := 3 * (a + 1) - 1) (by omega) hrot
    rw [hi0_1] at hr; exact hr.symm
  have hj_next : u[(j + 1) % u.length]? = some 1 := by
    have hr := rot_getElem hp (i := 3 * (a + 1)) (by omega) hrot
    rw [hi0_next] at hr
    have heq_idx : (3 * (a + 1) + p) % u.length = (j + 1) % u.length := by
      rw [Nat.add_mod j 1, show j % u.length = (3 * (a + 1) - 1 + p) % u.length from Nat.mod_mod _ _,
        ← Nat.add_mod]
      congr 1; omega
    rw [heq_idx] at hr; exact hr.symm
  have hj_prev : u[(3 * (a + 1) - 2 + p) % u.length]? = some 0 := by
    have hr := rot_getElem hp (i := 3 * (a + 1) - 2) (by omega) hrot
    rw [hi0_prev] at hr; exact hr.symm
  by_cases hj_in : j < 3 * (a + 1)
  · rw [hget j hj_lt, if_pos hj_in] at hj_1
    have hjm : j % 3 = 2 := by
      by_cases hm : j % 3 = 2
      · exact hm
      · rw [if_neg hm] at hj_1; nomatch hj_1
    rw [Nat.mod_eq_of_lt (by omega), hget (j + 1) (by omega), if_pos (by omega)] at hj_next
    have : (j + 1) % 3 ≠ 2 := by omega
    rw [if_neg this] at hj_next; nomatch hj_next
  · have hprev_idx : (3 * (a + 1) - 2 + p) % u.length = j - 1 := by
      have hj_pos : 1 ≤ j := by omega
      by_cases hw : 3 * (a + 1) - 1 + p < u.length
      · rw [Nat.mod_eq_of_lt (by omega)]
        have : j = 3 * (a + 1) - 1 + p := Nat.mod_eq_of_lt hw
        omega
      · have hj_eq : j = 3 * (a + 1) - 1 + p - u.length := by
          change (3 * (a + 1) - 1 + p) % u.length = _
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : 3 * (a + 1) - 2 + p = (j - 1) + u.length := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hprev_idx] at hj_prev
    by_cases hprev_eq : j - 1 = 3 * (a + 1) - 1
    · rw [hprev_eq, hi0_1] at hj_prev; nomatch hj_prev
    · rw [hget (j - 1) (by omega), if_neg (by omega)] at hj_prev; nomatch hj_prev

-- Pair 8: `[1]^(a+1) ++ [0,0,1]^(b+1)`
private theorem not_pp_1_001 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_001_1 b a)

private theorem noAdjNonPrim_L : ∀ {L : List (TokL × ℕ)}, validL L = true → NoAdjNonPrimRawNonComm specL L
  | [], _ => trivial
  | [_], _ => trivial
  | (.L01, _) :: (.L01, _) :: _, hv => by nomatch hv
  | (.L1, _) :: (.L1, _) :: _, hv => by nomatch hv
  | (.L01, a) :: (.L1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (L := (.L1, b) :: rest) hv⟩
      have h1 : specL.word .L01 ^ (specL.stride .L01 * a + specL.offset .L01) ++
          specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
          ([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_01_1 a b hp
  | (.L1, a) :: (.L01, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (L := (.L01, b) :: rest) hv⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .L01 ^ (specL.stride .L01 * b + specL.offset .L01) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_01 a b hp

private theorem noAdjNonPrim_R : ∀ {R : List (TokR × ℕ)}, validR R = true → NoAdjNonPrimRawNonComm specR R
  | [], _ => trivial
  | [_], _ => trivial
  | (.R0, _) :: (.R0, _) :: _, hv => by nomatch hv
  | (.R1, _) :: (.R1, _) :: _, hv => by nomatch hv
  | (.R001, _) :: (.R001, _) :: _, hv => by nomatch hv
  | (.R0, a) :: (.R1, b) :: rest, hv => by
      have ⟨ha0, hvt⟩ := Bool.and_eq_true _ _ |>.mp hv
      have ha : a = 0 := beq_iff_eq.mp ha0
      subst ha
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R hvt⟩
      have h1 : specR.word .R0 ^ (specR.stride .R0 * 0 + specR.offset .R0) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([0] : List (Fin 2)) ^ 1 ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * 0 + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_1_one b hp
  | (.R0, a) :: (.R001, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (R := (.R001, b) :: rest) hv⟩
      have h1 : specR.word .R0 ^ (specR.stride .R0 * a + specR.offset .R0) ++
          specR.word .R001 ^ (specR.stride .R001 * b + specR.offset .R001) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_001 a b hp
  | (.R1, a) :: (.R0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (R := (.R0, b) :: rest) hv⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .R0 ^ (specR.stride .R0 * b + specR.offset .R0) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_0 a b hp
  | (.R1, a) :: (.R001, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (R := (.R001, b) :: rest) hv⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .R001 ^ (specR.stride .R001 * b + specR.offset .R001) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_001 a b hp
  | (.R001, a) :: (.R0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (R := (.R0, b) :: rest) hv⟩
      have h1 : specR.word .R001 ^ (specR.stride .R001 * a + specR.offset .R001) ++
          specR.word .R0 ^ (specR.stride .R0 * b + specR.offset .R0) =
          ([0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_001_0 a b hp
  | (.R001, a) :: (.R1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (R := (.R1, b) :: rest) hv⟩
      have h1 : specR.word .R001 ^ (specR.stride .R001 * a + specR.offset .R001) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_001_1 a b hp

-- `takeNonTwPrefix` unfolding helpers

private theorem takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by
  cases xs <;> rfl

private theorem takeNonTw_L01 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L01 ((.L01, d) :: rest) (f + 1) = [] := by
  change (if specL.word .L01 ≠ specL.word .L01 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private theorem takeNonTw_L1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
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

private theorem takeNonTw_R001 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R001 ((.R001, d) :: rest) (f + 1) = [] := by
  change (if specR.word .R001 ≠ specR.word .R001 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private theorem takeNonTw_R1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R001 ((.R1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R001 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R1 * d + specR.offset .R1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R001 ((.R1, d) :: rest) (f + 1) =
      if specR.word .R1 ≠ specR.word .R001 then
        ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)) ++
          takeNonTwPrefix specR .R001 rest
            (f + 1 - ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R1 ≠ specR.word .R001), he]; rfl

private theorem takeNonTw_R0 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R001 ((.R0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R001 rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R0 * d + specR.offset .R0 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R001 ((.R0, d) :: rest) (f + 1) =
      if specR.word .R0 ≠ specR.word .R001 then
        ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)) ++
          takeNonTwPrefix specR .R001 rest
            (f + 1 - ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R0 ≠ specR.word .R001), he]; rfl

-- `GuardedCoalescedWord` on `L` (`tL = .L01`, non-`L01` prefix is pure `1`s => `No0`)

private def No0 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, xs[i]? ≠ some (0 : Fin 2)

private theorem no0_nil : No0 [] :=
  fun i h => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private theorem no0_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No0 xs) :
    No0 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i hi
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 1 n i hlt] at hi
    nomatch hi
  · rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i; omega),
      list_pow_length] at hi
    exact h _ hi

private theorem no0_take {xs : List (Fin 2)} (h : No0 xs) (n : ℕ) : No0 (xs.take n) := by
  intro i hi
  by_cases hlt : i < n
  · rw [List.getElem?_take_of_lt hlt] at hi; exact h i hi
  · have hnone : (xs.take n)[i]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at hi; nomatch hi

private theorem takeNonTw_L_no0 : ∀ (L : List (TokL × ℕ)) (fuel : ℕ),
    No0 (takeNonTwPrefix specL .L01 L fuel)
  | [], f => by cases f <;> exact no0_nil
  | _ :: _, 0 => no0_nil
  | (.L01, _) :: _, _ + 1 => by rw [takeNonTw_L01]; exact no0_nil
  | (.L1, d) :: rest, f + 1 => by
      rw [takeNonTw_L1]
      intro i hi
      set p := (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)
      by_cases hlt : i < p.length
      · rw [List.getElem?_append_left hlt] at hi
        have hno : No0 p := no0_take (by simpa using no0_pow1 (d + 1) no0_nil) (f + 1)
        exact hno i hi
      · rw [List.getElem?_append_right (by omega)] at hi
        exact takeNonTw_L_no0 rest _ (i - p.length) hi

private theorem coalesced_L : ∀ (L : List (TokL × ℕ)), GuardedCoalescedWord specL .L01 L
  | [] => trivial
  | f :: rest => by
      refine ⟨?_, coalesced_L rest⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_L_no0 (f :: rest) (3 * (specL.word .L01).length)
      have hpow : (specL.word .L01 ^ 2) = [(0 : Fin 2), 1, 0, 1] := rfl
      have h0 : (takeNonTwPrefix specL .L01 (f :: rest) (3 * (specL.word .L01).length))[p.length]? = some (0 : Fin 2) := by
        have hq := congrArg (fun l : List (Fin 2) => l[p.length]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          Nat.sub_self, hpow] at hq
        exact hq.symm
      exact hno p.length h0

-- `GuardedCoalescedWord` on `R` (`tR = .R001`, non-`R001` prefix avoids `[0, 0, 1]`)

private def No001 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 0 ∧ xs[i + 2]? = some 1)

private theorem no001_nil : No001 [] :=
  fun i ⟨h, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private theorem no001_take {xs : List (Fin 2)} (h : No001 xs) (n : ℕ) : No001 (xs.take n) := by
  intro i ⟨h0, h1, h2⟩
  by_cases hi : i + 2 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0
    rw [List.getElem?_take_of_lt (by omega)] at h1
    rw [List.getElem?_take_of_lt hi] at h2
    exact h i ⟨h0, h1, h2⟩
  · have hnone : (xs.take n)[i + 2]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h2; nomatch h2

private theorem no001_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No001 xs) :
    No001 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1, h2⟩
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 1 n i hlt] at h0; nomatch h0
  · rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i; omega), list_pow_length] at h0
    rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i + 1; omega), list_pow_length] at h1
    rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i + 2; omega), list_pow_length] at h2
    change xs[i - n * 1]? = some 0 at h0
    change xs[i + 1 - n * 1]? = some 0 at h1
    change xs[i + 2 - n * 1]? = some 1 at h2
    have e0 : i - n * 1 = i - n := by omega
    have e1 : i + 1 - n * 1 = (i - n) + 1 := by omega
    have e2 : i + 2 - n * 1 = (i - n) + 2 := by omega
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    exact h (i - n) ⟨h0, h1, h2⟩

private theorem no001_cons0 {xs : List (Fin 2)} (h : No001 xs)
    (h01 : ¬ (xs[0]? = some (0 : Fin 2) ∧ xs[1]? = some 1)) :
    No001 ((0 : Fin 2) :: xs) := by
  intro i ⟨ha, hb, hc⟩
  cases i with
  | zero => exact h01 ⟨hb, hc⟩
  | succ i => exact h i ⟨ha, hb, hc⟩

private theorem no001_pow0_only (n : ℕ) : No001 (([0] : List (Fin 2)) ^ n) := by
  intro i ⟨_, _, h2⟩
  by_cases hlt : i + 2 < n
  · rw [getElem_pow_bit 0 n (i + 2) hlt] at h2; nomatch h2
  · rw [List.getElem?_eq_none (by rw [list_pow_length]; change n * 1 ≤ i + 2; omega)] at h2; nomatch h2

private theorem takeNonTw_R_no001 : ∀ (R : List (TokR × ℕ)) (fuel : ℕ),
    validR R = true → No001 (takeNonTwPrefix specR .R001 R fuel)
  | [], f, _ => by cases f <;> exact no001_nil
  | _ :: _, 0, _ => no001_nil
  | (.R001, _) :: _, _ + 1, _ => by rw [takeNonTw_R001]; exact no001_nil
  | (.R1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 1) = 0; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        exact no001_take (by simpa using no001_pow1 (d + 1) no001_nil) (f + 1)
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 1 ≤ f + 1; omega)
        rw [htk]
        have hdec : f + 1 - (([1] : List (Fin 2)) ^ (d + 1)).length < f + 1 := by
          rw [list_pow_length]; change f + 1 - (d + 1) * 1 < f + 1; omega
        exact no001_pow1 (d + 1) (takeNonTw_R_no001 rest _ (validR_tail hv))
  | (.R0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R0]
      cases rest with
      | nil => nomatch hv
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R0 => nomatch hv
          | R001 =>
              have hnil : ∀ m, takeNonTwPrefix specR .R001 ((.R001, dg) :: rest2) m = [] := by
                intro m; cases m with
                | zero => exact takeNonTw_zero _ _ _
                | succ m' => exact takeNonTw_R001 _ _ _
              rw [hnil, List.append_nil]
              exact no001_take (no001_pow0_only (d + 1)) (f + 1)
          | R1 =>
              have ⟨hd0, hvt⟩ := Bool.and_eq_true _ _ |>.mp hv
              have hd : d = 0 := beq_iff_eq.mp hd0
              subst hd
              have htk : (([0] : List (Fin 2)) ^ 1).take (f + 1) = [(0 : Fin 2)] :=
                List.take_of_length_le (by change 1 ≤ f + 1; omega)
              rw [htk]
              change No001 ((0 : Fin 2) :: takeNonTwPrefix specR .R001 ((.R1, dg) :: rest2) (f + 1 - 1))
              rw [show f + 1 - 1 = f by omega]
              refine no001_cons0 (takeNonTw_R_no001 ((.R1, dg) :: rest2) f hvt) ?_
              cases f with
              | zero => rw [takeNonTw_zero]; rintro ⟨h0, _⟩; nomatch h0
              | succ f' =>
                  rw [takeNonTw_R1]
                  rintro ⟨h0, _⟩
                  have hne : 0 < ((([1] : List (Fin 2)) ^ (dg + 1)).take (f' + 1)).length := by
                    rw [List.length_take, list_pow_length]; change 0 < min (f' + 1) ((dg + 1) * 1); omega
                  rw [List.getElem?_append_left hne, List.getElem?_take_of_lt (by omega),
                    getElem_pow_bit 1 (dg + 1) 0 (by omega)] at h0
                  nomatch h0
termination_by _ fuel _ => fuel

private theorem coalesced_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → GuardedCoalescedWord specR .R001 R
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_R (validR_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_R_no001 (f :: rest) (3 * (specR.word .R001).length) hv
      have hpow : (specR.word .R001 ^ 2) = [(0 : Fin 2), 0, 1, 0, 0, 1] := rfl
      have get_eq : ∀ k, k < 3 →
          (takeNonTwPrefix specR .R001 (f :: rest) (3 * (specR.word .R001).length))[p.length + k]? =
            ([(0 : Fin 2), 0, 1, 0, 0, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 6; omega)] at hq
        exact hq.symm
      exact hno p.length ⟨get_eq 0 (by omega), get_eq 1 (by omega), get_eq 2 (by omega)⟩

-- ============================================================================
-- Section 5: Global Injectivity (`evalStackCfg_inj`) & Left Nowhere-Density
-- ============================================================================

-- Left half-tape injectivity (`L01 = [0,1]`, `L1 = [1]`)
private theorem encL_ne_default_of_cons (f : TokL × ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (f :: L) ≠ default := by
  intro heq
  rcases f with ⟨t, d⟩
  cases t with
  | L01 =>
      rw [encL_cons_L01, lb_pow_01_succ] at heq
      have h1 := congrArg (fun t : ListBlank (Fin 2) => t.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at h1
      nomatch h1
  | L1 =>
      rw [encL_cons_L1, lb_pow_1_succ] at heq
      have h0 := congrArg ListBlank.head heq
      rw [ListBlank.head_cons, head_default] at h0
      nomatch h0

private theorem encL_head_zero_of_L01 (d : ℕ) (L : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L01, d) :: L)).head = 0 := by
  rw [encL_cons_L01, lb_pow_01_succ, ListBlank.head_cons]

private theorem encL_head_one_of_L1 (d : ℕ) (L : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L1, d) :: L)).head = 1 := by
  rw [encL_cons_L1, lb_pow_1_succ, ListBlank.head_cons]

private def notHeadL (t : TokL) : List (TokL × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private theorem encL_L01_cancel (d₁ d₂ : ℕ) {L₁ L₂ : List (TokL × ℕ)}
    (h1 : notHeadL .L01 L₁)
    (h2 : notHeadL .L01 L₂)
    (heq : encGuardedHalf specL ((.L01, d₁) :: L₁) = encGuardedHalf specL ((.L01, d₂) :: L₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L01, encL_cons_L01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj heq).2).2⟩
      | succ d₂' =>
          rw [encL_cons_L01, encL_cons_L01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL L₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          cases L₁ with
          | nil =>
              rw [encL_nil] at htail
              have hbad := encL_ne_default_of_cons (.L01, d₂') L₂
              rw [encL_cons_L01] at hbad; exact absurd htail.symm hbad
          | cons g _ =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | L01 => exact False.elim (h1 rfl)
              | L1 =>
                  have hhd := congrArg ListBlank.head htail
                  rw [encL_head_one_of_L1, lb_pow_01_succ, ListBlank.head_cons] at hhd
                  nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L01, encL_cons_L01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL L₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          cases L₂ with
          | nil =>
              rw [encL_nil] at htail
              have hbad := encL_ne_default_of_cons (.L01, d₁') L₁
              rw [encL_cons_L01] at hbad; exact absurd htail hbad
          | cons g _ =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | L01 => exact False.elim (h2 rfl)
              | L1 =>
                  have hhd := congrArg ListBlank.head htail
                  rw [encL_head_one_of_L1, lb_pow_01_succ, ListBlank.head_cons] at hhd
                  nomatch hhd
      | succ d₂' =>
          rw [encL_cons_L01, encL_cons_L01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL L₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL L₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encL_cons_L01, ← encL_cons_L01] at htail
          have ⟨hd, hrest⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hrest⟩

private theorem encL_L1_cancel (d₁ d₂ : ℕ) {L₁ L₂ : List (TokL × ℕ)}
    (h1 : notHeadL .L1 L₁)
    (h2 : notHeadL .L1 L₂)
    (heq : encGuardedHalf specL ((.L1, d₁) :: L₁) = encGuardedHalf specL ((.L1, d₂) :: L₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L1, encL_cons_L1] at heq
          change (1 : Fin 2) >> encGuardedHalf specL L₁ = (1 : Fin 2) >> encGuardedHalf specL L₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encL_cons_L1, encL_cons_L1] at heq
          change (1 : Fin 2) >> encGuardedHalf specL L₁ =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL L₂) at heq
          have htail := (lb_cons_inj heq).2
          have hhd := congrArg ListBlank.head htail
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases L₁ with
          | nil => rw [encL_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | L1 => exact False.elim (h1 rfl)
              | L01 => rw [encL_head_zero_of_L01] at hhd; nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L1, encL_cons_L1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL L₁) =
            (1 : Fin 2) >> encGuardedHalf specL L₂ at heq
          have htail := (lb_cons_inj heq).2
          have hhd := congrArg ListBlank.head htail
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases L₂ with
          | nil => rw [encL_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | L1 => exact False.elim (h2 rfl)
              | L01 => rw [encL_head_zero_of_L01] at hhd; nomatch hhd
      | succ d₂' =>
          rw [encL_cons_L1, encL_cons_L1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL L₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL L₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encL_cons_L1, ← encL_cons_L1] at htail
          have ⟨hd, hrest⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hrest⟩

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encGuardedHalf specL L₁ = encGuardedHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, _, heq => absurd heq.symm (encL_ne_default_of_cons f _)
  | f :: _, [], _, _, heq => absurd heq (encL_ne_default_of_cons f _)
  | (.L01, d₁) :: rest₁, (.L1, d₂) :: rest₂, _, _, heq => by
      have hhd := congrArg ListBlank.head heq
      rw [encL_head_zero_of_L01, encL_head_one_of_L1] at hhd; nomatch hhd
  | (.L1, d₁) :: rest₁, (.L01, d₂) :: rest₂, _, _, heq => by
      have hhd := congrArg ListBlank.head heq
      rw [encL_head_one_of_L1, encL_head_zero_of_L01] at hhd; nomatch hhd
  | (.L01, d₁) :: rest₁, (.L01, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadL .L01 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L01 => nomatch hv1 | L1 => exact fun h => nomatch h
      have h2 : notHeadL .L01 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L01 => nomatch hv2 | L1 => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encL_L01_cancel d₁ d₂ h1 h2 heq
      rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]
  | (.L1, d₁) :: rest₁, (.L1, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadL .L1 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L01 => exact fun h => nomatch h | L1 => nomatch hv1
      have h2 : notHeadL .L1 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L01 => exact fun h => nomatch h | L1 => nomatch hv2
      have ⟨hd, hr⟩ := encL_L1_cancel d₁ d₂ h1 h2 heq
      rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]

-- Right half-tape injectivity (`R0 = [0]`, `R1 = [1]`, `R001 = [0,0,1]`)

private theorem encR_ne_default_of_valid_cons : ∀ {f : TokR × ℕ} {R : List (TokR × ℕ)},
    validR (f :: R) = true → encGuardedHalf specR (f :: R) ≠ default
  | (.R1, d), R, _ => by
      intro heq
      rw [encR_cons_R1, lb_pow_1_succ] at heq
      have h0 := congrArg ListBlank.head heq
      rw [ListBlank.head_cons, head_default] at h0; nomatch h0
  | (.R001, d), R, _ => by
      intro heq
      rw [encR_cons_R001, lb_pow_001_succ] at heq
      have h2 := congrArg (fun t : ListBlank (Fin 2) => t.tail.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.tail_cons, ListBlank.head_cons,
        tail_default, tail_default, head_default] at h2; nomatch h2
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
            rw [ListBlank.tail_cons, tail_default] at ht
            exact ih ht
      have hr := hstrip (d + 1) _ heq
      exact encR_ne_default_of_valid_cons (validR_tail hv) hr

private theorem encR_head_zero_of_R0 (d : ℕ) (R : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R0, d) :: R)).head = 0 := by
  rw [encR_cons_R0, lb_pow_0_succ, ListBlank.head_cons]

private theorem encR_head_one_of_R1 (d : ℕ) (R : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R1, d) :: R)).head = 1 := by
  rw [encR_cons_R1, lb_pow_1_succ, ListBlank.head_cons]

private theorem encR_head_zero_of_R001 (d : ℕ) (R : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R001, d) :: R)).head = 0 := by
  rw [encR_cons_R001, lb_pow_001_succ, ListBlank.head_cons]

private def notHeadR (t : TokR) : List (TokR × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private theorem encR_R1_cancel (d₁ d₂ : ℕ) {R₁ R₂ : List (TokR × ℕ)}
    (h1 : notHeadR .R1 R₁)
    (h2 : notHeadR .R1 R₂)
    (heq : encGuardedHalf specR ((.R1, d₁) :: R₁) = encGuardedHalf specR ((.R1, d₂) :: R₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encR_cons_R1, encR_cons_R1] at heq
          change (1 : Fin 2) >> encGuardedHalf specR R₁ = (1 : Fin 2) >> encGuardedHalf specR R₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encR_cons_R1, encR_cons_R1] at heq
          change (1 : Fin 2) >> encGuardedHalf specR R₁ =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR R₂) at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases R₁ with
          | nil => rw [encR_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | R1 => exact False.elim (h1 rfl)
              | R0 => rw [encR_head_zero_of_R0] at hhd; nomatch hhd
              | R001 => rw [encR_head_zero_of_R001] at hhd; nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encR_cons_R1, encR_cons_R1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR R₁) =
            (1 : Fin 2) >> encGuardedHalf specR R₂ at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases R₂ with
          | nil => rw [encR_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | R1 => exact False.elim (h2 rfl)
              | R0 => rw [encR_head_zero_of_R0] at hhd; nomatch hhd
              | R001 => rw [encR_head_zero_of_R001] at hhd; nomatch hhd
      | succ d₂' =>
          rw [encR_cons_R1, encR_cons_R1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR R₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR R₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encR_cons_R1, ← encR_cons_R1] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encR_R001_cancel (d₁ d₂ : ℕ) {R₁ R₂ : List (TokR × ℕ)}
    (h1 : notHeadR .R001 R₁)
    (h2 : notHeadR .R001 R₂)
    (hv1 : validR R₁ = true) (hv2 : validR R₂ = true)
    (heq : encGuardedHalf specR ((.R001, d₁) :: R₁) = encGuardedHalf specR ((.R001, d₂) :: R₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
  have hnot001 : ∀ {R : List (TokR × ℕ)}, validR R = true →
      notHeadR .R001 R →
      ∀ t, encGuardedHalf specR R = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t → False := by
    intro R hv hnt t h
    cases R with
    | nil =>
        rw [encR_nil] at h
        have h2 := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.head) h
        rw [tail_default, tail_default, head_default, ListBlank.tail_cons, ListBlank.tail_cons, ListBlank.head_cons] at h2
        nomatch h2
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | R001 => exact False.elim (hnt rfl)
        | R1 =>
            have h0 := congrArg ListBlank.head h
            rw [encR_head_one_of_R1] at h0; simp at h0
        | R0 =>
            cases rest with
            | nil => nomatch hv
            | cons g2 rest2 =>
                rcases g2 with ⟨tg2, dg2⟩
                cases tg2 with
                | R0 => nomatch hv
                | R1 =>
                    have hdg0 : dg = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                    subst hdg0
                    rw [encR_cons_R0] at h
                    change (0 : Fin 2) >> encGuardedHalf specR ((.R1, dg2) :: _) = _ at h
                    have h1 := congrArg ListBlank.head (lb_cons_inj h).2
                    rw [encR_head_one_of_R1] at h1; simp at h1
                | R001 =>
                    rw [encR_cons_R0, lb_pow_0_succ] at h
                    have ht1 := (lb_cons_inj h).2
                    cases dg with
                    | zero =>
                        rw [list_pow_zero] at ht1
                        change encGuardedHalf specR ((.R001, dg2) :: _) = (0 : Fin 2) >> (1 : Fin 2) >> t at ht1
                        rw [encR_cons_R001, lb_pow_001_succ] at ht1
                        have h2 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht1
                        rw [ListBlank.tail_cons, ListBlank.head_cons, ListBlank.tail_cons, ListBlank.head_cons] at h2
                        nomatch h2
                    | succ dg' =>
                        rw [lb_pow_0_succ] at ht1
                        have ht2 := (lb_cons_inj ht1).2
                        have h3 : (([0] : List (Fin 2)) ^ dg' +> encGuardedHalf specR ((.R001, dg2) :: rest2)).head = 0 := by
                          cases dg' with
                          | zero => exact encR_head_zero_of_R001 _ _
                          | succ _ => rw [lb_pow_0_succ, ListBlank.head_cons]
                        have h4 := congrArg ListBlank.head ht2
                        rw [h3, ListBlank.head_cons] at h4; nomatch h4
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encR_cons_R001, encR_cons_R001] at heq
          change (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R₁ =
            (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2⟩
      | succ d₂' =>
          rw [encR_cons_R001, encR_cons_R001] at heq
          change (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R₁ =
            (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR R₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
          rw [lb_pow_001_succ] at htail
          exact False.elim (hnot001 hv1 h1 _ htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encR_cons_R001, encR_cons_R001] at heq
          change (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR R₁) =
            (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
          rw [lb_pow_001_succ] at htail
          exact False.elim (hnot001 hv2 h2 _ htail.symm)
      | succ d₂' =>
          rw [encR_cons_R001, encR_cons_R001] at heq
          change (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR R₁) =
            (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR R₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
          rw [← encR_cons_R001, ← encR_cons_R001] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encR_R0_vs_R001_absurd {d₁ d₂ : ℕ} {R₁ R₂ : List (TokR × ℕ)}
    (hv1 : validR ((.R0, d₁) :: R₁) = true)
    (heq : encGuardedHalf specR ((.R0, d₁) :: R₁) = encGuardedHalf specR ((.R001, d₂) :: R₂)) :
    False := by
  cases R₁ with
  | nil => nomatch hv1
  | cons g rest1 =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 => nomatch hv1
      | R1 =>
          have hd0 : d₁ = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hv1).1
          subst hd0
          rw [encR_cons_R0, encR_cons_R001, list_pow_succ_left, append_assoc_lb] at heq
          change (0 : Fin 2) >> encGuardedHalf specR ((.R1, dg) :: rest1) =
            (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> _ at heq
          have h1 := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [encR_head_one_of_R1] at h1; simp at h1
      | R001 =>
          conv_lhs at heq => rw [encR_cons_R0, lb_pow_0_succ]
          conv_rhs at heq => rw [encR_cons_R001, lb_pow_001_succ]
          have ht1 := (lb_cons_inj heq).2
          cases d₁ with
          | zero =>
              rw [list_pow_zero] at ht1
              change encGuardedHalf specR ((.R001, dg) :: rest1) = (0 : Fin 2) >> (1 : Fin 2) >> _ at ht1
              rw [encR_cons_R001, lb_pow_001_succ] at ht1
              have h2 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) ht1
              rw [ListBlank.tail_cons, ListBlank.head_cons, ListBlank.tail_cons, ListBlank.head_cons] at h2
              nomatch h2
          | succ d₁' =>
              rw [lb_pow_0_succ] at ht1
              have ht2 := (lb_cons_inj ht1).2
              have h3 : (([0] : List (Fin 2)) ^ d₁' +> encGuardedHalf specR ((.R001, dg) :: rest1)).head = 0 := by
                cases d₁' with
                | zero => exact encR_head_zero_of_R001 _ _
                | succ _ => rw [lb_pow_0_succ, ListBlank.head_cons]
              have h4 := congrArg ListBlank.head ht2
              rw [h3, ListBlank.head_cons] at h4; nomatch h4

private theorem encR_R0_cancel (d₁ d₂ : ℕ) {R₁ R₂ : List (TokR × ℕ)}
    (hv1 : validR ((.R0, d₁) :: R₁) = true) (hv2 : validR ((.R0, d₂) :: R₂) = true)
    (heq : encGuardedHalf specR ((.R0, d₁) :: R₁) = encGuardedHalf specR ((.R0, d₂) :: R₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
  have h1_not0 : ∀ {d : ℕ} {R : List (TokR × ℕ)}, validR ((.R0, d) :: R) = true →
      match R with
      | (.R1, _) :: _ => d = 0
      | (.R001, _) :: _ => True
      | _ => False := by
    intro d R hv
    cases R with
    | nil => nomatch hv
    | cons g _ =>
        rcases g with ⟨tg, _⟩
        cases tg with
        | R0 => nomatch hv
        | R1 => exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
        | R001 => trivial
  -- Compare heads of `R₁`, `R₂` (must both be `R1` or both `R001`!)
  cases R₁ with
  | nil => nomatch hv1
  | cons g₁ rest₁ =>
      cases R₂ with
      | nil => nomatch hv2
      | cons g₂ rest₂ =>
          rcases g₁ with ⟨tg₁, dg₁⟩
          rcases g₂ with ⟨tg₂, dg₂⟩
          cases tg₁ with
          | R0 => nomatch hv1
          | R1 =>
              have hd1 : d₁ = 0 := h1_not0 hv1
              subst hd1
              cases tg₂ with
              | R0 => nomatch hv2
              | R1 =>
                  have hd2 : d₂ = 0 := h1_not0 hv2
                  subst hd2
                  rw [encR_cons_R0, encR_cons_R0] at heq
                  change (0 : Fin 2) >> encGuardedHalf specR ((.R1, dg₁) :: rest₁) =
                    (0 : Fin 2) >> encGuardedHalf specR ((.R1, dg₂) :: rest₂) at heq
                  exact ⟨rfl, (lb_cons_inj heq).2⟩
              | R001 =>
                  rw [encR_cons_R0, encR_cons_R0, list_pow_succ_left, append_assoc_lb] at heq
                  change (0 : Fin 2) >> encGuardedHalf specR ((.R1, dg₁) :: rest₁) =
                    (0 : Fin 2) >> (([0] : List (Fin 2)) ^ d₂ +> encGuardedHalf specR ((.R001, dg₂) :: rest₂)) at heq
                  have ht := (lb_cons_inj heq).2
                  have hhd := congrArg ListBlank.head ht
                  rw [encR_head_one_of_R1] at hhd
                  have h0 : (([0] : List (Fin 2)) ^ d₂ +> encGuardedHalf specR ((.R001, dg₂) :: rest₂)).head = 0 := by
                    cases d₂ with
                    | zero => exact encR_head_zero_of_R001 _ _
                    | succ _ => rw [lb_pow_0_succ, ListBlank.head_cons]
                  rw [h0] at hhd; nomatch hhd
          | R001 =>
              cases tg₂ with
              | R0 => nomatch hv2
              | R1 =>
                  have hd2 : d₂ = 0 := h1_not0 hv2
                  subst hd2
                  rw [encR_cons_R0, encR_cons_R0, list_pow_succ_left, append_assoc_lb] at heq
                  change (0 : Fin 2) >> (([0] : List (Fin 2)) ^ d₁ +> encGuardedHalf specR ((.R001, dg₁) :: rest₁)) =
                    (0 : Fin 2) >> encGuardedHalf specR ((.R1, dg₂) :: rest₂) at heq
                  have ht := (lb_cons_inj heq).2
                  have hhd := congrArg ListBlank.head ht
                  rw [encR_head_one_of_R1] at hhd
                  have h0 : (([0] : List (Fin 2)) ^ d₁ +> encGuardedHalf specR ((.R001, dg₁) :: rest₁)).head = 0 := by
                    cases d₁ with
                    | zero => exact encR_head_zero_of_R001 _ _
                    | succ _ => rw [lb_pow_0_succ, ListBlank.head_cons]
                  rw [h0] at hhd; nomatch hhd
              | R001 =>
                  -- Both tails start with `R001` (`001...`), so peeling leading `0`s directly matches `d₁` and `d₂`!
                  induction d₁ generalizing d₂ with
                  | zero =>
                      cases d₂ with
                      | zero =>
                          rw [encR_cons_R0, encR_cons_R0] at heq
                          change (0 : Fin 2) >> encGuardedHalf specR ((.R001, dg₁) :: rest₁) =
                            (0 : Fin 2) >> encGuardedHalf specR ((.R001, dg₂) :: rest₂) at heq
                          exact ⟨rfl, (lb_cons_inj heq).2⟩
                      | succ d₂' =>
                          rw [encR_cons_R0, encR_cons_R0] at heq
                          change (0 : Fin 2) >> encGuardedHalf specR ((.R001, dg₁) :: rest₁) =
                            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR ((.R001, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encR_cons_R0] at ht
                          have hv2' : validR ((.R0, d₂') :: (.R001, dg₂) :: rest₂) = true := hv2
                          exact False.elim (encR_R0_vs_R001_absurd hv2' ht.symm)
                  | succ d₁' ih =>
                      cases d₂ with
                      | zero =>
                          rw [encR_cons_R0, encR_cons_R0] at heq
                          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR ((.R001, dg₁) :: rest₁)) =
                            (0 : Fin 2) >> encGuardedHalf specR ((.R001, dg₂) :: rest₂) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encR_cons_R0] at ht
                          have hv1' : validR ((.R0, d₁') :: (.R001, dg₁) :: rest₁) = true := hv1
                          exact False.elim (encR_R0_vs_R001_absurd hv1' ht)
                      | succ d₂' =>
                          rw [encR_cons_R0, encR_cons_R0] at heq
                          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR ((.R001, dg₁) :: rest₁)) =
                            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR ((.R001, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encR_cons_R0, ← encR_cons_R0] at ht
                          have ⟨hd, hr⟩ := ih d₂' hv1 hv2 ht
                          exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    validR R₁ = true → validR R₂ = true →
    encGuardedHalf specR R₁ = encGuardedHalf specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], f :: rest, _, hv2, heq => absurd heq.symm (encR_ne_default_of_valid_cons hv2)
  | f :: rest, [], hv1, _, heq => absurd heq (encR_ne_default_of_valid_cons hv1)
  | (.R1, d₁) :: rest₁, (.R0, d₂) :: rest₂, _, _, heq => by
      have h := congrArg ListBlank.head heq
      rw [encR_head_one_of_R1, encR_head_zero_of_R0] at h; nomatch h
  | (.R1, d₁) :: rest₁, (.R001, d₂) :: rest₂, _, _, heq => by
      have h := congrArg ListBlank.head heq
      rw [encR_head_one_of_R1, encR_head_zero_of_R001] at h; nomatch h
  | (.R0, d₁) :: rest₁, (.R1, d₂) :: rest₂, _, _, heq => by
      have h := congrArg ListBlank.head heq
      rw [encR_head_zero_of_R0, encR_head_one_of_R1] at h; nomatch h
  | (.R001, d₁) :: rest₁, (.R1, d₂) :: rest₂, _, _, heq => by
      have h := congrArg ListBlank.head heq
      rw [encR_head_zero_of_R001, encR_head_one_of_R1] at h; nomatch h
  | (.R0, d₁) :: rest₁, (.R001, d₂) :: rest₂, hv1, _, heq =>
      False.elim (encR_R0_vs_R001_absurd hv1 heq)
  | (.R001, d₁) :: rest₁, (.R0, d₂) :: rest₂, _, hv2, heq =>
      False.elim (encR_R0_vs_R001_absurd hv2 heq.symm)
  | (.R1, d₁) :: rest₁, (.R1, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadR .R1 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => exact fun h => nomatch h | R1 => nomatch hv1 | R001 => exact fun h => nomatch h
      have h2 : notHeadR .R1 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => exact fun h => nomatch h | R1 => nomatch hv2 | R001 => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encR_R1_cancel d₁ d₂ h1 h2 heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]
  | (.R001, d₁) :: rest₁, (.R001, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadR .R001 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => exact fun h => nomatch h | R1 => exact fun h => nomatch h | R001 => nomatch hv1
      have h2 : notHeadR .R001 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => exact fun h => nomatch h | R1 => exact fun h => nomatch h | R001 => nomatch hv2
      have ⟨hd, hr⟩ := encR_R001_cancel d₁ d₂ h1 h2 (validR_tail hv1) (validR_tail hv2) heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]
  | (.R0, d₁) :: rest₁, (.R0, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encR_R0_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]

private theorem listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private theorem evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv1 hv2 heq
  have ⟨hvL1, hvR1⟩ := (evalValid_iff _).mp hv1
  have ⟨hvL2, hvR2⟩ := (evalValid_iff _).mp hv2
  dsimp only at hvL1 hvR1 hvL2 hvR2
  cases m₁ with
  | mDL =>
      cases m₂ with
      | mDL =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.left) heq)
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            congrArg (fun c => c.tape.right) heq
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mAR => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFR => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mAR =>
      cases m₂ with
      | mDL => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mAR =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            congrArg (fun c => c.tape.left) heq
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.right) heq)
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mFR => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mFR =>
      cases m₂ with
      | mDL => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mAR => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFR =>
          simp only [evalStackCfg] at heq
          have hL1 : (1 : Fin 2) >> encGuardedHalf specL L₁ = (1 : Fin 2) >> encGuardedHalf specL L₂ :=
            congrArg (fun c => c.tape.left) heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := (lb_cons_inj hL1).2
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.right) heq)
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]

-- Left half-tape constructive nowhere-density (`NoFactor [0, 0, 1]`)

private def No001LB (t : ListBlank (Fin 2)) : Prop :=
  ∀ pos : ℕ, ¬ (t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)

private theorem no001LB_default : No001LB (default : ListBlank (Fin 2)) := by
  intro pos ⟨_, _, h2⟩
  rw [default_nth] at h2; nomatch h2

private theorem nth_cons_zero (a : Fin 2) (t : ListBlank (Fin 2)) : (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]
private theorem nth_cons_succ (a : Fin 2) (t : ListBlank (Fin 2)) (n : ℕ) :
    (a >> t).nth (n + 1) = t.nth n := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem no001LB_cons1 {t : ListBlank (Fin 2)} (h : No001LB t) : No001LB ((1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero => rw [nth_cons_zero] at h0; nomatch h0
  | succ pos =>
      rw [nth_cons_succ] at h0
      rw [nth_cons_succ] at h1
      rw [show pos + 1 + 2 = (pos + 2) + 1 by omega, nth_cons_succ] at h2
      exact h pos ⟨h0, h1, h2⟩

private theorem no001LB_pow1 (n : ℕ) {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((([1] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      rw [lb_pow_1_succ]
      exact no001LB_cons1 ih

private theorem no001LB_cons01 {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((0 : Fin 2) >> (1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => rw [nth_cons_succ, nth_cons_zero] at h1; nomatch h1
  | 1 => rw [nth_cons_succ, nth_cons_zero] at h0; nomatch h0
  | pos + 2 =>
      rw [nth_cons_succ, nth_cons_succ] at h0
      rw [show pos + 2 + 1 = (pos + 1) + 2 by omega, nth_cons_succ, nth_cons_succ] at h1
      rw [show pos + 2 + 2 = (pos + 2) + 2 by omega, nth_cons_succ, nth_cons_succ] at h2
      exact h pos ⟨h0, h1, h2⟩

private theorem no001LB_pow01 (n : ℕ) {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((([0, 1] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      rw [lb_pow_01_succ]
      exact no001LB_cons01 ih

private theorem no001LB_encL : ∀ L : List (TokL × ℕ), No001LB (encGuardedHalf specL L)
  | [] => no001LB_default
  | (.L01, d) :: ls => by rw [encL_cons_L01]; exact no001LB_pow01 (d + 1) (no001LB_encL ls)
  | (.L1, d) :: ls => by rw [encL_cons_L1]; exact no001LB_pow1 (d + 1) (no001LB_encL ls)

private theorem left_truly_nowhere_dense :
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

-- `pushL1`
private theorem validL_pushL1 (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL1 n L) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases L with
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

private theorem encL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL1 n L) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => simp only [pushL1]; rw [encL_cons_L1, encL_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushL1]; rw [encL_cons_L1, encL_cons_L1,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add, append_assoc_lb]
          | L01 => simp only [pushL1]; rw [encL_cons_L1]

private theorem blL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL1 n L) = n + guardedStackBitLen specL L := by
  cases n with
  | zero => simp [pushL1]
  | succ n' =>
      cases L with
      | nil => simp [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 => simp [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]; omega
          | L01 => simp [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]

private theorem huL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushL1 n L) 0 n false := by
  cases n with
  | zero => exact Or.inl ⟨[], [], L, rfl, rfl, rfl, rfl, rfl⟩
  | succ n' =>
      cases L with
      | nil =>
          refine Or.inl ⟨[], [(.L1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]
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
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]

-- `pushL01`
private theorem validL_pushL01 (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL01 n L) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases L with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              change validL ((.L01, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L1 => exact hv

private theorem encL_pushL01 (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL01 n L) = (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => simp only [pushL01]; rw [encL_cons_L01, encL_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              simp only [pushL01]; rw [encL_cons_L01, encL_cons_L01,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add, append_assoc_lb]
          | L1 => simp only [pushL01]; rw [encL_cons_L01]

private theorem blL_pushL01 (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL01 n L) = 2 * n + guardedStackBitLen specL L := by
  cases n with
  | zero => simp [pushL01]
  | succ n' =>
      cases L with
      | nil => simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 => simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01]; omega
          | L1 => simp [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01]

-- `rep101List` & `push101Rep`
private theorem validL_rep101_append (k : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true)
    (hhead : match L with | (.L01, _) :: _ => False | _ => True) :
    validL (rep101List k ++ L) = true := by
  induction k with
  | zero => exact hv
  | succ k ih =>
      change validL ((.L1, 0) :: (.L01, 0) :: (rep101List k ++ L)) = true
      cases k with
      | zero =>
          cases L with
          | nil => rfl
          | cons f rest =>
              rcases f with ⟨t, d⟩
              cases t with
              | L01 => exact False.elim hhead
              | L1 => exact hv
      | succ k' => exact ih

private theorem validL_push101Rep (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (push101Rep n L) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      refine validL_rep101_append n' (validL_pushL1 1 (validL_pushL01 1 hv)) ?_
      cases L with
      | nil => trivial
      | cons f _ => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem encL_rep101_append (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (rep101List k ++ L) =
      (([1, 0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change encGuardedHalf specL ((.L1, 0) :: (.L01, 0) :: (rep101List k ++ L)) = _
      rw [encL_cons_L1, encL_cons_L01, ih, list_pow_succ_left, append_assoc_lb]
      rfl

private theorem encL_push101Rep (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push101Rep n L) =
      (([1, 0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      rw [push101Rep, encL_rep101_append, encL_pushL1, encL_pushL01,
        list_pow_add, append_assoc_lb]
      rfl

private theorem blL_rep101 (k : ℕ) :
    guardedStackBitLen specL (rep101List k) = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change guardedFrameBitLen specL (.L1, 0) +
        (guardedFrameBitLen specL (.L01, 0) + guardedStackBitLen specL (rep101List k)) = 3 * (k + 1)
      rw [blL_L1, blL_L01, ih]; omega

private theorem blL_push101Rep (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push101Rep n L) = 3 * n + guardedStackBitLen specL L := by
  cases n with
  | zero => simp [push101Rep]
  | succ n' =>
      rw [push101Rep, bitLen_append, blL_rep101, blL_pushL1, blL_pushL01]; omega

private theorem huL_push101Rep (n : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push101Rep n L) 0 (3 * n) false := by
  cases n with
  | zero => exact Or.inl ⟨[], [], L, rfl, rfl, rfl, rfl, rfl⟩
  | succ n' =>
      cases L with
      | nil =>
          refine Or.inl ⟨[], push101Rep (n' + 1) [], [], rfl, by simp, rfl, ?_, rfl⟩
          rw [blL_push101Rep]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              refine Or.inr ⟨[], rep101List n' ++ [(.L1, 0)], .L01, d, d + 1, rest,
                rfl, ?_, by decide, ?_, ?_, ?_⟩
              · simp [push101Rep, pushL01, pushL1, List.append_assoc]
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · rw [bitLen_append, blL_rep101]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              · exact (decide_eq_false (by omega)).symm
          | L1 =>
              refine Or.inl ⟨[], rep101List n' ++ [(.L1, 0), (.L01, 0)], (.L1, d) :: rest,
                rfl, ?_, rfl, ?_, rfl⟩
              · simp [push101Rep, pushL01, pushL1, List.append_assoc]
              · rw [bitLen_append, blL_rep101]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1, blL_L01]; omega

-- `huL_push101Rep_pushL1` (for `mAR` on `(.R0, 0) :: (.R001, d₂)`!)
private theorem huL_push101Rep_pushL1 (n m : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push101Rep n (pushL1 m L)) 0 (3 * n + m) false := by
  cases n with
  | zero => simpa [push101Rep] using huL_pushL1 m L
  | succ n' =>
      cases m with
      | zero => simpa [pushL1] using huL_push101Rep (n' + 1) L
      | succ m' =>
          cases L with
          | nil =>
              refine Or.inl ⟨[], push101Rep (n' + 1) [(.L1, m')], [], rfl, by simp [pushL1], rfl, ?_, rfl⟩
              rw [blL_push101Rep]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          | cons f rest =>
              rcases f with ⟨t, d⟩
              cases t with
              | L1 =>
                  refine Or.inr ⟨[], rep101List n' ++ [(.L1, 0), (.L01, 0)], .L1, d, d + m' + 1, rest,
                    rfl, ?_, by decide, ?_, ?_, ?_⟩
                  · simp [pushL1, push101Rep, pushL01, List.append_assoc]
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
                  · rw [bitLen_append, blL_rep101]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                  · exact (decide_eq_false (by omega)).symm
              | L01 =>
                  refine Or.inl ⟨[], rep101List n' ++ [(.L1, 0), (.L01, 0), (.L1, m')], (.L01, d) :: rest,
                    rfl, ?_, rfl, ?_, rfl⟩
                  · simp [pushL1, push101Rep, pushL01, List.append_assoc]
                  · rw [bitLen_append, blL_rep101]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1, blL_L01]; omega

-- `decL1`
private theorem validL_decL1 (d : ℕ) {rest : List (TokL × ℕ)} (hv : validL ((.L1, d) :: rest) = true) :
    validL (decL1 d rest) = true := by
  cases d with
  | zero => exact validL_tail hv
  | succ d' =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem encL_cons_L1_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: rest) = (1 : Fin 2) >> encGuardedHalf specL (decL1 d rest) := by
  cases d with
  | zero => rw [encL_cons_L1]; rfl
  | succ d' => rw [encL_cons_L1, decL1, encL_cons_L1]; rfl

private theorem blL_decL1 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L1, d) :: rest) = 1 + guardedStackBitLen specL (decL1 d rest) := by
  cases d with
  | zero => simp [decL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]
  | succ d' => simp [decL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]; omega

private theorem huL_decL1 (d : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpdate specL ((.L1, d) :: rest) (decL1 d rest) 1 0 (decide (2 ≤ d)) := by
  cases d with
  | zero =>
      refine Or.inl ⟨[(.L1, 0)], [], rest, rfl, rfl, ?_, rfl, rfl⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]
  | succ d' =>
      refine Or.inr ⟨[], [], .L1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

-- `decR1` & `decR001`
private theorem validR_decR1 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.R1, d) :: rest) = true) :
    validR (decR1 d rest) = true := by
  cases d with
  | zero => exact validR_tail hv
  | succ d' =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem encR_cons_R1_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: rest) = (1 : Fin 2) >> encGuardedHalf specR (decR1 d rest) := by
  cases d with
  | zero => rw [encR_cons_R1]; rfl
  | succ d' => rw [encR_cons_R1, decR1, encR_cons_R1]; rfl

private theorem validR_decR001 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.R001, d) :: rest) = true) :
    validR (decR001 d rest) = true := by
  cases d with
  | zero => exact validR_tail hv
  | succ d' =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem encR_cons_R001_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R001, d) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decR001 d rest) := by
  cases d with
  | zero => rw [encR_cons_R001]; rfl
  | succ d' => rw [encR_cons_R001, decR001, encR_cons_R001]; rfl

-- `pushR1`
private theorem validR_pushR1 (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR1 n R) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases R with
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
          | R001 => exact hv

private theorem encR_pushR1 (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR1 n R) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases R with
      | nil => simp only [pushR1]; rw [encR_cons_R1, encR_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              simp only [pushR1]; rw [encR_cons_R1, encR_cons_R1,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add, append_assoc_lb]
          | R0 => simp only [pushR1]; rw [encR_cons_R1]
          | R001 => simp only [pushR1]; rw [encR_cons_R1]

private theorem blR_pushR1 (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR1 n R) = n + guardedStackBitLen specR R := by
  cases n with
  | zero => simp [pushR1]
  | succ n' =>
      cases R with
      | nil => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]; omega
          | R0 => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
          | R001 => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]

private theorem huR_pushR1 (n : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushR1 n R) 0 n false := by
  cases n with
  | zero => exact Or.inl ⟨[], [], R, rfl, rfl, rfl, rfl, rfl⟩
  | succ n' =>
      cases R with
      | nil =>
          refine Or.inl ⟨[], [(.R1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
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
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
          | R001 =>
              refine Or.inl ⟨[], [(.R1, n')], (.R001, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]

-- `pushR001` & `pushR0Raw` & `pushR0`
private theorem validR_pushR001 (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR001 n R) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R001 =>
              change validR ((.R001, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R0 => exact hv
          | R1 => exact hv

private theorem encR_pushR001 (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR001 n R) =
      (([0, 0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases R with
      | nil => simp only [pushR001]; rw [encR_cons_R001, encR_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R001 =>
              simp only [pushR001]; rw [encR_cons_R001, encR_cons_R001,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add, append_assoc_lb]
          | R0 => simp only [pushR001]; rw [encR_cons_R001]
          | R1 => simp only [pushR001]; rw [encR_cons_R001]

private theorem validR_pushR0Raw_R001 (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR0Raw n (pushR001 1 R)) = true := by
  cases n with
  | zero => exact validR_pushR001 1 hv
  | succ n' =>
      have hv1 := validR_pushR001 1 hv
      cases R with
      | nil => exact hv1
      | cons f rest => rcases f with ⟨t, d⟩; cases t <;> exact hv1

private theorem encR_pushR0Raw (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR0Raw n R) = (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases R with
      | nil => simp only [pushR0Raw]; rw [encR_nil, zeros_pow_default]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              simp only [pushR0Raw]; rw [encR_cons_R0, encR_cons_R0,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add, append_assoc_lb]
          | R1 => simp only [pushR0Raw]; rw [encR_cons_R0]
          | R001 => simp only [pushR0Raw]; rw [encR_cons_R0]

private theorem validR_pushR0 (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR0 n R) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R001 => exact hv
          | R1 =>
              cases n' with
              | zero => exact hv
              | succ n'' => exact validR_pushR0Raw_R001 n'' (validR_decR1 d hv)
          | R0 =>
              cases rest with
              | nil => nomatch hv
              | cons g rest2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R0 => nomatch hv
                  | R1 => exact validR_pushR0Raw_R001 (d + n') (validR_decR1 dg (validR_tail hv))
                  | R001 => exact hv

private theorem encR_pushR0 (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR0 n R) = (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases R with
      | nil => simp only [pushR0]; rw [encR_nil, zeros_pow_default]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R001 => simp only [pushR0]; rw [encR_cons_R0]
          | R1 =>
              cases n' with
              | zero => simp only [pushR0]; rw [encR_cons_R0]
              | succ n'' =>
                  simp only [pushR0]; rw [encR_pushR0Raw, encR_pushR001, encR_cons_R1_dec,
                    show n'' + 1 + 1 = n'' + 2 by omega, list_pow_add, append_assoc_lb]
                  rfl
          | R0 =>
              cases rest with
              | nil =>
                  simp only [pushR0]; rw [encR_cons_R0, encR_cons_R0,
                    show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                    list_pow_add, append_assoc_lb]
              | cons g rest2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R1 =>
                      simp only [pushR0]; rw [encR_pushR0Raw, encR_pushR001, encR_cons_R0, encR_cons_R1_dec]
                      change (([0] : List (Fin 2)) ^ (d + n')) +>
                        ((([0] : List (Fin 2)) ^ 2) +> ((1 : Fin 2) >> encGuardedHalf specR (decR1 dg rest2))) = _
                      rw [← append_assoc_lb, ← append_assoc_lb, ← list_pow_add, ← list_pow_add,
                        show d + n' + 2 = n' + 1 + (d + 1) by omega]
                  | R0 =>
                      simp only [pushR0]
                      conv_lhs => rw [encR_cons_R0]
                      conv_rhs => rw [encR_cons_R0]
                      rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                        list_pow_add, append_assoc_lb]
                  | R001 =>
                      simp only [pushR0]; rw [encR_cons_R0, encR_cons_R0,
                        show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                        list_pow_add, append_assoc_lb]

-- Unified HalfUpdate helper for `pushR0 2 (decR1 d rest)` (used in `mFR` on `(.R1, d) :: rest`, `n = 2`)
private theorem huR_mFR_R1 (d : ℕ) (rest : List (TokR × ℕ)) (hv : validR ((.R1, d) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specR ((.R1, d) :: rest) (pushR0 2 (decR1 d rest)) rd wr p ∧
      rd ≤ 18 ∧ wr ≤ 18 ∧ (p = true → guardedStackBitLen specR ((.R1, d) :: rest) <
        guardedStackBitLen specR (pushR0 2 (decR1 d rest))) := by
  cases d with
  | zero =>
      cases rest with
      | nil =>
          refine ⟨1, 0, false, Or.inl ⟨[(.R1, 0)], [], [], rfl, rfl, ?_, rfl, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R1 => nomatch hv
          | R001 =>
              refine ⟨1, 2, false, Or.inl ⟨[(.R1, 0)], [(.R0, 1)], (.R001, dg) :: rest2, rfl, rfl, ?_, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]
          | R0 =>
              cases rest2 with
              | nil => nomatch hv
              | cons g2 rest3 =>
                  rcases g2 with ⟨tg2, dg2⟩
                  cases tg2 with
                  | R0 => nomatch hv
                  | R001 =>
                      refine ⟨1, 2, false, Or.inr ⟨[(.R1, 0)], [], .R0, dg, dg + 2, (.R001, dg2) :: rest3,
                        rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by nomatch h⟩
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                      · exact (decide_eq_false (by omega)).symm
                  | R1 =>
                      have hdg0 : dg = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                      subst hdg0
                      cases dg2 with
                      | zero =>
                          cases rest3 with
                          | nil =>
                              refine ⟨3, 4, false, Or.inl ⟨[(.R1, 0), (.R0, 0), (.R1, 0)], [(.R0, 0), (.R001, 0)], [],
                                rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]
                              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R001]
                          | cons g3 rest4 =>
                              rcases g3 with ⟨tg3, dg3⟩
                              cases tg3 with
                              | R001 =>
                                  refine ⟨3, 4, false, Or.inr ⟨[(.R1, 0), (.R0, 0), (.R1, 0)], [(.R0, 0)], .R001, dg3, dg3 + 1, rest4,
                                    rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  · exact (decide_eq_false (by omega)).symm
                              | R0 =>
                                  refine ⟨3, 4, false, Or.inl ⟨[(.R1, 0), (.R0, 0), (.R1, 0)], [(.R0, 0), (.R001, 0)], (.R0, dg3) :: rest4,
                                    rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R001]
                              | R1 =>
                                  refine ⟨3, 4, false, Or.inl ⟨[(.R1, 0), (.R0, 0), (.R1, 0)], [(.R0, 0), (.R001, 0)], (.R1, dg3) :: rest4,
                                    rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R001]
                      | succ dg2' =>
                          refine ⟨3, 4, decide (2 ≤ dg2' + 1), Or.inr ⟨[(.R1, 0), (.R0, 0)], [(.R0, 0), (.R001, 0)], .R1, dg2' + 1, dg2', rest3,
                            rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                          · intro _
                            simp only [pushR0, decR1, pushR0Raw, pushR001, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0, blR_R001]
                            omega
  | succ d' =>
      cases d' with
      | zero =>
          cases rest with
          | nil =>
              refine ⟨2, 3, false, Or.inl ⟨[(.R1, 1)], [(.R001, 0)], [], rfl, rfl, ?_, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
          | cons g rest2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | R001 =>
                  refine ⟨2, 3, false, Or.inr ⟨[(.R1, 1)], [], .R001, dg, dg + 1, rest2,
                    rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by nomatch h⟩
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                  · exact (decide_eq_false (by omega)).symm
              | R0 =>
                  refine ⟨2, 3, false, Or.inl ⟨[(.R1, 1)], [(.R001, 0)], (.R0, dg) :: rest2,
                    rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
              | R1 => nomatch hv
      | succ d'' =>
          refine ⟨2, 3, decide (2 ≤ d'' + 2), Or.inr ⟨[], [(.R001, 0)], .R1, d'' + 2, d'', rest,
            rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
          · intro _
            simp only [pushR0, decR1, pushR0Raw, pushR001, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R001]; omega

-- Helper: `HalfUpdate` for `pushR1 m (pushR0 1 (decR1 d rest))` (used in `mFR` `(.R0, 0) :: (.R1, d₂) :: rest2`, `m = 2`, `n = 4`)
private theorem huR_mFR_R0_0_R1 (d₂ : ℕ) (rest2 : List (TokR × ℕ)) (hv : validR ((.R1, d₂) :: rest2) = true) :
    ∃ rd wr p, HalfUpdate specR ((.R0, 0) :: (.R1, d₂) :: rest2)
      (pushR1 2 (pushR0 1 (decR1 d₂ rest2))) rd wr p ∧
      rd ≤ 20 ∧ wr ≤ 20 ∧ (p = true →
        guardedStackBitLen specR ((.R0, 0) :: (.R1, d₂) :: rest2) <
          guardedStackBitLen specR (pushR1 2 (pushR0 1 (decR1 d₂ rest2)))) := by
  cases d₂ with
  | zero =>
      cases rest2 with
      | nil =>
          refine ⟨2, 2, false, Or.inl ⟨[(.R0, 0), (.R1, 0)], [(.R1, 1)], [], rfl, rfl, ?_, ?_, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
      | cons g rest3 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R1 => nomatch hv
          | R001 =>
              refine ⟨2, 3, false, Or.inl ⟨[(.R0, 0), (.R1, 0)], [(.R1, 1), (.R0, 0)], (.R001, dg) :: rest3,
                rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]
          | R0 =>
              cases rest3 with
              | nil => nomatch hv
              | cons g2 rest4 =>
                  rcases g2 with ⟨tg2, dg2⟩
                  cases tg2 with
                  | R0 => nomatch hv
                  | R001 =>
                      refine ⟨2, 3, false, Or.inr ⟨[(.R0, 0), (.R1, 0)], [(.R1, 1)], .R0, dg, dg + 1, (.R001, dg2) :: rest4,
                        rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by nomatch h⟩
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · exact (decide_eq_false (by omega)).symm
                  | R1 =>
                      have hdg0 : dg = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                      subst hdg0
                      cases dg2 with
                      | zero =>
                          cases rest4 with
                          | nil =>
                              refine ⟨4, 5, false, Or.inl ⟨[(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0)], [(.R1, 1), (.R001, 0)], [],
                                rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]
                              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R001]
                          | cons g3 rest5 =>
                              rcases g3 with ⟨tg3, dg3⟩
                              cases tg3 with
                              | R001 =>
                                  refine ⟨4, 5, false, Or.inr ⟨[(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0)], [(.R1, 1)], .R001, dg3, dg3 + 1, rest5,
                                    rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  · exact (decide_eq_false (by omega)).symm
                              | R0 =>
                                  refine ⟨4, 5, false, Or.inl ⟨[(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0)], [(.R1, 1), (.R001, 0)], (.R0, dg3) :: rest5,
                                    rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R001]
                              | R1 =>
                                  refine ⟨4, 5, false, Or.inl ⟨[(.R0, 0), (.R1, 0), (.R0, 0), (.R1, 0)], [(.R1, 1), (.R001, 0)], (.R1, dg3) :: rest5,
                                    rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R001]
                      | succ dg2' =>
                          refine ⟨4, 5, decide (2 ≤ dg2' + 1), Or.inr ⟨[(.R0, 0), (.R1, 0), (.R0, 0)], [(.R1, 1), (.R001, 0)], .R1, dg2' + 1, dg2', rest4,
                            rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                          · intro _
                            simp only [pushR1, pushR0, pushR0Raw, pushR001, decR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1, blR_R001]
                            omega
  | succ d₂' =>
      refine ⟨2, 3, decide (2 ≤ d₂' + 1), Or.inr ⟨[(.R0, 0)], [(.R1, 1), (.R0, 0)], .R1, d₂' + 1, d₂', rest2,
        rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · intro _
        simp only [pushR1, pushR0, decR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]
        omega

private theorem blR_sing_R0 (d : ℕ) : guardedStackBitLen specR [(.R0, d)] = d + 1 := by
  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

-- Helper: `HalfUpdate` for `pushR1 k (decR001 d rest)` from `pfx ++ (.R001, d) :: rest`
private theorem huR_pfx_R001_to_R1 (pfx : List (TokR × ℕ)) (k d : ℕ) (rest : List (TokR × ℕ))
    (hk : 1 ≤ k) (hv : validR ((.R001, d) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.R001, d) :: rest) (pushR1 k (decR001 d rest)) rd wr p ∧
      rd = guardedStackBitLen specR pfx + 3 ∧ wr = k ∧
      (p = true → guardedStackBitLen specR (pfx ++ (.R001, d) :: rest) + k =
        guardedStackBitLen specR (pushR1 k (decR001 d rest)) + (guardedStackBitLen specR pfx + 3)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + k' = k' + 1 by omega]
  cases d with
  | zero =>
      cases rest with
      | nil =>
          refine ⟨guardedStackBitLen specR pfx + 3, k' + 1, false,
            Or.inl ⟨pfx ++ [(.R001, 0)], [(.R1, k')], [], by simp, rfl, ?_, ?_, rfl⟩,
            rfl, rfl, fun h => by nomatch h⟩
          · rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R001 => nomatch hv
          | R0 =>
              refine ⟨guardedStackBitLen specR pfx + 3, k' + 1, false,
                Or.inl ⟨pfx ++ [(.R001, 0)], [(.R1, k')], (.R0, dg) :: rest2, by simp, rfl, ?_, ?_, rfl⟩,
                rfl, rfl, fun h => by nomatch h⟩
              · rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
          | R1 =>
              refine ⟨guardedStackBitLen specR pfx + 3, k' + 1, false,
                Or.inr ⟨pfx ++ [(.R001, 0)], [], .R1, dg, dg + k' + 1, rest2, by simp, rfl,
                  by decide, ?_, ?_, ?_⟩, rfl, rfl, fun h => by nomatch h⟩
              · rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 3, k' + 1, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.R1, k')], .R001, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        rfl, rfl, ?_⟩
      · dsimp [specR]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · intro _
        rw [bitLen_append]; simp only [pushR1, decR001, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001, blR_R1]; omega

-- Helper: `HalfUpdate` for `pushR1 k (pushR0 1 (pushR1 1 (decR001 d rest)))`
private theorem huR_pfx_R001_to_R1_R0_R1 (pfx : List (TokR × ℕ)) (k d : ℕ) (rest : List (TokR × ℕ))
    (hk : 1 ≤ k) (hv : validR ((.R001, d) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.R001, d) :: rest)
      (pushR1 k (pushR0 1 (pushR1 1 (decR001 d rest)))) rd wr p ∧
      rd = guardedStackBitLen specR pfx + 3 ∧ wr = k + 2 ∧
      (p = true → guardedStackBitLen specR (pfx ++ (.R001, d) :: rest) + (k + 2) =
        guardedStackBitLen specR (pushR1 k (pushR0 1 (pushR1 1 (decR001 d rest)))) +
          (guardedStackBitLen specR pfx + 3)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + k' = k' + 1 by omega]
  cases d with
  | zero =>
      cases rest with
      | nil =>
          refine ⟨guardedStackBitLen specR pfx + 3, k' + 3, false,
            Or.inl ⟨pfx ++ [(.R001, 0)], [(.R1, k'), (.R0, 0), (.R1, 0)], [], by simp, rfl, ?_, ?_, rfl⟩,
            rfl, by omega, fun h => by nomatch h⟩
          · rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R001 => nomatch hv
          | R0 =>
              refine ⟨guardedStackBitLen specR pfx + 3, k' + 3, false,
                Or.inl ⟨pfx ++ [(.R001, 0)], [(.R1, k'), (.R0, 0), (.R1, 0)], (.R0, dg) :: rest2,
                  by simp, rfl, ?_, ?_, rfl⟩, rfl, by omega, fun h => by nomatch h⟩
              · rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | R1 =>
              refine ⟨guardedStackBitLen specR pfx + 3, k' + 3, false,
                Or.inr ⟨pfx ++ [(.R001, 0)], [(.R1, k'), (.R0, 0)], .R1, dg, dg + 1, rest2,
                  by simp, rfl, by decide, ?_, ?_, ?_⟩, rfl, by omega, fun h => by nomatch h⟩
              · rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact (decide_eq_false (by omega)).symm
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 3, k' + 3, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.R1, k'), (.R0, 0), (.R1, 0)], .R001, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        rfl, by omega, ?_⟩
      · dsimp [specR]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · intro _
        rw [bitLen_append]
        simp only [pushR1, pushR0, decR001, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001, blR_R1, blR_R0]; omega

-- Helper: `HalfUpdate` for `mAR` on `(.R001, d) :: rest` -> `pushR0 1 (decR001 d rest)` (`n = 3`)
private theorem huR_mAR_R001 (d : ℕ) (rest : List (TokR × ℕ)) (hv : validR ((.R001, d) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specR ((.R001, d) :: rest) (pushR0 1 (decR001 d rest)) rd wr p ∧
      rd ≤ 16 ∧ wr ≤ 16 ∧ (p = true →
        guardedStackBitLen specR ((.R001, d) :: rest) ≤
          2 + guardedStackBitLen specR (pushR0 1 (decR001 d rest))) := by
  cases d with
  | zero =>
      cases rest with
      | nil =>
          refine ⟨3, 0, false, Or.inl ⟨[(.R001, 0)], [], [], rfl, rfl, ?_, rfl, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R001 => nomatch hv
          | R1 =>
              refine ⟨3, 1, false, Or.inl ⟨[(.R001, 0)], [(.R0, 0)], (.R1, dg) :: rest2,
                rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]
          | R0 =>
              cases rest2 with
              | nil => nomatch hv
              | cons g2 rest3 =>
                  rcases g2 with ⟨tg2, dg2⟩
                  cases tg2 with
                  | R0 => nomatch hv
                  | R001 =>
                      refine ⟨3, 1, false, Or.inr ⟨[(.R001, 0)], [], .R0, dg, dg + 1, (.R001, dg2) :: rest3,
                        rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by nomatch h⟩
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                      · exact (decide_eq_false (by omega)).symm
                  | R1 =>
                      have hdg0 : dg = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                      subst hdg0
                      cases dg2 with
                      | zero =>
                          cases rest3 with
                          | nil =>
                              refine ⟨5, 3, false, Or.inl ⟨[(.R001, 0), (.R0, 0), (.R1, 0)], [(.R001, 0)], [],
                                rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001, blR_R0, blR_R1]
                              · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
                          | cons g3 rest4 =>
                              rcases g3 with ⟨tg3, dg3⟩
                              cases tg3 with
                              | R001 =>
                                  refine ⟨5, 3, false, Or.inr ⟨[(.R001, 0), (.R0, 0), (.R1, 0)], [], .R001, dg3, dg3 + 1, rest4,
                                    rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                                  · exact (decide_eq_false (by omega)).symm
                              | R0 =>
                                  refine ⟨5, 3, false, Or.inl ⟨[(.R001, 0), (.R0, 0), (.R1, 0)], [(.R001, 0)], (.R0, dg3) :: rest4,
                                    rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001, blR_R0, blR_R1]
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
                              | R1 =>
                                  refine ⟨5, 3, false, Or.inl ⟨[(.R001, 0), (.R0, 0), (.R1, 0)], [(.R001, 0)], (.R1, dg3) :: rest4,
                                    rfl, rfl, ?_, ?_, rfl⟩, by omega, by omega, fun h => by nomatch h⟩
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001, blR_R0, blR_R1]
                                  · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001]
                      | succ dg2' =>
                          refine ⟨5, 3, decide (2 ≤ dg2' + 1), Or.inr ⟨[(.R001, 0), (.R0, 0)], [(.R001, 0)], .R1, dg2' + 1, dg2', rest3,
                            rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                          · intro _
                            simp only [pushR0, pushR0Raw, pushR001, decR001, decR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001, blR_R0, blR_R1]
                            omega
  | succ d' =>
      refine ⟨3, 1, decide (2 ≤ d' + 1), Or.inr ⟨[], [(.R0, 0)], .R001, d' + 1, d', rest,
        rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · intro _
        simp only [pushR0, decR001, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R001, blR_R0]; omega

-- Helper: `HalfUpdate` for `(.R0, a) :: rest -> pushR1 k rest`
private theorem huR_R0_to_R1 (a k : ℕ) (rest : List (TokR × ℕ)) (hk : 1 ≤ k) :
    HalfUpdate specR ((.R0, a) :: rest) (pushR1 k rest) (a + 1) k false := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + k' = k' + 1 by omega]
  cases rest with
  | nil =>
      refine Or.inl ⟨[(.R0, a)], [(.R1, k')], [], rfl, rfl, ?_, ?_, rfl⟩
      · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]
      · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
  | cons g rest2 =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R1 =>
          refine Or.inr ⟨[(.R0, a)], [], .R1, dg, dg + k' + 1, rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · exact (decide_eq_false (by omega)).symm
      | R0 =>
          refine Or.inl ⟨[(.R0, a)], [(.R1, k')], (.R0, dg) :: rest2, rfl, rfl, ?_, ?_, rfl⟩
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
      | R001 =>
          refine Or.inl ⟨[(.R0, a)], [(.R1, k')], (.R001, dg) :: rest2, rfl, rfl, ?_, ?_, rfl⟩
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]
          · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]

-- Helper: `HalfUpdate` for `(.R0, d + s) :: rest -> pushR1 k ((.R0, d) :: rest)`
private theorem huR_R0_peel_R1 (d s k : ℕ) (rest : List (TokR × ℕ)) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    HalfUpdate specR ((.R0, d + s) :: rest) (pushR1 k ((.R0, d) :: rest)) s k (decide (2 ≤ d + s)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + k' = k' + 1 by omega]
  refine Or.inr ⟨[], [(.R1, k')], .R0, d + s, d, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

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
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{0}}> R) := rfl
private theorem raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{2}}> R) := rfl
private theorem raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{3}}> R) := rfl
private theorem raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ = some (L <{{3}} ((0 : Fin 2) >> R)) := rfl
private theorem raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ = some (L <{{4}} ((1 : Fin 2) >> R)) := rfl
private theorem raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{5}}> R) := rfl
private theorem raw_E0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{0}}> R) := rfl
private theorem raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ = some (L <{{3}} ((1 : Fin 2) >> R)) := rfl
private theorem raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{2}}> R) := rfl
private theorem raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ = some (L <{{2}} ((0 : Fin 2) >> R)) := rfl

-- Live inductive sweep 1: `mDL` across `[0, 1]^k` (`2 * k` raw steps)
private theorem sweep_DL_L01 (k : ℕ) (L R : ListBlank (Fin 2)) :
    ((((([0, 1] : List (Fin 2)) ^ k) +> L) <{{3}} R)) [target_tm]⊢^{2 * k}
      (L <{{3}} ((([1] : List (Fin 2)) ^ (2 * k)) +> R)) := by
  induction k generalizing R with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> L)) <{{3}} R) =
          some (((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> L)) <{{4}} ((1 : Fin 2) >> R)) :=
        step_headL (raw_D0 _ R)
      have h2 : step target_tm (((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> L)) <{{4}} ((1 : Fin 2) >> R)) =
          some (((([0, 1] : List (Fin 2)) ^ k) +> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
        step_headL (raw_E1 _ _)
      have htail := ih ((1 : Fin 2) >> (1 : Fin 2) >> R)
      have hcomp := mstep_cons h1 (mstep_cons h2 htail)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hcomp
      have hpow : ((([1] : List (Fin 2)) ^ (2 * k)) +> ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
          ((([1] : List (Fin 2)) ^ (2 * (k + 1))) +> R) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 2: `mFR` across `[0, 0, 1]^k` (`3 * k` raw steps)
private theorem sweep_FR_R001 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> L) {{5}}> ((([0, 0, 1] : List (Fin 2)) ^ k) +> R)) [target_tm]⊢^{3 * k}
      (((1 : Fin 2) >> ((([1, 0, 1] : List (Fin 2)) ^ k) +> L)) {{5}}> R) := by
  induction k generalizing L with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (((1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ k) +> R))) =
          some (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ k) +> R))) :=
        step_headR (raw_F0 _ _)
      have h2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ k) +> R))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ k) +> R))) :=
        step_headR (raw_C0 _ _)
      have h3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ k) +> R))) =
          some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> ((([0, 0, 1] : List (Fin 2)) ^ k) +> R)) :=
        step_headR (raw_D1 _ _)
      have htail := ih ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L)
      have hcomp := mstep_cons h1 (mstep_cons h2 (mstep_cons h3 htail))
      rw [show 3 * k + 1 + 1 + 1 = 3 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 0, 1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L)) =
          ((([1, 0, 1] : List (Fin 2)) ^ (k + 1)) +> L) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 3: `mAR` across `[1]^k` (`k` raw steps)
private theorem sweep_AR_R1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{0}}> ((([1] : List (Fin 2)) ^ k) +> R)) [target_tm]⊢^{k}
      ((((([1] : List (Fin 2)) ^ k) +> L) {{0}}> R)) := by
  induction k generalizing L with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (L {{0}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> R))) =
          some (((1 : Fin 2) >> L) {{0}}> ((([1] : List (Fin 2)) ^ k) +> R)) :=
        step_headR (raw_A1 L _)
      have htail := ih ((1 : Fin 2) >> L)
      have hcomp := mstep_cons h1 htail
      have hpow : ((([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> L)) =
          ((([1] : List (Fin 2)) ^ (k + 1)) +> L) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Constant-step micro-blocks (with direct `GSFinalStepDir` proofs!)

private theorem tm_DL_nil (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{3}} R) [target_tm]⊢^{3} (((1 : Fin 2) >> default) {{0}}> R)) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{3}} R) 3 Dir.right := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) <{{3}} R) =
      some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) := raw_D0 default R
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((1 : Fin 2) >> R)) := raw_E0 default _
  have h2' : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) {{0}}> ((1 : Fin 2) >> R)) := by rw [zero_cons_default] at h2; exact h2
  have h3 : step target_tm ((default : ListBlank (Fin 2)) {{0}}> ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> R) := step_headR (raw_A1 default R)
  have hm2 : multiStep target_tm ((default : ListBlank (Fin 2)) <{{3}} R) 2 =
      some ((default : ListBlank (Fin 2)) {{0}}> ((1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2' (mstep_0 _))
  refine ⟨mstep_cons h1 (mstep_cons h2' (mstep_cons h3 (mstep_0 _))),
    ⟨(default : ListBlank (Fin 2)) {{0}}> ((1 : Fin 2) >> R), hm2, ?_⟩⟩
  rw [headRight_cons]; rfl

private theorem tm_DL_1 (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> L) <{{3}} R) [target_tm]⊢^{1} (((1 : Fin 2) >> L) {{5}}> R)) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> L) <{{3}} R) 1 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> L) <{{3}} R) =
      some (((1 : Fin 2) >> L) {{5}}> R) := step_headL (raw_D1 L R)
  refine ⟨mstep_cons h1 (mstep_0 _), ⟨((1 : Fin 2) >> L) <{{3}} R, rfl, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_FR_000 (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{6}
      (L <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 6 Dir.left := by
  have h1 : step target_tm (((1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_F0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) := step_headR (raw_C0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_E1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_D0 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (L <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_E1 _ _)
  have hm5 := mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _)))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _)))))),
    ⟨((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R), hm5, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_FR_1 (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) [target_tm]⊢^{2} (L <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) 2 Dir.left := by
  have h1 : step target_tm (((1 : Fin 2) >> L) {{5}}> ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R)) := step_headR (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R)) =
      some (L <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)),
    ⟨((1 : Fin 2) >> L) <{{2}} ((0 : Fin 2) >> R), mstep_cons h1 (mstep_0 _), ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_FR_01 (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{4}
      (L <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) 4 Dir.left := by
  have h1 : step target_tm (((1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> R)) := step_headR (raw_F0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) := step_headR (raw_C1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_D0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (L <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_E1 _ _)
  have hm3 := mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _)))),
    ⟨((1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> R), hm3, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_AR_0000 (L R : ListBlank (Fin 2)) :
    ((L {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{5}
      (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 5 Dir.left := by
  have h1 : step target_tm (L {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_A0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) := step_headR (raw_C0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_E1 _ _)
  have hm4 := mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))),
    ⟨((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> R), hm4, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_AR_001 (L R : ListBlank (Fin 2)) :
    ((L {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{3}
      (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 3 Dir.left := by
  have h1 : step target_tm (L {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_A0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) := step_headR (raw_C1 _ _)
  have hm2 := mstep_cons h1 (mstep_cons h2 (mstep_0 _))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))),
    ⟨((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> R), hm2, ?_⟩⟩
  rw [headRight_cons]; rfl

private theorem tm_AR_0001 (L R : ListBlank (Fin 2)) :
    (L {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{4}
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> R) := by
  have h1 : step target_tm (L {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_A0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R)) := step_headR (raw_C0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> R) := step_headR (raw_D1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))

-- ============================================================================
-- Section 8: `UnifiedJBLU` Constructors & `one_sided_word_stack_step_sound`
-- ============================================================================

private theorem effCushionL_eq (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = match m with | .mFR => 1 | _ => 0 := by
  cases m with
  | mDL => rfl
  | mAR => rfl
  | mFR => cases L <;> rfl

private theorem effCushionR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := by
  cases R <;> rfl

private theorem mk_step_LL {s s' : GuardedStackState StackMode TokL TokR} {n rdL wrL rdR wrR : ℕ}
    (hm1 : modeIsRight s.mode = false) (hm2 : modeIsRight s'.mode = false)
    (hcL1 : gsEffCushionLen specL (modePfxL s.mode) s.L = 0)
    (hcR1 : gsEffCushionLen specR (modePfxR s.mode) s.R = 0)
    (hcL2 : gsEffCushionLen specL (modePfxL s'.mode) s'.L = 0)
    (hcR2 : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0)
    (hval' : evalOneSidedValid guardSpec s' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL s.L s'.L rdL wrL false)
    (hR : HalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hle : guardedStackBitLen specR s.R ≤ guardedStackBitLen specR s'.R)
    (hreach : multiStep target_tm (evalStackCfg s) n = some (evalStackCfg s')) :
    evalOneSidedValid guardSpec s' = true ∧ ∃ m,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R m ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) m Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) m Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{m} evalStackCfg s') := by
  refine ⟨hval', n, ?_, ?_, ?_, hreach⟩
  · rw [hm1, hm2, hcL1, hcR1, hcL2, hcR2]
    refine ⟨hn, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · intro ⟨⟨hf, _⟩, _⟩; nomatch hf
    · intro _; change (s'.R = [] ∨ 0 + guardedStackBitLen specR s.R ≤ 0 + guardedStackBitLen specR s'.R) ∧ false = false
      exact ⟨Or.inr (by omega), rfl⟩
    · intro hf; nomatch hf
    · intro hf; nomatch hf
  · intro hf _; rw [hm1] at hf; nomatch hf
  · intro _ hf; rw [hm2] at hf; nomatch hf

private theorem mk_step_RR {s s' : GuardedStackState StackMode TokL TokR}
    {n cL1 cL2 rdL wrL rdR wrR : ℕ}
    (hm1 : modeIsRight s.mode = true) (hm2 : modeIsRight s'.mode = true)
    (hcL1 : gsEffCushionLen specL (modePfxL s.mode) s.L = cL1)
    (hcR1 : gsEffCushionLen specR (modePfxR s.mode) s.R = 0)
    (hcL2 : gsEffCushionLen specL (modePfxL s'.mode) s'.L = cL2)
    (hcR2 : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0)
    (hval' : evalOneSidedValid guardSpec s' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL s.L s'.L rdL wrL false)
    (hR : HalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hle : cL1 + guardedStackBitLen specL s.L ≤ cL2 + guardedStackBitLen specL s'.L)
    (hreach : multiStep target_tm (evalStackCfg s) n = some (evalStackCfg s')) :
    evalOneSidedValid guardSpec s' = true ∧ ∃ m,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R m ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) m Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) m Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{m} evalStackCfg s') := by
  refine ⟨hval', n, ?_, ?_, ?_, hreach⟩
  · rw [hm1, hm2, hcL1, hcR1, hcL2, hcR2]
    refine ⟨hn, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · intro ⟨⟨hf, _⟩, _⟩; nomatch hf
    · intro _; exact ⟨Or.inr hle, rfl⟩
    · intro hf; nomatch hf
    · intro hf; nomatch hf
  · intro _ hf; rw [hm2] at hf; nomatch hf
  · intro hf _; rw [hm1] at hf; nomatch hf

private theorem mk_step_LR {s s' : GuardedStackState StackMode TokL TokR}
    {n cL2 rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hm1 : modeIsRight s.mode = false) (hm2 : modeIsRight s'.mode = true)
    (hcL1 : gsEffCushionLen specL (modePfxL s.mode) s.L = 0)
    (hcR1 : gsEffCushionLen specR (modePfxR s.mode) s.R = 0)
    (hcL2 : gsEffCushionLen specL (modePfxL s'.mode) s'.L = cL2)
    (hcR2 : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0)
    (hval' : evalOneSidedValid guardSpec s' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL s.L s'.L rdL wrL pL)
    (hR : HalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hcons : pL = true →
      guardedStackBitLen specL s.L + guardedStackBitLen specR s.R ≤
        cL2 + guardedStackBitLen specL s'.L + guardedStackBitLen specR s'.R)
    (hdir : GSFinalStepDir target_tm (evalStackCfg s) n Dir.right)
    (hreach : multiStep target_tm (evalStackCfg s) n = some (evalStackCfg s')) :
    evalOneSidedValid guardSpec s' = true ∧ ∃ m,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R m ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) m Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) m Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{m} evalStackCfg s') := by
  refine ⟨hval', n, ?_, ?_, fun _ _ => hdir, hreach⟩
  · rw [hm1, hm2, hcL1, hcR1, hcL2, hcR2]
    refine ⟨hn, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · intro ⟨_, hf, _⟩; nomatch hf
    · intro heq; nomatch heq
    · intro hpt; exact Or.inr ⟨rfl, rfl, by have := hcons hpt; omega⟩
    · intro hf; nomatch hf
  · intro hf _; rw [hm1] at hf; nomatch hf

private theorem mk_step_RL {s s' : GuardedStackState StackMode TokL TokR}
    {n cL1 rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm1 : modeIsRight s.mode = true) (hm2 : modeIsRight s'.mode = false)
    (hcL1 : gsEffCushionLen specL (modePfxL s.mode) s.L = cL1)
    (hcR1 : gsEffCushionLen specR (modePfxR s.mode) s.R = 0)
    (hcL2 : gsEffCushionLen specL (modePfxL s'.mode) s'.L = 0)
    (hcR2 : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0)
    (hval' : evalOneSidedValid guardSpec s' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL s.L s'.L rdL wrL false)
    (hR : HalfUpdate specR s.R s'.R rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hcons : pR = true →
      cL1 + guardedStackBitLen specL s.L + guardedStackBitLen specR s.R ≤
        guardedStackBitLen specL s'.L + guardedStackBitLen specR s'.R)
    (hdir : GSFinalStepDir target_tm (evalStackCfg s) n Dir.left)
    (hreach : multiStep target_tm (evalStackCfg s) n = some (evalStackCfg s')) :
    evalOneSidedValid guardSpec s' = true ∧ ∃ m,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R m ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) m Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) m Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{m} evalStackCfg s') := by
  refine ⟨hval', n, ?_, fun _ _ => hdir, ?_, hreach⟩
  · rw [hm1, hm2, hcL1, hcR1, hcL2, hcR2]
    refine ⟨hn, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · intro ⟨⟨hf, _⟩, _⟩; nomatch hf
    · intro heq; nomatch heq
    · intro hf; nomatch hf
    · intro hpt; exact Or.inr ⟨rfl, rfl, by have := hcons hpt; omega⟩
  · intro hf _; rw [hm1] at hf; nomatch hf

private theorem hu_id {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_pop_head {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    HalfUpdate spec (f :: rest) rest (guardedFrameBitLen spec f) 0 false := by
  refine Or.inl ⟨[f], [], rest, rfl, rfl, ?_, rfl, rfl⟩
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons]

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
  have ⟨hvL, hvR⟩ := (evalValid_iff _).mp hv
  dsimp only at hvL hvR
  cases m with
  | mDL =>
      cases L with
      | nil =>
          cases Option.some.inj hs
          have ⟨hreach, hdir⟩ := tm_DL_nil (encGuardedHalf specR R)
          refine mk_step_LR (s := ⟨.mDL, [], R⟩) (s' := ⟨.mAR, [(.L1, 0)], R⟩) (n := 3)
            rfl rfl (effCushionL_eq .mDL []) (effCushionR_eq .mDL R)
            (effCushionL_eq .mAR _) (effCushionR_eq .mAR R)
            ((evalValid_iff _).mpr ⟨rfl, hvR⟩) (by omega)
            (huL_pushL1 1 []) (hu_id specR R) (by omega) (by omega)
            (fun h => by nomatch h) hdir ?_
          rw [evalStackCfg, evalStackCfg, encL_nil, encL_cons_L1]; exact hreach
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              cases Option.some.inj hs
              have hsw := sweep_DL_L01 (d + 1) (encGuardedHalf specL rest) (encGuardedHalf specR R)
              have hval' : evalOneSidedValid guardSpec ⟨.mDL, rest, pushR1 (2 * (d + 1)) R⟩ = true :=
                (evalValid_iff _).mpr ⟨validL_tail hvL, validR_pushR1 _ hvR⟩
              refine mk_step_LL (s := ⟨.mDL, (.L01, d) :: rest, R⟩)
                (s' := ⟨.mDL, rest, pushR1 (2 * (d + 1)) R⟩) (n := 2 * (d + 1))
                rfl rfl (effCushionL_eq .mDL _) (effCushionR_eq .mDL R)
                (effCushionL_eq .mDL rest) (effCushionR_eq .mDL _)
                hval' (by omega) (hu_pop_head specL (.L01, d) rest) (huR_pushR1 (2 * (d + 1)) R)
                (by rw [blL_L01]; omega) (by omega)
                (by dsimp only; rw [blR_pushR1]; omega) ?_
              rw [evalStackCfg, evalStackCfg, encL_cons_L01, encR_pushR1]; exact hsw
          | L1 =>
              cases Option.some.inj hs
              have ⟨hreach, hdir⟩ := tm_DL_1 (encGuardedHalf specL (decL1 d rest)) (encGuardedHalf specR R)
              have hval' : evalOneSidedValid guardSpec ⟨.mFR, decL1 d rest, R⟩ = true :=
                (evalValid_iff _).mpr ⟨validL_decL1 d hvL, hvR⟩
              refine mk_step_LR (s := ⟨.mDL, (.L1, d) :: rest, R⟩) (s' := ⟨.mFR, decL1 d rest, R⟩) (n := 1)
                rfl rfl (effCushionL_eq .mDL _) (effCushionR_eq .mDL R)
                (effCushionL_eq .mFR _) (effCushionR_eq .mFR R)
                hval' (by omega) (huL_decL1 d rest) (hu_id specR R)
                (by omega) (by omega)
                (fun _ => by dsimp only; rw [blL_decL1]) ?_ ?_
              · rw [evalStackCfg, encL_cons_L1_dec]; exact hdir
              · rw [evalStackCfg, evalStackCfg, encL_cons_L1_dec]; exact hreach
  | mFR =>
      cases R with
      | nil =>
          cases Option.some.inj hs
          have ⟨hreach, hdir⟩ := tm_FR_000 (encGuardedHalf specL L) default
          have hdef3 : ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
            rw [zero_cons_default, zero_cons_default, zero_cons_default]
          rw [hdef3] at hreach hdir
          refine mk_step_RL (s := ⟨.mFR, L, []⟩) (s' := ⟨.mDL, L, [(.R1, 3)]⟩) (n := 6)
            rfl rfl (effCushionL_eq .mFR L) (effCushionR_eq .mFR [])
            (effCushionL_eq .mDL L) (effCushionR_eq .mDL _)
            ((evalValid_iff _).mpr ⟨hvL, rfl⟩) (by omega)
            (hu_id specL L) (huR_pushR1 4 []) (by omega) (by omega)
            (fun h => by nomatch h) hdir ?_
          rw [evalStackCfg, evalStackCfg, encR_nil, encR_cons_R1]; exact hreach
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              cases Option.some.inj hs
              have ⟨hreach, hdir⟩ := tm_FR_1 (encGuardedHalf specL L) (encGuardedHalf specR (decR1 d rest))
              have ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hgrowR⟩ := huR_mFR_R1 d rest hvR
              have hval' : evalOneSidedValid guardSpec ⟨.mDL, L, pushR0 2 (decR1 d rest)⟩ = true :=
                (evalValid_iff _).mpr ⟨hvL, validR_pushR0 2 (validR_decR1 d hvR)⟩
              refine mk_step_RL (s := ⟨.mFR, L, (.R1, d) :: rest⟩)
                (s' := ⟨.mDL, L, pushR0 2 (decR1 d rest)⟩) (n := 2)
                rfl rfl (effCushionL_eq .mFR L) (effCushionR_eq .mFR _)
                (effCushionL_eq .mDL L) (effCushionR_eq .mDL _)
                hval' (by omega) (hu_id specL L) hhuR (by omega) (by omega)
                (fun hp => by dsimp only; have := hgrowR hp; omega) ?_ ?_
              · rw [evalStackCfg, encR_cons_R1_dec]; exact hdir
              · rw [evalStackCfg, evalStackCfg, encR_cons_R1_dec, encR_pushR0]; exact hreach
          | R001 =>
              cases Option.some.inj hs
              have hsw := sweep_FR_R001 (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR rest)
              have hval' : evalOneSidedValid guardSpec ⟨.mFR, push101Rep (d + 1) L, rest⟩ = true :=
                (evalValid_iff _).mpr ⟨validL_push101Rep (d + 1) hvL, validR_tail hvR⟩
              refine mk_step_RR (s := ⟨.mFR, L, (.R001, d) :: rest⟩)
                (s' := ⟨.mFR, push101Rep (d + 1) L, rest⟩) (n := 3 * (d + 1))
                rfl rfl (effCushionL_eq .mFR L) (effCushionR_eq .mFR _)
                (effCushionL_eq .mFR _) (effCushionR_eq .mFR rest)
                hval' (by omega) (huL_push101Rep (d + 1) L) (hu_pop_head specR (.R001, d) rest)
                (by rw [blR_R001]; omega) (by omega)
                (by dsimp only; rw [blL_push101Rep]; omega) ?_
              rw [evalStackCfg, evalStackCfg, encR_cons_R001, encL_push101Rep]; exact hsw
          | R0 =>
              match d with
              | 0 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g rest2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R0 => nomatch hvR
                      | R1 =>
                          cases Option.some.inj hs
                          have ⟨hreach, hdir⟩ := tm_FR_01 (encGuardedHalf specL L) (encGuardedHalf specR (decR1 dg rest2))
                          have hv1 := validR_tail hvR
                          have ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hgrowR⟩ := huR_mFR_R0_0_R1 dg rest2 hv1
                          have hval' : evalOneSidedValid guardSpec ⟨.mDL, L, pushR1 2 (pushR0 1 (decR1 dg rest2))⟩ = true :=
                            (evalValid_iff _).mpr ⟨hvL, validR_pushR1 2 (validR_pushR0 1 (validR_decR1 dg hv1))⟩
                          refine mk_step_RL (s := ⟨.mFR, L, (.R0, 0) :: (.R1, dg) :: rest2⟩)
                            (s' := ⟨.mDL, L, pushR1 2 (pushR0 1 (decR1 dg rest2))⟩) (n := 4)
                            rfl rfl (effCushionL_eq .mFR L) (effCushionR_eq .mFR _)
                            (effCushionL_eq .mDL L) (effCushionR_eq .mDL _)
                            hval' (by omega) (hu_id specL L) hhuR (by omega) (by omega)
                            (fun hp => by dsimp only; have := hgrowR hp; omega) ?_ ?_
                          · rw [evalStackCfg, encR_cons_R0, encR_cons_R1_dec]; exact hdir
                          · rw [evalStackCfg, evalStackCfg, encR_cons_R0, encR_cons_R1_dec, encR_pushR1, encR_pushR0]; exact hreach
                      | R001 =>
                          cases Option.some.inj hs
                          have ⟨hreach, hdir⟩ := tm_FR_000 (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR (decR001 dg rest2))
                          have hv1 := validR_tail hvR
                          have ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hconsR⟩ :=
                            huR_pfx_R001_to_R1 [(.R0, 0)] 5 dg rest2 (by omega) hv1
                          have hval' : evalOneSidedValid guardSpec ⟨.mDL, L, pushR1 5 (decR001 dg rest2)⟩ = true :=
                            (evalValid_iff _).mpr ⟨hvL, validR_pushR1 5 (validR_decR001 dg hv1)⟩
                          refine mk_step_RL (s := ⟨.mFR, L, (.R0, 0) :: (.R001, dg) :: rest2⟩)
                            (s' := ⟨.mDL, L, pushR1 5 (decR001 dg rest2)⟩) (n := 6)
                            rfl rfl (effCushionL_eq .mFR L) (effCushionR_eq .mFR _)
                            (effCushionL_eq .mDL L) (effCushionR_eq .mDL _)
                            hval' (by omega) (hu_id specL L) hhuR
                            (by rw [blR_sing_R0] at hrdR; omega) (by omega)
                            (fun hp => by dsimp only; have hc := hconsR hp; rw [blR_sing_R0] at hc; dsimp only [List.cons_append, List.nil_append] at hc; omega) ?_ ?_
                          · rw [evalStackCfg, encR_cons_R0, encR_cons_R001_dec]; exact hdir
                          · rw [evalStackCfg, evalStackCfg, encR_cons_R0, encR_cons_R001_dec, encR_pushR1]; exact hreach
              | 1 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g rest2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R0 => nomatch hvR
                      | R1 => nomatch hvR
                      | R001 =>
                          cases Option.some.inj hs
                          have ⟨hreach, hdir⟩ := tm_FR_000 (encGuardedHalf specL L)
                            ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decR001 dg rest2))
                          have hv1 := validR_tail hvR
                          have ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hconsR⟩ :=
                            huR_pfx_R001_to_R1_R0_R1 [(.R0, 1)] 4 dg rest2 (by omega) hv1
                          have hval' : evalOneSidedValid guardSpec
                              ⟨.mDL, L, pushR1 4 (pushR0 1 (pushR1 1 (decR001 dg rest2)))⟩ = true :=
                            (evalValid_iff _).mpr ⟨hvL, validR_pushR1 4 (validR_pushR0 1 (validR_pushR1 1 (validR_decR001 dg hv1)))⟩
                          refine mk_step_RL (s := ⟨.mFR, L, (.R0, 1) :: (.R001, dg) :: rest2⟩)
                            (s' := ⟨.mDL, L, pushR1 4 (pushR0 1 (pushR1 1 (decR001 dg rest2)))⟩) (n := 6)
                            rfl rfl (effCushionL_eq .mFR L) (effCushionR_eq .mFR _)
                            (effCushionL_eq .mDL L) (effCushionR_eq .mDL _)
                            hval' (by omega) (hu_id specL L) hhuR
                            (by rw [blR_sing_R0] at hrdR; omega) (by omega)
                            (fun hp => by dsimp only; have hc := hconsR hp; rw [blR_sing_R0] at hc; dsimp only [List.cons_append, List.nil_append] at hc; omega) ?_ ?_
                          · rw [evalStackCfg, encR_cons_R0, encR_cons_R001_dec]; exact hdir
                          · rw [evalStackCfg, evalStackCfg, encR_cons_R0, encR_cons_R001_dec, encR_pushR1, encR_pushR0, encR_pushR1]; exact hreach
              | 2 =>
                  cases Option.some.inj hs
                  have ⟨hreach, hdir⟩ := tm_FR_000 (encGuardedHalf specL L) (encGuardedHalf specR rest)
                  have hval' : evalOneSidedValid guardSpec ⟨.mDL, L, pushR1 4 rest⟩ = true :=
                    (evalValid_iff _).mpr ⟨hvL, validR_pushR1 4 (validR_tail hvR)⟩
                  refine mk_step_RL (s := ⟨.mFR, L, (.R0, 2) :: rest⟩)
                    (s' := ⟨.mDL, L, pushR1 4 rest⟩) (n := 6)
                    rfl rfl (effCushionL_eq .mFR L) (effCushionR_eq .mFR _)
                    (effCushionL_eq .mDL L) (effCushionR_eq .mDL _)
                    hval' (by omega) (hu_id specL L) (huR_R0_to_R1 2 4 rest (by omega))
                    (by omega) (by omega) (fun h => by nomatch h) ?_ ?_
                  · rw [evalStackCfg, encR_cons_R0]; exact hdir
                  · rw [evalStackCfg, evalStackCfg, encR_cons_R0, encR_pushR1]; exact hreach
              | d' + 3 =>
                  cases Option.some.inj hs
                  have ⟨hreach, hdir⟩ := tm_FR_000 (encGuardedHalf specL L) (encGuardedHalf specR ((.R0, d') :: rest))
                  have hvR' : validR ((.R0, d') :: rest) = true := by
                    cases rest with
                    | nil => nomatch hvR
                    | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => nomatch hvR | R1 => nomatch hvR | R001 => exact hvR
                  have hval' : evalOneSidedValid guardSpec ⟨.mDL, L, pushR1 4 ((.R0, d') :: rest)⟩ = true :=
                    (evalValid_iff _).mpr ⟨hvL, validR_pushR1 4 hvR'⟩
                  refine mk_step_RL (s := ⟨.mFR, L, (.R0, d' + 3) :: rest⟩)
                    (s' := ⟨.mDL, L, pushR1 4 ((.R0, d') :: rest)⟩) (n := 6)
                    rfl rfl (effCushionL_eq .mFR L) (effCushionR_eq .mFR _)
                    (effCushionL_eq .mDL L) (effCushionR_eq .mDL _)
                    hval' (by omega) (hu_id specL L) (huR_R0_peel_R1 d' 3 4 rest (by omega) (by omega))
                    (by omega) (by omega)
                    (fun _ => by dsimp only; rw [blR_pushR1]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]; omega) ?_ ?_
                  · have hpow : encGuardedHalf specR ((.R0, d' + 3) :: rest) =
                        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R0, d') :: rest) := by
                      rw [encR_cons_R0, encR_cons_R0, show d' + 3 + 1 = 3 + (d' + 1) by omega,
                        list_pow_add, append_assoc_lb]; rfl
                    rw [evalStackCfg, hpow]; exact hdir
                  · have hpow : encGuardedHalf specR ((.R0, d' + 3) :: rest) =
                        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R0, d') :: rest) := by
                      rw [encR_cons_R0, encR_cons_R0, show d' + 3 + 1 = 3 + (d' + 1) by omega,
                        list_pow_add, append_assoc_lb]; rfl
                    rw [evalStackCfg, evalStackCfg, hpow, encR_pushR1]; exact hreach
  | mAR =>
      cases R with
      | nil =>
          cases Option.some.inj hs
          have ⟨hreach, hdir⟩ := tm_AR_0000 (encGuardedHalf specL L) default
          have hdef4 : ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
            rw [zero_cons_default, zero_cons_default, zero_cons_default, zero_cons_default]
          rw [hdef4] at hreach hdir
          refine mk_step_RL (s := ⟨.mAR, L, []⟩) (s' := ⟨.mDL, pushL1 2 L, [(.R1, 1)]⟩) (n := 5)
            rfl rfl (effCushionL_eq .mAR L) (effCushionR_eq .mAR [])
            (effCushionL_eq .mDL _) (effCushionR_eq .mDL _)
            ((evalValid_iff _).mpr ⟨validL_pushL1 2 hvL, rfl⟩) (by omega)
            (huL_pushL1 2 L) (huR_pushR1 2 []) (by omega) (by omega)
            (fun h => by nomatch h) hdir ?_
          rw [evalStackCfg, evalStackCfg, encR_nil, encL_pushL1, encR_cons_R1]; exact hreach
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              cases Option.some.inj hs
              have hsw := sweep_AR_R1 (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR rest)
              have hval' : evalOneSidedValid guardSpec ⟨.mAR, pushL1 (d + 1) L, rest⟩ = true :=
                (evalValid_iff _).mpr ⟨validL_pushL1 _ hvL, validR_tail hvR⟩
              refine mk_step_RR (s := ⟨.mAR, L, (.R1, d) :: rest⟩)
                (s' := ⟨.mAR, pushL1 (d + 1) L, rest⟩) (n := d + 1)
                rfl rfl (effCushionL_eq .mAR L) (effCushionR_eq .mAR _)
                (effCushionL_eq .mAR _) (effCushionR_eq .mAR rest)
                hval' (by omega) (huL_pushL1 (d + 1) L) (hu_pop_head specR (.R1, d) rest)
                (by rw [blR_R1]; omega) (by omega)
                (by dsimp only; rw [blL_pushL1]; omega) ?_
              rw [evalStackCfg, evalStackCfg, encR_cons_R1, encL_pushL1]; exact hsw
          | R001 =>
              cases Option.some.inj hs
              have ⟨hreach, hdir⟩ := tm_AR_001 (encGuardedHalf specL L) (encGuardedHalf specR (decR001 d rest))
              have ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hconsR⟩ := huR_mAR_R001 d rest hvR
              have hval' : evalOneSidedValid guardSpec ⟨.mDL, pushL1 2 L, pushR0 1 (decR001 d rest)⟩ = true :=
                (evalValid_iff _).mpr ⟨validL_pushL1 2 hvL, validR_pushR0 1 (validR_decR001 d hvR)⟩
              refine mk_step_RL (s := ⟨.mAR, L, (.R001, d) :: rest⟩)
                (s' := ⟨.mDL, pushL1 2 L, pushR0 1 (decR001 d rest)⟩) (n := 3)
                rfl rfl (effCushionL_eq .mAR L) (effCushionR_eq .mAR _)
                (effCushionL_eq .mDL _) (effCushionR_eq .mDL _)
                hval' (by omega) (huL_pushL1 2 L) hhuR (by omega) (by omega)
                (fun hp => by dsimp only; rw [blL_pushL1]; have := hconsR hp; omega) ?_ ?_
              · rw [evalStackCfg, encR_cons_R001_dec]; exact hdir
              · rw [evalStackCfg, evalStackCfg, encR_cons_R001_dec, encL_pushL1, encR_pushR0]; exact hreach
          | R0 =>
              match d with
              | 0 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g rest2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R0 => nomatch hvR
                      | R1 => nomatch hs
                      | R001 =>
                          cases Option.some.inj hs
                          have h4 := tm_AR_0001 (encGuardedHalf specL L)
                            ((([0, 0, 1] : List (Fin 2)) ^ dg) +> encGuardedHalf specR rest2)
                          have hsw := sweep_FR_R001 dg
                            ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
                            (encGuardedHalf specR rest2)
                          have hreach := mstep_add h4 hsw
                          have hval' : evalOneSidedValid guardSpec
                              ⟨.mFR, push101Rep dg (pushL1 3 L), rest2⟩ = true :=
                            (evalValid_iff _).mpr ⟨validL_push101Rep dg (validL_pushL1 3 hvL),
                              validR_tail (validR_tail hvR)⟩
                          have hhuR : HalfUpdate specR ((.R0, 0) :: (.R001, dg) :: rest2) rest2
                              (1 + 3 * (dg + 1)) 0 false := by
                            refine Or.inl ⟨[(.R0, 0), (.R001, dg)], [], rest2, rfl, rfl, ?_, rfl, rfl⟩
                            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R001]
                          refine mk_step_RR (s := ⟨.mAR, L, (.R0, 0) :: (.R001, dg) :: rest2⟩)
                            (s' := ⟨.mFR, push101Rep dg (pushL1 3 L), rest2⟩) (n := 4 + 3 * dg)
                            rfl rfl (effCushionL_eq .mAR L) (effCushionR_eq .mAR _)
                            (effCushionL_eq .mFR _) (effCushionR_eq .mFR rest2)
                            hval' (by omega) (huL_push101Rep_pushL1 dg 3 L) hhuR
                            (by omega) (by omega)
                            (by dsimp only; rw [blL_push101Rep, blL_pushL1]; omega) ?_
                          have hR_eq : encGuardedHalf specR ((.R0, 0) :: (.R001, dg) :: rest2) =
                              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                                ((([0, 0, 1] : List (Fin 2)) ^ dg) +> encGuardedHalf specR rest2) := by
                            rw [encR_cons_R0, encR_cons_R001, list_pow_succ_left, append_assoc_lb]; rfl
                          have hL_eq : encGuardedHalf specL (push101Rep dg (pushL1 3 L)) =
                              ((([1, 0, 1] : List (Fin 2)) ^ dg) +>
                                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)) := by
                            rw [encL_push101Rep, encL_pushL1]; rfl
                          rw [evalStackCfg, evalStackCfg, hR_eq, hL_eq]; exact hreach
              | 1 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g rest2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R0 => nomatch hvR
                      | R1 => nomatch hvR
                      | R001 =>
                          cases Option.some.inj hs
                          have ⟨hreach, hdir⟩ := tm_AR_0000 (encGuardedHalf specL L)
                            ((1 : Fin 2) >> encGuardedHalf specR (decR001 dg rest2))
                          have hv1 := validR_tail hvR
                          have ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hconsR⟩ :=
                            huR_pfx_R001_to_R1 [(.R0, 1)] 3 dg rest2 (by omega) hv1
                          have hval' : evalOneSidedValid guardSpec
                              ⟨.mDL, pushL1 2 L, pushR1 3 (decR001 dg rest2)⟩ = true :=
                            (evalValid_iff _).mpr ⟨validL_pushL1 2 hvL, validR_pushR1 3 (validR_decR001 dg hv1)⟩
                          refine mk_step_RL (s := ⟨.mAR, L, (.R0, 1) :: (.R001, dg) :: rest2⟩)
                            (s' := ⟨.mDL, pushL1 2 L, pushR1 3 (decR001 dg rest2)⟩) (n := 5)
                            rfl rfl (effCushionL_eq .mAR L) (effCushionR_eq .mAR _)
                            (effCushionL_eq .mDL _) (effCushionR_eq .mDL _)
                            hval' (by omega) (huL_pushL1 2 L) hhuR
                            (by rw [blR_sing_R0] at hrdR; omega) (by omega)
                            (fun hp => by dsimp only; rw [blL_pushL1]; have hc := hconsR hp; rw [blR_sing_R0] at hc; dsimp only [List.cons_append, List.nil_append] at hc; omega) ?_ ?_
                          · rw [evalStackCfg, encR_cons_R0, encR_cons_R001_dec]; exact hdir
                          · rw [evalStackCfg, evalStackCfg, encR_cons_R0, encR_cons_R001_dec, encL_pushL1, encR_pushR1]; exact hreach
              | 2 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g rest2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R0 => nomatch hvR
                      | R1 => nomatch hvR
                      | R001 =>
                          cases Option.some.inj hs
                          have ⟨hreach, hdir⟩ := tm_AR_0000 (encGuardedHalf specL L)
                            ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decR001 dg rest2))
                          have hv1 := validR_tail hvR
                          have ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hconsR⟩ :=
                            huR_pfx_R001_to_R1_R0_R1 [(.R0, 2)] 2 dg rest2 (by omega) hv1
                          have hval' : evalOneSidedValid guardSpec
                              ⟨.mDL, pushL1 2 L, pushR1 2 (pushR0 1 (pushR1 1 (decR001 dg rest2)))⟩ = true :=
                            (evalValid_iff _).mpr ⟨validL_pushL1 2 hvL,
                              validR_pushR1 2 (validR_pushR0 1 (validR_pushR1 1 (validR_decR001 dg hv1)))⟩
                          refine mk_step_RL (s := ⟨.mAR, L, (.R0, 2) :: (.R001, dg) :: rest2⟩)
                            (s' := ⟨.mDL, pushL1 2 L, pushR1 2 (pushR0 1 (pushR1 1 (decR001 dg rest2)))⟩) (n := 5)
                            rfl rfl (effCushionL_eq .mAR L) (effCushionR_eq .mAR _)
                            (effCushionL_eq .mDL _) (effCushionR_eq .mDL _)
                            hval' (by omega) (huL_pushL1 2 L) hhuR
                            (by rw [blR_sing_R0] at hrdR; omega) (by omega)
                            (fun hp => by dsimp only; rw [blL_pushL1]; have hc := hconsR hp; rw [blR_sing_R0] at hc; dsimp only [List.cons_append, List.nil_append] at hc; omega) ?_ ?_
                          · rw [evalStackCfg, encR_cons_R0, encR_cons_R001_dec]; exact hdir
                          · rw [evalStackCfg, evalStackCfg, encR_cons_R0, encR_cons_R001_dec, encL_pushL1, encR_pushR1, encR_pushR0, encR_pushR1]; exact hreach
              | 3 =>
                  cases Option.some.inj hs
                  have ⟨hreach, hdir⟩ := tm_AR_0000 (encGuardedHalf specL L) (encGuardedHalf specR rest)
                  have hval' : evalOneSidedValid guardSpec ⟨.mDL, pushL1 2 L, pushR1 2 rest⟩ = true :=
                    (evalValid_iff _).mpr ⟨validL_pushL1 2 hvL, validR_pushR1 2 (validR_tail hvR)⟩
                  refine mk_step_RL (s := ⟨.mAR, L, (.R0, 3) :: rest⟩)
                    (s' := ⟨.mDL, pushL1 2 L, pushR1 2 rest⟩) (n := 5)
                    rfl rfl (effCushionL_eq .mAR L) (effCushionR_eq .mAR _)
                    (effCushionL_eq .mDL _) (effCushionR_eq .mDL _)
                    hval' (by omega) (huL_pushL1 2 L) (huR_R0_to_R1 3 2 rest (by omega))
                    (by omega) (by omega) (fun h => by nomatch h) ?_ ?_
                  · rw [evalStackCfg, encR_cons_R0]; exact hdir
                  · rw [evalStackCfg, evalStackCfg, encR_cons_R0, encL_pushL1, encR_pushR1]; exact hreach
              | d' + 4 =>
                  cases Option.some.inj hs
                  have ⟨hreach, hdir⟩ := tm_AR_0000 (encGuardedHalf specL L) (encGuardedHalf specR ((.R0, d') :: rest))
                  have hvR' : validR ((.R0, d') :: rest) = true := by
                    cases rest with
                    | nil => nomatch hvR
                    | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => nomatch hvR | R1 => nomatch hvR | R001 => exact hvR
                  have hval' : evalOneSidedValid guardSpec ⟨.mDL, pushL1 2 L, pushR1 2 ((.R0, d') :: rest)⟩ = true :=
                    (evalValid_iff _).mpr ⟨validL_pushL1 2 hvL, validR_pushR1 2 hvR'⟩
                  refine mk_step_RL (s := ⟨.mAR, L, (.R0, d' + 4) :: rest⟩)
                    (s' := ⟨.mDL, pushL1 2 L, pushR1 2 ((.R0, d') :: rest)⟩) (n := 5)
                    rfl rfl (effCushionL_eq .mAR L) (effCushionR_eq .mAR _)
                    (effCushionL_eq .mDL _) (effCushionR_eq .mDL _)
                    hval' (by omega) (huL_pushL1 2 L) (huR_R0_peel_R1 d' 4 2 rest (by omega) (by omega))
                    (by omega) (by omega)
                    (fun _ => by dsimp only; rw [blL_pushL1, blR_pushR1]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]; omega) ?_ ?_
                  · have hpow : encGuardedHalf specR ((.R0, d' + 4) :: rest) =
                        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R0, d') :: rest) := by
                      rw [encR_cons_R0, encR_cons_R0, show d' + 4 + 1 = 4 + (d' + 1) by omega,
                        list_pow_add, append_assoc_lb]; rfl
                    rw [evalStackCfg, hpow]; exact hdir
                  · have hpow : encGuardedHalf specR ((.R0, d' + 4) :: rest) =
                        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R0, d') :: rest) := by
                      rw [encR_cons_R0, encR_cons_R0, show d' + 4 + 1 = 4 + (d' + 1) by omega,
                        list_pow_add, append_assoc_lb]; rfl
                    rw [evalStackCfg, evalStackCfg, hpow, encL_pushL1, encR_pushR1]; exact hreach

-- ============================================================================
-- Section 9: Halting Exit-Gate, Structural Audits, & Blank-Tape Orbit
-- ============================================================================

private theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  intro ⟨m, L, R⟩ hv hs
  have ⟨_, hvR⟩ := (evalValid_iff _).mp hv
  cases m with
  | mDL =>
      cases L with
      | nil => nomatch hs
      | cons f _ => rcases f with ⟨t, _⟩; cases t <;> nomatch hs
  | mFR =>
      cases R with
      | nil => nomatch hs
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 => nomatch hs
          | R001 => nomatch hs
          | R0 =>
              match d with
              | 0 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => nomatch hvR | R1 => nomatch hs | R001 => nomatch hs
              | 1 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => nomatch hvR | R1 => nomatch hvR | R001 => nomatch hs
              | 2 => nomatch hs
              | _ + 3 => nomatch hs
  | mAR =>
      cases R with
      | nil => nomatch hs
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 => nomatch hs
          | R001 => nomatch hs
          | R0 =>
              match d with
              | 0 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g rest2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R0 => nomatch hvR
                      | R001 => nomatch hs
                      | R1 =>
                          -- Single halting branch: `A0 -> 1RB`, then `B1 = none` (`n_h = 1`)!
                          refine ⟨1, ((1 : Fin 2) >> encGuardedHalf specL L) {{1}}>
                            ((1 : Fin 2) >> encGuardedHalf specR (decR1 dg rest2)), by decide, ?_, ?_⟩
                          · have h1 := step_headR (raw_A0 (encGuardedHalf specL L)
                              ((1 : Fin 2) >> encGuardedHalf specR (decR1 dg rest2)))
                            have hreach := mstep_cons h1 (mstep_0 _)
                            rw [evalStackCfg, encR_cons_R0, encR_cons_R1_dec]; exact hreach
                          · rw [headRight_cons]; rfl
              | 1 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => nomatch hvR | R1 => nomatch hvR | R001 => nomatch hs
              | 2 =>
                  cases rest with
                  | nil => nomatch hvR
                  | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => nomatch hvR | R1 => nomatch hvR | R001 => nomatch hs
              | 3 => nomatch hs
              | _ + 4 => nomatch hs

private theorem specL_word_inj : Function.Injective specL.word := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd h (by decide)

private theorem specR_word_inj : Function.Injective specR.word := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd h (by decide)

private theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mDL, .mAR, .mFR], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.L01, .L1], [.R0, .R1, .R001],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L01 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
  · intro t
    cases t with
    | R0 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R001 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩

private theorem audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mDL => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mAR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mFR => exact ⟨5, [1], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩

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
  exact ⟨merged_L hvL, merged_R hvR, noAdjStride0_L s.L, noAdjStride0_R s.R,
    noTripleCommute_L hvL, noTripleCommute_R hvR, noAdjNonPrim_L hvL, noAdjNonPrim_R hvR,
    no3Distinct_L s.L, no3Distinct_R s.R, anchored_L hvL, anchored_R hvR⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mDL => change some (3 : Fin 6) ≠ some 1; decide
  | mAR => change some (0 : Fin 6) ≠ some 1; decide
  | mFR => change some (5 : Fin 6) ≠ some 1; decide

private def depthLPair : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L1, 0) :: (.L01, 0) :: depthLPair k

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
  refine ⟨fun D => ⟨.mDL, depthLPair D, []⟩, fun D => ?_⟩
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
  refine ⟨fun D => ⟨.mDL, [(.L01, D)], []⟩, fun D => ?_⟩
  dsimp only
  have hv0 : evalOneSidedValid guardSpec ⟨.mDL, [(.L01, D)], []⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, rfl⟩
  have hsw := sweep_DL_L01 (D + 1) default default
  refine ⟨hv0, ⟨.mDL, [], pushR1 (2 * (D + 1)) []⟩, 2 * (D + 1), rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effCushionL_eq .mDL _, effCushionR_eq .mDL _, effCushionL_eq .mDL _, effCushionR_eq .mDL _]
    refine ⟨by omega, 2 * (D + 1), 0, 0, 2 * (D + 1), false, false,
      ?_, huR_pushR1 (2 * (D + 1)) [], by omega, by omega,
      (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf),
      (fun _ => ⟨Or.inr (by rw [blR_pushR1]; omega), rfl⟩),
      (fun hf => nomatch hf), (fun hf => nomatch hf)⟩
    simpa [blL_L01] using hu_pop_head specL (.L01, D) []
  · intro hf _; nomatch hf
  · intro _ hf; nomatch hf
  · rw [evalStackCfg, evalStackCfg, encL_cons_L01, encL_nil, encR_nil, encR_pushR1]; exact hsw
  · left
    refine ⟨[(.L01, D)], [], [], rfl, rfl, ?_⟩
    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 1)], [(.R1, 1)]⟩

private theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨5, by decide, ?_⟩
  have h1 : step target_tm (init []) =
      some (((1 : Fin 2) >> default) {{1}}> default) := raw_A0 default default
  have h2 : step target_tm (((1 : Fin 2) >> default) {{1}}> default) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> default) {{2}}> default) := raw_B0 _ default
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> default) {{2}}> default) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) {{3}}> default) := raw_C0 _ default
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) {{3}}> default) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) <{{4}} ((1 : Fin 2) >> default)) := raw_D0 _ default
  have h5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) <{{4}} ((1 : Fin 2) >> default)) =
      some (evalStackCfg s₀) := by
    have hr := step_headL (raw_E1 ((1 : Fin 2) >> (1 : Fin 2) >> default) ((1 : Fin 2) >> default))
    rw [evalStackCfg, s₀, encL_cons_L1, encR_cons_R1, encL_nil, encR_nil]; exact hr
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _)))))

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

private def s_1 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0)], [(.R1, 1)]⟩
private def s_7 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, 0)], [(.R001, 0), (.R1, 1)]⟩
private def s_9 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0)], [(.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_15 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 2)], [(.R001, 0), (.R0, 0), (.R1, 0)]⟩
private def s_21 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 1)], [(.R1, 1), (.R001, 0)]⟩
private def s_27 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 0), (.L1, 0), (.L01, 0)], [(.R1, 3)]⟩
private def s_33 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0)], [(.R1, 1), (.R001, 1), (.R1, 1)]⟩
private def s_39 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 2)], [(.R001, 0), (.R1, 4)]⟩
private def s_45 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 1), (.L1, 1)], [(.R001, 0), (.R1, 0)]⟩
private def s_50 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, 2), (.L1, 1)], [(.R1, 3)]⟩
private def s_56 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 0)], [(.R001, 0), (.R1, 5)]⟩
private def s_62 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 2)], [(.R001, 0), (.R1, 1)]⟩
private def s_68 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 4)], [(.R1, 3)]⟩
private def s_70 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, 4)], [(.R001, 0), (.R1, 1)]⟩
private def s_76 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 11)], [(.R1, 1), (.R0, 0), (.R1, 0)]⟩
private def s_80 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 0), (.L1, 9)], [(.R0, 0), (.R1, 0)]⟩
private def s_86 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 8)], [(.R001, 1)]⟩
private def s_92 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 0), (.L1, 7)], [(.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_98 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 5)], [(.R001, 2), (.R1, 1)]⟩
private def s_104 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 5)], [(.R1, 3)]⟩
private def s_110 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 0), (.L1, 5)], [(.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_116 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 3)], [(.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_122 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 3)], []⟩
private def s_123 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 3)], [(.R1, 3)]⟩
private def s_129 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 3)], [(.R1, 3), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_135 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 3)], [(.R1, 1), (.R001, 1), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_141 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R001, 1), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_147 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 0), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R001, 0)]⟩
private def s_153 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 3), (.R001, 0), (.R1, 1)]⟩
private def s_159 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 3), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_165 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0)], [(.R1, 1), (.R001, 1), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_171 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0)], [(.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_177 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0)], [(.R1, 1)]⟩
private def s_180 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0)], []⟩
private def s_186 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0)], [(.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_192 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, 1), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0)], [(.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_198 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, 0)], [(.R001, 1), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_204 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 3)], [(.R1, 6), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_210 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 0), (.L1, 1)], [(.R001, 0), (.R1, 2), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_216 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 2), (.L1, 1)], [(.R0, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_222 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 0)], [(.R1, 7), (.R0, 0), (.R1, 2), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_228 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 2)], [(.R1, 3), (.R0, 0), (.R1, 2), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_234 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 4)], [(.R0, 0), (.R1, 2), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_240 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 10)], [(.R001, 0), (.R0, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_246 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, 0), (.L1, 11)], [(.R1, 3), (.R0, 0), (.R1, 2), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_252 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 0), (.L1, 9)], [(.R001, 0), (.R1, 1), (.R0, 0), (.R1, 2), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_258 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 2), (.L1, 9)], [(.R1, 1), (.R0, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_264 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 7)], [(.R001, 0), (.R1, 3), (.R001, 0), (.R0, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_270 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 1), (.L1, 7)], [(.R001, 1), (.R0, 0), (.R1, 1), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_276 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 2), (.L1, 7)], [(.R1, 1), (.R001, 0), (.R0, 0), (.R1, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_282 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 0), (.L1, 5)], [(.R1, 3), (.R001, 1), (.R0, 0), (.R1, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_288 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 2), (.L1, 5)], [(.R0, 0), (.R1, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_294 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L01, 0), (.L1, 0), (.L01, 2), (.L1, 5)], [(.R001, 1), (.R0, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_300 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 4)], [(.R001, 0), (.R1, 3), (.R001, 2), (.R0, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_306 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L1, 0), (.L01, 1), (.L1, 3)], [(.R001, 3), (.R0, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_307 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L01, 1), (.L1, 3)], [(.R001, 3), (.R0, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩
private def s_71 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [], [(.R1, 9), (.R001, 0), (.R1, 1)]⟩
private def s_308 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 2), (.L1, 3)], [(.R0, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)]⟩

private theorem hop_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := rfl
private theorem hop_1_7 : iterGuardedStack stepStack 6 s_1 = some s_7 := rfl
private theorem hop_7_9 : iterGuardedStack stepStack 2 s_7 = some s_9 := rfl
private theorem hop_9_15 : iterGuardedStack stepStack 6 s_9 = some s_15 := rfl
private theorem hop_15_21 : iterGuardedStack stepStack 6 s_15 = some s_21 := rfl
private theorem hop_21_27 : iterGuardedStack stepStack 6 s_21 = some s_27 := rfl
private theorem hop_27_33 : iterGuardedStack stepStack 6 s_27 = some s_33 := rfl
private theorem hop_33_39 : iterGuardedStack stepStack 6 s_33 = some s_39 := rfl
private theorem hop_39_45 : iterGuardedStack stepStack 6 s_39 = some s_45 := rfl
private theorem hop_45_50 : iterGuardedStack stepStack 5 s_45 = some s_50 := rfl
private theorem hop_50_56 : iterGuardedStack stepStack 6 s_50 = some s_56 := rfl
private theorem hop_56_62 : iterGuardedStack stepStack 6 s_56 = some s_62 := rfl
private theorem hop_62_68 : iterGuardedStack stepStack 6 s_62 = some s_68 := rfl
private theorem hop_68_70 : iterGuardedStack stepStack 2 s_68 = some s_70 := rfl
private theorem hop_70_76 : iterGuardedStack stepStack 6 s_70 = some s_76 := rfl
private theorem hop_76_80 : iterGuardedStack stepStack 4 s_76 = some s_80 := rfl
private theorem hop_80_86 : iterGuardedStack stepStack 6 s_80 = some s_86 := rfl
private theorem hop_86_92 : iterGuardedStack stepStack 6 s_86 = some s_92 := rfl
private theorem hop_92_98 : iterGuardedStack stepStack 6 s_92 = some s_98 := rfl
private theorem hop_98_104 : iterGuardedStack stepStack 6 s_98 = some s_104 := rfl
private theorem hop_104_110 : iterGuardedStack stepStack 6 s_104 = some s_110 := rfl
private theorem hop_110_116 : iterGuardedStack stepStack 6 s_110 = some s_116 := rfl
private theorem hop_116_122 : iterGuardedStack stepStack 6 s_116 = some s_122 := rfl
private theorem hop_122_123 : iterGuardedStack stepStack 1 s_122 = some s_123 := rfl
private theorem hop_123_129 : iterGuardedStack stepStack 6 s_123 = some s_129 := rfl
private theorem hop_129_135 : iterGuardedStack stepStack 6 s_129 = some s_135 := rfl
private theorem hop_135_141 : iterGuardedStack stepStack 6 s_135 = some s_141 := rfl
private theorem hop_141_147 : iterGuardedStack stepStack 6 s_141 = some s_147 := rfl
private theorem hop_147_153 : iterGuardedStack stepStack 6 s_147 = some s_153 := rfl
private theorem hop_153_159 : iterGuardedStack stepStack 6 s_153 = some s_159 := rfl
private theorem hop_159_165 : iterGuardedStack stepStack 6 s_159 = some s_165 := rfl
private theorem hop_165_171 : iterGuardedStack stepStack 6 s_165 = some s_171 := rfl
private theorem hop_171_177 : iterGuardedStack stepStack 6 s_171 = some s_177 := rfl
private theorem hop_177_180 : iterGuardedStack stepStack 3 s_177 = some s_180 := rfl
private theorem hop_180_186 : iterGuardedStack stepStack 6 s_180 = some s_186 := rfl
private theorem hop_186_192 : iterGuardedStack stepStack 6 s_186 = some s_192 := rfl
private theorem hop_192_198 : iterGuardedStack stepStack 6 s_192 = some s_198 := rfl
private theorem hop_198_204 : iterGuardedStack stepStack 6 s_198 = some s_204 := rfl
private theorem hop_204_210 : iterGuardedStack stepStack 6 s_204 = some s_210 := rfl
private theorem hop_210_216 : iterGuardedStack stepStack 6 s_210 = some s_216 := rfl
private theorem hop_216_222 : iterGuardedStack stepStack 6 s_216 = some s_222 := rfl
private theorem hop_222_228 : iterGuardedStack stepStack 6 s_222 = some s_228 := rfl
private theorem hop_228_234 : iterGuardedStack stepStack 6 s_228 = some s_234 := rfl
private theorem hop_234_240 : iterGuardedStack stepStack 6 s_234 = some s_240 := rfl
private theorem hop_240_246 : iterGuardedStack stepStack 6 s_240 = some s_246 := rfl
private theorem hop_246_252 : iterGuardedStack stepStack 6 s_246 = some s_252 := rfl
private theorem hop_252_258 : iterGuardedStack stepStack 6 s_252 = some s_258 := rfl
private theorem hop_258_264 : iterGuardedStack stepStack 6 s_258 = some s_264 := rfl
private theorem hop_264_270 : iterGuardedStack stepStack 6 s_264 = some s_270 := rfl
private theorem hop_270_276 : iterGuardedStack stepStack 6 s_270 = some s_276 := rfl
private theorem hop_276_282 : iterGuardedStack stepStack 6 s_276 = some s_282 := rfl
private theorem hop_282_288 : iterGuardedStack stepStack 6 s_282 = some s_288 := rfl
private theorem hop_288_294 : iterGuardedStack stepStack 6 s_288 = some s_294 := rfl
private theorem hop_294_300 : iterGuardedStack stepStack 6 s_294 = some s_300 := rfl
private theorem hop_300_306 : iterGuardedStack stepStack 6 s_300 = some s_306 := rfl
private theorem hop_306_307 : iterGuardedStack stepStack 1 s_306 = some s_307 := rfl

private theorem orb_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := hop_0_1
private theorem orb_7 : iterGuardedStack stepStack 7 s₀ = some s_7 :=
  iterStack_trans_eq 1 6 7 s₀ s_1 s_7 rfl orb_1 hop_1_7
private theorem orb_9 : iterGuardedStack stepStack 9 s₀ = some s_9 :=
  iterStack_trans_eq 7 2 9 s₀ s_7 s_9 rfl orb_7 hop_7_9
private theorem orb_15 : iterGuardedStack stepStack 15 s₀ = some s_15 :=
  iterStack_trans_eq 9 6 15 s₀ s_9 s_15 rfl orb_9 hop_9_15
private theorem orb_21 : iterGuardedStack stepStack 21 s₀ = some s_21 :=
  iterStack_trans_eq 15 6 21 s₀ s_15 s_21 rfl orb_15 hop_15_21
private theorem orb_27 : iterGuardedStack stepStack 27 s₀ = some s_27 :=
  iterStack_trans_eq 21 6 27 s₀ s_21 s_27 rfl orb_21 hop_21_27
private theorem orb_33 : iterGuardedStack stepStack 33 s₀ = some s_33 :=
  iterStack_trans_eq 27 6 33 s₀ s_27 s_33 rfl orb_27 hop_27_33
private theorem orb_39 : iterGuardedStack stepStack 39 s₀ = some s_39 :=
  iterStack_trans_eq 33 6 39 s₀ s_33 s_39 rfl orb_33 hop_33_39
private theorem orb_45 : iterGuardedStack stepStack 45 s₀ = some s_45 :=
  iterStack_trans_eq 39 6 45 s₀ s_39 s_45 rfl orb_39 hop_39_45
private theorem orb_50 : iterGuardedStack stepStack 50 s₀ = some s_50 :=
  iterStack_trans_eq 45 5 50 s₀ s_45 s_50 rfl orb_45 hop_45_50
private theorem orb_56 : iterGuardedStack stepStack 56 s₀ = some s_56 :=
  iterStack_trans_eq 50 6 56 s₀ s_50 s_56 rfl orb_50 hop_50_56
private theorem orb_62 : iterGuardedStack stepStack 62 s₀ = some s_62 :=
  iterStack_trans_eq 56 6 62 s₀ s_56 s_62 rfl orb_56 hop_56_62
private theorem orb_68 : iterGuardedStack stepStack 68 s₀ = some s_68 :=
  iterStack_trans_eq 62 6 68 s₀ s_62 s_68 rfl orb_62 hop_62_68
private theorem orb_70 : iterGuardedStack stepStack 70 s₀ = some s_70 :=
  iterStack_trans_eq 68 2 70 s₀ s_68 s_70 rfl orb_68 hop_68_70
private theorem orb_76 : iterGuardedStack stepStack 76 s₀ = some s_76 :=
  iterStack_trans_eq 70 6 76 s₀ s_70 s_76 rfl orb_70 hop_70_76
private theorem orb_80 : iterGuardedStack stepStack 80 s₀ = some s_80 :=
  iterStack_trans_eq 76 4 80 s₀ s_76 s_80 rfl orb_76 hop_76_80
private theorem orb_86 : iterGuardedStack stepStack 86 s₀ = some s_86 :=
  iterStack_trans_eq 80 6 86 s₀ s_80 s_86 rfl orb_80 hop_80_86
private theorem orb_92 : iterGuardedStack stepStack 92 s₀ = some s_92 :=
  iterStack_trans_eq 86 6 92 s₀ s_86 s_92 rfl orb_86 hop_86_92
private theorem orb_98 : iterGuardedStack stepStack 98 s₀ = some s_98 :=
  iterStack_trans_eq 92 6 98 s₀ s_92 s_98 rfl orb_92 hop_92_98
private theorem orb_104 : iterGuardedStack stepStack 104 s₀ = some s_104 :=
  iterStack_trans_eq 98 6 104 s₀ s_98 s_104 rfl orb_98 hop_98_104
private theorem orb_110 : iterGuardedStack stepStack 110 s₀ = some s_110 :=
  iterStack_trans_eq 104 6 110 s₀ s_104 s_110 rfl orb_104 hop_104_110
private theorem orb_116 : iterGuardedStack stepStack 116 s₀ = some s_116 :=
  iterStack_trans_eq 110 6 116 s₀ s_110 s_116 rfl orb_110 hop_110_116
private theorem orb_122 : iterGuardedStack stepStack 122 s₀ = some s_122 :=
  iterStack_trans_eq 116 6 122 s₀ s_116 s_122 rfl orb_116 hop_116_122
private theorem orb_123 : iterGuardedStack stepStack 123 s₀ = some s_123 :=
  iterStack_trans_eq 122 1 123 s₀ s_122 s_123 rfl orb_122 hop_122_123
private theorem orb_129 : iterGuardedStack stepStack 129 s₀ = some s_129 :=
  iterStack_trans_eq 123 6 129 s₀ s_123 s_129 rfl orb_123 hop_123_129
private theorem orb_135 : iterGuardedStack stepStack 135 s₀ = some s_135 :=
  iterStack_trans_eq 129 6 135 s₀ s_129 s_135 rfl orb_129 hop_129_135
private theorem orb_141 : iterGuardedStack stepStack 141 s₀ = some s_141 :=
  iterStack_trans_eq 135 6 141 s₀ s_135 s_141 rfl orb_135 hop_135_141
private theorem orb_147 : iterGuardedStack stepStack 147 s₀ = some s_147 :=
  iterStack_trans_eq 141 6 147 s₀ s_141 s_147 rfl orb_141 hop_141_147
private theorem orb_153 : iterGuardedStack stepStack 153 s₀ = some s_153 :=
  iterStack_trans_eq 147 6 153 s₀ s_147 s_153 rfl orb_147 hop_147_153
private theorem orb_159 : iterGuardedStack stepStack 159 s₀ = some s_159 :=
  iterStack_trans_eq 153 6 159 s₀ s_153 s_159 rfl orb_153 hop_153_159
private theorem orb_165 : iterGuardedStack stepStack 165 s₀ = some s_165 :=
  iterStack_trans_eq 159 6 165 s₀ s_159 s_165 rfl orb_159 hop_159_165
private theorem orb_171 : iterGuardedStack stepStack 171 s₀ = some s_171 :=
  iterStack_trans_eq 165 6 171 s₀ s_165 s_171 rfl orb_165 hop_165_171
private theorem orb_177 : iterGuardedStack stepStack 177 s₀ = some s_177 :=
  iterStack_trans_eq 171 6 177 s₀ s_171 s_177 rfl orb_171 hop_171_177
private theorem orb_180 : iterGuardedStack stepStack 180 s₀ = some s_180 :=
  iterStack_trans_eq 177 3 180 s₀ s_177 s_180 rfl orb_177 hop_177_180
private theorem orb_186 : iterGuardedStack stepStack 186 s₀ = some s_186 :=
  iterStack_trans_eq 180 6 186 s₀ s_180 s_186 rfl orb_180 hop_180_186
private theorem orb_192 : iterGuardedStack stepStack 192 s₀ = some s_192 :=
  iterStack_trans_eq 186 6 192 s₀ s_186 s_192 rfl orb_186 hop_186_192
private theorem orb_198 : iterGuardedStack stepStack 198 s₀ = some s_198 :=
  iterStack_trans_eq 192 6 198 s₀ s_192 s_198 rfl orb_192 hop_192_198
private theorem orb_204 : iterGuardedStack stepStack 204 s₀ = some s_204 :=
  iterStack_trans_eq 198 6 204 s₀ s_198 s_204 rfl orb_198 hop_198_204
private theorem orb_210 : iterGuardedStack stepStack 210 s₀ = some s_210 :=
  iterStack_trans_eq 204 6 210 s₀ s_204 s_210 rfl orb_204 hop_204_210
private theorem orb_216 : iterGuardedStack stepStack 216 s₀ = some s_216 :=
  iterStack_trans_eq 210 6 216 s₀ s_210 s_216 rfl orb_210 hop_210_216
private theorem orb_222 : iterGuardedStack stepStack 222 s₀ = some s_222 :=
  iterStack_trans_eq 216 6 222 s₀ s_216 s_222 rfl orb_216 hop_216_222
private theorem orb_228 : iterGuardedStack stepStack 228 s₀ = some s_228 :=
  iterStack_trans_eq 222 6 228 s₀ s_222 s_228 rfl orb_222 hop_222_228
private theorem orb_234 : iterGuardedStack stepStack 234 s₀ = some s_234 :=
  iterStack_trans_eq 228 6 234 s₀ s_228 s_234 rfl orb_228 hop_228_234
private theorem orb_240 : iterGuardedStack stepStack 240 s₀ = some s_240 :=
  iterStack_trans_eq 234 6 240 s₀ s_234 s_240 rfl orb_234 hop_234_240
private theorem orb_246 : iterGuardedStack stepStack 246 s₀ = some s_246 :=
  iterStack_trans_eq 240 6 246 s₀ s_240 s_246 rfl orb_240 hop_240_246
private theorem orb_252 : iterGuardedStack stepStack 252 s₀ = some s_252 :=
  iterStack_trans_eq 246 6 252 s₀ s_246 s_252 rfl orb_246 hop_246_252
private theorem orb_258 : iterGuardedStack stepStack 258 s₀ = some s_258 :=
  iterStack_trans_eq 252 6 258 s₀ s_252 s_258 rfl orb_252 hop_252_258
private theorem orb_264 : iterGuardedStack stepStack 264 s₀ = some s_264 :=
  iterStack_trans_eq 258 6 264 s₀ s_258 s_264 rfl orb_258 hop_258_264
private theorem orb_270 : iterGuardedStack stepStack 270 s₀ = some s_270 :=
  iterStack_trans_eq 264 6 270 s₀ s_264 s_270 rfl orb_264 hop_264_270
private theorem orb_276 : iterGuardedStack stepStack 276 s₀ = some s_276 :=
  iterStack_trans_eq 270 6 276 s₀ s_270 s_276 rfl orb_270 hop_270_276
private theorem orb_282 : iterGuardedStack stepStack 282 s₀ = some s_282 :=
  iterStack_trans_eq 276 6 282 s₀ s_276 s_282 rfl orb_276 hop_276_282
private theorem orb_288 : iterGuardedStack stepStack 288 s₀ = some s_288 :=
  iterStack_trans_eq 282 6 288 s₀ s_282 s_288 rfl orb_282 hop_282_288
private theorem orb_294 : iterGuardedStack stepStack 294 s₀ = some s_294 :=
  iterStack_trans_eq 288 6 294 s₀ s_288 s_294 rfl orb_288 hop_288_294
private theorem orb_300 : iterGuardedStack stepStack 300 s₀ = some s_300 :=
  iterStack_trans_eq 294 6 300 s₀ s_294 s_300 rfl orb_294 hop_294_300
private theorem orb_306 : iterGuardedStack stepStack 306 s₀ = some s_306 :=
  iterStack_trans_eq 300 6 306 s₀ s_300 s_306 rfl orb_300 hop_300_306
private theorem orb_307 : iterGuardedStack stepStack 307 s₀ = some s_307 :=
  iterStack_trans_eq 306 1 307 s₀ s_306 s_307 rfl orb_306 hop_306_307

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨50, 123, s_50, s_123, by decide, by decide, by decide, orb_50, orb_123,
    by decide, by decide, by decide⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.L.length ∧
       12 ≤ guardedStackBitLen specL s_nd1.L ∧
       guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L) :=
  ⟨80, 180, s_80, s_180, by decide, by decide, by decide, orb_80, orb_180,
    by decide, by decide, by decide⟩

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨70, s_70, s_71, by decide, orb_70, rfl,
    4, [], rfl, by decide, ⟨(.L01, 4), rfl⟩⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R001, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨307, s_307, s_308, by decide, orb_307, rfl,
    3, [(.R0, 0), (.R001, 0), (.R1, 1), (.R001, 0), (.R1, 1)], rfl, by decide, ⟨(.R001, 3), rfl⟩⟩

private theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mDL => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mFR => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mAR => exact ⟨9, s_9, by decide, orb_9, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L01, .R001,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    left_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s _ => coalesced_L s.L⟩,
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

end BusyBeaver.M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC
