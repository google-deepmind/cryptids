/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB.PriorGuarded

/-!
# Busy Beaver Machine `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# Machine (`1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`) — Official One-Sided Word-Stack Reduction

Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm` (`Option B`)
for E1 Group 46 (`E1-92`), with ZERO dependency on `PriorGuarded` or `set_option`:
- **4 nullary control modes (`StackMode`, `4 ≤ 6`):** `mCR` (`{{2}}>`), `mFL` (`<{{5}}`
  on head bit `0`), `mF1` (`<{{5}}` with `modePfxL = [1]`), `mAL` (`<{{0}}` on empty `R`),
  eliminating 3 raw TM control states (`1`, `3`, `4`; witness `q_elim = 4`).
- **Right-side word-stack alphabet (`TokR`, `3 ≤ 5`, `NoFactor [0, 0, 1]`):**
  `R1 = [1]`, `R10 = [1, 0]`, `R50 = [1, 1, 1, 1, 1, 0]` (designated `tR`). All `stride = 1, offset = 1`.
- **Left-side word-stack alphabet (`TokL`, `3 ≤ 5`, dense binary):**
  `L0 = [0]`, `L1 = [1]`, `L011 = [0, 1, 1]` (designated `tL`). All `stride = 1, offset = 1`.
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47` on `.rightSide`):**
  every structural invariant is purely local (`headOkL`/`headOkR`/`winOkL`/`winOkR`/`tailOkL`/`tailOkR`).
- **Bilateral `PopsTop` multi-cell sweeps on the real blank-tape orbit:**
  - `orbit_word_sweep_L` (`tL = .L011`, `d = 4 ≥ 3`): `k_orbL = 200` (`mFL → mF1`).
  - `orbit_word_sweep_R` (`tR = .R50`, `d = 3 ≥ 3`): `k_orbR = 401` (`mCR → mCR`, `32*m`-step paired sweep).
- **Exact halting exit-gate soundness (`step_none_halts`):** `n_h ∈ {3, 6} ≤ 64`.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- (Strictly isolated for structural isolation: `guardSpec` and `stepStack`
--  do not reference each other, `target_tm`, TM semantics, `ListBlank`, or `Classical`.)
-- ============================================================================

/-- Four nullary control modes of `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` (`E1-92`), eliminating 3 raw TM states
    (`1`, `3`, and halting state `4`). -/
inductive StackMode
  | mCR
  | mFL
  | mF1
  | mAL
  deriving DecidableEq, Repr

/-- Left half-tape word-stack tokens (dense side; all `stride = 1, offset = 1, base = []`). -/
inductive TokL
  | L0
  | L1
  | L011
  deriving DecidableEq, Repr

/-- Right half-tape word-stack tokens (nowhere-dense `NoFactor [0, 0, 1]`; all `stride = 1, offset = 1, base = []`). -/
inductive TokR
  | R1
  | R10
  | R50
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | .mFL, (.L1, _) :: _ => false
  | _, _ => true

def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | .mAL, _ :: _ => false
  | _, _ => true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L0, _), (.L0, _), _ => false
  | (.L1, _), (.L1, _), _ => false
  | (.L011, _), (.L011, _), _ => false
  | (.L0, _), (.L1, (c, _)), _ => c.val == 0
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.L0, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R1, _), (.R1, _), _ => false
  | (.R1, _), (.R50, _), _ => false
  | (.R1, (c, _)), (.R10, _), _ => c.val != 3
  | (.R10, _), (.R10, _), _ => false
  | (.R50, _), (.R50, _), _ => false
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.R1, _) => false
  | _ => true

def trivialDfaR : OneSidedWordStackDfa StackMode TokR TokL 0 where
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
  dfa := .rightSide trivialDfaR

-- ----- Isolated `stepStack` subtree (ZERO reference to `guardSpec` helpers) -----

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, L => (.L1, n) :: L

def pushL011 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.L011, d) :: rest => (.L011, d + n + 1) :: rest
  | n + 1, L => (.L011, n) :: L

def pushBit0 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L011, d) :: rest => (.L0, 0) :: (.L011, d) :: rest
  | (.L1, 0) :: rest => (.L0, 0) :: (.L1, 0) :: rest
  | (.L1, 1) :: rest => pushL011 1 rest
  | (.L1, d + 2) :: rest => (.L011, 0) :: (.L1, d) :: rest

def push01 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushBit0 (pushL1 1 L)

def rep01List : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L0, 0) :: (.L1, 0) :: rep01List k

def push01Rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, L => rep01List n ++ push01 L

def repPairChunk : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L011, 1) :: (.L0, 0) :: (.L1, 0) :: (.L011, 0) :: (.L1, 0) :: repPairChunk k

def pushR50PairsL (m : ℕ) (tailL : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match m with
  | 0 => (.L1, 0) :: tailL
  | k + 1 => (.L1, 3) :: (repPairChunk k ++ ((.L011, 1) :: (.L0, 0) :: (.L1, 0) :: pushBit0 tailL))

def mkF (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match L with
  | (.L1, 0) :: ls => ⟨.mF1, ls, R⟩
  | (.L1, d + 1) :: ls => ⟨.mF1, (.L1, d) :: ls, R⟩
  | _ => ⟨.mFL, L, R⟩

def decR10 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R10, d) :: rest

def decR50 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R50, d) :: rest

def pushR10 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.R10, d) :: rest => (.R10, d + n + 1) :: rest
  | n + 1, R => (.R10, n) :: R

def pushR50 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.R50, d) :: rest => (.R50, d + n + 1) :: rest
  | n + 1, R => (.R50, n) :: R

def pushRO2 (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R1, 1) :: pushR10 1 R

def bumpR2 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, 0), (.R10, 0)]
  | (.R10, d) :: rest => (.R1, 1) :: (.R10, d) :: rest
  | (.R50, d) :: rest => (.R1, 5) :: pushR10 1 (decR50 d rest)
  | (.R1, 1) :: (.R10, e) :: rest2 => pushR50 1 (decR10 e rest2)
  | (.R1, d) :: rest => (.R1, d + 2) :: rest

def bumpR4 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, 2), (.R10, 0)]
  | (.R10, d) :: rest => pushR50 1 (decR10 d rest)
  | (.R50, d) :: rest => (.R1, 7) :: pushR10 1 (decR50 d rest)
  | (.R1, d) :: rest => (.R1, d + 4) :: rest

def stepCR (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GuardedStackState StackMode TokL TokR)
  | [] => some ⟨.mAL, L, []⟩
  | (.R10, d) :: [] => some ⟨.mCR, pushL1 3 (push01Rep d L), []⟩
  | (.R10, d) :: r₁ :: rs => some ⟨.mCR, push01Rep (d + 1) L, r₁ :: rs⟩
  | (.R50, d) :: rs =>
      match L with
      | (.L1, dL) :: ls =>
          if d % 2 == 1 then
            let tailL := match dL with
              | 0 => ls
              | dL' + 1 => (.L1, dL') :: ls
            some ⟨.mCR, pushR50PairsL (d / 2 + 1) tailL, rs⟩
          else
            some ⟨.mF1, pushL011 1 L, bumpR2 (decR50 d rs)⟩
      | _ => some ⟨.mF1, pushL011 1 L, bumpR2 (decR50 d rs)⟩
  | (.R1, d) :: (.R10, e) :: rest2 =>
      let ro_d := d + 1
      let q := ro_d / 3
      let lmid := pushL011 q L
      match ro_d % 3 with
      | 0 =>
          match e with
          | 0 =>
              match rest2 with
              | [] => some ⟨.mCR, pushL1 3 lmid, []⟩
              | _ :: _ => some ⟨.mCR, push01 lmid, rest2⟩
          | e' + 1 =>
              let l1 := push01 lmid
              match rest2 with
              | [] => some ⟨.mCR, pushL1 3 (push01Rep e' l1), []⟩
              | _ :: _ => some ⟨.mCR, push01Rep (e' + 1) l1, rest2⟩
      | 1 => some ⟨.mF1, lmid, bumpR2 (decR10 e rest2)⟩
      | _ =>
          let l1 := pushL1 4 lmid
          match e with
          | 0 => some ⟨.mCR, l1, rest2⟩
          | e' + 1 =>
              match rest2 with
              | [] => some ⟨.mCR, pushL1 3 (push01Rep e' l1), []⟩
              | _ :: _ => some ⟨.mCR, push01Rep (e' + 1) l1, rest2⟩
  | (.R1, _) :: _ => none

def stepAL_L1_2 : List (TokL × ℕ) → Option (GuardedStackState StackMode TokL TokR)
  | (.L0, 0) :: (.L1, 0) :: ls3 =>
      some (mkF ls3 [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)])
  | (.L011, d2) :: ls2 =>
      let k_blk := d2 + 1
      let mm := k_blk / 2
      let mid := pushR50 mm [(.R1, 0), (.R10, 0)]
      if k_blk % 2 == 1 then
        some ⟨.mF1, ls2, pushRO2 mid⟩
      else
        some ⟨.mF1, pushL1 1 ls2, mid⟩
  | _ => none

def stepAL : List (TokL × ℕ) → Option (GuardedStackState StackMode TokL TokR)
  | [] => some ⟨.mCR, [(.L1, 1)], []⟩
  | (.L0, 0) :: ls => some ⟨.mCR, pushL1 2 ls, []⟩
  | (.L0, d + 1) :: ls => some ⟨.mCR, pushL1 2 ((.L0, d) :: ls), []⟩
  | (.L011, 0) :: ls => some ⟨.mCR, pushL1 4 ls, []⟩
  | (.L011, d + 1) :: ls => some ⟨.mCR, pushL1 4 ((.L011, d) :: ls), []⟩
  | (.L1, 0) :: ls => some (mkF ls [(.R1, 0), (.R10, 0)])
  | (.L1, 1) :: ls => some ⟨.mF1, ls, [(.R1, 0), (.R10, 0)]⟩
  | (.L1, 2) :: ls => stepAL_L1_2 ls
  | (.L1, 3) :: ls => some ⟨.mCR, pushBit0 ls, [(.R10, 0), (.R1, 0), (.R10, 0)]⟩
  | (.L1, d + 4) :: ls => some ⟨.mCR, pushBit0 ((.L1, d) :: ls), [(.R10, 0), (.R1, 0), (.R10, 0)]⟩

def stepFL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [] => some ⟨.mCR, [(.L1, 1)], R⟩
  | (.L0, 0) :: (.L1, 0) :: ls2 => some (mkF ls2 (bumpR2 R))
  | (.L0, 0) :: (.L011, 0) :: ls2 => some ⟨.mCR, pushL1 4 ls2, R⟩
  | (.L0, 0) :: (.L011, d2 + 1) :: ls2 => some ⟨.mCR, pushL1 4 ((.L011, d2) :: ls2), R⟩
  | (.L0, 0) :: _ => none
  | (.L0, 1) :: ls => some ⟨.mCR, pushL1 2 ls, R⟩
  | (.L0, d + 2) :: ls => some ⟨.mCR, pushL1 2 ((.L0, d) :: ls), R⟩
  | (.L011, 0) :: ls => some ⟨.mF1, ls, bumpR2 R⟩
  | (.L011, d + 1) :: ls =>
      let k_blk := d + 2
      let mm := k_blk / 2
      if k_blk % 2 == 0 then
        some ⟨.mF1, pushL1 1 ls, pushR50 (mm - 1) (bumpR4 R)⟩
      else
        some ⟨.mF1, ls, pushRO2 (pushR50 (mm - 1) (bumpR4 R))⟩
  | (.L1, _) :: _ => none

def stepF1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [] => some ⟨.mFL, [], bumpR2 R⟩
  | (.L0, 0) :: ls => some (mkF ls (bumpR2 R))
  | (.L0, 1) :: ls => some ⟨.mFL, (.L0, 0) :: ls, bumpR2 R⟩
  | (.L0, 2) :: ls => some ⟨.mCR, pushL1 2 ls, bumpR2 R⟩
  | (.L0, d + 3) :: ls => some ⟨.mCR, pushL1 2 ((.L0, d) :: ls), bumpR2 R⟩
  | (.L011, d) :: ls =>
      let k_blk := d + 1
      let mm := k_blk / 2
      if k_blk % 2 == 1 then
        some ⟨.mF1, pushL1 1 ls, pushR50 mm (bumpR2 R)⟩
      else
        some ⟨.mF1, ls, pushRO2 (pushR50 (mm - 1) (bumpR2 R))⟩
  | (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: ls3 => some (mkF ls3 (pushRO2 R))
  | (.L1, 0) :: (.L011, d2) :: ls2 =>
      let k_blk := d2 + 1
      let mm := k_blk / 2
      if k_blk % 2 == 1 then
        some ⟨.mF1, ls2, pushRO2 (pushR50 mm R)⟩
      else
        some ⟨.mF1, pushL1 1 ls2, pushR50 mm R⟩
  | (.L1, 0) :: _ => none
  | (.L1, 1) :: ls => some ⟨.mCR, pushBit0 ls, pushR10 1 R⟩
  | (.L1, d + 2) :: ls => some ⟨.mCR, pushBit0 ((.L1, d) :: ls), pushR10 1 R⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mCR => stepCR s.L s.R
  | .mAL => stepAL s.L
  | .mFL => stepFL s.L s.R
  | .mF1 => stepF1 s.L s.R

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 1)], []⟩

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .L011 => [0, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R1 => [1]
    | .R10 => [1, 0]
    | .R50 => [1, 1, 1, 1, 1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mCR => true
  | .mFL => false
  | .mF1 => false
  | .mAL => false

def modePfxL : StackMode → List (Fin 2)
  | .mF1 => [1]
  | _ => []

def modePfxR (_ : StackMode) : List (Fin 2) := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mCR => l {{2}}> r
  | .mFL => l <{{5}} r
  | .mF1 => ((1 : Fin 2) >> l) <{{5}} r
  | .mAL => l <{{0}} r

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Recursive Structural Validity Mirrors & Basic `ListBlank` / `^` Helpers
-- ============================================================================

private def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.L011, _)] => true
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L0, _) :: (.L1, d₂) :: rest => (d₂ == 0) && validL ((.L1, d₂) :: rest)
  | (.L0, _) :: (.L011, d₂) :: rest => validL ((.L011, d₂) :: rest)
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L1, _) :: f :: rest => validL (f :: rest)
  | (.L011, _) :: (.L011, _) :: _ => false
  | (.L011, _) :: f :: rest => validL (f :: rest)

private def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R1, _)] => false
  | [(.R10, _)] => true
  | [(.R50, _)] => true
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R1, _) :: (.R50, _) :: _ => false
  | (.R1, d₁) :: (.R10, d₂) :: rest => (d₁ != 3) && validR ((.R10, d₂) :: rest)
  | (.R10, _) :: (.R10, _) :: _ => false
  | (.R10, _) :: f :: rest => validR (f :: rest)
  | (.R50, _) :: (.R50, _) :: _ => false
  | (.R50, _) :: f :: rest => validR (f :: rest)

private def okHeadL : StackMode → List (TokL × ℕ) → Bool
  | .mFL, (.L1, _) :: _ => false
  | _, _ => true

private def okHeadR : StackMode → List (TokR × ℕ) → Bool
  | .mAL, _ :: _ => false
  | _, _ => true

private theorem min4_beq_zero (d : ℕ) : (min d 4 == 0) = (d == 0) := by
  cases d with
  | zero => rfl
  | succ k =>
      rw [beq_eq_false_iff_ne.mpr (by omega : min (k + 1) 4 ≠ 0),
        beq_eq_false_iff_ne.mpr (by omega : k + 1 ≠ 0)]

private theorem min4_bne_three (d : ℕ) : (min d 4 != 3) = (d != 3) := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 =>
      have hm : min (k + 4) 4 = 4 := by omega
      change (!(min (k + 4) 4 == 3)) = (!(k + 4 == 3))
      rw [hm, beq_eq_false_iff_ne.mpr (by omega : k + 4 ≠ 3)]
      rfl

private theorem headOkL_eq (m : StackMode) (L : List (TokL × ℕ)) :
    headOkL m ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = okHeadL m L := by
  cases m with
  | mCR => rfl
  | mF1 => rfl
  | mAL => rfl
  | mFL =>
      cases L with
      | nil => rfl
      | cons f _ =>
          rcases f with ⟨t, _⟩
          cases t <;> rfl

private theorem headOkR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    headOkR m ((R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = okHeadR m R := by
  cases m with
  | mCR => rfl
  | mFL => rfl
  | mF1 => rfl
  | mAL =>
      cases R with
      | nil => rfl
      | cons _ _ => rfl

private theorem winOkL_eq (t₁ t₂ : TokL) (d₁ d₂ : ℕ)
    (opt : Option (TokL × WordStackCountTag)) :
    winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt =
      match t₁, t₂ with
      | .L0, .L0 => false
      | .L1, .L1 => false
      | .L011, .L011 => false
      | .L0, .L1 => d₂ == 0
      | _, _ => true := by
  cases t₁ <;> cases t₂ <;> first | rfl | exact min4_beq_zero d₂

private theorem winOkR_eq (t₁ t₂ : TokR) (d₁ d₂ : ℕ)
    (opt : Option (TokR × WordStackCountTag)) :
    winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt =
      match t₁, t₂ with
      | .R1, .R1 => false
      | .R1, .R50 => false
      | .R1, .R10 => d₁ != 3
      | .R10, .R10 => false
      | .R50, .R50 => false
      | _, _ => true := by
  cases t₁ <;> cases t₂ <;> first | rfl | exact min4_bne_three d₁

private theorem checkL_eq_validL : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows winOkL L && checkWordStackTail tailOkL L) = validL L
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      change (winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
        tailOkL (t₂, tagWordStackCount d₂)) = validL [(t₁, d₁), (t₂, d₂)]
      rw [winOkL_eq]
      cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkL_eq_validL ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkL_eq]
      cases t₁ <;> cases t₂ <;> rfl

private theorem checkR_eq_validR : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows winOkR R && checkWordStackTail tailOkR R) = validR R
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      change (winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
        tailOkR (t₂, tagWordStackCount d₂)) = validR [(t₁, d₁), (t₂, d₂)]
      rw [winOkR_eq]
      cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkR_eq_validR ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkR_eq]
      cases t₁ <;> cases t₂ <;> rfl

private theorem evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s =
      (okHeadL s.mode s.L && okHeadR s.mode s.R && validL s.L && validR s.R) := by
  have hL := checkL_eq_validL s.L
  have hR := checkR_eq_validR s.R
  have hhL := headOkL_eq s.mode s.L
  have hhR := headOkR_eq s.mode s.R
  have hdfa : evalOneSidedDfa trivialDfaR s.mode s.R s.L = true := rfl
  change (headOkL s.mode ((s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) &&
    headOkR s.mode ((s.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) &&
    checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R &&
    checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R &&
    evalOneSidedDfa trivialDfaR s.mode s.R s.L) =
    (okHeadL s.mode s.L && okHeadR s.mode s.R && validL s.L && validR s.R)
  rw [hhL, hhR, hdfa, ← hL, ← hR]
  cases okHeadL s.mode s.L <;>
    cases okHeadR s.mode s.R <;>
    cases checkWordStackWindows winOkL s.L <;>
    cases checkWordStackWindows winOkR s.R <;>
    cases checkWordStackTail tailOkL s.L <;>
    cases checkWordStackTail tailOkR s.R <;> rfl

private theorem evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      validL s.L = true ∧ validR s.R = true ∧
      okHeadL s.mode s.L = true ∧ okHeadR s.mode s.R = true := by
  rw [evalOneSidedValid_eq]
  cases okHeadL s.mode s.L <;>
    cases okHeadR s.mode s.R <;>
    cases validL s.L <;>
    cases validR s.R <;> decide

private theorem validL_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (hv : validL (f :: rest) = true) : validL rest = true := by
  cases rest with
  | nil => rfl
  | cons g rest' =>
      rcases f with ⟨t₁, _⟩
      rcases g with ⟨t₂, d₂⟩
      cases t₁ with
      | L0 =>
          cases t₂ with
          | L0 => nomatch hv
          | L1 => exact (Bool.and_eq_true _ _ |>.mp hv).2
          | L011 => exact hv
      | L1 =>
          cases t₂ with
          | L0 => exact hv
          | L1 => nomatch hv
          | L011 => exact hv
      | L011 =>
          cases t₂ with
          | L0 => exact hv
          | L1 => exact hv
          | L011 => nomatch hv

private theorem validR_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)}
    (hv : validR (f :: rest) = true) : validR rest = true := by
  cases rest with
  | nil => rfl
  | cons g rest' =>
      rcases f with ⟨t₁, _⟩
      rcases g with ⟨t₂, _⟩
      cases t₁ with
      | R1 =>
          cases t₂ with
          | R1 => nomatch hv
          | R50 => nomatch hv
          | R10 => exact (Bool.and_eq_true _ _ |>.mp hv).2
      | R10 =>
          cases t₂ with
          | R1 => exact hv
          | R10 => nomatch hv
          | R50 => exact hv
      | R50 =>
          cases t₂ with
          | R1 => exact hv
          | R10 => exact hv
          | R50 => nomatch hv

private theorem head_default : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem tail_default : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem default_nth (n : ℕ) : (default : ListBlank (Fin 2)).nth n = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [ListBlank.nth_succ, tail_default]; exact ih

private theorem cons_zero_default : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
  apply ListBlank.ext
  intro n
  cases n with
  | zero => rw [ListBlank.nth_zero, ListBlank.head_cons]; rfl
  | succ _ => rw [ListBlank.nth_succ, ListBlank.tail_cons, default_nth, default_nth]

private theorem lb_eq_of_head_tail {x y : ListBlank (Fin 2)}
    (hh : x.head = y.head) (ht : x.tail = y.tail) : x = y := by
  apply ListBlank.ext
  intro n
  cases n with
  | zero => rw [ListBlank.nth_zero, ListBlank.nth_zero]; exact hh
  | succ _ => rw [ListBlank.nth_succ, ListBlank.nth_succ, ht]

private theorem list_pow_zero (w : List (Fin 2)) : (w ^ (0 : ℕ)) = [] := rfl
private theorem list_pow_one (w : List (Fin 2)) : (w ^ (1 : ℕ)) = w := List.append_nil w
private theorem list_pow_succ (w : List (Fin 2)) (n : ℕ) : (w ^ (n + 1)) = w ++ (w ^ n) := rfl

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
private theorem lb_pow_011_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_10_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_50_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_111_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_011011_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl

private theorem lb_pow_0_one (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (1 : ℕ)) +> t = (0 : Fin 2) >> t := rfl
private theorem lb_pow_1_one (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (1 : ℕ)) +> t = (1 : Fin 2) >> t := rfl
private theorem lb_pow_011_one (t : ListBlank (Fin 2)) :
    (([0, 1, 1] : List (Fin 2)) ^ (1 : ℕ)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t := rfl
private theorem lb_pow_10_one (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ (1 : ℕ)) +> t = (1 : Fin 2) >> (0 : Fin 2) >> t := rfl
private theorem lb_pow_50_one (t : ListBlank (Fin 2)) :
    (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (1 : ℕ)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t := rfl

private theorem list_pow_add (w : List (Fin 2)) (a b : ℕ) :
    (w ^ (a + b)) = (w ^ a) ++ (w ^ b) := by
  induction a with
  | zero => rw [Nat.zero_add, list_pow_zero, List.nil_append]
  | succ k ih =>
      rw [Nat.succ_add, list_pow_succ, ih, list_pow_succ, List.append_assoc]

private theorem len_list_pow (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => exact (Nat.zero_mul w.length).symm
  | succ k ih =>
      rw [list_pow_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem append_pow_add (w : List (Fin 2)) (a b : ℕ) (t : ListBlank (Fin 2)) :
    (w ^ (a + b)) +> t = (w ^ a) +> ((w ^ b) +> t) := by
  rw [list_pow_add, append_assoc_lb]

private theorem cons_inj {a : Fin 2} {t₁ t₂ : ListBlank (Fin 2)} (h : a >> t₁ = a >> t₂) :
    t₁ = t₂ := by
  have ht := congrArg ListBlank.tail h
  rw [ListBlank.tail_cons, ListBlank.tail_cons] at ht
  exact ht

private theorem head_eq_of_eq {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b := by
  have hh := congrArg ListBlank.head h
  rw [ListBlank.head_cons, ListBlank.head_cons] at hh
  exact hh

private theorem append_list_inj (l : List (Fin 2)) {x y : ListBlank (Fin 2)}
    (h : l +> x = l +> y) : x = y := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact ih (cons_inj h)

private theorem encL_nil : encGuardedHalf specL [] = (default : ListBlank (Fin 2)) := rfl
private theorem encR_nil : encGuardedHalf specR [] = (default : ListBlank (Fin 2)) := rfl

private theorem encL_cons_L0 (d : ℕ) (r : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: r) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL r := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL r = _
  rw [Nat.one_mul]

private theorem encL_cons_L1 (d : ℕ) (r : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: r) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL r := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL r = _
  rw [Nat.one_mul]

private theorem encL_cons_L011 (d : ℕ) (r : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L011, d) :: r) = (([0, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL r := by
  change (([0, 1, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL r = _
  rw [Nat.one_mul]

private theorem encR_cons_R1 (d : ℕ) (r : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: r) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR r := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR r = _
  rw [Nat.one_mul]

private theorem encR_cons_R10 (d : ℕ) (r : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R10, d) :: r) = (([1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR r := by
  change (([1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR r = _
  rw [Nat.one_mul]

private theorem encR_cons_R50 (d : ℕ) (r : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R50, d) :: r) =
      (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR r := by
  change (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR r = _
  rw [Nat.one_mul]

private theorem blL_L0 (d : ℕ) : guardedFrameBitLen specL (.L0, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega

private theorem blL_L1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega

private theorem blL_L011 (d : ℕ) : guardedFrameBitLen specL (.L011, d) = 3 * (d + 1) := by
  change 3 * (1 * d + 1) = 3 * (d + 1); omega

private theorem blR_R1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega

private theorem blR_R10 (d : ℕ) : guardedFrameBitLen specR (.R10, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega

private theorem blR_R50 (d : ℕ) : guardedFrameBitLen specR (.R50, d) = 6 * (d + 1) := by
  change 6 * (1 * d + 1) = 6 * (d + 1); omega

private theorem bl_append {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) :
    guardedStackBitLen spec (u ++ v) = guardedStackBitLen spec u + guardedStackBitLen spec v := by
  induction u with
  | nil => rw [List.nil_append]; change guardedStackBitLen spec v = 0 + guardedStackBitLen spec v; omega
  | cons _ _ ih =>
      rw [List.cons_append]
      change guardedFrameBitLen spec _ + guardedStackBitLen spec _ =
        (guardedFrameBitLen spec _ + guardedStackBitLen spec _) + guardedStackBitLen spec v
      rw [ih, Nat.add_assoc]

private theorem repeat_mul_three_ones (q : ℕ) :
    (([1] : List (Fin 2)) ^ (3 * q)) = (([1, 1, 1] : List (Fin 2)) ^ q) := by
  induction q with
  | zero => rfl
  | succ k ih =>
      rw [show 3 * (k + 1) = 3 + 3 * k by omega, list_pow_add, ih]
      rfl

private theorem repeat_mul_two_011 (m : ℕ) :
    (([0, 1, 1] : List (Fin 2)) ^ (2 * m)) = (([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, list_pow_add, ih]
      rfl

-- ============================================================================
-- Section 4: Canonical Hygiene, `NoAdjNonPrimRawNonComm`, & `GuardedCoalescedWord`
-- ============================================================================

private theorem merged_L : ∀ {L : List (TokL × ℕ)}, validL L = true → GuardedMergedFrames specL L
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_L (validL_tail hv)⟩
      intro _ heq
      subst heq
      cases t₁ <;> nomatch hv

private theorem merged_R : ∀ {R : List (TokR × ℕ)}, validR R = true → GuardedMergedFrames specR R
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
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

private theorem noTripleCommute_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → NoTripleCommute specL L
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
      refine ⟨?_, noTripleCommute_L (validL_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | L0 =>
          cases t₂ with
          | L0 => nomatch hv
          | L1 => exact absurd h12 (by decide)
          | L011 => exact absurd h12 (by decide)
      | L1 =>
          cases t₂ with
          | L0 => exact absurd h12 (by decide)
          | L1 => nomatch hv
          | L011 => exact absurd h12 (by decide)
      | L011 =>
          cases t₂ with
          | L0 => exact absurd h12 (by decide)
          | L1 => exact absurd h12 (by decide)
          | L011 => nomatch hv

private theorem noTripleCommute_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → NoTripleCommute specR R
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
      refine ⟨?_, noTripleCommute_R (validR_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | R1 =>
          cases t₂ with
          | R1 => nomatch hv
          | R50 => nomatch hv
          | R10 => exact absurd h12 (by decide)
      | R10 =>
          cases t₂ with
          | R1 => exact absurd h12 (by decide)
          | R10 => nomatch hv
          | R50 => exact absurd h12 (by decide)
      | R50 =>
          cases t₂ with
          | R1 => exact absurd h12 (by decide)
          | R10 => exact absurd h12 (by decide)
          | R50 => nomatch hv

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
  | [(t, _)], hv => by
      cases t with
      | L0 => nomatch hv
      | L1 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
      | L011 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | _ :: f :: rest, hv => by
      change GuardedAnchoredFrames specL (f :: rest)
      exact anchored_L (validL_tail hv)

private theorem anchored_R : ∀ {R : List (TokR × ℕ)}, validR R = true → GuardedAnchoredFrames specR R
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | R1 => nomatch hv
      | R10 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
      | R50 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | _ :: f :: rest, hv => by
      change GuardedAnchoredFrames specR (f :: rest)
      exact anchored_R (validR_tail hv)

-- Index-wise `NoAdjNonPrimRawNonComm` lemmas (`gsIsProperPower = false`)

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

private theorem rot_shift {w : List (Fin 2)} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : p + i < w.length) :
    w[p + i]? = w[i]? := by
  have hq : (w.drop p ++ w.take p)[i]? = w[i]? := congrArg (fun l : List (Fin 2) => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop] at hq
  exact hq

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

private theorem getElem?_pow011 (a i : ℕ) (hi : i < 3 * a) :
    (([0, 1, 1] : List (Fin 2)) ^ a)[i]? = some (if i % 3 = 0 then (0 : Fin 2) else 1) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | i' + 3 =>
          change (([0, 1, 1] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 3) % 3 = i' % 3 by omega]

private theorem getElem?_pow10 (a i : ℕ) (hi : i < 2 * a) :
    (([1, 0] : List (Fin 2)) ^ a)[i]? = some (if i % 2 = 0 then (1 : Fin 2) else 0) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i' + 2 =>
          change (([1, 0] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 2) % 2 = i' % 2 by omega]

private theorem getElem?_pow50 (a i : ℕ) (hi : i < 6 * a) :
    (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ a)[i]? =
      some (if i % 6 = 5 then (0 : Fin 2) else 1) := by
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
          change (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 6) % 6 = i' % 6 by omega]

private theorem len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by
  rw [len_list_pow]; change a * 1 = a; omega

private theorem len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by
  rw [len_list_pow]; change a * 1 = a; omega

private theorem len_pow011 (a : ℕ) : (([0, 1, 1] : List (Fin 2)) ^ a).length = 3 * a := by
  rw [len_list_pow]; change a * 3 = 3 * a; omega

private theorem len_pow10 (a : ℕ) : (([1, 0] : List (Fin 2)) ^ a).length = 2 * a := by
  rw [len_list_pow]; change a * 2 = 2 * a; omega

private theorem len_pow50 (a : ℕ) : (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ a).length = 6 * a := by
  rw [len_list_pow]; change a * 6 = 6 * a; omega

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
      len_pow0, getElem?_pow0 a (a - p) (by omega),
      getElem?_pow1 b (a - a) (by omega)] at h
    exact absurd h (by decide)
  · have h := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero,
      List.getElem?_append_right (by rw [len_pow0]; omega),
      List.getElem?_append_left (by rw [len_pow0]; omega),
      len_pow0, getElem?_pow0 a 0 (by omega),
      getElem?_pow1 b (p - a) (by rw [hlen] at h2p; omega)] at h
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
      len_pow1, getElem?_pow1 a (a - p) (by omega),
      getElem?_pow0 b (a - a) (by omega)] at h
    exact absurd h (by decide)
  · have h := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero,
      List.getElem?_append_right (by rw [len_pow1]; omega),
      List.getElem?_append_left (by rw [len_pow1]; omega),
      len_pow1, getElem?_pow1 a 0 (by omega),
      getElem?_pow0 b (p - a) (by rw [hlen] at h2p; omega)] at h
    exact absurd h (by decide)

private theorem not_pp_0_011 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by
    change ((([0] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)).length = a + 3 * b
    rw [List.length_append, len_pow0, len_pow011]
  have hwL : ∀ j, j < a → w[j]? = some (0 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow0]; exact hj)]; exact getElem?_pow0 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 3 * b →
      w[j]? = some (if (j - a) % 3 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow0]; exact hj1), len_pow0]
    exact getElem?_pow011 b (j - a) (by omega)
  by_cases hp1 : p ≤ 3 * b - 2
  · have hs1 := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
    have hs2 := rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs1
    rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega)] at hs2
    have hm1 : (p + (a - 1) - a) % 3 = 0 := by
      by_cases hc : (p + (a - 1) - a) % 3 = 0
      · exact hc
      · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
    have hm2 : (p + a - a) % 3 = 0 := by
      have ha0 : (a - a) % 3 = 0 := by omega
      rw [if_pos ha0] at hs2
      by_cases hc : (p + a - a) % 3 = 0
      · exact hc
      · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
    omega
  · by_cases hp2 : p ≤ 3 * b
    · have hs := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
      rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs
      have hne : (p + (a - 1) - a) % 3 ≠ 0 := by omega
      rw [if_neg hne] at hs
      exact absurd hs (by decide)
    · rw [hlen] at h2p
      have hs := rot_shift hrot (i := a + 3 * b - 1 - p) (by rw [hlen]; omega)
      have heq : p + (a + 3 * b - 1 - p) = a + 3 * b - 1 := by omega
      rw [heq, hwR (a + 3 * b - 1) (by omega) (by omega),
        hwL (a + 3 * b - 1 - p) (by omega)] at hs
      have hne : (a + 3 * b - 1 - a) % 3 ≠ 0 := by omega
      rw [if_neg hne] at hs
      exact absurd hs (by decide)

private theorem not_pp_011_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by
    change ((([0, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 3 * a + b
    rw [List.length_append, len_pow011, len_pow0]
  have hwL : ∀ j, j < 3 * a →
      w[j]? = some (if j % 3 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow011]; exact hj)]
    exact getElem?_pow011 a j hj
  have hwR : ∀ j, 3 * a ≤ j → j < 3 * a + b → w[j]? = some (0 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow011]; exact hj1), len_pow011]
    exact getElem?_pow0 b (j - 3 * a) (by omega)
  by_cases hb1 : b = 1
  · subst hb1
    rw [hlen] at h2p hdvd
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega)] at hs
    have hp3 : p % 3 = 0 := by
      by_cases hc : p % 3 = 0
      · exact hc
      · rw [if_neg hc] at hs; exact absurd hs (by decide)
    rcases Nat.dvd_of_mod_eq_zero hp3 with ⟨m, hm⟩
    rcases hdvd with ⟨k, hk⟩
    have hmul : 3 * a + 1 = 3 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
    omega
  · by_cases hp1 : p = 1
    · subst hp1
      have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
      exact absurd hs (by decide)
    · by_cases hpa : p ≤ 3 * a
      · have hs1 := rot_shift hrot (i := 3 * a - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 3 * a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (3 * a - p) = 3 * a by omega,
          hwR (3 * a) (by omega) (by omega), hwL (3 * a - p) (by omega)] at hs1
        rw [show p + (3 * a + 1 - p) = 3 * a + 1 by omega,
          hwR (3 * a + 1) (by omega) (by omega), hwL (3 * a + 1 - p) (by omega)] at hs2
        have hm1 : (3 * a - p) % 3 = 0 := by
          by_cases hc : (3 * a - p) % 3 = 0
          · exact hc
          · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
        have hm2 : (3 * a + 1 - p) % 3 = 0 := by
          by_cases hc : (3 * a + 1 - p) % 3 = 0
          · exact hc
          · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
        omega
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
        rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at hs
        exact absurd hs (by decide)

private theorem not_pp_1_011 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1] : List (Fin 2)) ^ b)).length = a + 3 * b
    rw [List.length_append, len_pow1, len_pow011]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 3 * b →
      w[j]? = some (if (j - a) % 3 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_pow011 b (j - a) (by omega)
  by_cases ha2 : a ≤ 2
  · rw [hlen] at h2p hdvd
    have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega)] at hs
    rw [if_pos (by omega : (a - a) % 3 = 0)] at hs
    have hp3 : p % 3 = 0 := by
      have hm : (p + a - a) % 3 = 0 := by
        by_cases hc : (p + a - a) % 3 = 0
        · exact hc
        · rw [if_neg hc] at hs; exact absurd hs (by decide)
      omega
    rcases Nat.dvd_of_mod_eq_zero hp3 with ⟨m, hm⟩
    rcases hdvd with ⟨k, hk⟩
    have hmul : a + 3 * b = 3 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
    omega
  · by_cases hp2 : p ≤ 2
    · have hs := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
      rw [show p + (a - p) = a by omega,
        hwR a (by omega) (by omega), hwL (a - p) (by omega)] at hs
      rw [if_pos (by omega : (a - a) % 3 = 0)] at hs
      exact absurd hs (by decide)
    · by_cases hpb : p ≤ 3 * b
      · have hs1 := rot_shift hrot (i := a - 3) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := a - 2) (by rw [hlen]; omega)
        have hs3 := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
        rw [hwR (p + (a - 3)) (by omega) (by omega), hwL (a - 3) (by omega)] at hs1
        rw [hwR (p + (a - 2)) (by omega) (by omega), hwL (a - 2) (by omega)] at hs2
        rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs3
        have hmod : (p + (a - 3) - a) % 3 = 0 ∨ (p + (a - 2) - a) % 3 = 0 ∨
            (p + (a - 1) - a) % 3 = 0 := by omega
        rcases hmod with hm | hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
        · rw [if_pos hm] at hs3; exact absurd hs3 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
        rw [show p + (a - p) = a by omega,
          hwR a (by omega) (by omega), hwL (a - p) (by omega)] at hs
        rw [if_pos (by omega : (a - a) % 3 = 0)] at hs
        exact absurd hs (by decide)

private theorem not_pp_011_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by
    change ((([0, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 3 * a + b
    rw [List.length_append, len_pow011, len_pow1]
  have hwL : ∀ j, j < 3 * a →
      w[j]? = some (if j % 3 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow011]; exact hj)]
    exact getElem?_pow011 a j hj
  have hwR : ∀ j, 3 * a ≤ j → j < 3 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow011]; exact hj1), len_pow011]
    exact getElem?_pow1 b (j - 3 * a) (by omega)
  by_cases hb2 : b ≤ 2
  · rw [hlen] at h2p hdvd
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega)] at hs
    have hp3 : p % 3 = 0 := by
      by_cases hc : p % 3 = 0
      · exact hc
      · rw [if_neg hc] at hs; exact absurd hs (by decide)
    rcases Nat.dvd_of_mod_eq_zero hp3 with ⟨m, hm⟩
    rcases hdvd with ⟨k, hk⟩
    have hmul : 3 * a + b = 3 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
    omega
  · by_cases hp2 : p ≤ 2
    · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega)] at hs
      rw [if_neg (by omega : p % 3 ≠ 0)] at hs
      exact absurd hs (by decide)
    · by_cases hpa : p ≤ 3 * a
      · have hs1 := rot_shift hrot (i := 3 * a - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 3 * a + 1 - p) (by rw [hlen]; omega)
        have hs3 := rot_shift hrot (i := 3 * a + 2 - p) (by rw [hlen]; omega)
        rw [show p + (3 * a - p) = 3 * a by omega,
          hwR (3 * a) (by omega) (by omega), hwL (3 * a - p) (by omega)] at hs1
        rw [show p + (3 * a + 1 - p) = 3 * a + 1 by omega,
          hwR (3 * a + 1) (by omega) (by omega), hwL (3 * a + 1 - p) (by omega)] at hs2
        rw [show p + (3 * a + 2 - p) = 3 * a + 2 by omega,
          hwR (3 * a + 2) (by omega) (by omega), hwL (3 * a + 2 - p) (by omega)] at hs3
        have hmod : (3 * a - p) % 3 = 0 ∨ (3 * a + 1 - p) % 3 = 0 ∨
            (3 * a + 2 - p) % 3 = 0 := by omega
        rcases hmod with hm | hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
        · rw [if_pos hm] at hs3; exact absurd hs3 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at hs
        exact absurd hs (by decide)

private theorem not_pp_1_10 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)).length = a + 2 * b
    rw [List.length_append, len_pow1, len_pow10]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 2 * b →
      w[j]? = some (if (j - a) % 2 = 0 then (1 : Fin 2) else 0) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_pow10 b (j - a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [show 1 + a = a + 1 by omega,
      hwR (a + 1) (by omega) (by omega), hwR a (by omega) (by omega)] at hs
    rw [if_neg (by omega : (a + 1 - a) % 2 ≠ 0), if_pos (by omega : (a - a) % 2 = 0)] at hs
    exact absurd hs (by decide)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 2) (by rw [hlen]; omega)
      rw [hwR (p + 2) (by omega) (by omega), hwR 2 (by omega) (by omega)] at hs
      rw [if_neg (by omega : (2 - 1) % 2 ≠ 0)] at hs
      have hp2 : p % 2 = 0 := by
        have hm : (p + 2 - 1) % 2 ≠ 0 := by
          by_cases hc : (p + 2 - 1) % 2 = 0
          · rw [if_pos hc] at hs; exact absurd hs (by decide)
          · exact hc
        omega
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 1 + 2 * b = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpb : p ≤ 2 * b - 1
      · have hs1 := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := a) (by rw [hlen]; omega)
        rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs1
        rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega)] at hs2
        rw [if_pos (by omega : (a - a) % 2 = 0)] at hs2
        have hmod : (p + (a - 1) - a) % 2 ≠ 0 ∨ (p + a - a) % 2 ≠ 0 := by omega
        rcases hmod with hm | hm
        · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (a + 1 - p) = a + 1 by omega,
          hwR (a + 1) (by omega) (by omega),
          if_neg (by omega : (a + 1 - a) % 2 ≠ 0)] at hs
        rw [hwL (a + 1 - p) (by omega)] at hs
        exact absurd hs (by decide)

private theorem not_pp_10_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by
    change ((([1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 2 * a + b
    rw [List.length_append, len_pow10, len_pow1]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (1 : Fin 2) else 0) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow10]; exact hj)]
    exact getElem?_pow10 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow10]; exact hj1), len_pow10]
    exact getElem?_pow1 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hb1 : b = 1
    · subst hb1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [hwL (p + 1) (by omega), hwL 1 (by omega)] at hs
      have hp2 : p % 2 = 0 := by
        have hm : (p + 1) % 2 ≠ 0 := by
          by_cases hc : (p + 1) % 2 = 0
          · rw [if_pos hc] at hs; exact absurd hs (by decide)
          · exact hc
        omega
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
        have hmod : (2 * a - p) % 2 ≠ 0 ∨ (2 * a + 1 - p) % 2 ≠ 0 := by omega
        rcases hmod with hm | hm
        · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
        rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at hs
        exact absurd hs (by decide)

private theorem not_pp_10_50 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower
      ((([1, 0] : List (Fin 2)) ^ a) ++ (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1, 0] : List (Fin 2)) ^ a) ++ (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + 6 * b := by
    change ((([1, 0] : List (Fin 2)) ^ a) ++ (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ b)).length =
      2 * a + 6 * b
    rw [List.length_append, len_pow10, len_pow50]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (1 : Fin 2) else 0) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow10]; exact hj)]
    exact getElem?_pow10 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + 6 * b →
      w[j]? = some (if (j - 2 * a) % 6 = 5 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow10]; exact hj1), len_pow10]
    exact getElem?_pow50 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hpa : p ≤ 2 * a
    · have hs1 := rot_shift hrot (i := 2 * a - p) (by rw [hlen]; omega)
      have hs2 := rot_shift hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
      rw [show p + (2 * a - p) = 2 * a by omega,
        hwR (2 * a) (by omega) (by omega), hwL (2 * a - p) (by omega),
        if_neg (by omega : (2 * a - 2 * a) % 6 ≠ 5)] at hs1
      rw [show p + (2 * a + 1 - p) = 2 * a + 1 by omega,
        hwR (2 * a + 1) (by omega) (by omega), hwL (2 * a + 1 - p) (by omega),
        if_neg (by omega : (2 * a + 1 - 2 * a) % 6 ≠ 5)] at hs2
      have hmod : (2 * a - p) % 2 ≠ 0 ∨ (2 * a + 1 - p) % 2 ≠ 0 := by omega
      rcases hmod with hm | hm
      · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
      · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
    · rw [hlen] at h2p hdvd
      by_cases ha1 : a = 1
      · subst ha1
        have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
        rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at hs
        have hp6 : p % 6 = 0 := by
          have hm : (p + 1 - 2 * 1) % 6 = 5 := by
            by_cases hc : (p + 1 - 2 * 1) % 6 = 5
            · exact hc
            · rw [if_neg hc] at hs; exact absurd hs (by decide)
          omega
        rcases Nat.dvd_of_mod_eq_zero hp6 with ⟨m, hm⟩
        rcases hdvd with ⟨k, hk⟩
        have hmul : 2 * 1 + 6 * b = 6 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
      · have hs1 := rot_shift hrot (i := 2 * a - 3) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 2 * a - 1) (by rw [hlen]; omega)
        rw [hwR (p + (2 * a - 3)) (by omega) (by omega), hwL (2 * a - 3) (by omega),
          if_neg (by omega : (2 * a - 3) % 2 ≠ 0)] at hs1
        rw [hwR (p + (2 * a - 1)) (by omega) (by omega), hwL (2 * a - 1) (by omega),
          if_neg (by omega : (2 * a - 1) % 2 ≠ 0)] at hs2
        have hm1 : (p + (2 * a - 3) - 2 * a) % 6 = 5 := by
          by_cases hc : (p + (2 * a - 3) - 2 * a) % 6 = 5
          · exact hc
          · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
        have hm2 : (p + (2 * a - 1) - 2 * a) % 6 = 5 := by
          by_cases hc : (p + (2 * a - 1) - 2 * a) % 6 = 5
          · exact hc
          · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
        omega

private theorem not_pp_50_10 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower
      ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = 6 * a + 2 * b := by
    change ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ a) ++ (([1, 0] : List (Fin 2)) ^ b)).length =
      6 * a + 2 * b
    rw [List.length_append, len_pow50, len_pow10]
  have hwL : ∀ j, j < 6 * a →
      w[j]? = some (if j % 6 = 5 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow50]; exact hj)]
    exact getElem?_pow50 a j hj
  have hwR : ∀ j, 6 * a ≤ j → j < 6 * a + 2 * b →
      w[j]? = some (if (j - 6 * a) % 2 = 0 then (1 : Fin 2) else 0) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow50]; exact hj1), len_pow50]
    exact getElem?_pow10 b (j - 6 * a) (by omega)
  by_cases hp2 : p ≤ 2
  · have hs := rot_shift hrot (i := 5 - p) (by rw [hlen]; omega)
    rw [show p + (5 - p) = 5 by omega, hwL 5 (by omega), hwL (5 - p) (by omega)] at hs
    rw [if_neg (by omega : (5 - p) % 6 ≠ 5)] at hs
    exact absurd hs (by decide)
  · by_cases hpb : p ≤ 2 * b
    · have hs1 := rot_shift hrot (i := 6 * a - 3) (by rw [hlen]; omega)
      have hs2 := rot_shift hrot (i := 6 * a - 2) (by rw [hlen]; omega)
      rw [hwR (p + (6 * a - 3)) (by omega) (by omega), hwL (6 * a - 3) (by omega),
        if_neg (by omega : (6 * a - 3) % 6 ≠ 5)] at hs1
      rw [hwR (p + (6 * a - 2)) (by omega) (by omega), hwL (6 * a - 2) (by omega),
        if_neg (by omega : (6 * a - 2) % 6 ≠ 5)] at hs2
      have hmod : (p + (6 * a - 3) - 6 * a) % 2 ≠ 0 ∨ (p + (6 * a - 2) - 6 * a) % 2 ≠ 0 := by
        omega
      rcases hmod with hm | hm
      · rw [if_neg hm] at hs1; exact absurd hs1 (by decide)
      · rw [if_neg hm] at hs2; exact absurd hs2 (by decide)
    · rw [hlen] at h2p
      by_cases hb1 : b = 1
      · subst hb1
        have hs1 := rot_shift hrot (i := 6 * a + 1 - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 6 * a - 1 - p) (by rw [hlen]; omega)
        rw [show p + (6 * a + 1 - p) = 6 * a + 1 by omega,
          hwR (6 * a + 1) (by omega) (by omega),
          if_neg (by omega : (6 * a + 1 - 6 * a) % 2 ≠ 0),
          hwL (6 * a + 1 - p) (by omega)] at hs1
        rw [show p + (6 * a - 1 - p) = 6 * a - 1 by omega,
          hwL (6 * a - 1) (by omega),
          if_pos (by omega : (6 * a - 1) % 6 = 5),
          hwL (6 * a - 1 - p) (by omega)] at hs2
        have hm1 : (6 * a + 1 - p) % 6 = 5 := by
          by_cases hc : (6 * a + 1 - p) % 6 = 5
          · exact hc
          · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
        have hm2 : (6 * a - 1 - p) % 6 = 5 := by
          by_cases hc : (6 * a - 1 - p) % 6 = 5
          · exact hc
          · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
        omega
      · have hs1 := rot_shift hrot (i := 6 * a + 1 - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 6 * a + 3 - p) (by rw [hlen]; omega)
        rw [show p + (6 * a + 1 - p) = 6 * a + 1 by omega,
          hwR (6 * a + 1) (by omega) (by omega),
          if_neg (by omega : (6 * a + 1 - 6 * a) % 2 ≠ 0),
          hwL (6 * a + 1 - p) (by omega)] at hs1
        rw [show p + (6 * a + 3 - p) = 6 * a + 3 by omega,
          hwR (6 * a + 3) (by omega) (by omega),
          if_neg (by omega : (6 * a + 3 - 6 * a) % 2 ≠ 0),
          hwL (6 * a + 3 - p) (by omega)] at hs2
        have hm1 : (6 * a + 1 - p) % 6 = 5 := by
          by_cases hc : (6 * a + 1 - p) % 6 = 5
          · exact hc
          · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
        have hm2 : (6 * a + 3 - p) % 6 = 5 := by
          by_cases hc : (6 * a + 3 - p) % 6 = 5
          · exact hc
          · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
        omega

private theorem noAdjNonPrim_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → NoAdjNonPrimRawNonComm specL L
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjNonPrim_L (validL_tail hv)⟩
      intro ⟨_, hpp⟩
      change gsIsProperPower
        (((specL.word t₁) ^ (1 * d₁ + 1)) ++ ((specL.word t₂) ^ (1 * d₂ + 1))) = true at hpp
      rw [Nat.one_mul, Nat.one_mul] at hpp
      cases t₁ with
      | L0 =>
          cases t₂ with
          | L0 => nomatch hv
          | L1 => exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
          | L011 => exact not_pp_0_011 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      | L1 =>
          cases t₂ with
          | L0 => exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
          | L1 => nomatch hv
          | L011 => exact not_pp_1_011 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      | L011 =>
          cases t₂ with
          | L0 => exact not_pp_011_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
          | L1 => exact not_pp_011_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
          | L011 => nomatch hv

private theorem noAdjNonPrim_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → NoAdjNonPrimRawNonComm specR R
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjNonPrim_R (validR_tail hv)⟩
      intro ⟨_, hpp⟩
      change gsIsProperPower
        (((specR.word t₁) ^ (1 * d₁ + 1)) ++ ((specR.word t₂) ^ (1 * d₂ + 1))) = true at hpp
      rw [Nat.one_mul, Nat.one_mul] at hpp
      cases t₁ with
      | R1 =>
          cases t₂ with
          | R1 => nomatch hv
          | R50 => nomatch hv
          | R10 => exact not_pp_1_10 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      | R10 =>
          cases t₂ with
          | R1 => exact not_pp_10_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
          | R10 => nomatch hv
          | R50 => exact not_pp_10_50 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      | R50 =>
          cases t₂ with
          | R1 =>
              apply not_pp_of_shift (w := (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (d₁ + 1)) ++ (([1] : List (Fin 2)) ^ (d₂ + 1))) ?_ hpp
              intro p hp h2p hdvd hrot
              set a := d₁ + 1
              set b := d₂ + 1
              set w := (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
              have hlen : w.length = 6 * a + b := by
                change ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 6 * a + b
                rw [List.length_append, len_pow50, len_pow1]
              have hwL : ∀ j, j < 6 * a → w[j]? = some (if j % 6 = 5 then (0 : Fin 2) else 1) := fun j hj => by
                rw [List.getElem?_append_left (by rw [len_pow50]; exact hj)]; exact getElem?_pow50 a j hj
              have hwR : ∀ j, 6 * a ≤ j → j < 6 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
                rw [List.getElem?_append_right (by rw [len_pow50]; exact hj1), len_pow50]
                exact getElem?_pow1 b (j - 6 * a) (by omega)
              by_cases hp5 : p ≤ 5
              · have hs := rot_shift hrot (i := 5 - p) (by rw [hlen]; omega)
                rw [show p + (5 - p) = 5 by omega, hwL 5 (by omega), hwL (5 - p) (by omega),
                  if_neg (by omega : (5 - p) % 6 ≠ 5)] at hs
                exact absurd hs (by decide)
              · by_cases hb5 : b ≤ 5
                · have hb1 : 1 ≤ b := Nat.succ_pos d₂
                  rw [hlen] at h2p hdvd
                  have hs := rot_shift hrot (i := 6 * a - 1 - p) (by rw [hlen]; omega)
                  rw [show p + (6 * a - 1 - p) = 6 * a - 1 by omega,
                    hwL (6 * a - 1) (by omega), if_pos (by omega : (6 * a - 1) % 6 = 5),
                    hwL (6 * a - 1 - p) (by omega)] at hs
                  have hp6 : p % 6 = 0 := by
                    have hm : (6 * a - 1 - p) % 6 = 5 := by
                      by_cases hc : (6 * a - 1 - p) % 6 = 5
                      · exact hc
                      · rw [if_neg hc] at hs; exact absurd hs (by decide)
                    omega
                  rcases Nat.dvd_of_mod_eq_zero hp6 with ⟨m, hm⟩
                  rcases hdvd with ⟨k, hk⟩
                  have hmul : 6 * a + b = 6 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
                  omega
                · by_cases hpa : p ≤ 6 * a
                  · have h6 : ∀ k, k < 6 → w[6 * a + k - p]? = some (1 : Fin 2) := fun k hk => by
                      have hs := rot_shift hrot (i := 6 * a + k - p) (by rw [hlen]; omega)
                      rw [show p + (6 * a + k - p) = 6 * a + k by omega,
                        hwR (6 * a + k) (by omega) (by omega)] at hs
                      exact hs.symm
                    have hmod : (6 * a - p) % 6 = 5 ∨ (6 * a + 1 - p) % 6 = 5 ∨
                        (6 * a + 2 - p) % 6 = 5 ∨ (6 * a + 3 - p) % 6 = 5 ∨
                        (6 * a + 4 - p) % 6 = 5 ∨ (6 * a + 5 - p) % 6 = 5 := by omega
                    rcases hmod with hm | hm | hm | hm | hm | hm
                    · have hc := h6 0 (by omega); rw [hwL (6 * a + 0 - p) (by omega), if_pos (by omega)] at hc; exact absurd hc (by decide)
                    · have hc := h6 1 (by omega); rw [hwL (6 * a + 1 - p) (by omega), if_pos hm] at hc; exact absurd hc (by decide)
                    · have hc := h6 2 (by omega); rw [hwL (6 * a + 2 - p) (by omega), if_pos hm] at hc; exact absurd hc (by decide)
                    · have hc := h6 3 (by omega); rw [hwL (6 * a + 3 - p) (by omega), if_pos hm] at hc; exact absurd hc (by decide)
                    · have hc := h6 4 (by omega); rw [hwL (6 * a + 4 - p) (by omega), if_pos hm] at hc; exact absurd hc (by decide)
                    · have hc := h6 5 (by omega); rw [hwL (6 * a + 5 - p) (by omega), if_pos hm] at hc; exact absurd hc (by decide)
                  · rw [hlen] at h2p
                    have hs := rot_shift hrot (i := 5) (by rw [hlen]; omega)
                    rw [hwR (p + 5) (by omega) (by omega), hwL 5 (by omega)] at hs
                    exact absurd hs (by decide)
          | R10 => exact not_pp_50_10 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
          | R50 => nomatch hv

-- `takeNonTwPrefix` crisp single-step helpers (zero unused `simp` args)

private theorem takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (t_w : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec t_w xs 0 = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => rfl

private theorem takeNonTw_L0 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L011 ((.L0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L011 rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L0 * d + specL.offset .L0 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L011 ((.L0, d) :: rest) (f + 1) =
      if specL.word .L0 ≠ specL.word .L011 then
        ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)) ++
          takeNonTwPrefix specL .L011 rest
            (f + 1 - ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L0 ≠ specL.word .L011), he]
  rfl

private theorem takeNonTw_L1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L011 ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L011 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L011 ((.L1, d) :: rest) (f + 1) =
      if specL.word .L1 ≠ specL.word .L011 then
        ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
          takeNonTwPrefix specL .L011 rest
            (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L1 ≠ specL.word .L011), he]
  rfl

private theorem takeNonTw_L011 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L011 ((.L011, d) :: rest) (f + 1) = [] := by
  change (if specL.word .L011 ≠ specL.word .L011 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private theorem takeNonTw_R1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R50 ((.R1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R50 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R1 * d + specR.offset .R1 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R50 ((.R1, d) :: rest) (f + 1) =
      if specR.word .R1 ≠ specR.word .R50 then
        ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)) ++
          takeNonTwPrefix specR .R50 rest
            (f + 1 - ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R1 ≠ specR.word .R50), he]
  rfl

private theorem takeNonTw_R10 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R50 ((.R10, d) :: rest) (f + 1) =
      ((([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R50 rest
          (f + 1 - ((([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R10 * d + specR.offset .R10 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R50 ((.R10, d) :: rest) (f + 1) =
      if specR.word .R10 ≠ specR.word .R50 then
        ((specR.word .R10 ^ (specR.stride .R10 * d + specR.offset .R10)).take (f + 1)) ++
          takeNonTwPrefix specR .R50 rest
            (f + 1 - ((specR.word .R10 ^ (specR.stride .R10 * d + specR.offset .R10)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R10 ≠ specR.word .R50), he]
  rfl

private theorem takeNonTw_R50 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R50 ((.R50, d) :: rest) (f + 1) = [] := by
  change (if specR.word .R50 ≠ specR.word .R50 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

-- `GuardedCoalescedWord` on `L` (`tL = .L011`, no `[0, 1, 1]` factor in any non-`L011` window!)

private def No011 (xs : List (Fin 2)) : Prop :=
  ∀ i, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 1 ∧ xs[i + 2]? = some 1)

private theorem no011_take {xs : List (Fin 2)} (h : No011 xs) (n : ℕ) : No011 (xs.take n) := by
  intro i ⟨h0, h1, h2⟩
  by_cases hi : i + 2 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0
    rw [List.getElem?_take_of_lt (by omega)] at h1
    rw [List.getElem?_take_of_lt (by omega)] at h2
    exact h i ⟨h0, h1, h2⟩
  · have hnone : (xs.take n)[i + 2]? = none := List.getElem?_eq_none (by
      rw [List.length_take]; omega)
    rw [hnone] at h2; exact absurd h2 (by decide)

private theorem no011_nil : No011 [] :=
  fun i ⟨h0, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h0; nomatch h0

private theorem no011_cons1 {xs : List (Fin 2)} (h : No011 xs) : No011 ((1 : Fin 2) :: xs) := by
  intro i ⟨h0, h1, h2⟩
  cases i with
  | zero => change some (1 : Fin 2) = some 0 at h0; exact absurd h0 (by decide)
  | succ j => exact h j ⟨h0, h1, h2⟩

private theorem no011_pow1 (k : ℕ) {xs : List (Fin 2)} (h : No011 xs) :
    No011 ((([1] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact no011_cons1 ih

private theorem no011_cons0 {xs : List (Fin 2)} (h : No011 xs)
    (hs : ¬ (xs[0]? = some (1 : Fin 2) ∧ xs[1]? = some 1)) :
    No011 ((0 : Fin 2) :: xs) := by
  intro i ⟨h0, h1, h2⟩
  cases i with
  | zero => exact hs ⟨h1, h2⟩
  | succ j => exact h j ⟨h0, h1, h2⟩

private theorem no011_pow0 (k : ℕ) {xs : List (Fin 2)} (h : No011 xs)
    (hs : ¬ (xs[0]? = some (1 : Fin 2) ∧ xs[1]? = some 1)) :
    No011 ((([0] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ m ih =>
      cases m with
      | zero => exact no011_cons0 h hs
      | succ _ =>
          refine no011_cons0 ih ?_
          intro ⟨h0, _⟩
          change some (0 : Fin 2) = some 1 at h0
          exact absurd h0 (by decide)

private def headL1IsZero : List (TokL × ℕ) → Prop
  | (.L1, d) :: _ => d = 0
  | _ => True

private theorem takeNonTw_L_not_11 (L : List (TokL × ℕ)) (f : ℕ)
    (hhead : headL1IsZero L)
    (hv : validL L = true) :
    ¬ ((takeNonTwPrefix specL .L011 L f)[0]? = some (1 : Fin 2) ∧
       (takeNonTwPrefix specL .L011 L f)[1]? = some 1) := by
  cases f with
  | zero => rw [takeNonTw_zero]; intro ⟨h0, _⟩; exact absurd h0 (by decide)
  | succ f' =>
      cases L with
      | nil => intro ⟨h0, _⟩; change none = some (1 : Fin 2) at h0; nomatch h0
      | cons hd rest =>
          rcases hd with ⟨t, d⟩
          cases t with
          | L011 =>
              rw [takeNonTw_L011]
              intro ⟨h0, _⟩; exact absurd h0 (by decide)
          | L0 =>
              rw [takeNonTw_L0]
              intro ⟨h0, _⟩
              rw [List.getElem?_append_left (by rw [List.length_take, len_pow0]; omega),
                List.getElem?_take_of_lt (by omega),
                getElem?_pow0 (d + 1) 0 (by omega)] at h0
              exact absurd h0 (by decide)
          | L1 =>
              change d = 0 at hhead
              subst hhead
              rw [takeNonTw_L1]
              have hchunk : (([1] : List (Fin 2)) ^ 1).take (f' + 1) = [(1 : Fin 2)] :=
                List.take_of_length_le (by change 1 ≤ f' + 1; omega)
              rw [hchunk]
              intro ⟨_, h1⟩
              change (takeNonTwPrefix specL .L011 rest (f' + 1 - 1))[0]? = some (1 : Fin 2) at h1
              rw [show f' + 1 - 1 = f' by omega] at h1
              cases f' with
              | zero => rw [takeNonTw_zero] at h1; exact absurd h1 (by decide)
              | succ f'' =>
                  cases rest with
                  | nil => change none = some (1 : Fin 2) at h1; nomatch h1
                  | cons hd2 rest2 =>
                      rcases hd2 with ⟨t2, d2⟩
                      cases t2 with
                      | L1 => nomatch hv
                      | L011 => rw [takeNonTw_L011] at h1; exact absurd h1 (by decide)
                      | L0 =>
                          rw [takeNonTw_L0,
                            List.getElem?_append_left (by rw [List.length_take, len_pow0]; omega),
                            List.getElem?_take_of_lt (by omega),
                            getElem?_pow0 (d2 + 1) 0 (by omega)] at h1
                          exact absurd h1 (by decide)

private theorem takeNonTw_L_no011 : ∀ (L : List (TokL × ℕ)) (f : ℕ),
    validL L = true → No011 (takeNonTwPrefix specL .L011 L f)
  | [], f, _ => by cases f <;> exact no011_nil
  | _ :: _, 0, _ => no011_nil
  | (.L011, d) :: rest, f + 1, _ => by
      rw [takeNonTw_L011]
      exact no011_nil
  | (.L1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow1]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk0 := no011_take (no011_pow1 (d + 1) (xs := []) no011_nil) (f + 1)
        rw [List.append_nil] at htk0
        exact htk0
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow1]; omega)
        rw [htk]
        exact no011_pow1 (d + 1) (takeNonTw_L_no011 rest _ (validL_tail hv))
  | (.L0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L0]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow0]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk0 := no011_take (no011_pow0 (d + 1) (xs := []) no011_nil
          (fun ⟨h0, _⟩ => by change none = some (1 : Fin 2) at h0; nomatch h0)) (f + 1)
        rw [List.append_nil] at htk0
        exact htk0
      · have htk : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow0]; omega)
        rw [htk]
        have hhd : headL1IsZero rest := by
          cases rest with
          | nil => trivial
          | cons f₂ _ =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | L0 => trivial
              | L011 => trivial
              | L1 => exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
        exact no011_pow0 (d + 1) (takeNonTw_L_no011 rest _ (validL_tail hv))
          (takeNonTw_L_not_11 rest _ hhd (validL_tail hv))

private theorem coalesced_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → GuardedCoalescedWord specL .L011 L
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

-- `GuardedCoalescedWord` on `R` (`tR = .R50`, no `[0, 1, 1, 1, 1, 1, 0]` factor in non-`R50`!)

private def No0111110 (xs : List (Fin 2)) : Prop :=
  ∀ i, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 1 ∧ xs[i + 2]? = some 1 ∧
          xs[i + 3]? = some 1 ∧ xs[i + 4]? = some 1 ∧ xs[i + 5]? = some 1 ∧
          xs[i + 6]? = some 0)

private def LeadNot5Ones0 (xs : List (Fin 2)) : Prop :=
  ¬ (xs[0]? = some (1 : Fin 2) ∧ xs[1]? = some 1 ∧ xs[2]? = some 1 ∧
     xs[3]? = some 1 ∧ xs[4]? = some 1 ∧ xs[5]? = some 0)

private theorem no0111110_take {xs : List (Fin 2)} (h : No0111110 xs) (n : ℕ) :
    No0111110 (xs.take n) := by
  intro i ⟨h0, h1, h2, h3, h4, h5, h6⟩
  by_cases hi : i + 6 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0
    rw [List.getElem?_take_of_lt (by omega)] at h1
    rw [List.getElem?_take_of_lt (by omega)] at h2
    rw [List.getElem?_take_of_lt (by omega)] at h3
    rw [List.getElem?_take_of_lt (by omega)] at h4
    rw [List.getElem?_take_of_lt (by omega)] at h5
    rw [List.getElem?_take_of_lt (by omega)] at h6
    exact h i ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · have hnone : (xs.take n)[i + 6]? = none := List.getElem?_eq_none (by
      rw [List.length_take]; omega)
    rw [hnone] at h6; exact absurd h6 (by decide)

private theorem no0111110_nil : No0111110 [] :=
  fun i ⟨h0, _, _, _, _, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h0; nomatch h0

private theorem no0111110_cons1 {xs : List (Fin 2)} (h : No0111110 xs) :
    No0111110 ((1 : Fin 2) :: xs) := by
  intro i ⟨h0, h1, h2, h3, h4, h5, h6⟩
  cases i with
  | zero => change some (1 : Fin 2) = some 0 at h0; exact absurd h0 (by decide)
  | succ j => exact h j ⟨h0, h1, h2, h3, h4, h5, h6⟩

private theorem no0111110_pow1 (k : ℕ) {xs : List (Fin 2)} (h : No0111110 xs) :
    No0111110 ((([1] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact no0111110_cons1 ih

private theorem no0111110_pow10 (k : ℕ) {xs : List (Fin 2)} (h : No0111110 xs)
    (hl : LeadNot5Ones0 xs) :
    No0111110 ((([1, 0] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ m ih =>
      change No0111110 ((1 : Fin 2) :: (0 : Fin 2) :: ((([1, 0] : List (Fin 2)) ^ m) ++ xs))
      intro i ⟨h0, h1, h2, h3, h4, h5, h6⟩
      match i with
      | 0 => change some (1 : Fin 2) = some 0 at h0; exact absurd h0 (by decide)
      | 1 =>
          cases m with
          | zero => exact hl ⟨h1, h2, h3, h4, h5, h6⟩
          | succ _ => change some (0 : Fin 2) = some 1 at h2; exact absurd h2 (by decide)
      | j + 2 => exact ih j ⟨h0, h1, h2, h3, h4, h5, h6⟩

private theorem takeNonTw_R_leadNot5 (R : List (TokR × ℕ)) (f : ℕ) (hv : validR R = true) :
    LeadNot5Ones0 (takeNonTwPrefix specR .R50 R f) := by
  intro ⟨h0, h1, h2, h3, h4, h5⟩
  cases f with
  | zero => rw [takeNonTw_zero] at h0; exact absurd h0 (by decide)
  | succ f' =>
      cases R with
      | nil => change none = some (1 : Fin 2) at h0; nomatch h0
      | cons hd rest =>
          rcases hd with ⟨t, d⟩
          cases t with
          | R50 => rw [takeNonTw_R50] at h0; exact absurd h0 (by decide)
          | R10 =>
              rw [takeNonTw_R10] at h1
              cases f' with
              | zero =>
                  have hlen1 : (((([1, 0] : List (Fin 2)) ^ (d + 1)).take 1) ++
                      takeNonTwPrefix specR .R50 rest
                        (1 - ((([1, 0] : List (Fin 2)) ^ (d + 1)).take 1).length)).length ≤ 1 := by
                    rw [List.length_append, List.length_take, len_pow10]
                    have hrem : 1 - min 1 (2 * (d + 1)) = 0 := by omega
                    rw [hrem, takeNonTw_zero]
                    change min 1 (2 * (d + 1)) + 0 ≤ 1; omega
                  rw [List.getElem?_eq_none hlen1] at h1
                  exact absurd h1 (by decide)
              | succ f'' =>
                  rw [List.getElem?_append_left (by rw [List.length_take, len_pow10]; omega),
                    List.getElem?_take_of_lt (by omega),
                    getElem?_pow10 (d + 1) 1 (by omega)] at h1
                  exact absurd h1 (by decide)
          | R1 =>
              cases rest with
              | nil => nomatch hv
              | cons hd2 rest2 =>
                  rcases hd2 with ⟨t2, e⟩
                  cases t2 with
                  | R1 => nomatch hv
                  | R50 => nomatch hv
                  | R10 =>
                      have hne3 : d ≠ 3 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hv).1
                      have h10_bit1 : ∀ k, 2 ≤ k →
                          (takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) k)[1]? = some (0 : Fin 2) := by
                        intro k hk
                        cases k with
                        | zero => omega
                        | succ k' =>
                            rw [takeNonTw_R10,
                              List.getElem?_append_left (by rw [List.length_take, len_pow10]; omega),
                              List.getElem?_take_of_lt (by omega),
                              getElem?_pow10 (e + 1) 1 (by omega)]
                            rfl
                      have h10_bit0 : ∀ k, 1 ≤ k →
                          (takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) k)[0]? = some (1 : Fin 2) := by
                        intro k hk
                        cases k with
                        | zero => omega
                        | succ k' =>
                            rw [takeNonTw_R10,
                              List.getElem?_append_left (by rw [List.length_take, len_pow10]; omega),
                              List.getElem?_take_of_lt (by omega),
                              getElem?_pow10 (e + 1) 0 (by omega)]
                            rfl
                      have hnone_sub : ∀ k, k ≤ 1 →
                          (takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) k)[1]? = none := by
                        intro k hk
                        cases k with
                        | zero => rw [takeNonTw_zero]; rfl
                        | succ k' =>
                            have hk0 : k' = 0 := by omega
                            subst hk0
                            apply List.getElem?_eq_none
                            rw [takeNonTw_R10, List.length_append, List.length_take, len_pow10]
                            have hrem : 1 - min 1 (2 * (e + 1)) = 0 := by omega
                            rw [hrem, takeNonTw_zero]
                            change min 1 (2 * (e + 1)) + 0 ≤ 1; omega
                      match d with
                      | 0 =>
                          rw [takeNonTw_R1] at h2
                          have htk : (([1] : List (Fin 2)) ^ 1).take (f' + 1) = [(1 : Fin 2)] :=
                            List.take_of_length_le (by change 1 ≤ f' + 1; omega)
                          rw [htk] at h2
                          change (takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) (f' + 1 - 1))[1]? = some 1 at h2
                          rw [show f' + 1 - 1 = f' by omega] at h2
                          by_cases hf : 2 ≤ f'
                          · rw [h10_bit1 f' hf] at h2; exact absurd h2 (by decide)
                          · rw [hnone_sub f' (by omega)] at h2; exact absurd h2 (by decide)
                      | 1 =>
                          rw [takeNonTw_R1] at h3
                          match f' with
                          | 0 =>
                              have htk : (([1] : List (Fin 2)) ^ 2).take 1 = [(1 : Fin 2)] := rfl
                              rw [htk] at h3
                              change ([(1 : Fin 2)] ++ takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) 0)[3]? = some 1 at h3
                              rw [takeNonTw_zero] at h3; exact absurd h3 (by decide)
                          | f'' + 1 =>
                              have htk : (([1] : List (Fin 2)) ^ 2).take (f'' + 2) = [(1 : Fin 2), 1] :=
                                List.take_of_length_le (by change 2 ≤ f'' + 2; omega)
                              rw [htk] at h3
                              change (takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) (f'' + 2 - 2))[1]? = some 1 at h3
                              rw [show f'' + 2 - 2 = f'' by omega] at h3
                              by_cases hf : 2 ≤ f''
                              · rw [h10_bit1 f'' hf] at h3; exact absurd h3 (by decide)
                              · rw [hnone_sub f'' (by omega)] at h3; exact absurd h3 (by decide)
                      | 2 =>
                          rw [takeNonTw_R1] at h4
                          match f' with
                          | 0 =>
                              have htk : (([1] : List (Fin 2)) ^ 3).take 1 = [(1 : Fin 2)] := rfl
                              rw [htk] at h4
                              change ([(1 : Fin 2)] ++ takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) 0)[4]? = some 1 at h4
                              rw [takeNonTw_zero] at h4; exact absurd h4 (by decide)
                          | 1 =>
                              have htk : (([1] : List (Fin 2)) ^ 3).take 2 = [(1 : Fin 2), 1] := rfl
                              rw [htk] at h4
                              change ([(1 : Fin 2), 1] ++ takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) 0)[4]? = some 1 at h4
                              rw [takeNonTw_zero] at h4; exact absurd h4 (by decide)
                          | f'' + 2 =>
                              have htk : (([1] : List (Fin 2)) ^ 3).take (f'' + 3) = [(1 : Fin 2), 1, 1] :=
                                List.take_of_length_le (by change 3 ≤ f'' + 3; omega)
                              rw [htk] at h4
                              change (takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) (f'' + 3 - 3))[1]? = some 1 at h4
                              rw [show f'' + 3 - 3 = f'' by omega] at h4
                              by_cases hf : 2 ≤ f''
                              · rw [h10_bit1 f'' hf] at h4; exact absurd h4 (by decide)
                              · rw [hnone_sub f'' (by omega)] at h4; exact absurd h4 (by decide)
                      | 3 => exact absurd rfl hne3
                      | 4 =>
                          rw [takeNonTw_R1] at h5
                          by_cases hf : f' + 1 ≤ 5
                          · have hnone : (((([1] : List (Fin 2)) ^ 5).take (f' + 1)) ++
                                takeNonTwPrefix specR .R50 ((.R10, e) :: rest2)
                                  (f' + 1 - ((([1] : List (Fin 2)) ^ 5).take (f' + 1)).length))[5]? = none := by
                              apply List.getElem?_eq_none
                              rw [List.length_append, List.length_take, len_pow1]
                              have hrem : f' + 1 - min (f' + 1) 5 = 0 := by omega
                              rw [hrem, takeNonTw_zero]
                              change min (f' + 1) 5 + 0 ≤ 5; omega
                            rw [hnone] at h5; exact absurd h5 (by decide)
                          · have htk : (([1] : List (Fin 2)) ^ 5).take (f' + 1) = [(1 : Fin 2), 1, 1, 1, 1] :=
                              List.take_of_length_le (by rw [len_pow1]; omega)
                            rw [htk] at h5
                            change (takeNonTwPrefix specR .R50 ((.R10, e) :: rest2) (f' + 1 - 5))[0]? = some 0 at h5
                            rw [h10_bit0 (f' + 1 - 5) (by omega)] at h5
                            exact absurd h5 (by decide)
                      | d' + 5 =>
                          rw [takeNonTw_R1] at h5
                          by_cases hf : f' + 1 ≤ 5
                          · have hnone : (((([1] : List (Fin 2)) ^ (d' + 5 + 1)).take (f' + 1)) ++
                                takeNonTwPrefix specR .R50 ((.R10, e) :: rest2)
                                  (f' + 1 - ((([1] : List (Fin 2)) ^ (d' + 5 + 1)).take (f' + 1)).length))[5]? = none := by
                              apply List.getElem?_eq_none
                              rw [List.length_append, List.length_take, len_pow1]
                              have hrem : f' + 1 - min (f' + 1) (d' + 6) = 0 := by omega
                              rw [hrem, takeNonTw_zero]
                              change min (f' + 1) (d' + 6) + 0 ≤ 5
                              omega
                            rw [hnone] at h5; exact absurd h5 (by decide)
                          · rw [List.getElem?_append_left (by rw [List.length_take, len_pow1]; omega),
                              List.getElem?_take_of_lt (by omega),
                              getElem?_pow1 (d' + 5 + 1) 5 (by omega)] at h5
                            exact absurd h5 (by decide)

private theorem takeNonTw_R_no0111110 : ∀ (R : List (TokR × ℕ)) (f : ℕ),
    validR R = true → No0111110 (takeNonTwPrefix specR .R50 R f)
  | [], f, _ => by cases f <;> exact no0111110_nil
  | _ :: _, 0, _ => no0111110_nil
  | (.R50, d) :: rest, f + 1, _ => by
      rw [takeNonTw_R50]
      exact no0111110_nil
  | (.R1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow1]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk0 := no0111110_take (no0111110_pow1 (d + 1) (xs := []) no0111110_nil) (f + 1)
        rw [List.append_nil] at htk0
        exact htk0
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow1]; omega)
        rw [htk]
        exact no0111110_pow1 (d + 1) (takeNonTw_R_no0111110 rest _ (validR_tail hv))
  | (.R10, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R10]
      by_cases hf : f + 1 ≤ 2 * (d + 1)
      · have hrem : f + 1 - ((([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow10]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk0 := no0111110_take (no0111110_pow10 (d + 1) (xs := []) no0111110_nil
          (fun ⟨h0, _, _, _, _, _⟩ => by change none = some (1 : Fin 2) at h0; nomatch h0)) (f + 1)
        rw [List.append_nil] at htk0
        exact htk0
      · have htk : (([1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1, 0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow10]; omega)
        rw [htk]
        exact no0111110_pow10 (d + 1) (takeNonTw_R_no0111110 rest _ (validR_tail hv))
          (takeNonTw_R_leadNot5 rest _ (validR_tail hv))

private theorem coalesced_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → GuardedCoalescedWord specR .R50 R
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_R (validR_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_R_no0111110 (f :: rest) (3 * (specR.word .R50).length) hv
      have hpow : (specR.word .R50 ^ 2) =
          [(1 : Fin 2), 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0] := rfl
      have get_eq : ∀ k, k < 12 →
          (takeNonTwPrefix specR .R50 (f :: rest) (3 * (specR.word .R50).length))[p.length + k]? =
            ([(1 : Fin 2), 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 12; omega)] at hq
        exact hq.symm
      exact hno (p.length + 5)
        ⟨get_eq 5 (by omega),
         by rw [show p.length + 5 + 1 = p.length + 6 by omega]; exact get_eq 6 (by omega),
         by rw [show p.length + 5 + 2 = p.length + 7 by omega]; exact get_eq 7 (by omega),
         by rw [show p.length + 5 + 3 = p.length + 8 by omega]; exact get_eq 8 (by omega),
         by rw [show p.length + 5 + 4 = p.length + 9 by omega]; exact get_eq 9 (by omega),
         by rw [show p.length + 5 + 5 = p.length + 10 by omega]; exact get_eq 10 (by omega),
         by rw [show p.length + 5 + 6 = p.length + 11 by omega]; exact get_eq 11 (by omega)⟩

-- ============================================================================
-- Section 5: Global Injectivity (`evalStackCfg_inj`)
-- ============================================================================

private theorem encL_head_zero_of_ne_L1 : ∀ {L : List (TokL × ℕ)},
    (∀ d r, L ≠ (.L1, d) :: r) → (encGuardedHalf specL L).head = 0
  | [], _ => rfl
  | (.L1, d) :: r, hne => absurd rfl (hne d r)
  | (.L0, _) :: _, _ => by
      rw [encL_cons_L0, lb_pow_0_succ, ListBlank.head_cons]
  | (.L011, _) :: _, _ => by
      rw [encL_cons_L011, lb_pow_011_succ, ListBlank.head_cons]

private theorem encL_ne_default : ∀ {L : List (TokL × ℕ)},
    L ≠ [] → validL L = true → encGuardedHalf specL L ≠ default
  | [], hne, _ => absurd rfl hne
  | (.L1, _) :: _, _, _ => fun h => by
      rw [encL_cons_L1, lb_pow_1_succ] at h
      have hh := congrArg ListBlank.head h
      rw [ListBlank.head_cons, head_default] at hh
      exact absurd hh (by decide)
  | (.L011, _) :: _, _, _ => fun h => by
      rw [encL_cons_L011, lb_pow_011_succ] at h
      have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h
      rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero, ListBlank.head_cons,
        default_nth] at h1
      exact absurd h1 (by decide)
  | [(.L0, _)], _, hv => nomatch hv
  | (.L0, d) :: f :: rest, _, hv => fun h => by
      rw [encL_cons_L0] at h
      have h0z : ∀ (n : ℕ) (t : ListBlank (Fin 2)),
          (([0] : List (Fin 2)) ^ n) +> t = default → t = default := by
        intro n
        induction n with
        | zero => intro _ ht; exact ht
        | succ _ ih =>
            intro t ht
            apply ih
            rw [lb_pow_0_succ, ← cons_zero_default] at ht
            exact cons_inj ht
      exact encL_ne_default (List.cons_ne_nil f rest) (validL_tail hv) (h0z (d + 1) _ h)

private theorem encL_L0_not_011 {d : ℕ} {r : List (TokL × ℕ)}
    (hv : validL ((.L0, d) :: r) = true) {t : ListBlank (Fin 2)} :
    encGuardedHalf specL ((.L0, d) :: r) ≠ (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t := by
  intro heq
  cases d with
  | succ _ =>
      rw [encL_cons_L0, lb_pow_0_succ, lb_pow_0_succ] at heq
      exact absurd (head_eq_of_eq (cons_inj heq)) (by decide)
  | zero =>
      cases r with
      | nil => nomatch hv
      | cons f r' =>
          rcases f with ⟨t₁, d₁⟩
          cases t₁ with
          | L0 => nomatch hv
          | L011 =>
              rw [encL_cons_L0, lb_pow_0_one, encL_cons_L011, lb_pow_011_succ] at heq
              exact absurd (head_eq_of_eq (cons_inj heq)) (by decide)
          | L1 =>
              have hd1 : d₁ = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
              subst hd1
              have hne : ∀ d₂ r₂, r' ≠ (.L1, d₂) :: r₂ := by
                intro d₂ r₂ hr
                have hv' := validL_tail hv
                rw [hr] at hv'
                nomatch hv'
              rw [encL_cons_L0, lb_pow_0_one, encL_cons_L1, lb_pow_1_one] at heq
              have hh := congrArg ListBlank.head (cons_inj (cons_inj heq))
              rw [encL_head_zero_of_ne_L1 hne, ListBlank.head_cons] at hh
              exact absurd hh (by decide)

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encGuardedHalf specL L₁ = encGuardedHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], f :: rs, _, hv2, h => absurd h.symm (encL_ne_default (List.cons_ne_nil f rs) hv2)
  | f :: rs, [], hv1, _, h => absurd h (encL_ne_default (List.cons_ne_nil f rs) hv1)
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv1, hv2, h => by
      cases t₁ with
      | L1 =>
          cases t₂ with
          | L0 =>
              rw [encL_cons_L1, lb_pow_1_succ, encL_cons_L0, lb_pow_0_succ] at h
              exact absurd (head_eq_of_eq h) (by decide)
          | L011 =>
              rw [encL_cons_L1, lb_pow_1_succ, encL_cons_L011, lb_pow_011_succ] at h
              exact absurd (head_eq_of_eq h) (by decide)
          | L1 =>
              rcases Nat.lt_trichotomy d₁ d₂ with hlt | rfl | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encL_cons_L1, encL_cons_L1,
                  show d₁ + k + 1 + 1 = (d₁ + 1) + (k + 1) by omega,
                  append_pow_add [1] (d₁ + 1) (k + 1)] at h
                have h' := append_list_inj (([1] : List (Fin 2)) ^ (d₁ + 1)) h
                have hne1 : ∀ d r, r₁ ≠ (.L1, d) :: r := fun d r hr => by
                  rw [hr] at hv1; nomatch hv1
                rw [lb_pow_1_succ] at h'
                have hh := congrArg ListBlank.head h'
                rw [encL_head_zero_of_ne_L1 hne1, ListBlank.head_cons] at hh
                exact absurd hh (by decide)
              · rw [encL_cons_L1, encL_cons_L1] at h
                exact congrArg ((.L1, d₁) :: ·)
                  (encL_inj (validL_tail hv1) (validL_tail hv2)
                    (append_list_inj (([1] : List (Fin 2)) ^ (d₁ + 1)) h))
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encL_cons_L1, encL_cons_L1,
                  show d₂ + k + 1 + 1 = (d₂ + 1) + (k + 1) by omega,
                  append_pow_add [1] (d₂ + 1) (k + 1)] at h
                have h' := append_list_inj (([1] : List (Fin 2)) ^ (d₂ + 1)) h
                have hne2 : ∀ d r, r₂ ≠ (.L1, d) :: r := fun d r hr => by
                  rw [hr] at hv2; nomatch hv2
                rw [lb_pow_1_succ] at h'
                have hh := congrArg ListBlank.head h'
                rw [encL_head_zero_of_ne_L1 hne2, ListBlank.head_cons] at hh
                exact absurd hh (by decide)
      | L011 =>
          cases t₂ with
          | L1 =>
              rw [encL_cons_L011, lb_pow_011_succ, encL_cons_L1, lb_pow_1_succ] at h
              exact absurd (head_eq_of_eq h) (by decide)
          | L0 =>
              rw [encL_cons_L011, lb_pow_011_succ] at h
              exact absurd h.symm (encL_L0_not_011 hv2)
          | L011 =>
              have hnot011 : ∀ (L : List (TokL × ℕ)), validL ((.L011, 0) :: L) = true →
                  ∀ t, encGuardedHalf specL L ≠ (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t := by
                intro L hvL t ht
                cases L with
                | nil =>
                    have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) ht
                    rw [encL_nil, default_nth, ListBlank.nth_succ, ListBlank.tail_cons,
                      ListBlank.nth_zero, ListBlank.head_cons] at h1
                    exact absurd h1 (by decide)
                | cons p _ =>
                    rcases p with ⟨tp, _⟩
                    cases tp with
                    | L011 => nomatch hvL
                    | L1 =>
                        rw [encL_cons_L1, lb_pow_1_succ] at ht
                        exact absurd (head_eq_of_eq ht) (by decide)
                    | L0 => exact encL_L0_not_011 (validL_tail hvL) ht
              rcases Nat.lt_trichotomy d₁ d₂ with hlt | rfl | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encL_cons_L011, encL_cons_L011,
                  show d₁ + k + 1 + 1 = (d₁ + 1) + (k + 1) by omega,
                  append_pow_add [0, 1, 1] (d₁ + 1) (k + 1)] at h
                have h' := append_list_inj (([0, 1, 1] : List (Fin 2)) ^ (d₁ + 1)) h
                rw [lb_pow_011_succ] at h'
                have hv1' : validL ((.L011, 0) :: r₁) = true := by
                  cases r₁ with
                  | nil => rfl
                  | cons f _ =>
                      rcases f with ⟨tf, _⟩
                      cases tf with
                      | L0 => exact hv1
                      | L1 => exact hv1
                      | L011 => nomatch hv1
                exact False.elim (hnot011 r₁ hv1' _ h')
              · rw [encL_cons_L011, encL_cons_L011] at h
                exact congrArg ((.L011, d₁) :: ·)
                  (encL_inj (validL_tail hv1) (validL_tail hv2)
                    (append_list_inj (([0, 1, 1] : List (Fin 2)) ^ (d₁ + 1)) h))
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encL_cons_L011, encL_cons_L011,
                  show d₂ + k + 1 + 1 = (d₂ + 1) + (k + 1) by omega,
                  append_pow_add [0, 1, 1] (d₂ + 1) (k + 1)] at h
                have h' := append_list_inj (([0, 1, 1] : List (Fin 2)) ^ (d₂ + 1)) h
                rw [lb_pow_011_succ] at h'
                have hv2' : validL ((.L011, 0) :: r₂) = true := by
                  cases r₂ with
                  | nil => rfl
                  | cons f _ =>
                      rcases f with ⟨tf, _⟩
                      cases tf with
                      | L0 => exact hv2
                      | L1 => exact hv2
                      | L011 => nomatch hv2
                exact False.elim (hnot011 r₂ hv2' _ h'.symm)
      | L0 =>
          cases t₂ with
          | L1 =>
              rw [encL_cons_L0, lb_pow_0_succ, encL_cons_L1, lb_pow_1_succ] at h
              exact absurd (head_eq_of_eq h) (by decide)
          | L011 =>
              rw [encL_cons_L011, lb_pow_011_succ] at h
              exact absurd h (encL_L0_not_011 hv1)
          | L0 =>
              have hstep : ∀ {d_a d_b : ℕ} {ra rb : List (TokL × ℕ)},
                  d_a < d_b → validL ((.L0, d_a) :: ra) = true → validL ((.L0, d_b) :: rb) = true →
                  encGuardedHalf specL ((.L0, d_a) :: ra) = encGuardedHalf specL ((.L0, d_b) :: rb) → False := by
                intro d_a d_b ra rb hlt hva hvb heq
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encL_cons_L0, encL_cons_L0,
                  show d_a + k + 1 + 1 = (d_a + 1) + (k + 1) by omega,
                  append_pow_add [0] (d_a + 1) (k + 1)] at heq
                have h' := append_list_inj (([0] : List (Fin 2)) ^ (d_a + 1)) heq
                have hvb' : validL ((.L0, k) :: rb) = true := by
                  cases rb with
                  | nil => nomatch hvb
                  | cons f _ =>
                      rcases f with ⟨tf, _⟩
                      cases tf with
                      | L0 => nomatch hvb
                      | L1 => exact hvb
                      | L011 => exact hvb
                rw [← encL_cons_L0 k rb] at h'
                cases ra with
                | nil => nomatch hva
                | cons p _ =>
                    rcases p with ⟨tp, _⟩
                    cases tp with
                    | L0 => nomatch hva
                    | L1 =>
                        rw [encL_cons_L1, lb_pow_1_succ, encL_cons_L0, lb_pow_0_succ] at h'
                        exact absurd (head_eq_of_eq h') (by decide)
                    | L011 =>
                        rw [encL_cons_L011, lb_pow_011_succ] at h'
                        exact encL_L0_not_011 hvb' h'.symm
              rcases Nat.lt_trichotomy d₁ d₂ with hlt | rfl | hgt
              · exact False.elim (hstep hlt hv1 hv2 h)
              · rw [encL_cons_L0, encL_cons_L0] at h
                exact congrArg ((.L0, d₁) :: ·)
                  (encL_inj (validL_tail hv1) (validL_tail hv2)
                    (append_list_inj (([0] : List (Fin 2)) ^ (d₁ + 1)) h))
              · exact False.elim (hstep hgt hv2 hv1 h.symm)

private theorem encR_head_one : ∀ {R : List (TokR × ℕ)},
    R ≠ [] → ∃ t, encGuardedHalf specR R = (1 : Fin 2) >> t
  | [], hne => absurd rfl hne
  | (.R1, d) :: r, _ => ⟨_, by rw [encR_cons_R1, lb_pow_1_succ]⟩
  | (.R10, d) :: r, _ => ⟨_, by rw [encR_cons_R10, lb_pow_10_succ]⟩
  | (.R50, d) :: r, _ => ⟨_, by rw [encR_cons_R50, lb_pow_50_succ]⟩

private theorem encR_ne_default {R : List (TokR × ℕ)} (hne : R ≠ []) :
    encGuardedHalf specR R ≠ default := by
  intro h
  rcases encR_head_one hne with ⟨_, ht⟩
  rw [ht] at h
  have hh := congrArg ListBlank.head h
  rw [ListBlank.head_cons, head_default] at hh
  exact absurd hh (by decide)

private theorem encR_R1_not_10 {d : ℕ} {r : List (TokR × ℕ)}
    (hv : validR ((.R1, d) :: r) = true) {t : ListBlank (Fin 2)} :
    encGuardedHalf specR ((.R1, d) :: r) ≠ (1 : Fin 2) >> (0 : Fin 2) >> t := by
  intro h
  cases r with
  | nil => nomatch hv
  | cons hd _ =>
      rcases hd with ⟨t₂, _⟩
      cases t₂ with
      | R1 => nomatch hv
      | R50 => nomatch hv
      | R10 =>
          cases d with
          | zero =>
              rw [encR_cons_R1, lb_pow_1_one, encR_cons_R10, lb_pow_10_succ] at h
              exact absurd (head_eq_of_eq (cons_inj h)) (by decide)
          | succ _ =>
              rw [encR_cons_R1, lb_pow_1_succ, lb_pow_1_succ] at h
              exact absurd (head_eq_of_eq (cons_inj h)) (by decide)

private theorem encR_R1_not_50 {d : ℕ} {r : List (TokR × ℕ)}
    (hv : validR ((.R1, d) :: r) = true) {t : ListBlank (Fin 2)} :
    encGuardedHalf specR ((.R1, d) :: r) ≠
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t := by
  intro h
  cases r with
  | nil => nomatch hv
  | cons hd _ =>
      rcases hd with ⟨t₂, _⟩
      cases t₂ with
      | R1 => nomatch hv
      | R50 => nomatch hv
      | R10 =>
          have hne3 : d ≠ 3 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hv).1
          rw [encR_cons_R1, encR_cons_R10, lb_pow_10_succ] at h
          match d with
          | 0 =>
              rw [lb_pow_1_one] at h
              exact absurd (head_eq_of_eq (cons_inj (cons_inj h))) (by decide)
          | 1 =>
              rw [lb_pow_1_succ, lb_pow_1_one] at h
              exact absurd (head_eq_of_eq (cons_inj (cons_inj (cons_inj h)))) (by decide)
          | 2 =>
              rw [lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_one] at h
              exact absurd (head_eq_of_eq (cons_inj (cons_inj (cons_inj (cons_inj h))))) (by decide)
          | 3 => exact absurd rfl hne3
          | d' + 4 =>
              rw [show d' + 4 + 1 = 5 + d' by omega, append_pow_add] at h
              have h5 : (([1] : List (Fin 2)) ^ d') +> ((1 : Fin 2) >> (0 : Fin 2) >> _) =
                  (0 : Fin 2) >> t :=
                cons_inj (cons_inj (cons_inj (cons_inj (cons_inj h))))
              cases d' with
              | zero => exact absurd (head_eq_of_eq h5) (by decide)
              | succ _ =>
                  rw [lb_pow_1_succ] at h5
                  exact absurd (head_eq_of_eq h5) (by decide)

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    validR R₁ = true → validR R₂ = true →
    encGuardedHalf specR R₁ = encGuardedHalf specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], f :: rs, _, _, h => absurd h.symm (encR_ne_default (List.cons_ne_nil f rs))
  | f :: rs, [], _, _, h => absurd h (encR_ne_default (List.cons_ne_nil f rs))
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv1, hv2, h => by
      cases t₁ with
      | R10 =>
          cases t₂ with
          | R1 =>
              rw [encR_cons_R10, lb_pow_10_succ] at h
              exact absurd h.symm (encR_R1_not_10 hv2)
          | R50 =>
              rw [encR_cons_R10, lb_pow_10_succ, encR_cons_R50, lb_pow_50_succ] at h
              exact absurd (head_eq_of_eq (cons_inj h)) (by decide)
          | R10 =>
              have hnot10 : ∀ (r : List (TokR × ℕ)), validR ((.R10, 0) :: r) = true →
                  ∀ t, encGuardedHalf specR r ≠ (1 : Fin 2) >> (0 : Fin 2) >> t := by
                intro r hvr t ht
                cases r with
                | nil =>
                    have hh := congrArg ListBlank.head ht
                    rw [encR_nil, head_default, ListBlank.head_cons] at hh
                    exact absurd hh (by decide)
                | cons f _ =>
                    rcases f with ⟨tf, _⟩
                    cases tf with
                    | R10 => nomatch hvr
                    | R1 => exact encR_R1_not_10 (validR_tail hvr) ht
                    | R50 =>
                        rw [encR_cons_R50, lb_pow_50_succ] at ht
                        exact absurd (head_eq_of_eq (cons_inj ht)) (by decide)
              rcases Nat.lt_trichotomy d₁ d₂ with hlt | rfl | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encR_cons_R10, encR_cons_R10,
                  show d₁ + k + 1 + 1 = (d₁ + 1) + (k + 1) by omega,
                  append_pow_add [1, 0] (d₁ + 1) (k + 1)] at h
                have h' := append_list_inj (([1, 0] : List (Fin 2)) ^ (d₁ + 1)) h
                rw [lb_pow_10_succ] at h'
                have hv1' : validR ((.R10, 0) :: r₁) = true := by
                  cases r₁ with
                  | nil => rfl
                  | cons f _ =>
                      rcases f with ⟨tf, _⟩
                      cases tf with
                      | R10 => nomatch hv1
                      | R1 => exact hv1
                      | R50 => exact hv1
                exact False.elim (hnot10 r₁ hv1' _ h')
              · rw [encR_cons_R10, encR_cons_R10] at h
                exact congrArg ((.R10, d₁) :: ·)
                  (encR_inj (validR_tail hv1) (validR_tail hv2)
                    (append_list_inj (([1, 0] : List (Fin 2)) ^ (d₁ + 1)) h))
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encR_cons_R10, encR_cons_R10,
                  show d₂ + k + 1 + 1 = (d₂ + 1) + (k + 1) by omega,
                  append_pow_add [1, 0] (d₂ + 1) (k + 1)] at h
                have h' := append_list_inj (([1, 0] : List (Fin 2)) ^ (d₂ + 1)) h
                rw [lb_pow_10_succ] at h'
                have hv2' : validR ((.R10, 0) :: r₂) = true := by
                  cases r₂ with
                  | nil => rfl
                  | cons f _ =>
                      rcases f with ⟨tf, _⟩
                      cases tf with
                      | R10 => nomatch hv2
                      | R1 => exact hv2
                      | R50 => exact hv2
                exact False.elim (hnot10 r₂ hv2' _ h'.symm)
      | R50 =>
          cases t₂ with
          | R1 =>
              rw [encR_cons_R50, lb_pow_50_succ] at h
              exact absurd h.symm (encR_R1_not_50 hv2)
          | R10 =>
              rw [encR_cons_R50, lb_pow_50_succ, encR_cons_R10, lb_pow_10_succ] at h
              exact absurd (head_eq_of_eq (cons_inj h)) (by decide)
          | R50 =>
              have hnot50 : ∀ (r : List (TokR × ℕ)), validR ((.R50, 0) :: r) = true →
                  ∀ t, encGuardedHalf specR r ≠
                    (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t := by
                intro r hvr t ht
                cases r with
                | nil =>
                    have hh := congrArg ListBlank.head ht
                    rw [encR_nil, head_default, ListBlank.head_cons] at hh
                    exact absurd hh (by decide)
                | cons f _ =>
                    rcases f with ⟨tf, _⟩
                    cases tf with
                    | R50 => nomatch hvr
                    | R1 => exact encR_R1_not_50 (validR_tail hvr) ht
                    | R10 =>
                        rw [encR_cons_R10, lb_pow_10_succ] at ht
                        exact absurd (head_eq_of_eq (cons_inj ht)) (by decide)
              rcases Nat.lt_trichotomy d₁ d₂ with hlt | rfl | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encR_cons_R50, encR_cons_R50,
                  show d₁ + k + 1 + 1 = (d₁ + 1) + (k + 1) by omega,
                  append_pow_add [1, 1, 1, 1, 1, 0] (d₁ + 1) (k + 1)] at h
                have h' := append_list_inj (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (d₁ + 1)) h
                rw [lb_pow_50_succ] at h'
                have hv1' : validR ((.R50, 0) :: r₁) = true := by
                  cases r₁ with
                  | nil => rfl
                  | cons f _ =>
                      rcases f with ⟨tf, _⟩
                      cases tf with
                      | R50 => nomatch hv1
                      | R1 => exact hv1
                      | R10 => exact hv1
                exact False.elim (hnot50 r₁ hv1' _ h')
              · rw [encR_cons_R50, encR_cons_R50] at h
                exact congrArg ((.R50, d₁) :: ·)
                  (encR_inj (validR_tail hv1) (validR_tail hv2)
                    (append_list_inj (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (d₁ + 1)) h))
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encR_cons_R50, encR_cons_R50,
                  show d₂ + k + 1 + 1 = (d₂ + 1) + (k + 1) by omega,
                  append_pow_add [1, 1, 1, 1, 1, 0] (d₂ + 1) (k + 1)] at h
                have h' := append_list_inj (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (d₂ + 1)) h
                rw [lb_pow_50_succ] at h'
                have hv2' : validR ((.R50, 0) :: r₂) = true := by
                  cases r₂ with
                  | nil => rfl
                  | cons f _ =>
                      rcases f with ⟨tf, _⟩
                      cases tf with
                      | R50 => nomatch hv2
                      | R1 => exact hv2
                      | R10 => exact hv2
                exact False.elim (hnot50 r₂ hv2' _ h'.symm)
      | R1 =>
          cases t₂ with
          | R10 =>
              rw [encR_cons_R10, lb_pow_10_succ] at h
              exact absurd h (encR_R1_not_10 hv1)
          | R50 =>
              rw [encR_cons_R50, lb_pow_50_succ] at h
              exact absurd h (encR_R1_not_50 hv1)
          | R1 =>
              have hR1_lt : ∀ {d_a d_b : ℕ} {ra rb : List (TokR × ℕ)},
                  d_a < d_b → validR ((.R1, d_a) :: ra) = true → validR ((.R1, d_b) :: rb) = true →
                  encGuardedHalf specR ((.R1, d_a) :: ra) = encGuardedHalf specR ((.R1, d_b) :: rb) → False := by
                intro d_a d_b ra rb hlt hva hvb heq
                obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encR_cons_R1, encR_cons_R1,
                  show d_a + k + 1 + 1 = (d_a + 1) + (k + 1) by omega,
                  append_pow_add [1] (d_a + 1) (k + 1)] at heq
                have h' := append_list_inj (([1] : List (Fin 2)) ^ (d_a + 1)) heq
                cases ra with
                | nil => nomatch hva
                | cons fa _ =>
                    rcases fa with ⟨tfa, _⟩
                    cases tfa with
                    | R1 => nomatch hva
                    | R50 => nomatch hva
                    | R10 =>
                        rw [encR_cons_R10, lb_pow_10_succ] at h'
                        cases k with
                        | zero =>
                            cases rb with
                            | nil => nomatch hvb
                            | cons fb _ =>
                                rcases fb with ⟨tfb, _⟩
                                cases tfb with
                                | R1 => nomatch hvb
                                | R50 => nomatch hvb
                                | R10 =>
                                    rw [lb_pow_1_one, encR_cons_R10, lb_pow_10_succ] at h'
                                    exact absurd (head_eq_of_eq (cons_inj h')) (by decide)
                        | succ _ =>
                            rw [lb_pow_1_succ, lb_pow_1_succ] at h'
                            exact absurd (head_eq_of_eq (cons_inj h')) (by decide)
              rcases Nat.lt_trichotomy d₁ d₂ with hlt | rfl | hgt
              · exact False.elim (hR1_lt hlt hv1 hv2 h)
              · rw [encR_cons_R1, encR_cons_R1] at h
                exact congrArg ((.R1, d₁) :: ·)
                  (encR_inj (validR_tail hv1) (validR_tail hv2)
                    (append_list_inj (([1] : List (Fin 2)) ^ (d₁ + 1)) h))
              · exact False.elim (hR1_lt hgt hv2 hv1 h.symm)

private theorem evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true →
      evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro s₁ s₂ h1 h2 heq
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  have ⟨hL1, hR1, hhdL1, _⟩ := (evalValid_iff ⟨m₁, L₁, R₁⟩).mp h1
  have ⟨hL2, hR2, hhdL2, _⟩ := (evalValid_iff ⟨m₂, L₂, R₂⟩).mp h2
  have hL_not_L1 : ∀ L : List (TokL × ℕ), okHeadL .mFL L = true →
      (encGuardedHalf specL L).head = 0 := by
    intro L hhd
    apply encL_head_zero_of_ne_L1
    intro d r hr
    rw [hr] at hhd
    nomatch hhd
  cases m₁ <;> cases m₂
  · -- mCR, mCR
    have hT := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := congrArg Tape.left hT
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
      lb_eq_of_head_tail (congrArg Tape.head hT) (congrArg Tape.right hT)
    have heL : L₁ = L₂ := encL_inj hL1 hL2 hL
    have heR : R₁ = R₂ := encR_inj hR1 hR2 hR
    rw [heL, heR]
  · have hq : some (2 : Fin 6) = some 5 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · have hq : some (2 : Fin 6) = some 5 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · have hq : some (2 : Fin 6) = some 0 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · have hq : some (5 : Fin 6) = some 2 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · -- mFL, mFL
    have hT := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
      lb_eq_of_head_tail (congrArg Tape.head hT) (congrArg Tape.left hT)
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := congrArg Tape.right hT
    have heL : L₁ = L₂ := encL_inj hL1 hL2 hL
    have heR : R₁ = R₂ := encR_inj hR1 hR2 hR
    rw [heL, heR]
  · -- mFL, mF1 (head bit mismatch: 0 vs 1!)
    have hh : (encGuardedHalf specL L₁).head = ((1 : Fin 2) >> encGuardedHalf specL L₂).head :=
      congrArg (fun c : Cfg (Fin 2) (Fin 6) => c.tape.head) heq
    rw [hL_not_L1 L₁ hhdL1, ListBlank.head_cons] at hh
    exact absurd hh (by decide)
  · have hq : some (5 : Fin 6) = some 0 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · have hq : some (5 : Fin 6) = some 2 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · -- mF1, mFL (head bit mismatch: 1 vs 0!)
    have hh : ((1 : Fin 2) >> encGuardedHalf specL L₁).head = (encGuardedHalf specL L₂).head :=
      congrArg (fun c : Cfg (Fin 2) (Fin 6) => c.tape.head) heq
    rw [hL_not_L1 L₂ hhdL2, ListBlank.head_cons] at hh
    exact absurd hh (by decide)
  · -- mF1, mF1
    have hT := congrArg Cfg.tape heq
    have htl : ((1 : Fin 2) >> encGuardedHalf specL L₁).tail =
        ((1 : Fin 2) >> encGuardedHalf specL L₂).tail := congrArg Tape.left hT
    rw [ListBlank.tail_cons, ListBlank.tail_cons] at htl
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := congrArg Tape.right hT
    have heL : L₁ = L₂ := encL_inj hL1 hL2 htl
    have heR : R₁ = R₂ := encR_inj hR1 hR2 hR
    rw [heL, heR]
  · have hq : some (5 : Fin 6) = some 0 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · have hq : some (0 : Fin 6) = some 2 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · have hq : some (0 : Fin 6) = some 5 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · have hq : some (0 : Fin 6) = some 5 := congrArg Cfg.q heq; exact absurd hq (by decide)
  · -- mAL, mAL
    have hT := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
      lb_eq_of_head_tail (congrArg Tape.head hT) (congrArg Tape.left hT)
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := congrArg Tape.right hT
    have heL : L₁ = L₂ := encL_inj hL1 hL2 hL
    have heR : R₁ = R₂ := encR_inj hR1 hR2 hR
    rw [heL, heR]

-- ============================================================================
-- Section 6: One-Sided `IsTrulyNowhereDenseFamily` (`NoFactor [0, 0, 1]` on `R`)
-- ============================================================================

private def No001LB (t : ListBlank (Fin 2)) : Prop :=
  ∀ n : ℕ, ¬ (t.nth n = 0 ∧ t.nth (n + 1) = 0 ∧ t.nth (n + 2) = 1)

private def IsRStream (t : ListBlank (Fin 2)) : Prop :=
  t = default ∨ ∃ t', t = (1 : Fin 2) >> t'

private theorem no001LB_default : No001LB (default : ListBlank (Fin 2)) := by
  intro n ⟨_, _, h2⟩
  rw [default_nth] at h2
  exact absurd h2 (by decide)

private theorem no001LB_cons1 {t : ListBlank (Fin 2)} (ht : No001LB t) :
    No001LB ((1 : Fin 2) >> t) := by
  intro n ⟨h0, h1, h2⟩
  cases n with
  | zero =>
      rw [ListBlank.nth_zero, ListBlank.head_cons] at h0
      exact absurd h0 (by decide)
  | succ k =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht k ⟨h0, h1, h2⟩

private theorem no001LB_cons0_stream {t : ListBlank (Fin 2)} (hs : IsRStream t) (ht : No001LB t) :
    No001LB ((0 : Fin 2) >> t) := by
  intro n ⟨h0, h1, h2⟩
  cases n with
  | zero =>
      rcases hs with rfl | ⟨t', rfl⟩
      · rw [show (0 : ℕ) + 2 = 1 + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
          default_nth] at h2
        exact absurd h2 (by decide)
      · rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero, ListBlank.head_cons] at h1
        exact absurd h1 (by decide)
  | succ k =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht k ⟨h0, h1, h2⟩

private theorem no001LB_pow1 (k : ℕ) {t : ListBlank (Fin 2)} (ht : No001LB t) :
    No001LB ((([1] : List (Fin 2)) ^ k) +> t) := by
  induction k with
  | zero => exact ht
  | succ _ ih => exact no001LB_cons1 ih

private theorem no001LB_pow10 (k : ℕ) {t : ListBlank (Fin 2)} (hs : IsRStream t) (ht : No001LB t) :
    No001LB ((([1, 0] : List (Fin 2)) ^ k) +> t) := by
  induction k with
  | zero => exact ht
  | succ m ih =>
      have hs' : IsRStream ((([1, 0] : List (Fin 2)) ^ m) +> t) := by
        cases m with
        | zero => exact hs
        | succ _ => exact Or.inr ⟨_, rfl⟩
      exact no001LB_cons1 (no001LB_cons0_stream hs' ih)

private theorem no001LB_pow50 (k : ℕ) {t : ListBlank (Fin 2)} (hs : IsRStream t) (ht : No001LB t) :
    No001LB ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ k) +> t) := by
  induction k with
  | zero => exact ht
  | succ m ih =>
      have hs' : IsRStream ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ m) +> t) := by
        cases m with
        | zero => exact hs
        | succ _ => exact Or.inr ⟨_, rfl⟩
      exact no001LB_cons1 (no001LB_cons1 (no001LB_cons1 (no001LB_cons1 (no001LB_cons1
        (no001LB_cons0_stream hs' ih)))))

private theorem isRStream_encR (R : List (TokR × ℕ)) : IsRStream (encGuardedHalf specR R) := by
  cases R with
  | nil => exact Or.inl rfl
  | cons f rs =>
      rcases encR_head_one (List.cons_ne_nil f rs) with ⟨t, ht⟩
      exact Or.inr ⟨t, ht⟩

private theorem no001LB_encR : ∀ R : List (TokR × ℕ), No001LB (encGuardedHalf specR R)
  | [] => no001LB_default
  | (.R1, d) :: rs => by rw [encR_cons_R1]; exact no001LB_pow1 (d + 1) (no001LB_encR rs)
  | (.R10, d) :: rs => by
      rw [encR_cons_R10]
      exact no001LB_pow10 (d + 1) (isRStream_encR rs) (no001LB_encR rs)
  | (.R50, d) :: rs => by
      rw [encR_cons_R50]
      exact no001LB_pow50 (d + 1) (isRStream_encR rs) (no001LB_encR rs)

private theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specR s.R) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 : (encGuardedHalf specR s.R).nth pos = 0 := hmatch 0 (by decide)
  have h1 : (encGuardedHalf specR s.R).nth (pos + 1) = 0 := hmatch 1 (by decide)
  have h2 : (encGuardedHalf specR s.R).nth (pos + 2) = 1 := hmatch 2 (by decide)
  exact no001LB_encR s.R pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 7: Symbolic Push / Bump Helper Lemmas (`valid`, `enc`, `bitLen`, `HalfUpdate`)
-- ============================================================================

-- Left-stack `validL`, `encL`, `bitLen` lemmas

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
          | L0 => exact hv
          | L011 => exact hv

private theorem validL_pushL011 (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL011 n L) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases L with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L011 =>
              change validL ((.L011, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L0 => exact hv
          | L1 => exact hv

private theorem validL_pushBit0 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushBit0 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          change validL ((.L0, d + 1) :: rest) = true
          cases rest with
          | nil => nomatch hv
          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
      | L011 => exact hv
      | L1 =>
          match d with
          | 0 => exact hv
          | 1 => exact validL_pushL011 1 (validL_tail hv)
          | d' + 2 =>
              change validL ((.L1, d') :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem pushBit0_not_L1 : ∀ {L : List (TokL × ℕ)}, validL L = true →
    ∀ d r, pushBit0 L ≠ (.L1, d) :: r
  | [], _, _, _, h => nomatch h
  | (.L0, _) :: _, _, _, _, h => nomatch h
  | (.L011, _) :: _, _, _, _, h => nomatch h
  | (.L1, 0) :: _, _, _, _, h => nomatch h
  | (.L1, 1) :: rest, _, _, _, h => by
      cases rest with
      | nil => nomatch h
      | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> nomatch h
  | (.L1, _ + 2) :: _, _, _, _, h => nomatch h

private theorem validL_push01 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (push01 L) = true := validL_pushBit0 (validL_pushL1 1 hv)

private theorem push01_not_L1 {L : List (TokL × ℕ)} (hv : validL L = true) :
    ∀ d r, push01 L ≠ (.L1, d) :: r :=
  pushBit0_not_L1 (validL_pushL1 1 hv)

private theorem push01_ne_nil {L : List (TokL × ℕ)} : push01 L ≠ [] := by
  cases L with
  | nil => exact fun h => nomatch h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => exact fun h => nomatch h
      | L011 => exact fun h => nomatch h
      | L1 =>
          cases d with
          | zero =>
              cases rest with
              | nil => exact fun h => nomatch h
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact fun h => nomatch h
          | succ _ => exact fun h => nomatch h

private theorem validL_rep01List_append (k : ℕ) {L : List (TokL × ℕ)}
    (hv : validL L = true) (hne : L ≠ []) (hnL1 : ∀ d r, L ≠ (.L1, d) :: r) :
    validL (rep01List k ++ L) = true := by
  induction k with
  | zero => exact hv
  | succ m ih =>
      change validL ((.L0, 0) :: (.L1, 0) :: (rep01List m ++ L)) = true
      have hsub : validL ((.L1, 0) :: (rep01List m ++ L)) = true := by
        cases m with
        | zero =>
            cases L with
            | nil => exact absurd rfl hne
            | cons f _ =>
                rcases f with ⟨t, d⟩
                cases t with
                | L1 => exact absurd rfl (hnL1 d _)
                | L0 => exact hv
                | L011 => exact hv
        | succ _ => exact ih
      exact hsub

private theorem validL_push01Rep (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (push01Rep n L) = true := by
  cases n with
  | zero => exact hv
  | succ k =>
      exact validL_rep01List_append k (validL_push01 hv) push01_ne_nil (push01_not_L1 hv)

private theorem validL_repPairChunk (k : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true)
    (hneL0 : L = [] ∨ ∃ d r, L = (.L0, d) :: r ∨ L = (.L011, d) :: r) :
    validL ((.L1, 3) :: (repPairChunk k ++ ((.L011, 1) :: (.L0, 0) :: (.L1, 0) :: L))) = true := by
  have hbase : validL ((.L011, 1) :: (.L0, 0) :: (.L1, 0) :: L) = true := by
    change validL ((.L1, 0) :: L) = true
    rcases hneL0 with rfl | ⟨d, r, rfl | rfl⟩
    · rfl
    · exact hv
    · exact hv
  have hmid : ∀ m : ℕ,
      validL (repPairChunk m ++ ((.L011, 1) :: (.L0, 0) :: (.L1, 0) :: L)) = true := by
    intro m
    induction m with
    | zero => exact hbase
    | succ m' ih =>
        cases m' with
        | zero => exact ih
        | succ _ => exact ih
  cases k with
  | zero => exact hbase
  | succ k' => exact hmid (k' + 1)

private theorem pushBit0_head_cases {L : List (TokL × ℕ)} (hv : validL L = true) :
    pushBit0 L = [] ∨ ∃ d r, pushBit0 L = (.L0, d) :: r ∨ pushBit0 L = (.L011, d) :: r := by
  cases hp : pushBit0 L with
  | nil => exact Or.inl rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => exact Or.inr ⟨d, r, Or.inl rfl⟩
      | L011 => exact Or.inr ⟨d, r, Or.inr rfl⟩
      | L1 => exact absurd hp (pushBit0_not_L1 hv d r)

private theorem validL_pushR50PairsL (m : ℕ) {tailL : List (TokL × ℕ)} (hm : 1 ≤ m)
    (hv : validL tailL = true) :
    validL (pushR50PairsL m tailL) = true := by
  cases m with
  | zero => omega
  | succ k =>
      exact validL_repPairChunk k (validL_pushBit0 hv) (pushBit0_head_cases hv)

private theorem encL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL1 n L) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => exact encL_cons_L1 n' []
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              change encGuardedHalf specL ((.L1, d + n' + 1) :: rest) = _
              rw [encL_cons_L1, encL_cons_L1, show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                append_pow_add]
          | L0 => exact encL_cons_L1 n' ((.L0, d) :: rest)
          | L011 => exact encL_cons_L1 n' ((.L011, d) :: rest)

private theorem encL_pushL011 (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL011 n L) = (([0, 1, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => exact encL_cons_L011 n' []
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L011 =>
              change encGuardedHalf specL ((.L011, d + n' + 1) :: rest) = _
              rw [encL_cons_L011, encL_cons_L011, show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                append_pow_add]
          | L0 => exact encL_cons_L011 n' ((.L0, d) :: rest)
          | L1 => exact encL_cons_L011 n' ((.L1, d) :: rest)

private theorem encL_pushBit0 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushBit0 L) = (0 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil => exact cons_zero_default.symm
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          change encGuardedHalf specL ((.L0, d + 1) :: rest) = _
          rw [encL_cons_L0, encL_cons_L0, show d + 1 + 1 = 1 + (d + 1) by omega,
            append_pow_add]
          rfl
      | L011 =>
          change encGuardedHalf specL ((.L0, 0) :: (.L011, d) :: rest) = _
          rw [encL_cons_L0]; rfl
      | L1 =>
          match d with
          | 0 =>
              change encGuardedHalf specL ((.L0, 0) :: (.L1, 0) :: rest) = _
              rw [encL_cons_L0]; rfl
          | 1 =>
              change encGuardedHalf specL (pushL011 1 rest) = _
              rw [encL_pushL011, encL_cons_L1]; rfl
          | d' + 2 =>
              change encGuardedHalf specL ((.L011, 0) :: (.L1, d') :: rest) = _
              rw [encL_cons_L011, encL_cons_L1, encL_cons_L1,
                show d' + 2 + 1 = 2 + (d' + 1) by omega,
                append_pow_add ([1] : List (Fin 2)) 2 (d' + 1)]
              rfl

private theorem encL_push01 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push01 L) = (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
  change encGuardedHalf specL (pushBit0 (pushL1 1 L)) = _
  rw [encL_pushBit0, encL_pushL1]; rfl

private theorem encL_rep01List (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (rep01List k ++ L) =
      (([0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  induction k with
  | zero => rfl
  | succ m ih =>
      change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (rep01List m ++ L) = _
      rw [ih]; rfl

private theorem encL_push01Rep (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push01Rep n L) =
      (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
  cases n with
  | zero => rfl
  | succ k =>
      change encGuardedHalf specL (rep01List k ++ push01 L) = _
      rw [encL_rep01List, encL_push01, list_pow_add ([0, 1] : List (Fin 2)) k 1,
        append_assoc_lb, list_pow_one]
      rfl

private theorem encL_repPairChunk (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (repPairChunk k ++ L) =
      (([0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  induction k with
  | zero => rfl
  | succ m ih =>
      change encGuardedHalf specL ((.L011, 1) :: (.L0, 0) :: (.L1, 0) :: (.L011, 0) :: (.L1, 0) :: (repPairChunk m ++ L)) = _
      rw [encL_cons_L011, encL_cons_L0, encL_cons_L1, encL_cons_L011, encL_cons_L1, ih]
      rfl

private theorem encL_pushR50PairsL (k : ℕ) (tailL : List (TokL × ℕ)) :
    encGuardedHalf specL (pushR50PairsL (k + 1) tailL) =
      ([1, 1, 1, 1] : List (Fin 2)) +>
        ((([0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +>
          (([0, 1, 1, 0, 1, 1, 0, 1, 0] : List (Fin 2)) +> encGuardedHalf specL tailL)) := by
  change encGuardedHalf specL
    ((.L1, 3) :: (repPairChunk k ++ ((.L011, 1) :: (.L0, 0) :: (.L1, 0) :: pushBit0 tailL))) = _
  rw [encL_cons_L1, encL_repPairChunk, encL_cons_L011, encL_cons_L0, encL_cons_L1, encL_pushBit0]
  rfl

private theorem blL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL1 n L) = guardedStackBitLen specL L + n := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => change 1 * (1 * n' + 1) + 0 = 0 + (n' + 1); omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              change guardedFrameBitLen specL (.L1, d + n' + 1) + guardedStackBitLen specL rest =
                guardedFrameBitLen specL (.L1, d) + guardedStackBitLen specL rest + (n' + 1)
              rw [blL_L1, blL_L1]; omega
          | L0 =>
              dsimp only [pushL1]; rw [guardedStackBitLen_cons, blL_L1]; omega
          | L011 =>
              dsimp only [pushL1]; rw [guardedStackBitLen_cons, blL_L1]; omega

private theorem blL_pushL011 (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL011 n L) = guardedStackBitLen specL L + 3 * n := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => change 3 * (1 * n' + 1) + 0 = 0 + 3 * (n' + 1); omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L011 =>
              change guardedFrameBitLen specL (.L011, d + n' + 1) + guardedStackBitLen specL rest =
                guardedFrameBitLen specL (.L011, d) + guardedStackBitLen specL rest + 3 * (n' + 1)
              rw [blL_L011, blL_L011]; omega
          | L0 =>
              dsimp only [pushL011]; rw [guardedStackBitLen_cons, blL_L011]; omega
          | L1 =>
              dsimp only [pushL011]; rw [guardedStackBitLen_cons, blL_L011]; omega

private theorem blL_pushBit0_le (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushBit0 L) =
      match L with | [] => 0 | _ :: _ => guardedStackBitLen specL L + 1 := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          change guardedFrameBitLen specL (.L0, d + 1) + guardedStackBitLen specL rest =
            guardedFrameBitLen specL (.L0, d) + guardedStackBitLen specL rest + 1
          rw [blL_L0, blL_L0]; omega
      | L011 =>
          change guardedFrameBitLen specL (.L0, 0) +
              guardedStackBitLen specL ((.L011, d) :: rest) =
            guardedStackBitLen specL ((.L011, d) :: rest) + 1
          rw [blL_L0]; omega
      | L1 =>
          match d with
          | 0 =>
              change guardedFrameBitLen specL (.L0, 0) +
                  guardedStackBitLen specL ((.L1, 0) :: rest) =
                guardedStackBitLen specL ((.L1, 0) :: rest) + 1
              rw [blL_L0]; omega
          | 1 =>
              change guardedStackBitLen specL (pushL011 1 rest) =
                guardedFrameBitLen specL (.L1, 1) + guardedStackBitLen specL rest + 1
              rw [blL_pushL011, blL_L1]; omega
          | d' + 2 =>
              change guardedFrameBitLen specL (.L011, 0) +
                (guardedFrameBitLen specL (.L1, d') + guardedStackBitLen specL rest) =
                guardedFrameBitLen specL (.L1, d' + 2) + guardedStackBitLen specL rest + 1
              rw [blL_L011, blL_L1, blL_L1]; omega

private theorem blL_push01 (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push01 L) = guardedStackBitLen specL L + 2 := by
  unfold push01
  have hne : pushL1 1 L ≠ [] := by
    cases L with
    | nil => exact fun h => nomatch h
    | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> exact fun h => nomatch h
  cases hp : pushL1 1 L with
  | nil => exact absurd hp hne
  | cons f r =>
      rw [blL_pushBit0_le]
      change guardedStackBitLen specL (f :: r) + 1 = guardedStackBitLen specL L + 2
      rw [← hp, blL_pushL1]

private theorem blL_rep01List (k : ℕ) : guardedStackBitLen specL (rep01List k) = 2 * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      change 1 + (1 + guardedStackBitLen specL (rep01List m)) = 2 * (m + 1)
      rw [ih]; omega

private theorem blL_push01Rep (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push01Rep n L) = guardedStackBitLen specL L + 2 * n := by
  cases n with
  | zero => change guardedStackBitLen specL L = guardedStackBitLen specL L + 0; omega
  | succ k =>
      change guardedStackBitLen specL (rep01List k ++ push01 L) = _
      rw [bl_append, blL_rep01List, blL_push01]; omega

private theorem blL_repPairChunk (k : ℕ) : guardedStackBitLen specL (repPairChunk k) = 12 * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      change 6 + (1 + (1 + (3 + (1 + guardedStackBitLen specL (repPairChunk m))))) = 12 * (m + 1)
      rw [ih]; omega

private theorem blL_pushR50PairsL (k : ℕ) (tailL : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushR50PairsL (k + 1) tailL) =
      12 * (k + 1) + match tailL with | [] => 0 | _ :: _ => guardedStackBitLen specL tailL + 1 := by
  change guardedFrameBitLen specL (.L1, 3) +
    guardedStackBitLen specL (repPairChunk k ++ ((.L011, 1) :: (.L0, 0) :: (.L1, 0) :: pushBit0 tailL)) = _
  rw [blL_L1, bl_append, blL_repPairChunk]
  change 4 + (12 * k + (6 + (1 + (1 + guardedStackBitLen specL (pushBit0 tailL))))) = _
  rw [blL_pushBit0_le]
  cases tailL <;> omega

-- Right-stack `validR`, `encR`, `bitLen` lemmas

private theorem validR_decR10 (d : ℕ) {rs : List (TokR × ℕ)}
    (hv : validR ((.R10, d) :: rs) = true) : validR (decR10 d rs) = true := by
  cases d with
  | zero => exact validR_tail hv
  | succ d' =>
      change validR ((.R10, d') :: rs) = true
      cases rs with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem validR_decR50 (d : ℕ) {rs : List (TokR × ℕ)}
    (hv : validR ((.R50, d) :: rs) = true) : validR (decR50 d rs) = true := by
  cases d with
  | zero => exact validR_tail hv
  | succ d' =>
      change validR ((.R50, d') :: rs) = true
      cases rs with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem validR_pushR10 (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR10 n R) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 =>
              change validR ((.R10, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R1 => exact hv
          | R50 => exact hv

private theorem validR_pushR50 (n : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR50 n R) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R50 =>
              change validR ((.R50, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R1 => exact hv
          | R10 => exact hv

private theorem validR_pushRO2 {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushRO2 R) = true := by
  have h1 := validR_pushR10 1 hv
  cases R with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨tf, _⟩
      cases tf with
      | R10 => exact h1
      | R1 => exact h1
      | R50 => exact h1

private theorem validR_bumpR2 {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (bumpR2 R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R10 => exact hv
      | R50 =>
          have h1 := validR_pushR10 1 (validR_decR50 d hv)
          change validR ((.R1, 5) :: pushR10 1 (decR50 d rest)) = true
          cases hdec : decR50 d rest with
          | nil => rfl
          | cons g _ =>
              rw [hdec] at h1
              rcases g with ⟨tg, _⟩
              cases tg <;> exact h1
      | R1 =>
          cases rest with
          | nil => nomatch hv
          | cons g rest2 =>
              rcases g with ⟨tg, e⟩
              cases tg with
              | R1 => nomatch hv
              | R50 => nomatch hv
              | R10 =>
                  match d with
                  | 0 =>
                      change validR ((.R10, e) :: rest2) = true
                      exact validR_tail hv
                  | 1 => exact validR_pushR50 1 (validR_decR10 e (validR_tail hv))
                  | d' + 2 =>
                      have htail := validR_tail hv
                      change (((d' + 4 != 3) && validR ((.R10, e) :: rest2)) = true)
                      have hne : (d' + 4 != 3) = true := bne_iff_ne.mpr (by omega)
                      rw [hne, Bool.true_and]; exact htail

private theorem validR_bumpR4 {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (bumpR4 R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R10 => exact validR_pushR50 1 (validR_decR10 d hv)
      | R50 =>
          have h1 := validR_pushR10 1 (validR_decR50 d hv)
          change validR ((.R1, 7) :: pushR10 1 (decR50 d rest)) = true
          cases hdec : decR50 d rest with
          | nil => rfl
          | cons g _ =>
              rw [hdec] at h1
              rcases g with ⟨tg, _⟩
              cases tg <;> exact h1
      | R1 =>
          cases rest with
          | nil => nomatch hv
          | cons g rest2 =>
              rcases g with ⟨tg, e⟩
              cases tg with
              | R1 => nomatch hv
              | R50 => nomatch hv
              | R10 =>
                  have htail := validR_tail hv
                  change (((d + 4 != 3) && validR ((.R10, e) :: rest2)) = true)
                  have hne : (d + 4 != 3) = true := bne_iff_ne.mpr (by omega)
                  rw [hne, Bool.true_and]; exact htail

private theorem pushR50_add_one (m : ℕ) (R : List (TokR × ℕ)) :
    pushR50 m (pushR50 1 R) = pushR50 (m + 1) R := by
  cases m with
  | zero => rfl
  | succ m' =>
      cases R with
      | nil =>
          change [(TokR.R50, 0 + m' + 1)] = [(TokR.R50, m' + 1)]
          rw [Nat.zero_add]
      | cons g rest =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R50 =>
              change (TokR.R50, dg + 0 + 1 + m' + 1) :: rest = (TokR.R50, dg + (m' + 1) + 1) :: rest
              exact congrArg (fun x => (TokR.R50, x) :: rest) (by omega)
          | R1 =>
              change (TokR.R50, 0 + m' + 1) :: (TokR.R1, dg) :: rest =
                (TokR.R50, m' + 1) :: (TokR.R1, dg) :: rest
              rw [Nat.zero_add]
          | R10 =>
              change (TokR.R50, 0 + m' + 1) :: (TokR.R10, dg) :: rest =
                (TokR.R50, m' + 1) :: (TokR.R10, dg) :: rest
              rw [Nat.zero_add]

private theorem bumpR2_not_R10 : ∀ (R : List (TokR × ℕ)) (d : ℕ) (rs : List (TokR × ℕ)),
    bumpR2 R ≠ (.R10, d) :: rs
  | [], _, _, h => nomatch h
  | (.R10, _) :: _, _, _, h => nomatch h
  | (.R50, _) :: _, _, _, h => nomatch h
  | (.R1, 1) :: (.R10, e) :: rest2, _, _, h => by
      change pushR50 1 (decR10 e rest2) = _ at h
      cases hdec : decR10 e rest2 with
      | nil => rw [hdec] at h; nomatch h
      | cons g _ => rw [hdec] at h; rcases g with ⟨tg, _⟩; cases tg <;> nomatch h
  | (.R1, 0) :: _, _, _, h => nomatch h
  | (.R1, 1) :: [], _, _, h => nomatch h
  | (.R1, 1) :: (.R1, _) :: _, _, _, h => nomatch h
  | (.R1, 1) :: (.R50, _) :: _, _, _, h => nomatch h
  | (.R1, _ + 2) :: _, _, _, h => nomatch h

private theorem bumpR4_not_R10 : ∀ (R : List (TokR × ℕ)) (d : ℕ) (rs : List (TokR × ℕ)),
    bumpR4 R ≠ (.R10, d) :: rs
  | [], _, _, h => nomatch h
  | (.R10, d) :: rest, _, _, h => by
      change pushR50 1 (decR10 d rest) = _ at h
      cases hdec : decR10 d rest with
      | nil => rw [hdec] at h; nomatch h
      | cons g _ => rw [hdec] at h; rcases g with ⟨tg, _⟩; cases tg <;> nomatch h
  | (.R50, _) :: _, _, _, h => nomatch h
  | (.R1, _) :: _, _, _, h => nomatch h

private theorem pushR50_not_R10 (m : ℕ) {R : List (TokR × ℕ)}
    (h : ∀ d rs, R ≠ (.R10, d) :: rs) : ∀ d rs, pushR50 m R ≠ (.R10, d) :: rs := by
  cases m with
  | zero => exact h
  | succ _ =>
      intro d rs heq
      cases R with
      | nil => nomatch heq
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> nomatch heq

private theorem pushRO2_eq_of_not_R10 {R : List (TokR × ℕ)}
    (h : ∀ d rs, R ≠ (.R10, d) :: rs) :
    pushRO2 R = (.R1, 1) :: (.R10, 0) :: R := by
  cases R with
  | nil => rfl
  | cons g rest =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R10 => exact absurd rfl (h dg rest)
      | R1 => rfl
      | R50 => rfl

private theorem encR_decR10 (d : ℕ) (rs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R10, d) :: rs) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR10 d rs) := by
  cases d with
  | zero => rw [encR_cons_R10, lb_pow_10_one]; rfl
  | succ d' => rw [encR_cons_R10, lb_pow_10_succ, ← encR_cons_R10]; rfl

private theorem encR_decR50 (d : ℕ) (rs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R50, d) :: rs) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        encGuardedHalf specR (decR50 d rs) := by
  cases d with
  | zero => rw [encR_cons_R50, lb_pow_50_one]; rfl
  | succ d' => rw [encR_cons_R50, lb_pow_50_succ, ← encR_cons_R50]; rfl

private theorem encR_pushR10 (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR10 n R) = (([1, 0] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases R with
      | nil => exact encR_cons_R10 n' []
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 =>
              change encGuardedHalf specR ((.R10, d + n' + 1) :: rest) = _
              rw [encR_cons_R10, encR_cons_R10, show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                append_pow_add]
          | R1 => exact encR_cons_R10 n' ((.R1, d) :: rest)
          | R50 => exact encR_cons_R10 n' ((.R50, d) :: rest)

private theorem encR_pushR50 (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR50 n R) =
      (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases R with
      | nil => exact encR_cons_R50 n' []
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R50 =>
              change encGuardedHalf specR ((.R50, d + n' + 1) :: rest) = _
              rw [encR_cons_R50, encR_cons_R50, show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                append_pow_add]
          | R1 => exact encR_cons_R50 n' ((.R1, d) :: rest)
          | R10 => exact encR_cons_R50 n' ((.R10, d) :: rest)

private theorem encR_pushRO2 (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRO2 R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R := by
  change encGuardedHalf specR ((.R1, 1) :: pushR10 1 R) = _
  rw [encR_cons_R1, encR_pushR10]; rfl

private theorem encR_bumpR2 (R : List (TokR × ℕ)) :
    encGuardedHalf specR (bumpR2 R) = (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R := by
  cases R with
  | nil =>
      change (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default =
        (1 : Fin 2) >> (1 : Fin 2) >> default
      rw [cons_zero_default]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R10 => rw [bumpR2, encR_cons_R1]; rfl
      | R50 =>
          change encGuardedHalf specR ((.R1, 5) :: pushR10 1 (decR50 d rest)) = _
          rw [encR_cons_R1, encR_pushR10, encR_decR50]; rfl
      | R1 =>
          match d, rest with
          | 1, (.R10, e) :: rest2 =>
              change encGuardedHalf specR (pushR50 1 (decR10 e rest2)) = _
              rw [encR_pushR50, encR_cons_R1, encR_decR10]; rfl
          | 0, r =>
              change encGuardedHalf specR ((.R1, 2) :: r) =
                (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R1, 0) :: r)
              rw [encR_cons_R1, encR_cons_R1]; rfl
          | 1, [] =>
              change encGuardedHalf specR [(.R1, 3)] =
                (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR [(.R1, 1)]
              rw [encR_cons_R1, encR_cons_R1]; rfl
          | 1, (.R1, d₂) :: r =>
              change encGuardedHalf specR ((.R1, 3) :: (.R1, d₂) :: r) =
                (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R1, 1) :: (.R1, d₂) :: r)
              rw [encR_cons_R1 3 ((.R1, d₂) :: r), encR_cons_R1 1 ((.R1, d₂) :: r)]; rfl
          | 1, (.R50, d₂) :: r =>
              change encGuardedHalf specR ((.R1, 3) :: (.R50, d₂) :: r) =
                (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R1, 1) :: (.R50, d₂) :: r)
              rw [encR_cons_R1, encR_cons_R1]; rfl
          | d' + 2, r =>
              change encGuardedHalf specR ((.R1, d' + 4) :: r) =
                (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R1, d' + 2) :: r)
              rw [encR_cons_R1, encR_cons_R1, show d' + 4 + 1 = 2 + (d' + 3) by omega,
                append_pow_add ([1] : List (Fin 2)) 2 (d' + 3)]; rfl

private theorem encR_bumpR4 (R : List (TokR × ℕ)) :
    encGuardedHalf specR (bumpR4 R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R := by
  cases R with
  | nil =>
      change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default
      rw [cons_zero_default]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R10 =>
          change encGuardedHalf specR (pushR50 1 (decR10 d rest)) = _
          rw [encR_pushR50, encR_decR10]; rfl
      | R50 =>
          change encGuardedHalf specR ((.R1, 7) :: pushR10 1 (decR50 d rest)) = _
          rw [encR_cons_R1, encR_pushR10, encR_decR50]; rfl
      | R1 =>
          change encGuardedHalf specR ((.R1, d + 4) :: rest) = _
          rw [encR_cons_R1, encR_cons_R1, show d + 4 + 1 = 4 + (d + 1) by omega,
            append_pow_add]; rfl

private theorem blR_decR10 (d : ℕ) (rs : List (TokR × ℕ)) :
    guardedStackBitLen specR (decR10 d rs) + 2 = guardedStackBitLen specR ((.R10, d) :: rs) := by
  cases d with
  | zero => change guardedStackBitLen specR rs + 2 = 2 * 1 + guardedStackBitLen specR rs; omega
  | succ d' =>
      change guardedFrameBitLen specR (.R10, d') + guardedStackBitLen specR rs + 2 =
        guardedFrameBitLen specR (.R10, d' + 1) + guardedStackBitLen specR rs
      rw [blR_R10, blR_R10]; omega

private theorem blR_decR50 (d : ℕ) (rs : List (TokR × ℕ)) :
    guardedStackBitLen specR (decR50 d rs) + 6 = guardedStackBitLen specR ((.R50, d) :: rs) := by
  cases d with
  | zero => change guardedStackBitLen specR rs + 6 = 6 * 1 + guardedStackBitLen specR rs; omega
  | succ d' =>
      change guardedFrameBitLen specR (.R50, d') + guardedStackBitLen specR rs + 6 =
        guardedFrameBitLen specR (.R50, d' + 1) + guardedStackBitLen specR rs
      rw [blR_R50, blR_R50]; omega

private theorem blR_pushR10 (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR10 n R) = guardedStackBitLen specR R + 2 * n := by
  cases n with
  | zero => change guardedStackBitLen specR R = guardedStackBitLen specR R + 0; omega
  | succ n' =>
      cases R with
      | nil => change 2 * (1 * n' + 1) + 0 = 0 + 2 * (n' + 1); omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 =>
              change guardedFrameBitLen specR (.R10, d + n' + 1) + guardedStackBitLen specR rest =
                guardedFrameBitLen specR (.R10, d) + guardedStackBitLen specR rest + 2 * (n' + 1)
              rw [blR_R10, blR_R10]; omega
          | R1 =>
              dsimp only [pushR10]; rw [guardedStackBitLen_cons]; have h : guardedFrameBitLen specR (.R10, n') = 2 * (n' + 1) := by simp [guardedFrameBitLen, specR]
              rw [h]; omega
          | R50 =>
              dsimp only [pushR10]; rw [guardedStackBitLen_cons]; have h : guardedFrameBitLen specR (.R10, n') = 2 * (n' + 1) := by simp [guardedFrameBitLen, specR]
              rw [h]; omega

private theorem blR_pushR50 (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR50 n R) = guardedStackBitLen specR R + 6 * n := by
  cases n with
  | zero => change guardedStackBitLen specR R = guardedStackBitLen specR R + 0; omega
  | succ n' =>
      cases R with
      | nil => change 6 * (1 * n' + 1) + 0 = 0 + 6 * (n' + 1); omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R50 =>
              change guardedFrameBitLen specR (.R50, d + n' + 1) + guardedStackBitLen specR rest =
                guardedFrameBitLen specR (.R50, d) + guardedStackBitLen specR rest + 6 * (n' + 1)
              rw [blR_R50, blR_R50]; omega
          | R1 =>
              dsimp only [pushR50]; rw [guardedStackBitLen_cons]; have h : guardedFrameBitLen specR (.R50, n') = 6 * (n' + 1) := by simp [guardedFrameBitLen, specR]
              rw [h]; omega
          | R10 =>
              dsimp only [pushR50]; rw [guardedStackBitLen_cons]; have h : guardedFrameBitLen specR (.R50, n') = 6 * (n' + 1) := by simp [guardedFrameBitLen, specR]
              rw [h]; omega

private theorem blR_pushRO2 (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushRO2 R) = guardedStackBitLen specR R + 4 := by
  change guardedFrameBitLen specR (.R1, 1) + guardedStackBitLen specR (pushR10 1 R) = _
  rw [blR_R1, blR_pushR10]; omega

private theorem blR_bumpR2 (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (bumpR2 R) =
      match R with | [] => 3 | _ :: _ => guardedStackBitLen specR R + 2 := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R10 =>
          change 2 + (guardedFrameBitLen specR (.R10, d) + guardedStackBitLen specR rest) =
            guardedFrameBitLen specR (.R10, d) + guardedStackBitLen specR rest + 2
          omega
      | R50 =>
          change 6 + guardedStackBitLen specR (pushR10 1 (decR50 d rest)) =
            guardedStackBitLen specR ((.R50, d) :: rest) + 2
          rw [blR_pushR10]
          have hd := blR_decR50 d rest
          omega
      | R1 =>
          match d, rest with
          | 1, (.R10, e) :: rest2 =>
              change guardedStackBitLen specR (pushR50 1 (decR10 e rest2)) =
                guardedFrameBitLen specR (.R1, 1) + guardedStackBitLen specR ((.R10, e) :: rest2) + 2
              rw [blR_pushR50, blR_R1]
              have hd := blR_decR10 e rest2
              omega
          | 0, rest =>
              simp only [bumpR2, guardedStackBitLen_cons, blR_R1]; omega
          | 1, [] => rfl
          | 1, (.R1, d₂) :: rest2 =>
              simp only [bumpR2, guardedStackBitLen_cons, blR_R1]; omega
          | 1, (.R50, d₂) :: rest2 =>
              simp only [bumpR2, guardedStackBitLen_cons, blR_R1]; omega
          | d' + 2, rest =>
              simp only [bumpR2, guardedStackBitLen_cons, blR_R1]; omega

private theorem blR_bumpR4 (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (bumpR4 R) =
      match R with | [] => 5 | _ :: _ => guardedStackBitLen specR R + 4 := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R10 =>
          change guardedStackBitLen specR (pushR50 1 (decR10 d rest)) =
            guardedStackBitLen specR ((.R10, d) :: rest) + 4
          rw [blR_pushR50]
          have hd := blR_decR10 d rest
          omega
      | R50 =>
          change 8 + guardedStackBitLen specR (pushR10 1 (decR50 d rest)) =
            guardedStackBitLen specR ((.R50, d) :: rest) + 4
          rw [blR_pushR10]
          have hd := blR_decR50 d rest
          omega
      | R1 =>
          simp only [bumpR4, guardedStackBitLen_cons, blR_R1]; omega

private theorem blR_bumpR2_ge (R : List (TokR × ℕ)) :
    guardedStackBitLen specR R + 2 ≤ guardedStackBitLen specR (bumpR2 R) := by
  rw [blR_bumpR2]
  cases R with
  | nil => change 0 + 2 ≤ 3; omega
  | cons x xs =>
      change guardedStackBitLen specR (x :: xs) + 2 ≤ guardedStackBitLen specR (x :: xs) + 2
      exact Nat.le_refl _

private theorem blR_bumpR4_ge (R : List (TokR × ℕ)) :
    guardedStackBitLen specR R + 4 ≤ guardedStackBitLen specR (bumpR4 R) := by
  rw [blR_bumpR4]
  cases R with
  | nil => change 0 + 4 ≤ 5; omega
  | cons x xs =>
      change guardedStackBitLen specR (x :: xs) + 4 ≤ guardedStackBitLen specR (x :: xs) + 4
      exact Nat.le_refl _

-- Generic `HalfUpdate` constructors

private theorem hu_id {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseA {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    HalfUpdate spec (u ++ rest) (v ++ rest)
      (guardedStackBitLen spec u) (guardedStackBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_prepend {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (w : List (Tok × ℕ)) (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec (w ++ xs) xs' (guardedStackBitLen spec w + rd) wr p := by
  rcases h with ⟨u, v, rest, rfl, rfl, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, hrd, hwr, hp⟩
  · refine Or.inl ⟨w ++ u, v, rest, (List.append_assoc w u rest).symm, rfl, ?_, hwr, hp⟩
    rw [bl_append, hrd]
  · refine Or.inr ⟨w ++ u, v, t, d, d', rest, (List.append_assoc w u ((t, d) :: rest)).symm, rfl, hs, ?_, hwr, hp⟩
    rw [bl_append, hrd, Nat.add_assoc]

private theorem hu_prepend_out {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (w : List (Tok × ℕ)) (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec xs (w ++ xs') rd (guardedStackBitLen spec w + wr) p := by
  rcases h with ⟨u, v, rest, rfl, rfl, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, hrd, hwr, hp⟩
  · refine Or.inl ⟨u, w ++ v, rest, rfl, (List.append_assoc w v rest).symm, hrd, ?_, hp⟩
    rw [bl_append, hwr]
  · refine Or.inr ⟨u, w ++ v, t, d, d', rest, rfl, (List.append_assoc w v ((t, d') :: rest)).symm, hs, hrd, ?_, hp⟩
    rw [bl_append, hwr, Nat.add_assoc]

private theorem hu_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushL1 n L) 0 n false := by
  cases n with
  | zero => exact hu_id specL L
  | succ n' =>
      cases L with
      | nil => exact Or.inl ⟨[], [(.L1, n')], [], rfl, rfl, rfl, by change n' + 1 = 1 * (1 * n' + 1) + 0; omega, rfl⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              refine Or.inr ⟨[], [], .L1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · change 0 = 0 + (d - (d + n' + 1)) * 1 * 1; omega
              · change n' + 1 = 0 + (d + n' + 1 - d) * 1 * 1; omega
              · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm
          | L0 => exact Or.inl ⟨[], [(.L1, n')], (.L0, d) :: rest, rfl, rfl, rfl, by change n' + 1 = 1 * (1 * n' + 1) + 0; omega, rfl⟩
          | L011 => exact Or.inl ⟨[], [(.L1, n')], (.L011, d) :: rest, rfl, rfl, rfl, by change n' + 1 = 1 * (1 * n' + 1) + 0; omega, rfl⟩

private theorem hu_pushL011 (n : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushL011 n L) 0 (3 * n) false := by
  cases n with
  | zero => exact hu_id specL L
  | succ n' =>
      cases L with
      | nil => exact Or.inl ⟨[], [(.L011, n')], [], rfl, rfl, rfl, by change 3 * (n' + 1) = 3 * (1 * n' + 1) + 0; omega, rfl⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L011 =>
              refine Or.inr ⟨[], [], .L011, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · change 0 = 0 + (d - (d + n' + 1)) * 1 * 3; omega
              · change 3 * (n' + 1) = 0 + (d + n' + 1 - d) * 1 * 3; omega
              · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm
          | L0 => exact Or.inl ⟨[], [(.L011, n')], (.L0, d) :: rest, rfl, rfl, rfl, by change 3 * (n' + 1) = 3 * (1 * n' + 1) + 0; omega, rfl⟩
          | L1 => exact Or.inl ⟨[], [(.L011, n')], (.L1, d) :: rest, rfl, rfl, rfl, by change 3 * (n' + 1) = 3 * (1 * n' + 1) + 0; omega, rfl⟩

private theorem hu_pushBit0 (L : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL L (pushBit0 L) rd wr p ∧ rd ≤ 2 ∧ wr ≤ 3 ∧
      (p = true → L ≠ []) := by
  cases L with
  | nil => exact ⟨0, 0, false, hu_id specL [], by omega, by omega, fun h => absurd h (by decide)⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨0, 1, false, Or.inr ⟨[], [], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun h => absurd h (by decide)⟩
          · change 0 = 0 + (d - (d + 1)) * 1 * 1; omega
          · change 1 = 0 + (d + 1 - d) * 1 * 1; omega
          · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm
      | L011 =>
          exact ⟨0, 1, false, hu_caseA specL [] [(.L0, 0)] ((.L011, d) :: rest),
            by omega, by omega, fun h => absurd h (by decide)⟩
      | L1 =>
          match d with
          | 0 => exact ⟨0, 1, false, hu_caseA specL [] [(.L0, 0)] ((.L1, 0) :: rest),
              by omega, by omega, fun h => absurd h (by decide)⟩
          | 1 =>
              have h := hu_prepend specL [(.L1, 1)] (hu_pushL011 1 rest)
              exact ⟨2, 3, false, h, by omega, by omega, fun hh => absurd hh (by decide)⟩
          | d' + 2 =>
              refine ⟨2, 3, decide (d' < d' + 2 ∧ 2 ≤ d' + 2),
                Or.inr ⟨[], [(.L011, 0)], .L1, d' + 2, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, fun _ => List.cons_ne_nil _ _⟩
              · change 2 = 0 + (d' + 2 - d') * 1 * 1; omega
              · change 3 = 3 + 0 + (d' - (d' + 2)) * 1 * 1; omega

private theorem hu_push01 (L : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL L (push01 L) rd wr p ∧ rd ≤ 1 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (push01 L)) := by
  cases L with
  | nil =>
      exact ⟨0, 2, false, hu_caseA specL [] [(.L0, 0), (.L1, 0)] [],
        by omega, by omega, fun h => absurd h (by decide)⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          exact ⟨0, 2, false, hu_caseA specL [] [(.L0, 0), (.L1, 0)] ((.L0, d) :: rest),
            by omega, by omega, fun h => absurd h (by decide)⟩
      | L011 =>
          exact ⟨0, 2, false, hu_caseA specL [] [(.L0, 0), (.L1, 0)] ((.L011, d) :: rest),
            by omega, by omega, fun h => absurd h (by decide)⟩
      | L1 =>
          cases d with
          | zero =>
              have h := hu_prepend specL [(.L1, 0)] (hu_pushL011 1 rest)
              exact ⟨1, 3, false, h, by omega, by omega, fun hh => absurd hh (by decide)⟩
          | succ d' =>
              refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.L011, 0)], .L1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · change 1 = 0 + (d' + 1 - d') * 1 * 1; omega
              · change 3 = 3 + 0 + (d' - (d' + 1)) * 1 * 1; omega
              · intro _
                rw [blL_push01]; omega

private theorem hu_push01Rep (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL L (push01Rep n L) rd wr p ∧ rd ≤ 1 ∧ wr ≤ 2 * n + 1 ∧
      (p = true → guardedStackBitLen specL L < guardedStackBitLen specL (push01Rep n L)) := by
  cases n with
  | zero => exact ⟨0, 0, false, hu_id specL L, by omega, by omega, fun h => absurd h (by decide)⟩
  | succ k =>
      rcases hu_push01 L with ⟨rd, wr, p, hu, hrd, hwr, hp⟩
      refine ⟨rd, 2 * k + wr, p, ?_, hrd, by omega, ?_⟩
      · have h2 := hu_prepend_out specL (rep01List k) hu
        rw [blL_rep01List] at h2
        exact h2
      · intro _; rw [blL_push01Rep]; omega

private theorem hu_pushR10 (n : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushR10 n R) 0 (2 * n) false := by
  cases n with
  | zero => exact hu_id specR R
  | succ n' =>
      cases R with
      | nil => exact Or.inl ⟨[], [(.R10, n')], [], rfl, rfl, rfl, by change 2 * (n' + 1) = 2 * (1 * n' + 1) + 0; omega, rfl⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 =>
              refine Or.inr ⟨[], [], .R10, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · change 0 = 0 + (d - (d + n' + 1)) * 1 * 2; omega
              · change 2 * (n' + 1) = 0 + (d + n' + 1 - d) * 1 * 2; omega
              · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm
          | R1 => exact Or.inl ⟨[], [(.R10, n')], (.R1, d) :: rest, rfl, rfl, rfl, by change 2 * (n' + 1) = 2 * (1 * n' + 1) + 0; omega, rfl⟩
          | R50 => exact Or.inl ⟨[], [(.R10, n')], (.R50, d) :: rest, rfl, rfl, rfl, by change 2 * (n' + 1) = 2 * (1 * n' + 1) + 0; omega, rfl⟩

private theorem hu_pushR50 (n : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushR50 n R) 0 (6 * n) false := by
  cases n with
  | zero => exact hu_id specR R
  | succ n' =>
      cases R with
      | nil => exact Or.inl ⟨[], [(.R50, n')], [], rfl, rfl, rfl, by change 6 * (n' + 1) = 6 * (1 * n' + 1) + 0; omega, rfl⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R50 =>
              refine Or.inr ⟨[], [], .R50, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · change 0 = 0 + (d - (d + n' + 1)) * 1 * 6; omega
              · change 6 * (n' + 1) = 0 + (d + n' + 1 - d) * 1 * 6; omega
              · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm
          | R1 => exact Or.inl ⟨[], [(.R50, n')], (.R1, d) :: rest, rfl, rfl, rfl, by change 6 * (n' + 1) = 6 * (1 * n' + 1) + 0; omega, rfl⟩
          | R10 => exact Or.inl ⟨[], [(.R50, n')], (.R10, d) :: rest, rfl, rfl, rfl, by change 6 * (n' + 1) = 6 * (1 * n' + 1) + 0; omega, rfl⟩

private theorem hu_pushRO2 (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushRO2 R) 0 4 false :=
  hu_prepend_out specR [(.R1, 1)] (hu_pushR10 1 R)

private theorem hu_pushR50_bumpR2 (m : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (pushR50 m (bumpR2 R)) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 6 * m + 8 := by
  cases R with
  | nil =>
      refine ⟨0, guardedStackBitLen specR (pushR50 m [(.R1, 0), (.R10, 0)]), false,
        Or.inl ⟨[], pushR50 m [(.R1, 0), (.R10, 0)], [], rfl, (List.append_nil _).symm, rfl, rfl, rfl⟩,
        by omega, ?_⟩
      rw [blR_pushR50]; change 3 + 6 * m ≤ 6 * m + 8; omega
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R10 =>
          cases m with
          | zero => exact ⟨0, 2, false, hu_caseA specR [] [(.R1, 1)] ((.R10, d) :: rest), by omega, by omega⟩
          | succ m' =>
              refine ⟨0, _, false, hu_caseA specR [] [(.R50, m'), (.R1, 1)] ((.R10, d) :: rest),
                by omega, ?_⟩
              change 6 * (1 * m' + 1) + (2 + 0) ≤ 6 * (m' + 1) + 8; omega
      | R50 =>
          cases d with
          | zero =>
              have h1 := hu_prepend_out specR [(.R1, 5)] (hu_pushR10 1 rest)
              have h2 := hu_prepend specR [(.R50, 0)] h1
              cases m with
              | zero => exact ⟨6, 8, false, h2, by omega, by omega⟩
              | succ m' =>
                  refine ⟨6, _, false, hu_prepend_out specR [(.R50, m')] h2, by omega, ?_⟩
                  change 6 * (1 * m' + 1) + 0 + (6 + 2) ≤ 6 * (m' + 1) + 8; omega
          | succ d' =>
              cases m with
              | zero =>
                  refine ⟨6, 8, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                    Or.inr ⟨[], [(.R1, 5), (.R10, 0)], .R50, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                    by omega, by omega⟩
                  · change 6 = 0 + (d' + 1 - d') * 1 * 6; omega
                  · change 8 = 6 + (2 + 0) + (d' - (d' + 1)) * 1 * 6; omega
              | succ m' =>
                  refine ⟨6, 6 * (m' + 1) + 8, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                    Or.inr ⟨[], [(.R50, m'), (.R1, 5), (.R10, 0)], .R50, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                    by omega, by omega⟩
                  · change 6 = 0 + (d' + 1 - d') * 1 * 6; omega
                  · change 6 * (m' + 1) + 8 = 6 * (1 * m' + 1) + (6 + (2 + 0)) + (d' - (d' + 1)) * 1 * 6; omega
      | R1 =>
          match d, rest with
          | 1, (.R10, e) :: rest2 =>
              cases e with
              | zero =>
                  have h := hu_prepend specR [(.R1, 1), (.R10, 0)] (hu_pushR50 (m + 1) rest2)
                  refine ⟨4, 6 * (m + 1), false, ?_, by omega, by omega⟩
                  change HalfUpdate specR ((.R1, 1) :: (.R10, 0) :: rest2)
                    (pushR50 m (pushR50 1 rest2)) _ _ _
                  rw [pushR50_add_one]; exact h
              | succ e' =>
                  refine ⟨4, 6 * (m + 1), decide (e' < e' + 1 ∧ 2 ≤ e' + 1),
                    Or.inr ⟨[(.R1, 1)], [(.R50, m)], .R10, e' + 1, e', rest2, rfl, ?_, by decide, ?_, ?_, rfl⟩,
                    by omega, by omega⟩
                  · cases m with
                    | zero => rfl
                    | succ m' =>
                        change (.R50, 0 + m' + 1) :: (.R10, e') :: rest2 = (.R50, m' + 1) :: (.R10, e') :: rest2
                        rw [Nat.zero_add]
                  · change 4 = 2 + 0 + (e' + 1 - e') * 1 * 2; omega
                  · change 6 * (m + 1) = 6 * (1 * m + 1) + 0 + (e' - (e' + 1)) * 1 * 2; omega
          | 0, rest =>
              cases m with
              | zero =>
                  refine ⟨0, 2, false, Or.inr ⟨[], [], .R1, 0, 2, rest, rfl, rfl, by decide, ?_, ?_, rfl⟩, by omega, by omega⟩
                  · change 0 = 0 + (0 - 2) * 1 * 1; omega
                  · change 2 = 0 + (2 - 0) * 1 * 1; omega
              | succ m' =>
                  refine ⟨0, 6 * (m' + 1) + 2, false,
                    Or.inr ⟨[], [(.R50, m')], .R1, 0, 2, rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                    by omega, by omega⟩
                  · change 0 = 0 + (0 - 2) * 1 * 1; omega
                  · change 6 * (m' + 1) + 2 = 6 * (1 * m' + 1) + 0 + (2 - 0) * 1 * 1; omega
          | 1, [] =>
              refine ⟨0, 6 * m + 2, false, ?_, by omega, by omega⟩
              cases m with
              | zero => exact Or.inr ⟨[], [], .R1, 1, 3, [], rfl, rfl, by decide, rfl, rfl, rfl⟩
              | succ m' =>
                  refine Or.inr ⟨[], [(.R50, m')], .R1, 1, 3, [], rfl, rfl, by decide, rfl, ?_, rfl⟩
                  change 6 * (m' + 1) + 2 = 6 * (1 * m' + 1) + 0 + (3 - 1) * 1 * 1; omega
          | 1, (.R1, d₂) :: rest2 =>
              cases m with
              | zero =>
                  exact ⟨0, 2, false, Or.inr ⟨[], [], .R1, 1, 3, (.R1, d₂) :: rest2, rfl, rfl, by decide, rfl, rfl, rfl⟩, by omega, by omega⟩
              | succ m' =>
                  refine ⟨0, 6 * (m' + 1) + 2, false,
                    Or.inr ⟨[], [(.R50, m')], .R1, 1, 3, (.R1, d₂) :: rest2, rfl, rfl, by decide, rfl, ?_, rfl⟩,
                    by omega, by omega⟩
                  change 6 * (m' + 1) + 2 = 6 * (1 * m' + 1) + 0 + (3 - 1) * 1 * 1; omega
          | 1, (.R50, d₂) :: rest2 =>
              cases m with
              | zero =>
                  exact ⟨0, 2, false, Or.inr ⟨[], [], .R1, 1, 3, (.R50, d₂) :: rest2, rfl, rfl, by decide, rfl, rfl, rfl⟩, by omega, by omega⟩
              | succ m' =>
                  refine ⟨0, 6 * (m' + 1) + 2, false,
                    Or.inr ⟨[], [(.R50, m')], .R1, 1, 3, (.R50, d₂) :: rest2, rfl, rfl, by decide, rfl, ?_, rfl⟩,
                    by omega, by omega⟩
                  change 6 * (m' + 1) + 2 = 6 * (1 * m' + 1) + 0 + (3 - 1) * 1 * 1; omega
          | d' + 2, rest =>
              cases m with
              | zero =>
                  refine ⟨0, 2, false, Or.inr ⟨[], [], .R1, d' + 2, d' + 4, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega⟩
                  · change 0 = 0 + (d' + 2 - (d' + 4)) * 1 * 1; omega
                  · change 2 = 0 + (d' + 4 - (d' + 2)) * 1 * 1; omega
                  · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm
              | succ m' =>
                  refine ⟨0, 6 * (m' + 1) + 2, false,
                    Or.inr ⟨[], [(.R50, m')], .R1, d' + 2, d' + 4, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                    by omega, by omega⟩
                  · change 0 = 0 + (d' + 2 - (d' + 4)) * 1 * 1; omega
                  · change 6 * (m' + 1) + 2 = 6 * (1 * m' + 1) + 0 + (d' + 4 - (d' + 2)) * 1 * 1; omega
                  · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm

private theorem hu_pushR50_bumpR4 (m : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (pushR50 m (bumpR4 R)) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 6 * m + 10 := by
  cases R with
  | nil =>
      refine ⟨0, guardedStackBitLen specR (pushR50 m [(.R1, 2), (.R10, 0)]), false,
        Or.inl ⟨[], pushR50 m [(.R1, 2), (.R10, 0)], [], rfl, (List.append_nil _).symm, rfl, rfl, rfl⟩,
        by omega, ?_⟩
      rw [blR_pushR50]; change 5 + 6 * m ≤ 6 * m + 10; omega
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R10 =>
          cases d with
          | zero =>
              have h := hu_prepend specR [(.R10, 0)] (hu_pushR50 (m + 1) rest)
              refine ⟨2, 6 * (m + 1), false, ?_, by omega, by omega⟩
              change HalfUpdate specR ((.R10, 0) :: rest) (pushR50 m (pushR50 1 rest)) _ _ _
              rw [pushR50_add_one]; exact h
          | succ d' =>
              refine ⟨2, 6 * (m + 1), decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.R50, m)], .R10, d' + 1, d', rest, rfl, ?_, by decide, ?_, ?_, rfl⟩,
                by omega, by omega⟩
              · cases m with
                | zero => rfl
                | succ m' =>
                    change (.R50, 0 + m' + 1) :: (.R10, d') :: rest = (.R50, m' + 1) :: (.R10, d') :: rest
                    rw [Nat.zero_add]
              · change 2 = 0 + (d' + 1 - d') * 1 * 2; omega
              · change 6 * (m + 1) = 6 * (1 * m + 1) + 0 + (d' - (d' + 1)) * 1 * 2; omega
      | R50 =>
          cases d with
          | zero =>
              have h1 := hu_prepend_out specR [(.R1, 7)] (hu_pushR10 1 rest)
              have h2 := hu_prepend specR [(.R50, 0)] h1
              cases m with
              | zero => exact ⟨6, 10, false, h2, by omega, by omega⟩
              | succ m' =>
                  refine ⟨6, _, false, hu_prepend_out specR [(.R50, m')] h2, by omega, ?_⟩
                  change 6 * (1 * m' + 1) + 0 + (8 + 2) ≤ 6 * (m' + 1) + 10; omega
          | succ d' =>
              cases m with
              | zero =>
                  refine ⟨6, 10, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                    Or.inr ⟨[], [(.R1, 7), (.R10, 0)], .R50, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                    by omega, by omega⟩
                  · change 6 = 0 + (d' + 1 - d') * 1 * 6; omega
                  · change 10 = 8 + (2 + 0) + (d' - (d' + 1)) * 1 * 6; omega
              | succ m' =>
                  refine ⟨6, 6 * (m' + 1) + 10, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                    Or.inr ⟨[], [(.R50, m'), (.R1, 7), (.R10, 0)], .R50, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                    by omega, by omega⟩
                  · change 6 = 0 + (d' + 1 - d') * 1 * 6; omega
                  · change 6 * (m' + 1) + 10 = 6 * (1 * m' + 1) + (8 + (2 + 0)) + (d' - (d' + 1)) * 1 * 6; omega
      | R1 =>
          cases m with
          | zero =>
              refine ⟨0, 4, false, Or.inr ⟨[], [], .R1, d, d + 4, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega⟩
              · change 0 = 0 + (d - (d + 4)) * 1 * 1; omega
              · change 4 = 0 + (d + 4 - d) * 1 * 1; omega
              · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm
          | succ m' =>
              refine ⟨0, 6 * (m' + 1) + 4, false,
                Or.inr ⟨[], [(.R50, m')], .R1, d, d + 4, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega⟩
              · change 0 = 0 + (d - (d + 4)) * 1 * 1; omega
              · change 6 * (m' + 1) + 4 = 6 * (1 * m' + 1) + 0 + (d + 4 - d) * 1 * 1; omega
              · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm

private theorem hu_bumpR2 (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (bumpR2 R) rd wr p ∧ rd ≤ 6 ∧ wr ≤ 8 :=
  hu_pushR50_bumpR2 0 R

-- ============================================================================
-- Section 8: Raw-TM Micro-Steps & Live Inductive Sweeps (`target_tm`)
-- ============================================================================

private theorem mstep_0 (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c := rfl

private theorem mstep_succ (c : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm c (n + 1) = (multiStep target_tm c n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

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

private theorem raw_A0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨0, L, R⟩⟩ =
      some ⟨some 1, ⟨R.head, (1 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_A1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ =
      some ⟨some 3, ⟨R.head, (1 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ =
      some ⟨some 2, ⟨R.head, (1 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_B1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, L, R⟩⟩ =
      some ⟨some 3, ⟨L.head, L.tail, (1 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ =
      some ⟨some 0, ⟨L.head, L.tail, (0 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ =
      some ⟨some 0, ⟨R.head, (1 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ =
      some ⟨some 4, ⟨L.head, L.tail, (1 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ =
      some ⟨some 2, ⟨R.head, (0 : Fin 2) >> L, R.tail⟩⟩ := rfl
private theorem raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ =
      some ⟨some 5, ⟨L.head, L.tail, (1 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ =
      some ⟨some 0, ⟨L.head, L.tail, (0 : Fin 2) >> R⟩⟩ := rfl
private theorem raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ =
      some ⟨some 1, ⟨L.head, L.tail, (0 : Fin 2) >> R⟩⟩ := rfl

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

private theorem step_headR0 {q : Fin 6} {L : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨0, L, default⟩⟩ = some c') :
    step target_tm (L {{q}}> default) = some c' := by
  rw [head_default, tail_default]; exact h

private theorem step_headL {q : Fin 6} {a : Fin 2} {L R : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, L, R⟩⟩ = some c') :
    step target_tm ((a >> L) <{{q}} R) = some c' := by
  rw [headLeft_cons]; exact h

private theorem step_C_0 (L : ListBlank (Fin 2)) :
    step target_tm (L {{2}}> default) = some (L <{{0}} default) := by
  have h := step_headR0 (raw_C0 L default)
  rw [cons_zero_default] at h
  exact h

private theorem step_C_111 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 3 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) :=
  mstep_cons (step_headR (raw_C1 L ((1 : Fin 2) >> (1 : Fin 2) >> R)))
    (mstep_cons (step_headR (raw_A1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)))
      (mstep_cons (step_headR (raw_D1 ((1 : Fin 2) >> (1 : Fin 2) >> L) R))
        (mstep_0 _)))

theorem sweep_C_111 (q : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((([1, 1, 1] : List (Fin 2)) ^ q) +> R)) (3 * q) =
      some (((([0, 1, 1] : List (Fin 2)) ^ q) +> L) {{2}}> R) := by
  induction q generalizing L with
  | zero => rfl
  | succ k ih =>
      rw [show 3 * (k + 1) = 3 + 3 * k by omega, lb_pow_111_succ]
      have ha := step_C_111 L ((([1, 1, 1] : List (Fin 2)) ^ k) +> R)
      have hb := ih ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
      have hc := mstep_add ha hb
      have hcomm : (([0, 1, 1] : List (Fin 2)) ^ k) +>
          ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) =
          (([0, 1, 1] : List (Fin 2)) ^ (k + 1)) +> L := by
        rw [list_pow_add ([0, 1, 1] : List (Fin 2)) k 1, append_assoc_lb, list_pow_one]; rfl
      rw [hcomm] at hc
      exact hc

private theorem step_C_10_nil (L : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> default)) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> default) := by
  rw [cons_zero_default]
  exact mstep_cons (step_headR (raw_C1 L default))
    (mstep_cons (step_headR0 (raw_A0 ((1 : Fin 2) >> L) default))
      (mstep_cons (step_headR0 (raw_B0 ((1 : Fin 2) >> (1 : Fin 2) >> L) default))
        (mstep_0 _)))

private theorem step_C_101 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 4 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> R)) :=
  mstep_cons (step_headR (raw_C1 L ((0 : Fin 2) >> (1 : Fin 2) >> R)))
    (mstep_cons (step_headR (raw_A0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)))
      (mstep_cons (step_headR (raw_B1 ((1 : Fin 2) >> (1 : Fin 2) >> L) R))
        (mstep_cons (step_headL (raw_D1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)))
          (mstep_0 _))))

theorem sweep_C_10 (k : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> R))) (4 * k) =
      some (((([0, 1] : List (Fin 2)) ^ k) +> L) {{2}}> ((1 : Fin 2) >> R)) := by
  induction k generalizing L with
  | zero => rfl
  | succ m ih =>
      rw [show 4 * (m + 1) = 4 + 4 * m by omega, lb_pow_10_succ]
      have hhd : ∃ t, (([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> R) = (1 : Fin 2) >> t := by
        cases m with
        | zero => exact ⟨R, rfl⟩
        | succ _ => exact ⟨_, rfl⟩
      rcases hhd with ⟨t, ht⟩
      have ha : multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >>
          ((([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> R)))) 4 =
          some (((0 : Fin 2) >> (1 : Fin 2) >> L) {{2}}>
            ((([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> R))) := by
        rw [ht]; exact step_C_101 L t
      have hb := ih ((0 : Fin 2) >> (1 : Fin 2) >> L)
      have hc := mstep_add ha hb
      have hcomm : (([0, 1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> (1 : Fin 2) >> L) =
          (([0, 1] : List (Fin 2)) ^ (m + 1)) +> L := by
        rw [list_pow_add ([0, 1] : List (Fin 2)) m 1, append_assoc_lb, list_pow_one]; rfl
      rw [hcomm] at hc
      exact hc

private theorem step_C_110 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 4 =
      some (((1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
  mstep_cons (step_headR (raw_C1 L ((1 : Fin 2) >> (0 : Fin 2) >> R)))
    (mstep_cons (step_headR (raw_A1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)))
      (mstep_cons (step_headR (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> L) R))
        (mstep_cons (step_headL (raw_E1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)))
          (mstep_0 _))))

private theorem step_C_1110 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (L {{2}}>
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 6 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) :=
  mstep_add (step_C_111 L ((0 : Fin 2) >> R))
    (mstep_cons (step_headR (raw_C0 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R))
      (mstep_cons (step_headL (raw_A0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)))
        (mstep_cons (step_headR (raw_B0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R))
          (mstep_0 _))))

private theorem step_A_0 (L : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> L) <{{0}} default) 2 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> default) :=
  mstep_cons (step_headL (raw_A0 L default))
    (mstep_cons (step_headR0 (raw_B0 ((1 : Fin 2) >> L) default))
      (mstep_0 _))

private theorem step_A_1 (L : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> L) <{{0}} default) 3 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> default)) :=
  mstep_cons (step_headL (raw_A1 L default))
    (mstep_cons (step_headR0 (raw_D0 ((1 : Fin 2) >> L) default))
      (mstep_cons (step_headL (raw_E1 L ((1 : Fin 2) >> default)))
        (mstep_0 _)))

private theorem step_F_00 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{2}}> R) :=
  mstep_cons (step_headL (raw_F0 ((0 : Fin 2) >> L) R))
    (mstep_cons (step_headL (raw_A0 L ((0 : Fin 2) >> R)))
      (mstep_cons (step_headR (raw_B0 ((1 : Fin 2) >> L) R))
        (mstep_0 _)))

private theorem step_F_01 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 4 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
  mstep_cons (step_headL (raw_F0 ((1 : Fin 2) >> L) R))
    (mstep_cons (step_headL (raw_A1 L ((0 : Fin 2) >> R)))
      (mstep_cons (step_headR (raw_D0 ((1 : Fin 2) >> L) R))
        (mstep_cons (step_headL (raw_E1 L ((1 : Fin 2) >> R)))
          (mstep_0 _))))

private theorem step_F_10 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 6 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
  mstep_cons (step_headL (raw_F1 ((0 : Fin 2) >> L) R))
    (mstep_cons (step_headL (raw_B0 L ((0 : Fin 2) >> R)))
      (mstep_cons (step_headR (raw_C0 ((1 : Fin 2) >> L) R))
        (mstep_cons (step_headL (raw_A1 L ((0 : Fin 2) >> R)))
          (mstep_cons (step_headR (raw_D0 ((1 : Fin 2) >> L) R))
            (mstep_cons (step_headL (raw_E1 L ((1 : Fin 2) >> R)))
              (mstep_0 _))))))

private theorem step_F_1101 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 4 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) :=
  mstep_cons (step_headL (raw_F1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) R))
    (mstep_cons (step_headL (raw_B1 ((0 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)))
      (mstep_cons (step_headL (raw_D0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)))
        (mstep_cons (step_headL (raw_E1 L ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)))
          (mstep_0 _))))

private theorem step_F_111 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 3 =
      some (((0 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
  mstep_cons (step_headL (raw_F1 ((1 : Fin 2) >> (1 : Fin 2) >> L) R))
    (mstep_cons (step_headL (raw_B1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)))
      (mstep_cons (step_headL (raw_D1 L ((1 : Fin 2) >> (0 : Fin 2) >> R)))
        (mstep_0 _)))

private theorem halt_F_1100 (L R : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 3 = some cfg_h ∧
      (step target_tm cfg_h).isNone = true := by
  refine ⟨⟨some 4, ⟨0, L, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R⟩⟩, ?_, rfl⟩
  have s3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some ⟨some 4, ⟨0, L, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R⟩⟩ := by
    have h := step_headL (raw_D0 ((0 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R))
    rw [headLeft_cons 4 0 L ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)] at h
    exact h
  exact mstep_cons (step_headL (raw_F1 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) R))
    (mstep_cons (step_headL (raw_B1 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> R)))
      (mstep_cons s3 (mstep_0 _)))

private theorem step_F_11_011011 (L R : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 10 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}}
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) :=
  mstep_add (step_F_1101 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R)
    (step_F_10 ((1 : Fin 2) >> (1 : Fin 2) >> L)
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R))

theorem sweep_F_11_pairs (m : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ m) +> L)) <{{5}} R) (10 * m) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}}
        ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ m) +> R)) := by
  induction m generalizing R with
  | zero => rfl
  | succ k ih =>
      rw [show 10 * (k + 1) = 10 + 10 * k by omega, lb_pow_011011_succ]
      have ha := step_F_11_011011 ((([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> L) R
      have hb := ih ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
      have hc := mstep_add ha hb
      have hcomm : (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ k) +>
          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R) =
          (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (k + 1)) +> R := by
        rw [list_pow_add ([1, 1, 1, 1, 1, 0] : List (Fin 2)) k 1, append_assoc_lb, list_pow_one]; rfl
      rw [hcomm] at hc
      exact hc

/-- Single 32-step paired `R50` bounce-and-sweep (`[1, 1, 1, 1, 1, 0]^2`):
    consumes `12` right-tape bits while replacing `[1]` on `L` with the 13-bit
    prefix `[1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0]`. -/
private theorem step_C_R50_pair (L R : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> L) {{2}}>
        (([1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0] : List (Fin 2)) +> R)) 32 =
      some ((([1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0] : List (Fin 2)) +> L) {{2}}> R) := by
  have h1 := step_C_111 ((1 : Fin 2) >> L)
    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  have h2 := step_C_110 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  have h3 := step_F_10 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  have h4 := step_F_111 L
    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  have h5 := step_C_101 ((0 : Fin 2) >> L)
    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  have h6 := step_C_111 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L)
    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  have h7 := step_C_111 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L)
    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
  have h8 := step_C_1110
    ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) R
  exact mstep_add (mstep_add (mstep_add (mstep_add (mstep_add (mstep_add (mstep_add h1 h2) h3) h4) h5) h6) h7) h8

theorem sweep_C_R50_pairs (k : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> L) {{2}}>
        ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (2 * (k + 1))) +> R)) (32 * (k + 1)) =
      some ((([1, 1, 1, 1] : List (Fin 2)) +>
        ((([0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +>
          (([0, 1, 1, 0, 1, 1, 0, 1, 0] : List (Fin 2)) +> L))) {{2}}> R) := by
  induction k generalizing R with
  | zero => exact step_C_R50_pair L R
  | succ k' ih =>
      rw [show 32 * (k' + 1 + 1) = 32 * (k' + 1) + 32 by omega,
        show 2 * (k' + 1 + 1) = 2 * (k' + 1) + 2 by omega,
        append_pow_add [1, 1, 1, 1, 1, 0] (2 * (k' + 1)) 2]
      have ha := ih ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ 2) +> R)
      have hb := step_C_R50_pair
        (([1, 1, 1] : List (Fin 2)) +>
          ((([0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k') +>
            (([0, 1, 1, 0, 1, 1, 0, 1, 0] : List (Fin 2)) +> L))) R
      exact mstep_add ha hb

-- ============================================================================
-- Section 9: `GSFinalStepDir` Transition Direction Lemmas
-- ============================================================================

private def dirCheckC (q : Fin 6) (b : Fin 2) : Bool :=
  match target_tm q b with
  | none => true
  | some (q', a) =>
      match q' with
      | some qv => if qv = 2 then match a.dir with | Dir.right => true | Dir.left => false else true
      | none => true

private def dirCheckF (q : Fin 6) (b : Fin 2) : Bool :=
  match target_tm q b with
  | none => true
  | some (q', a) =>
      match q' with
      | some qv => if qv = 5 then match a.dir with | Dir.left => true | Dir.right => false else true
      | none => true

private theorem dirCheckC_all : ∀ (q : Fin 6) (b : Fin 2), dirCheckC q b = true := by decide
private theorem dirCheckF_all : ∀ (q : Fin 6) (b : Fin 2), dirCheckF q b = true := by decide

private theorem step_to_C_dir (qv : Fin 6) (Tp : Tape (Fin 2)) (c' : Cfg (Fin 2) (Fin 6))
    (hm : step target_tm ⟨some qv, Tp⟩ = some c') (hq : c'.q = some 2) :
    gsStepMoveDir target_tm ⟨some qv, Tp⟩ = some Dir.right := by
  rcases Tp with ⟨hd, _, _⟩
  have hc := dirCheckC_all qv hd
  dsimp only [step, gsStepMoveDir_none, gsStepMoveDir_some] at hm ⊢
  dsimp only [dirCheckC] at hc
  cases ht : target_tm qv hd with
  | none => rw [ht] at hm; nomatch hm
  | some val =>
      rcases val with ⟨q', a⟩
      rw [ht] at hc hm
      cases Option.some.inj hm
      cases q' with
      | none => nomatch hq
      | some qval =>
          cases Option.some.inj hq
          change (if (2 : Fin 6) = 2 then
              match a.dir with | Dir.right => true | Dir.left => false
            else true) = true at hc
          rw [if_pos rfl] at hc
          rcases a with ⟨_, dir⟩
          cases dir with
          | right => rfl
          | left => nomatch hc

private theorem step_to_F_dir (qv : Fin 6) (Tp : Tape (Fin 2)) (c' : Cfg (Fin 2) (Fin 6))
    (hm : step target_tm ⟨some qv, Tp⟩ = some c') (hq : c'.q = some 5) :
    gsStepMoveDir target_tm ⟨some qv, Tp⟩ = some Dir.left := by
  rcases Tp with ⟨hd, _, _⟩
  have hc := dirCheckF_all qv hd
  dsimp only [step, gsStepMoveDir_none, gsStepMoveDir_some] at hm ⊢
  dsimp only [dirCheckF] at hc
  cases ht : target_tm qv hd with
  | none => rw [ht] at hm; nomatch hm
  | some val =>
      rcases val with ⟨q', a⟩
      rw [ht] at hc hm
      cases Option.some.inj hm
      cases q' with
      | none => nomatch hq
      | some qval =>
          cases Option.some.inj hq
          change (if (5 : Fin 6) = 5 then
              match a.dir with | Dir.left => true | Dir.right => false
            else true) = true at hc
          rw [if_pos rfl] at hc
          rcases a with ⟨_, dir⟩
          cases dir with
          | left => rfl
          | right => nomatch hc

private theorem final_dir_to_C {c c' : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (hn : 1 ≤ n) (hm : multiStep target_tm c n = some c') (hq : c'.q = some 2) :
    GSFinalStepDir target_tm c n Dir.right := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + k = k + 1 by omega, mstep_succ] at hm
  cases hp : multiStep target_tm c k with
  | none => rw [hp] at hm; nomatch hm
  | some cp =>
      rw [hp] at hm
      change step target_tm cp = some c' at hm
      refine ⟨cp, ?_, ?_⟩
      · rw [show 1 + k - 1 = k by omega]; exact hp
      · rcases cp with ⟨qp, Tp⟩
        cases qp with
        | none => nomatch hm
        | some qv => exact step_to_C_dir qv Tp c' hm hq

private theorem final_dir_to_F {c c' : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (hn : 1 ≤ n) (hm : multiStep target_tm c n = some c') (hq : c'.q = some 5) :
    GSFinalStepDir target_tm c n Dir.left := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + k = k + 1 by omega, mstep_succ] at hm
  cases hp : multiStep target_tm c k with
  | none => rw [hp] at hm; nomatch hm
  | some cp =>
      rw [hp] at hm
      change step target_tm cp = some c' at hm
      refine ⟨cp, ?_, ?_⟩
      · rw [show 1 + k - 1 = k by omega]; exact hp
      · rcases cp with ⟨qp, Tp⟩
        cases qp with
        | none => nomatch hm
        | some qv => exact step_to_F_dir qv Tp c' hm hq

private theorem effCushionL_eq (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = match m with | .mF1 => 1 | _ => 0 := by
  cases m with
  | mCR => rfl
  | mFL => rfl
  | mAL => rfl
  | mF1 => cases L <;> rfl

private theorem effCushionR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := by
  cases R <;> rfl

-- ============================================================================
-- Section 10: `UnifiedJBLU` Constructors & `one_sided_word_stack_step_sound`
-- ============================================================================

private theorem mk_step_RR {s s' : GuardedStackState StackMode TokL TokR} {n rdL wrL rdR wrR : ℕ}
    {pL : Bool}
    (hm1 : modeIsRight s.mode = true) (hm2 : modeIsRight s'.mode = true)
    (hcL1 : gsEffCushionLen specL (modePfxL s.mode) s.L = 0)
    (hcR1 : gsEffCushionLen specR (modePfxR s.mode) s.R = 0)
    (hcL2 : gsEffCushionLen specL (modePfxL s'.mode) s'.L = 0)
    (hcR2 : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0)
    (hval' : evalOneSidedValid guardSpec s' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL s.L s'.L rdL wrL pL)
    (hR : HalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hle : guardedStackBitLen specL s.L ≤ guardedStackBitLen specL s'.L)
    (hpL : pL = true → guardedStackBitLen specL s.L < guardedStackBitLen specL s'.L)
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
    refine ⟨hn, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · intro ⟨_, hfalse, _⟩; exact absurd hfalse (by decide)
    · intro _; change (s'.L = [] ∨ 0 + guardedStackBitLen specL s.L ≤ 0 + guardedStackBitLen specL s'.L) ∧ false = false
      exact ⟨Or.inr (by omega), rfl⟩
    · intro hpt; exact Or.inl (by have := hpL hpt; omega)
    · intro hf; exact absurd hf (by decide)
  · intro _ hf; rw [hm2] at hf; exact absurd hf (by decide)
  · intro hf _; rw [hm1] at hf; exact absurd hf (by decide)

private theorem mk_step_RL {s s' : GuardedStackState StackMode TokL TokR}
    {n cL' rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm1 : modeIsRight s.mode = true) (hm2 : modeIsRight s'.mode = false)
    (hcL1 : gsEffCushionLen specL (modePfxL s.mode) s.L = 0)
    (hcR1 : gsEffCushionLen specR (modePfxR s.mode) s.R = 0)
    (hcL2 : gsEffCushionLen specL (modePfxL s'.mode) s'.L = cL')
    (hcR2 : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0)
    (hval' : evalOneSidedValid guardSpec s' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL s.L s'.L rdL wrL false)
    (hR : HalfUpdate specR s.R s'.R rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hcons : pR = true →
      guardedStackBitLen specL s.L + guardedStackBitLen specR s.R ≤
        cL' + guardedStackBitLen specL s'.L + guardedStackBitLen specR s'.R)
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
    · intro ⟨⟨hf, _⟩, _⟩; exact absurd hf (by decide)
    · intro heq; exact absurd heq (by decide)
    · intro hf; exact absurd hf (by decide)
    · intro hpt; exact Or.inr ⟨rfl, rfl, by have := hcons hpt; omega⟩
  · intro hf _; rw [hm1] at hf; exact absurd hf (by decide)

private theorem mk_step_LL {s s' : GuardedStackState StackMode TokL TokR}
    {n cL cL' rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm1 : modeIsRight s.mode = false) (hm2 : modeIsRight s'.mode = false)
    (hcL1 : gsEffCushionLen specL (modePfxL s.mode) s.L = cL)
    (hcR1 : gsEffCushionLen specR (modePfxR s.mode) s.R = 0)
    (hcL2 : gsEffCushionLen specL (modePfxL s'.mode) s'.L = cL')
    (hcR2 : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0)
    (hval' : evalOneSidedValid guardSpec s' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL s.L s'.L rdL wrL false)
    (hR : HalfUpdate specR s.R s'.R rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hle : guardedStackBitLen specR s.R ≤ guardedStackBitLen specR s'.R)
    (hpR : pR = true → guardedStackBitLen specR s.R < guardedStackBitLen specR s'.R)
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
    refine ⟨hn, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · intro ⟨⟨hf, _⟩, _⟩; exact absurd hf (by decide)
    · intro _
      change (s'.R = [] ∨ 0 + guardedStackBitLen specR s.R ≤ 0 + guardedStackBitLen specR s'.R) ∧
        false = false
      exact ⟨Or.inr (by omega), rfl⟩
    · intro hf; exact absurd hf (by decide)
    · intro hpt; exact Or.inl (by have := hpR hpt; omega)
  · intro hf _; rw [hm1] at hf; exact absurd hf (by decide)
  · intro _ hf; rw [hm2] at hf; exact absurd hf (by decide)

private theorem mk_step_LR {s s' : GuardedStackState StackMode TokL TokR}
    {n cL rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm1 : modeIsRight s.mode = false) (hm2 : modeIsRight s'.mode = true)
    (hcL1 : gsEffCushionLen specL (modePfxL s.mode) s.L = cL)
    (hcR1 : gsEffCushionLen specR (modePfxR s.mode) s.R = 0)
    (hcL2 : gsEffCushionLen specL (modePfxL s'.mode) s'.L = 0)
    (hcR2 : gsEffCushionLen specR (modePfxR s'.mode) s'.R = 0)
    (hval' : evalOneSidedValid guardSpec s' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL s.L s'.L rdL wrL pL)
    (hR : HalfUpdate specR s.R s'.R rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hpR : pR = true → guardedStackBitLen specR s.R < guardedStackBitLen specR s'.R)
    (hcons : pL = true →
      cL + guardedStackBitLen specL s.L + guardedStackBitLen specR s.R ≤
        guardedStackBitLen specL s'.L + guardedStackBitLen specR s'.R)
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
    refine ⟨hn, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
    · intro ⟨_, hpr, hnot⟩
      exact hnot (by have := hpR hpr; omega)
    · intro heq; exact absurd heq (by decide)
    · intro hpt; exact Or.inr ⟨rfl, rfl, by have := hcons hpt; omega⟩
    · intro hpt; exact Or.inl (by have := hpR hpt; omega)
  · intro hf _; rw [hm1] at hf; exact absurd hf (by decide)

private theorem mkF_eval (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalStackCfg (mkF L R) = encGuardedHalf specL L <{{5}} encGuardedHalf specR R := by
  cases L with
  | nil => rfl
  | cons f ls =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => rfl
      | L011 => rfl
      | L1 =>
          cases d with
          | zero =>
              change (((1 : Fin 2) >> encGuardedHalf specL ls) <{{5}} encGuardedHalf specR R) =
                (encGuardedHalf specL ((.L1, 0) :: ls) <{{5}} encGuardedHalf specR R)
              rw [encL_cons_L1 0 ls]; rfl
          | succ d' =>
              change (((1 : Fin 2) >> encGuardedHalf specL ((.L1, d') :: ls)) <{{5}} encGuardedHalf specR R) =
                (encGuardedHalf specL ((.L1, d' + 1) :: ls) <{{5}} encGuardedHalf specR R)
              rw [encL_cons_L1 (d' + 1) ls, encL_cons_L1 d' ls]; rfl

private theorem mkF_valid {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hL : validL L = true) (hR : validR R = true) :
    evalOneSidedValid guardSpec (mkF L R) = true := by
  cases L with
  | nil => exact (evalValid_iff _).mpr ⟨rfl, hR, rfl, rfl⟩
  | cons f ls =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => exact (evalValid_iff _).mpr ⟨hL, hR, rfl, rfl⟩
      | L011 => exact (evalValid_iff _).mpr ⟨hL, hR, rfl, rfl⟩
      | L1 =>
          cases d with
          | zero => exact (evalValid_iff _).mpr ⟨validL_tail hL, hR, rfl, rfl⟩
          | succ d' =>
              have hL' : validL ((.L1, d') :: ls) = true := by
                cases ls with
                | nil => rfl
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
              exact (evalValid_iff _).mpr ⟨hL', hR, rfl, rfl⟩

private theorem hu_pushR50PairsL (k' dL : ℕ) (ls : List (TokL × ℕ)) :
    ∃ rd wr p,
      HalfUpdate specL ((.L1, dL) :: ls)
        (pushR50PairsL (k' + 1) (match dL with | 0 => ls | dL' + 1 => (.L1, dL') :: ls))
        rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 12 * (k' + 1) + 3 ∧
      guardedStackBitLen specL ((.L1, dL) :: ls) <
        guardedStackBitLen specL
          (pushR50PairsL (k' + 1) (match dL with | 0 => ls | dL' + 1 => (.L1, dL') :: ls)) := by
  let pfx := (.L1, 3) :: (repPairChunk k' ++ [(.L011, 1), (.L0, 0), (.L1, 0)])
  have hpfx_len : guardedStackBitLen specL pfx = 12 * (k' + 1) := by
    change guardedFrameBitLen specL (.L1, 3) +
      guardedStackBitLen specL (repPairChunk k' ++ [(.L011, 1), (.L0, 0), (.L1, 0)]) = _
    rw [blL_L1, bl_append, blL_repPairChunk]
    change 4 + (12 * k' + (6 + (1 + (1 + 0)))) = 12 * (k' + 1)
    omega
  have hpush_eq : ∀ tL : List (TokL × ℕ),
      pushR50PairsL (k' + 1) tL = pfx ++ pushBit0 tL := by
    intro tL
    change (.L1, 3) :: (repPairChunk k' ++ ((.L011, 1) :: (.L0, 0) :: (.L1, 0) :: pushBit0 tL)) =
      (.L1, 3) :: ((repPairChunk k' ++ [(.L011, 1), (.L0, 0), (.L1, 0)]) ++ pushBit0 tL)
    rw [List.append_assoc]; rfl
  match dL with
  | 0 =>
      rcases hu_pushBit0 ls with ⟨rd, wr, p, hbu, hrd, hwr, _⟩
      have h1 := hu_prepend specL [(.L1, 0)] hbu
      have h2 := hu_prepend_out specL pfx h1
      rw [← hpush_eq ls, hpfx_len] at h2
      have hbl : guardedStackBitLen specL ((.L1, 0) :: ls) <
          guardedStackBitLen specL (pushR50PairsL (k' + 1) ls) := by
        rw [blL_pushR50PairsL]
        cases ls with
        | nil => change 1 + 0 < 12 * (k' + 1) + 0; omega
        | cons f r =>
            change 1 + guardedStackBitLen specL (f :: r) <
              12 * (k' + 1) + (guardedStackBitLen specL (f :: r) + 1)
            omega
      exact ⟨1 + rd, 12 * (k' + 1) + wr, p, h2, by omega, by omega, hbl⟩
  | 1 =>
      have hbl : guardedStackBitLen specL ((.L1, 1) :: ls) <
          guardedStackBitLen specL (pushR50PairsL (k' + 1) ((.L1, 0) :: ls)) := by
        rw [blL_pushR50PairsL]
        change 2 + guardedStackBitLen specL ls < 12 * (k' + 1) + (1 + guardedStackBitLen specL ls + 1)
        omega
      refine ⟨2, 12 * (k' + 1) + 2, false, ?_, by omega, by omega, hbl⟩
      have h := hu_caseA specL [(.L1, 1)] (pfx ++ [(.L0, 0), (.L1, 0)]) ls
      rw [List.append_assoc] at h
      have hwr : guardedStackBitLen specL (pfx ++ [(.L0, 0), (.L1, 0)]) = 12 * (k' + 1) + 2 := by
        rw [bl_append, hpfx_len]; rfl
      rw [hwr] at h
      rw [hpush_eq ((.L1, 0) :: ls)]
      exact h
  | 2 =>
      have hbl : guardedStackBitLen specL ((.L1, 2) :: ls) <
          guardedStackBitLen specL (pushR50PairsL (k' + 1) ((.L1, 1) :: ls)) := by
        rw [blL_pushR50PairsL]
        change 3 + guardedStackBitLen specL ls < 12 * (k' + 1) + (2 + guardedStackBitLen specL ls + 1)
        omega
      have h1 := hu_prepend specL [(.L1, 2)] (hu_pushL011 1 ls)
      have h2 := hu_prepend_out specL pfx h1
      rw [hpfx_len] at h2
      have heq : pfx ++ pushL011 1 ls = pushR50PairsL (k' + 1) ((.L1, 1) :: ls) :=
        (hpush_eq ((.L1, 1) :: ls)).symm
      rw [heq] at h2
      exact ⟨3, 12 * (k' + 1) + 3, false, h2, by omega, by omega, hbl⟩
  | d'' + 3 =>
      have hbl : guardedStackBitLen specL ((.L1, d'' + 3) :: ls) <
          guardedStackBitLen specL (pushR50PairsL (k' + 1) ((.L1, d'' + 2) :: ls)) := by
        rw [blL_pushR50PairsL]
        change guardedFrameBitLen specL (.L1, d'' + 3) + guardedStackBitLen specL ls <
          12 * (k' + 1) + (guardedFrameBitLen specL (.L1, d'' + 2) + guardedStackBitLen specL ls + 1)
        rw [blL_L1, blL_L1]; omega
      refine ⟨3, 12 * (k' + 1) + 3, decide (d'' < d'' + 3 ∧ 2 ≤ d'' + 3),
        Or.inr ⟨[], pfx ++ [(.L011, 0)], .L1, d'' + 3, d'', ls, rfl, ?_, by decide, ?_, ?_, rfl⟩,
        by omega, by omega, hbl⟩
      · rw [hpush_eq ((.L1, d'' + 2) :: ls), List.append_assoc]; rfl
      · change 3 = 0 + (d'' + 3 - d'') * 1 * 1; omega
      · rw [bl_append, hpfx_len]; change 12 * (k' + 1) + 3 = (12 * (k' + 1) + 3) + (d'' - (d'' + 3)) * 1 * 1; omega

private theorem sweep_C_R10_sound (L : List (TokL × ℕ)) (d : ℕ) (rs : List (TokR × ℕ))
    (hL : validL L = true) (hR : validR ((.R10, d) :: rs) = true) :
    let s' := match rs with
      | [] => ⟨.mCR, pushL1 3 (push01Rep d L), []⟩
      | _ :: _ => ⟨.mCR, push01Rep (d + 1) L, rs⟩
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      (match rs with | [] => n = 4 * d + 3 | _ :: _ => n = 4 * (d + 1)) ∧
      UnifiedJBLU specL specR true true 0 0 0 0 L s'.L ((.R10, d) :: rs) s'.R n ∧
      multiStep target_tm (evalStackCfg ⟨.mCR, L, (.R10, d) :: rs⟩) n = some (evalStackCfg s') := by
  cases rs with
  | nil =>
      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 3 (validL_push01Rep d hL), rfl, rfl, rfl⟩,
        4 * d + 3, rfl, ?_, ?_⟩
      · rcases hu_push01Rep d L with ⟨rdL, wrL, pL, huL, hrd, hwr, _⟩
        have huL' : ∃ rd wr p, HalfUpdate specL L (pushL1 3 (push01Rep d L)) rd wr p ∧
            rd ≤ 1 ∧ wr ≤ 2 * d + 4 := by
          cases d with
          | zero =>
              exact ⟨0, 3, false, hu_pushL1 3 L, by omega, by omega⟩
          | succ d' =>
              have hne : push01Rep (d' + 1) L = (.L0, 0) :: (.L1, 0) :: (rep01List d' ++ push01 L) ∨
                  ∃ d0 r0, push01Rep (d' + 1) L = (.L0, d0) :: r0 ∨
                  push01Rep (d' + 1) L = (.L011, d0) :: r0 := by
                cases d' with
                | zero =>
                    have h := pushBit0_head_cases (validL_pushL1 1 hL)
                    rcases h with he | ⟨d0, r0, he | he⟩
                    · exact absurd he push01_ne_nil
                    · exact Or.inr ⟨d0, r0, Or.inl he⟩
                    · exact Or.inr ⟨d0, r0, Or.inr he⟩
                | succ d'' => exact Or.inr ⟨0, (.L1, 0) :: (rep01List d'' ++ push01 L), Or.inl rfl⟩
              have hL1eq : pushL1 3 (push01Rep (d' + 1) L) = (.L1, 2) :: push01Rep (d' + 1) L := by
                rcases hne with he | ⟨d0, r0, he | he⟩ <;> rw [he] <;> rfl
              refine ⟨rdL, 3 + wrL, pL, ?_, hrd, by omega⟩
              rw [hL1eq]
              exact hu_prepend_out specL [(.L1, 2)] huL
        rcases huL' with ⟨rdL', wrL', pL', hL', hrd', hwr'⟩
        have hR' : HalfUpdate specR [(.R10, d)] [] (2 * (d + 1)) 0 false := by
          have h := hu_caseA specR [(.R10, d)] [] []
          change HalfUpdate specR [(.R10, d)] [] (2 * (1 * d + 1) + 0) 0 false at h
          rw [show 2 * (1 * d + 1) + 0 = 2 * (d + 1) by omega] at h
          exact h
        have hbl : guardedStackBitLen specL L <
            guardedStackBitLen specL (pushL1 3 (push01Rep d L)) := by
          rw [blL_pushL1, blL_push01Rep]; omega
        refine ⟨by omega, rdL', wrL', 2 * (d + 1), 0, pL', false, hL', hR',
          by omega, by omega, fun ⟨_, hf, _⟩ => absurd hf (by decide),
          fun _ => ⟨Or.inr (by dsimp only; omega), rfl⟩,
          fun _ => Or.inl (by dsimp only; omega),
          fun hf => absurd hf (by decide)⟩
      · change multiStep target_tm
          (encGuardedHalf specL L {{2}}> encGuardedHalf specR [(.R10, d)]) (4 * d + 3) =
          some (encGuardedHalf specL (pushL1 3 (push01Rep d L)) {{2}}> default)
        rw [encR_cons_R10, append_pow_add ([1, 0] : List (Fin 2)) d 1, lb_pow_10_one]
        change multiStep target_tm
          (encGuardedHalf specL L {{2}}>
            ((([1, 0] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> (0 : Fin 2) >> default))) (4 * d + 3) = _
        have h1 := sweep_C_10 d (encGuardedHalf specL L) default
        have h2 := step_C_10_nil ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specL L)
        rw [cons_zero_default] at h2 ⊢
        have hm := mstep_add h1 h2
        rw [encL_pushL1, encL_push01Rep]
        exact hm
  | cons r₁ rs' =>
      refine ⟨(evalValid_iff _).mpr ⟨validL_push01Rep (d + 1) hL, validR_tail hR, rfl, rfl⟩,
        4 * (d + 1), rfl, ?_, ?_⟩
      · rcases hu_push01Rep (d + 1) L with ⟨rdL, wrL, pL, hL', hrd, hwr, _⟩
        have hR' : HalfUpdate specR ((.R10, d) :: r₁ :: rs') (r₁ :: rs') (2 * (d + 1)) 0 false := by
          have h := hu_caseA specR [(.R10, d)] [] (r₁ :: rs')
          change HalfUpdate specR ((.R10, d) :: r₁ :: rs') (r₁ :: rs') (2 * (1 * d + 1) + 0) 0 false at h
          rw [show 2 * (1 * d + 1) + 0 = 2 * (d + 1) by omega] at h
          exact h
        have hbl : guardedStackBitLen specL L <
            guardedStackBitLen specL (push01Rep (d + 1) L) := by
          rw [blL_push01Rep]; omega
        refine ⟨by omega, rdL, wrL, 2 * (d + 1), 0, pL, false, hL', hR',
          by omega, by omega, fun ⟨_, hf, _⟩ => absurd hf (by decide),
          fun _ => ⟨Or.inr (by dsimp only; omega), rfl⟩,
          fun _ => Or.inl (by dsimp only; omega),
          fun hf => absurd hf (by decide)⟩
      · rcases encR_head_one (R := r₁ :: rs') (List.cons_ne_nil r₁ rs') with ⟨t, ht⟩
        change multiStep target_tm
          (encGuardedHalf specL L {{2}}> encGuardedHalf specR ((.R10, d) :: r₁ :: rs'))
          (4 * (d + 1)) =
          some (encGuardedHalf specL (push01Rep (d + 1) L) {{2}}>
            encGuardedHalf specR (r₁ :: rs'))
        rw [encR_cons_R10, ht, encL_push01Rep]
        exact sweep_C_10 (d + 1) (encGuardedHalf specL L) t

private theorem blR_pair_R1_R10 (d e : ℕ) :
    guardedStackBitLen specR [(.R1, d), (.R10, e)] = (d + 1) + 2 * (e + 1) := by
  change guardedFrameBitLen specR (.R1, d) + (guardedFrameBitLen specR (.R10, e) + 0) = _
  rw [blR_R1, blR_R10]; omega

private theorem stepCR_R50_L1 (dL d : ℕ) (ls : List (TokL × ℕ)) (rs : List (TokR × ℕ)) :
    stepCR ((.L1, dL) :: ls) ((.R50, d) :: rs) =
      if d % 2 == 1 then
        some ⟨.mCR, pushR50PairsL (d / 2 + 1)
          (match dL with | 0 => ls | dL' + 1 => (.L1, dL') :: ls), rs⟩
      else
        some ⟨.mF1, pushL011 1 ((.L1, dL) :: ls), bumpR2 (decR50 d rs)⟩ := rfl

private theorem stepCR_R1_R10 (L : List (TokL × ℕ)) (d e : ℕ) (rest2 : List (TokR × ℕ)) :
    stepCR L ((.R1, d) :: (.R10, e) :: rest2) =
      let q := (d + 1) / 3
      let lmid := pushL011 q L
      match (d + 1) % 3 with
      | 0 =>
          match e with
          | 0 =>
              match rest2 with
              | [] => some ⟨.mCR, pushL1 3 lmid, []⟩
              | _ :: _ => some ⟨.mCR, push01 lmid, rest2⟩
          | e' + 1 =>
              match rest2 with
              | [] => some ⟨.mCR, pushL1 3 (push01Rep e' (push01 lmid)), []⟩
              | _ :: _ => some ⟨.mCR, push01Rep (e' + 1) (push01 lmid), rest2⟩
      | 1 => some ⟨.mF1, lmid, bumpR2 (decR10 e rest2)⟩
      | _ =>
          let l1 := pushL1 4 lmid
          match e with
          | 0 => some ⟨.mCR, l1, rest2⟩
          | e' + 1 =>
              match rest2 with
              | [] => some ⟨.mCR, pushL1 3 (push01Rep e' l1), []⟩
              | _ :: _ => some ⟨.mCR, push01Rep (e' + 1) l1, rest2⟩ := rfl

private theorem pushL011_succ_head (q' : ℕ) (L : List (TokL × ℕ)) :
    ∃ dl rl, pushL011 (q' + 1) L = (.L011, dl) :: rl := by
  cases L with
  | nil => exact ⟨q', [], rfl⟩
  | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> exact ⟨_, _, rfl⟩

private theorem hu_pushL1_4_pushL011 (q : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushL1 4 (pushL011 q L)) 0 (4 + 3 * q) false := by
  cases q with
  | zero => exact hu_pushL1 4 L
  | succ q' =>
      rcases pushL011_succ_head q' L with ⟨dl, rl, heq⟩
      have hpush : pushL1 4 (pushL011 (q' + 1) L) = (.L1, 3) :: pushL011 (q' + 1) L := by
        rw [heq]; rfl
      rw [hpush]
      exact hu_prepend_out specL [(.L1, 3)] (hu_pushL011 (q' + 1) L)

private theorem hu_push01_pushL1_4_pushL011 (q : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push01 (pushL1 4 (pushL011 q L))) 0 (3 * q + 6) false := by
  cases q with
  | zero =>
      cases L with
      | nil =>
          exact Or.inl ⟨[], [(.L011, 0), (.L1, 2)], [], rfl, rfl, rfl, rfl, rfl⟩
      | cons f ls =>
          rcases f with ⟨tf, df⟩
          cases tf with
          | L1 =>
              refine Or.inr ⟨[], [(.L011, 0)], .L1, df, df + 3, ls, rfl, ?_, by decide, ?_, ?_, ?_⟩
              · change pushBit0 ((.L1, (df + 3 + 1) + 0 + 1) :: ls) = (.L011, 0) :: (.L1, df + 3) :: ls
                rw [show (df + 3 + 1) + 0 + 1 = (df + 3) + 2 by omega]; rfl
              · change 0 = 0 + (df - (df + 3)) * 1 * 1; omega
              · change 6 = 3 + (df + 3 - df) * 1 * 1; omega
              · exact (decide_eq_false (fun ⟨h, _⟩ => by omega)).symm
          | L0 =>
              exact Or.inl ⟨[], [(.L011, 0), (.L1, 2)], (.L0, df) :: ls, rfl, rfl, rfl, rfl, rfl⟩
          | L011 =>
              exact Or.inl ⟨[], [(.L011, 0), (.L1, 2)], (.L011, df) :: ls, rfl, rfl, rfl, rfl, rfl⟩
  | succ q' =>
      rcases pushL011_succ_head q' L with ⟨dl, rl, heq⟩
      have hpush : push01 (pushL1 4 (pushL011 (q' + 1) L)) =
          (.L011, 0) :: (.L1, 2) :: pushL011 (q' + 1) L := by
        rw [heq]; rfl
      rw [hpush]
      have h := hu_prepend_out specL [(.L011, 0), (.L1, 2)] (hu_pushL011 (q' + 1) L)
      have hlen : guardedStackBitLen specL [(.L011, 0), (.L1, 2)] = 6 := rfl
      rw [hlen, show 6 + 3 * (q' + 1) = 3 * (q' + 1) + 6 by omega] at h
      exact h

private theorem hu_pushL1_3_pushL1_4_pushL011 (q : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushL1 3 (pushL1 4 (pushL011 q L))) 0 (3 * q + 7) false := by
  cases q with
  | zero =>
      have heq : pushL1 3 (pushL1 4 L) = pushL1 7 L := by
        cases L with
        | nil => rfl
        | cons f rest =>
            rcases f with ⟨tf, df⟩
            cases tf with
            | L1 =>
                change (TokL.L1, df + 3 + 1 + 2 + 1) :: rest = (TokL.L1, df + 6 + 1) :: rest
                exact congrArg (fun x => (TokL.L1, x) :: rest) (by omega)
            | L0 => rfl
            | L011 => rfl
      change HalfUpdate specL L (pushL1 3 (pushL1 4 L)) 0 7 false
      rw [heq]; exact hu_pushL1 7 L
  | succ q' =>
      rcases pushL011_succ_head q' L with ⟨dl, rl, heq⟩
      have hpush : pushL1 3 (pushL1 4 (pushL011 (q' + 1) L)) =
          (.L1, 6) :: pushL011 (q' + 1) L := by
        rw [heq]; rfl
      rw [hpush]
      have h := hu_prepend_out specL [(.L1, 6)] (hu_pushL011 (q' + 1) L)
      have hlen : guardedStackBitLen specL [(.L1, 6)] = 7 := rfl
      rw [hlen, show 7 + 3 * (q' + 1) = 3 * (q' + 1) + 7 by omega] at h
      exact h

private theorem hu_pushRO2_pushR50 (mm : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushRO2 (pushR50 mm R)) 0 (6 * mm + 4) false := by
  cases mm with
  | zero => exact hu_pushRO2 R
  | succ m' =>
      have hpush : pushRO2 (pushR50 (m' + 1) R) =
          (.R1, 1) :: (.R10, 0) :: pushR50 (m' + 1) R := by
        cases R with
        | nil => rfl
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
      rw [hpush]
      have h := hu_prepend_out specR [(.R1, 1), (.R10, 0)] (hu_pushR50 (m' + 1) R)
      have hlen : guardedStackBitLen specR [(.R1, 1), (.R10, 0)] = 4 := rfl
      rw [hlen, show 4 + 6 * (m' + 1) = 6 * (m' + 1) + 4 by omega] at h
      exact h

private theorem hu_AL_L1_d4 (d' : ℕ) (ls : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L1, d' + 4) :: ls)
      (pushBit0 ((.L1, d') :: ls)) rd wr p ∧ rd ≤ 6 ∧ wr ≤ 3 := by
  cases d' with
  | zero =>
      exact ⟨4, 1, decide (0 < 4 ∧ 2 ≤ 4),
        Or.inr ⟨[], [(.L0, 0)], .L1, 4, 0, ls, rfl, rfl, by decide, rfl, rfl, rfl⟩,
        by omega, by omega⟩
  | succ k =>
      cases k with
      | zero =>
          exact ⟨6, 3, false, hu_prepend specL [(.L1, 5)] (hu_pushL011 1 ls), by omega, by omega⟩
      | succ d'' =>
          refine ⟨6, 3, decide (d'' < d'' + 6 ∧ 2 ≤ d'' + 6),
            Or.inr ⟨[], [(.L011, 0)], .L1, d'' + 6, d'', ls, rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · change 6 = 0 + (d'' + 6 - d'') * 1 * 1; omega
          · change 3 = 3 + (d'' - (d'' + 6)) * 1 * 1; omega

private theorem hu_F1_L1_d2 (d' : ℕ) (ls : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L1, d' + 2) :: ls)
      (pushBit0 ((.L1, d') :: ls)) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 3 := by
  cases d' with
  | zero =>
      exact ⟨2, 1, decide (0 < 2 ∧ 2 ≤ 2),
        Or.inr ⟨[], [(.L0, 0)], .L1, 2, 0, ls, rfl, rfl, by decide, rfl, rfl, rfl⟩,
        by omega, by omega⟩
  | succ k =>
      cases k with
      | zero =>
          exact ⟨4, 3, false, hu_prepend specL [(.L1, 3)] (hu_pushL011 1 ls), by omega, by omega⟩
      | succ d'' =>
          refine ⟨4, 3, decide (d'' < d'' + 4 ∧ 2 ≤ d'' + 4),
            Or.inr ⟨[], [(.L011, 0)], .L1, d'' + 4, d'', ls, rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · change 4 = 0 + (d'' + 4 - d'') * 1 * 1; omega
          · change 3 = 3 + (d'' - (d'' + 4)) * 1 * 1; omega

private theorem stepAL_L1_2_L011 (d2 : ℕ) (ls2 : List (TokL × ℕ)) :
    stepAL_L1_2 ((.L011, d2) :: ls2) =
      if (d2 + 1) % 2 == 1 then
        some ⟨.mF1, ls2, pushRO2 (pushR50 ((d2 + 1) / 2) [(.R1, 0), (.R10, 0)])⟩
      else
        some ⟨.mF1, pushL1 1 ls2, pushR50 ((d2 + 1) / 2) [(.R1, 0), (.R10, 0)]⟩ := rfl

private theorem stepFL_L011_succ (d' : ℕ) (ls : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    stepFL ((.L011, d' + 1) :: ls) R =
      if (d' + 2) % 2 == 0 then
        some ⟨.mF1, pushL1 1 ls, pushR50 ((d' + 2) / 2 - 1) (bumpR4 R)⟩
      else
        some ⟨.mF1, ls, pushRO2 (pushR50 ((d' + 2) / 2 - 1) (bumpR4 R))⟩ := rfl

private theorem stepF1_L011 (d : ℕ) (ls : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    stepF1 ((.L011, d) :: ls) R =
      if (d + 1) % 2 == 1 then
        some ⟨.mF1, pushL1 1 ls, pushR50 ((d + 1) / 2) (bumpR2 R)⟩
      else
        some ⟨.mF1, ls, pushRO2 (pushR50 ((d + 1) / 2 - 1) (bumpR2 R))⟩ := rfl

private theorem stepF1_L1_0_L011 (d2 : ℕ) (ls2 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    stepF1 ((.L1, 0) :: (.L011, d2) :: ls2) R =
      if (d2 + 1) % 2 == 1 then
        some ⟨.mF1, ls2, pushRO2 (pushR50 ((d2 + 1) / 2) R)⟩
      else
        some ⟨.mF1, pushL1 1 ls2, pushR50 ((d2 + 1) / 2) R⟩ := rfl

private theorem encR_const_2_10_1_10 :
    encGuardedHalf specR [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)] =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (1 : Fin 2) >> (1 : Fin 2) >> default := by
  change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
    (1 : Fin 2) >> (1 : Fin 2) >> ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = _
  rw [cons_zero_default]

private theorem encR_const_10_1_10 :
    encGuardedHalf specR [(.R10, 0), (.R1, 0), (.R10, 0)] =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default := by
  change (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = _
  rw [cons_zero_default]

private theorem step_sound_mCR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hL : validL L = true) (hR : validR R = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hs : stepCR L R = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode)
        0 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0
        L s'.L R s'.R n ∧
      (modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, R⟩) n Dir.left) ∧
      ((evalStackCfg ⟨.mCR, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases R with
  | nil =>
      change some ⟨.mAL, L, []⟩ = some s' at hs
      cases Option.some.inj hs
      have hreach : multiStep target_tm (evalStackCfg ⟨.mCR, L, []⟩) 1 =
          some (evalStackCfg ⟨.mAL, L, []⟩) := step_C_0 (encGuardedHalf specL L)
      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, []⟩) 1 Dir.left := by
        refine ⟨evalStackCfg ⟨.mCR, L, []⟩, rfl, ?_⟩
        change (target_tm 2 (default : ListBlank (Fin 2)).head).map (fun ⟨_, a⟩ => a.dir) = some Dir.left
        rw [head_default]; rfl
      have hres := mk_step_RL (s := ⟨.mCR, L, []⟩) (s' := ⟨.mAL, L, []⟩) (n := 1) (cL' := 0)
        rfl rfl rfl rfl rfl rfl ((evalValid_iff _).mpr ⟨hL, rfl, rfl, rfl⟩)
        (by omega) (hu_id specL L) (hu_id specR []) (by omega) (by omega)
        (fun hf => absurd hf (by decide)) hdir hreach
      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
  | cons hd rs =>
      rcases hd with ⟨t, d⟩
      cases t with
      | R10 =>
          have h := sweep_C_R10_sound L d rs hL hR
          cases rs with
          | nil =>
              change some ⟨.mCR, pushL1 3 (push01Rep d L), []⟩ = some s' at hs
              cases Option.some.inj hs
              rcases h with ⟨hv', n, _, hj, hre⟩
              exact ⟨hv', n, hj, (fun hf => by change true = false at hf; nomatch hf), hre⟩
          | cons r₁ rs' =>
              change some ⟨.mCR, push01Rep (d + 1) L, r₁ :: rs'⟩ = some s' at hs
              cases Option.some.inj hs
              rcases h with ⟨hv', n, _, hj, hre⟩
              exact ⟨hv', n, hj, (fun hf => by change true = false at hf; nomatch hf), hre⟩
      | R50 =>
          have hsingle : ∀ (hb : s' = ⟨.mF1, pushL011 1 L, bumpR2 (decR50 d rs)⟩),
              evalOneSidedValid guardSpec s' = true ∧ ∃ n,
                UnifiedJBLU specL specR true (modeIsRight s'.mode)
                  0 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0
                  L s'.L ((.R50, d) :: rs) s'.R n ∧
                (modeIsRight s'.mode = false →
                  GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, (.R50, d) :: rs⟩) n Dir.left) ∧
                ((evalStackCfg ⟨.mCR, L, (.R50, d) :: rs⟩) [target_tm]⊢^{n} evalStackCfg s') := by
            intro hb; subst hb
            have hv' : evalOneSidedValid guardSpec ⟨.mF1, pushL011 1 L, bumpR2 (decR50 d rs)⟩ = true :=
              (evalValid_iff _).mpr ⟨validL_pushL011 1 hL, validR_bumpR2 (validR_decR50 d hR), rfl, rfl⟩
            have hreach : multiStep target_tm (evalStackCfg ⟨.mCR, L, (.R50, d) :: rs⟩) 7 =
                some (evalStackCfg ⟨.mF1, pushL011 1 L, bumpR2 (decR50 d rs)⟩) := by
              change multiStep target_tm
                (encGuardedHalf specL L {{2}}> encGuardedHalf specR ((.R50, d) :: rs)) 7 =
                some (((1 : Fin 2) >> encGuardedHalf specL (pushL011 1 L)) <{{5}}
                  encGuardedHalf specR (bumpR2 (decR50 d rs)))
              rw [encR_decR50, encL_pushL011, encR_bumpR2]
              exact mstep_add
                (step_C_111 (encGuardedHalf specL L)
                  ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR50 d rs)))
                (step_C_110 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
                  (encGuardedHalf specR (decR50 d rs)))
            have hdir := final_dir_to_F (by omega) hreach rfl
            have hhuR : ∃ rd wr p, HalfUpdate specR ((.R50, d) :: rs) (bumpR2 (decR50 d rs)) rd wr p ∧
                rd ≤ 12 ∧ wr ≤ 8 := by
              cases d with
              | zero =>
                  rcases hu_bumpR2 rs with ⟨rd, wr, p, hbu, hrd, hwr⟩
                  exact ⟨6 + rd, wr, p, hu_prepend specR [(.R50, 0)] hbu, by omega, by omega⟩
              | succ d' =>
                  cases d' with
                  | zero =>
                      have h1 := hu_prepend_out specR [(.R1, 5)] (hu_pushR10 1 rs)
                      exact ⟨12, 8, false, hu_prepend specR [(.R50, 1)] h1, by omega, by omega⟩
                  | succ d'' =>
                      refine ⟨12, 8, decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2),
                        Or.inr ⟨[], [(.R1, 5), (.R10, 0)], .R50, d'' + 2, d'', rs, rfl, rfl, by decide,
                          ?_, ?_, rfl⟩, by omega, by omega⟩
                      · change 12 = 0 + (d'' + 2 - d'') * 1 * 6; omega
                      · change 8 = 6 + (2 + 0) + (d'' - (d'' + 2)) * 1 * 6; omega
            rcases hhuR with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
            have hcons : guardedStackBitLen specL L + guardedStackBitLen specR ((.R50, d) :: rs) ≤
                1 + guardedStackBitLen specL (pushL011 1 L) +
                  guardedStackBitLen specR (bumpR2 (decR50 d rs)) := by
              rw [blL_pushL011]
              have hd := blR_decR50 d rs
              have hge := blR_bumpR2_ge (decR50 d rs)
              omega
            have hres := mk_step_RL (s := ⟨.mCR, L, (.R50, d) :: rs⟩)
              (s' := ⟨.mF1, pushL011 1 L, bumpR2 (decR50 d rs)⟩) (n := 7) (cL' := 1)
              rfl rfl rfl rfl (effCushionL_eq .mF1 _) rfl hv'
              (by omega) (hu_pushL011 1 L) hR' (by omega) (by omega)
              (fun _ => hcons) hdir hreach
            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
          cases L with
          | nil => exact hsingle (Option.some.inj hs).symm
          | cons fL ls =>
              rcases fL with ⟨tL, dL⟩
              cases tL with
              | L0 => exact hsingle (Option.some.inj hs).symm
              | L011 => exact hsingle (Option.some.inj hs).symm
              | L1 =>
                  rw [stepCR_R50_L1] at hs
                  by_cases hodd : (d % 2 == 1) = true
                  · rw [if_pos hodd] at hs
                    cases Option.some.inj hs
                    have hdmod : d % 2 = 1 := beq_iff_eq.mp hodd
                    let k' := d / 2
                    let tailL := match dL with | 0 => ls | dL' + 1 => (.L1, dL') :: ls
                    have htv : validL tailL = true := by
                      cases dL with
                      | zero => exact validL_tail hL
                      | succ dL' =>
                          cases ls with
                          | nil => rfl
                          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
                    have hval' : evalOneSidedValid guardSpec ⟨.mCR, pushR50PairsL (k' + 1) tailL, rs⟩ = true :=
                      (evalValid_iff _).mpr ⟨validL_pushR50PairsL (k' + 1) (by omega) htv,
                        validR_tail hR, rfl, rfl⟩
                    rcases hu_pushR50PairsL k' dL ls with ⟨rdL, wrL, pL, hL', hrdL, hwrL, hblL⟩
                    have hR' : HalfUpdate specR ((.R50, d) :: rs) rs (6 * (d + 1)) 0 false := by
                      have h := hu_caseA specR [(.R50, d)] [] rs
                      change HalfUpdate specR ((.R50, d) :: rs) rs (6 * (1 * d + 1) + 0) 0 false at h
                      rw [show 6 * (1 * d + 1) + 0 = 6 * (d + 1) by omega] at h
                      exact h
                    have hL_enc : encGuardedHalf specL ((.L1, dL) :: ls) =
                        (1 : Fin 2) >> encGuardedHalf specL tailL := by
                      cases dL with
                      | zero => rw [encL_cons_L1]; rfl
                      | succ dL' => rw [encL_cons_L1, encL_cons_L1]; rfl
                    have hreach : multiStep target_tm
                        (evalStackCfg ⟨.mCR, (.L1, dL) :: ls, (.R50, d) :: rs⟩) (32 * (k' + 1)) =
                        some (evalStackCfg ⟨.mCR, pushR50PairsL (k' + 1) tailL, rs⟩) := by
                      change multiStep target_tm
                        (encGuardedHalf specL ((.L1, dL) :: ls) {{2}}>
                          encGuardedHalf specR ((.R50, d) :: rs)) (32 * (k' + 1)) =
                        some (encGuardedHalf specL (pushR50PairsL (k' + 1) tailL) {{2}}>
                          encGuardedHalf specR rs)
                      rw [hL_enc, encR_cons_R50, show d + 1 = 2 * (k' + 1) by omega, encL_pushR50PairsL]
                      exact sweep_C_R50_pairs k' (encGuardedHalf specL tailL) (encGuardedHalf specR rs)
                    have hres := mk_step_RR (s := ⟨.mCR, (.L1, dL) :: ls, (.R50, d) :: rs⟩)
                      (s' := ⟨.mCR, pushR50PairsL (k' + 1) tailL, rs⟩) (n := 32 * (k' + 1))
                      rfl rfl rfl rfl rfl rfl hval' (by omega) hL' hR'
                      (by omega) (by omega) (Nat.le_of_lt hblL) (fun _ => hblL) hreach
                    exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
                  · rw [if_neg hodd] at hs
                    exact hsingle (Option.some.inj hs).symm
      | R1 =>
          cases rs with
          | nil => nomatch hR
          | cons g rest2 =>
              rcases g with ⟨tg, e⟩
              cases tg with
              | R1 => nomatch hR
              | R50 => nomatch hR
              | R10 =>
                  have hR_tail : validR ((.R10, e) :: rest2) = true := validR_tail hR
                  let q := (d + 1) / 3
                  let lmid := pushL011 q L
                  have hlmid_v : validL lmid = true := validL_pushL011 q hL
                  have hmod_cases : (d + 1) % 3 = 0 ∨ (d + 1) % 3 = 1 ∨ (d + 1) % 3 = 2 := by omega
                  have h1_split : ∀ (rem : ℕ), d + 1 = 3 * q + rem →
                      encGuardedHalf specR ((.R1, d) :: (.R10, e) :: rest2) =
                        (([1, 1, 1] : List (Fin 2)) ^ q) +>
                          ((([1] : List (Fin 2)) ^ rem) +>
                            ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR10 e rest2))) := by
                    intro rem hEq
                    rw [encR_cons_R1, hEq, append_pow_add ([1] : List (Fin 2)) (3 * q) rem,
                      repeat_mul_three_ones, encR_decR10]
                  have hs_match := hs
                  rw [stepCR_R1_R10] at hs_match
                  rcases hmod_cases with hm | hm | hm
                  · -- (d + 1) % 3 = 0
                    have hdq : d + 1 = 3 * q := by omega
                    have hq_pos : 1 ≤ q := by omega
                    rw [hm] at hs_match
                    have hsw := sweep_C_111 q (encGuardedHalf specL L)
                      ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR10 e rest2))
                    have hsw' : multiStep target_tm
                        (evalStackCfg ⟨.mCR, L, (.R1, d) :: (.R10, e) :: rest2⟩) (3 * q) =
                        some (encGuardedHalf specL lmid {{2}}>
                          ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR10 e rest2))) := by
                      change multiStep target_tm
                        (encGuardedHalf specL L {{2}}> encGuardedHalf specR ((.R1, d) :: (.R10, e) :: rest2)) (3 * q) = _
                      rw [h1_split 0 hdq, list_pow_zero, encL_pushL011]
                      exact hsw
                    have lmid_is_L011 : ∃ dl rl, lmid = (.L011, dl) :: rl := by
                      rcases pushL011_succ_head (q - 1) L with ⟨dl, rl, heq⟩
                      refine ⟨dl, rl, ?_⟩
                      have hq_eq : q = (q - 1) + 1 := by omega
                      change pushL011 q L = (.L011, dl) :: rl
                      rw [hq_eq]
                      exact heq
                    have hpush01_lmid : push01 lmid = (.L0, 0) :: (.L1, 0) :: lmid := by
                      rcases lmid_is_L011 with ⟨dl, rl, heq⟩; rw [heq]; rfl
                    cases e with
                    | zero =>
                        cases rest2 with
                        | nil =>
                            cases Option.some.inj hs_match
                            have hpush3 : pushL1 3 lmid = (.L1, 2) :: lmid := by
                              rcases lmid_is_L011 with ⟨dl, rl, heq⟩; rw [heq]; rfl
                            have hL' : HalfUpdate specL L (pushL1 3 lmid) 0 (3 + 3 * q) false := by
                              rw [hpush3]; exact hu_prepend_out specL [(.L1, 2)] (hu_pushL011 q L)
                            have hR' : HalfUpdate specR [(.R1, d), (.R10, 0)] [] (3 * q + 2) 0 false := by
                              have h := hu_caseA specR [(.R1, d), (.R10, 0)] [] []
                              rw [blR_pair_R1_R10, show (d + 1) + 2 * (0 + 1) = 3 * q + 2 by omega] at h
                              exact h
                            have hreach : multiStep target_tm
                                (evalStackCfg ⟨.mCR, L, [(.R1, d), (.R10, 0)]⟩) (3 * q + 3) =
                                some (evalStackCfg ⟨.mCR, pushL1 3 lmid, []⟩) := by
                              have hr := mstep_add hsw' (step_C_10_nil (encGuardedHalf specL lmid))
                              change multiStep target_tm
                                  (evalStackCfg ⟨.mCR, L, [(.R1, d), (.R10, 0)]⟩) (3 * q + 3) =
                                  some (((([1] : List (Fin 2)) ^ 3) +> encGuardedHalf specL lmid) {{2}}> default) at hr
                              rw [← encL_pushL1 3 lmid] at hr
                              exact hr
                            have hres := mk_step_RR (s := ⟨.mCR, L, [(.R1, d), (.R10, 0)]⟩)
                              (s' := ⟨.mCR, pushL1 3 lmid, []⟩) (n := 3 * q + 3)
                              rfl rfl rfl rfl rfl rfl
                              ((evalValid_iff _).mpr ⟨validL_pushL1 3 hlmid_v, rfl, rfl, rfl⟩)
                              (by omega) hL' hR' (by omega) (by omega)
                              (by dsimp only; rw [blL_pushL1, blL_pushL011]; omega)
                              (fun hf => absurd hf (by decide)) hreach
                            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
                        | cons r₂ rest3 =>
                            cases Option.some.inj hs_match
                            have hL' : HalfUpdate specL L (push01 lmid) 0 (2 + 3 * q) false := by
                              rw [hpush01_lmid]; exact hu_prepend_out specL [(.L0, 0), (.L1, 0)] (hu_pushL011 q L)
                            have hR' : HalfUpdate specR ((.R1, d) :: (.R10, 0) :: r₂ :: rest3)
                                (r₂ :: rest3) (3 * q + 2) 0 false := by
                              have h := hu_caseA specR [(.R1, d), (.R10, 0)] [] (r₂ :: rest3)
                              rw [blR_pair_R1_R10, show (d + 1) + 2 * (0 + 1) = 3 * q + 2 by omega] at h
                              exact h
                            rcases encR_head_one (R := r₂ :: rest3) (List.cons_ne_nil r₂ rest3) with ⟨t, ht⟩
                            have hst : multiStep target_tm
                                (encGuardedHalf specL lmid {{2}}>
                                  ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (r₂ :: rest3))) 4 =
                                some (encGuardedHalf specL (push01 lmid) {{2}}>
                                  encGuardedHalf specR (r₂ :: rest3)) := by
                              rw [ht, encL_push01]; exact step_C_101 (encGuardedHalf specL lmid) t
                            have hreach := mstep_add hsw' hst
                            have hres := mk_step_RR (s := ⟨.mCR, L, (.R1, d) :: (.R10, 0) :: r₂ :: rest3⟩)
                              (s' := ⟨.mCR, push01 lmid, r₂ :: rest3⟩) (n := 3 * q + 4)
                              rfl rfl rfl rfl rfl rfl
                              ((evalValid_iff _).mpr ⟨validL_push01 hlmid_v, validR_tail hR_tail, rfl, rfl⟩)
                              (by omega) hL' hR' (by omega) (by omega)
                              (by dsimp only; rw [blL_push01, blL_pushL011]; omega)
                              (fun hf => absurd hf (by decide)) hreach
                            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
                    | succ e' =>
                        have h4 := step_C_101 (encGuardedHalf specL lmid)
                          ((0 : Fin 2) >> encGuardedHalf specR (decR10 e' rest2))
                        have hsw_r : multiStep target_tm
                            (evalStackCfg ⟨.mCR, L, (.R1, d) :: (.R10, e' + 1) :: rest2⟩) (3 * q) =
                            some (encGuardedHalf specL lmid {{2}}>
                              ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                                encGuardedHalf specR (decR10 e' rest2))) := by
                          have htmp := hsw'
                          change multiStep target_tm _ (3 * q) =
                            some (encGuardedHalf specL lmid {{2}}>
                              ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R10, e') :: rest2))) at htmp
                          rw [encR_decR10 e' rest2] at htmp
                          exact htmp
                        have hsw1 : multiStep target_tm
                            (evalStackCfg ⟨.mCR, L, (.R1, d) :: (.R10, e' + 1) :: rest2⟩) (3 * q + 4) =
                            some (encGuardedHalf specL (push01 lmid) {{2}}>
                              encGuardedHalf specR ((.R10, e') :: rest2)) := by
                          rw [encL_push01, encR_decR10 e' rest2]
                          exact mstep_add hsw_r h4
                        have htail := sweep_C_R10_sound (push01 lmid) e' rest2
                          (validL_push01 hlmid_v) (validR_decR10 (e' + 1) hR_tail)
                        have hL01_rep : ∀ k : ℕ, push01Rep k (push01 lmid) =
                            rep01List k ++ ((.L0, 0) :: (.L1, 0) :: lmid) := by
                          intro k
                          cases k with
                          | zero => exact hpush01_lmid
                          | succ k' =>
                              change rep01List k' ++ push01 (push01 lmid) =
                                (.L0, 0) :: (.L1, 0) :: (rep01List k' ++ ((.L0, 0) :: (.L1, 0) :: lmid))
                              rw [hpush01_lmid]
                              induction k' with
                              | zero => rfl
                              | succ m ih =>
                                  change (.L0, 0) :: (.L1, 0) :: (rep01List m ++ _) =
                                    (.L0, 0) :: (.L1, 0) :: ((.L0, 0) :: (.L1, 0) :: _)
                                  rw [ih]; rfl
                        cases rest2 with
                        | nil =>
                            cases Option.some.inj hs_match
                            rcases htail with ⟨hv', nt, hnt, _, hret⟩
                            rw [hnt] at hret
                            have hreach := mstep_add hsw1 hret
                            have hpfx : pushL1 3 (push01Rep e' (push01 lmid)) =
                                ((.L1, 2) :: (rep01List e' ++ [(.L0, 0), (.L1, 0)])) ++ lmid := by
                              rw [hL01_rep e']
                              have htail_eq : rep01List e' ++ ((.L0, 0) :: (.L1, 0) :: lmid) =
                                  (rep01List e' ++ [(.L0, 0), (.L1, 0)]) ++ lmid := by
                                rw [List.append_assoc]; rfl
                              cases e' with
                              | zero => rfl
                              | succ _ => exact congrArg ((TokL.L1, 2) :: ·) htail_eq
                            have hL' : HalfUpdate specL L (pushL1 3 (push01Rep e' (push01 lmid)))
                                0 ((3 + 2 * e' + 2) + 3 * q) false := by
                              rw [hpfx]
                              have h := hu_prepend_out specL ((.L1, 2) :: (rep01List e' ++ [(.L0, 0), (.L1, 0)]))
                                (hu_pushL011 q L)
                              have hbl : guardedStackBitLen specL ((.L1, 2) :: (rep01List e' ++ [(.L0, 0), (.L1, 0)])) =
                                  3 + 2 * e' + 2 := by
                                change 3 + guardedStackBitLen specL (rep01List e' ++ [(.L0, 0), (.L1, 0)]) = _
                                rw [bl_append, blL_rep01List]; change 3 + (2 * e' + 2) = _; omega
                              rw [hbl] at h; exact h
                            have hR' : HalfUpdate specR [(.R1, d), (.R10, e' + 1)] []
                                (3 * q + 2 * (e' + 2)) 0 false := by
                              have h := hu_caseA specR [(.R1, d), (.R10, e' + 1)] [] []
                              rw [blR_pair_R1_R10,
                                show (d + 1) + 2 * (e' + 1 + 1) = 3 * q + 2 * (e' + 2) by omega] at h
                              exact h
                            have hres := mk_step_RR (s := ⟨.mCR, L, [(.R1, d), (.R10, e' + 1)]⟩)
                              (s' := ⟨.mCR, pushL1 3 (push01Rep e' (push01 lmid)), []⟩)
                              (n := 3 * q + 4 + (4 * e' + 3))
                              rfl rfl rfl rfl rfl rfl hv' (by omega) hL' hR'
                              (by omega) (by omega)
                              (by dsimp only; rw [blL_pushL1, blL_push01Rep, blL_push01, blL_pushL011]; omega)
                              (fun hf => absurd hf (by decide)) hreach
                            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
                        | cons r₂ rest3 =>
                            cases Option.some.inj hs_match
                            rcases htail with ⟨hv', nt, hnt, _, hret⟩
                            rw [hnt] at hret
                            have hreach := mstep_add hsw1 hret
                            have hL' : HalfUpdate specL L (push01Rep (e' + 1) (push01 lmid))
                                0 ((2 * (e' + 1) + 2) + 3 * q) false := by
                              rw [hL01_rep (e' + 1)]
                              have h := hu_prepend_out specL (rep01List (e' + 1) ++ [(.L0, 0), (.L1, 0)])
                                (hu_pushL011 q L)
                              rw [List.append_assoc] at h
                              have hbl : guardedStackBitLen specL (rep01List (e' + 1) ++ [(.L0, 0), (.L1, 0)]) =
                                  2 * (e' + 1) + 2 := by
                                rw [bl_append, blL_rep01List]; change 2 * (e' + 1) + 2 = _; omega
                              rw [hbl] at h; exact h
                            have hR' : HalfUpdate specR ((.R1, d) :: (.R10, e' + 1) :: r₂ :: rest3)
                                (r₂ :: rest3) (3 * q + 2 * (e' + 2)) 0 false := by
                              have h := hu_caseA specR [(.R1, d), (.R10, e' + 1)] [] (r₂ :: rest3)
                              rw [blR_pair_R1_R10,
                                show (d + 1) + 2 * (e' + 1 + 1) = 3 * q + 2 * (e' + 2) by omega] at h
                              exact h
                            have hres := mk_step_RR (s := ⟨.mCR, L, (.R1, d) :: (.R10, e' + 1) :: r₂ :: rest3⟩)
                              (s' := ⟨.mCR, push01Rep (e' + 1) (push01 lmid), r₂ :: rest3⟩)
                              (n := 3 * q + 4 + 4 * (e' + 1))
                              rfl rfl rfl rfl rfl rfl hv' (by omega) hL' hR'
                              (by omega) (by omega)
                              (by dsimp only; rw [blL_push01Rep, blL_push01, blL_pushL011]; omega)
                              (fun hf => absurd hf (by decide)) hreach
                            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
                  · -- (d + 1) % 3 = 1 -> mCR to mF1 bounce!
                    rw [hm] at hs_match
                    cases Option.some.inj hs_match
                    have hv' : evalOneSidedValid guardSpec ⟨.mF1, lmid, bumpR2 (decR10 e rest2)⟩ = true :=
                      (evalValid_iff _).mpr ⟨hlmid_v, validR_bumpR2 (validR_decR10 e hR_tail), rfl, rfl⟩
                    have hreach : multiStep target_tm
                        (evalStackCfg ⟨.mCR, L, (.R1, d) :: (.R10, e) :: rest2⟩) (3 * q + 4) =
                        some (evalStackCfg ⟨.mF1, lmid, bumpR2 (decR10 e rest2)⟩) := by
                      change multiStep target_tm
                        (encGuardedHalf specL L {{2}}> encGuardedHalf specR ((.R1, d) :: (.R10, e) :: rest2))
                        (3 * q + 4) =
                        some (((1 : Fin 2) >> encGuardedHalf specL lmid) <{{5}}
                          encGuardedHalf specR (bumpR2 (decR10 e rest2)))
                      rw [h1_split 1 (by omega), lb_pow_1_one, encL_pushL011, encR_bumpR2]
                      exact mstep_add
                        (sweep_C_111 q (encGuardedHalf specL L)
                          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR10 e rest2)))
                        (step_C_110 ((([0, 1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specL L)
                          (encGuardedHalf specR (decR10 e rest2)))
                    have hdir := final_dir_to_F (by omega) hreach rfl
                    have hhuR : ∃ rd wr p,
                        HalfUpdate specR ((.R1, d) :: (.R10, e) :: rest2)
                          (bumpR2 (decR10 e rest2)) rd wr p ∧
                        rd ≤ 3 * q + 9 ∧ wr ≤ 8 := by
                      cases e with
                      | zero =>
                          rcases hu_bumpR2 rest2 with ⟨rd, wr, p, hbu, hrd, hwr⟩
                          have h := hu_prepend specR [(.R1, d), (.R10, 0)] hbu
                          refine ⟨(3 * q + 1 + 2) + rd, wr, p, ?_, by omega, hwr⟩
                          rw [blR_pair_R1_R10, show (d + 1) + 2 * (0 + 1) = 3 * q + 1 + 2 by omega] at h
                          exact h
                      | succ e' =>
                          refine ⟨3 * q + 1 + 2, 2, decide (e' < e' + 1 ∧ 2 ≤ e' + 1),
                            Or.inr ⟨[(.R1, d)], [(.R1, 1)], .R10, e' + 1, e', rest2, rfl, rfl, by decide,
                              ?_, ?_, rfl⟩, by omega, by omega⟩
                          · change 3 * q + 1 + 2 = (guardedFrameBitLen specR (.R1, d) + 0) + (e' + 1 - e') * 1 * 2
                            rw [blR_R1]; omega
                          · change 2 = 2 + (e' - (e' + 1)) * 1 * 2; omega
                    rcases hhuR with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
                    have hcons : guardedStackBitLen specL L +
                          guardedStackBitLen specR ((.R1, d) :: (.R10, e) :: rest2) ≤
                        1 + guardedStackBitLen specL lmid +
                          guardedStackBitLen specR (bumpR2 (decR10 e rest2)) := by
                      rw [blL_pushL011]
                      have hd := blR_decR10 e rest2
                      have hge := blR_bumpR2_ge (decR10 e rest2)
                      change guardedStackBitLen specL L +
                        (guardedFrameBitLen specR (.R1, d) +
                          guardedStackBitLen specR ((.R10, e) :: rest2)) ≤ _
                      rw [blR_R1]
                      omega
                    have hres := mk_step_RL (s := ⟨.mCR, L, (.R1, d) :: (.R10, e) :: rest2⟩)
                      (s' := ⟨.mF1, lmid, bumpR2 (decR10 e rest2)⟩) (n := 3 * q + 4) (cL' := 1)
                      rfl rfl rfl rfl (effCushionL_eq .mF1 _) rfl hv'
                      (by omega) (hu_pushL011 q L) hR' (by omega) (by omega)
                      (fun _ => hcons) hdir hreach
                    exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
                  · -- (d + 1) % 3 = 2 -> mCR -> mCR
                    rw [hm] at hs_match
                    have hsw1 : multiStep target_tm
                        (evalStackCfg ⟨.mCR, L, (.R1, d) :: (.R10, e) :: rest2⟩) (3 * q + 6) =
                        some (encGuardedHalf specL (pushL1 4 lmid) {{2}}>
                          encGuardedHalf specR (decR10 e rest2)) := by
                      change multiStep target_tm
                        (encGuardedHalf specL L {{2}}> encGuardedHalf specR ((.R1, d) :: (.R10, e) :: rest2))
                        (3 * q + 6) = _
                      rw [h1_split 2 (by omega), encL_pushL1, encL_pushL011]
                      exact mstep_add
                        (sweep_C_111 q (encGuardedHalf specL L)
                          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                            encGuardedHalf specR (decR10 e rest2)))
                        (step_C_1110 ((([0, 1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specL L)
                          (encGuardedHalf specR (decR10 e rest2)))
                    have hl1_hu : HalfUpdate specL L (pushL1 4 lmid) 0 (4 + 3 * q) false :=
                      hu_pushL1_4_pushL011 q L
                    cases e with
                    | zero =>
                        cases Option.some.inj hs_match
                        have hR' : HalfUpdate specR ((.R1, d) :: (.R10, 0) :: rest2)
                            rest2 (3 * q + 4) 0 false := by
                          have h := hu_caseA specR [(.R1, d), (.R10, 0)] [] rest2
                          rw [blR_pair_R1_R10, show (d + 1) + 2 * (0 + 1) = 3 * q + 4 by omega] at h
                          exact h
                        have hres := mk_step_RR (s := ⟨.mCR, L, (.R1, d) :: (.R10, 0) :: rest2⟩)
                          (s' := ⟨.mCR, pushL1 4 lmid, rest2⟩) (n := 3 * q + 6)
                          rfl rfl rfl rfl rfl rfl
                          ((evalValid_iff _).mpr ⟨validL_pushL1 4 hlmid_v, validR_tail hR_tail, rfl, rfl⟩)
                          (by omega) hl1_hu hR' (by omega) (by omega)
                          (by dsimp only; rw [blL_pushL1, blL_pushL011]; omega)
                          (fun hf => absurd hf (by decide)) hsw1
                        exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
                    | succ e' =>
                        let l1 := pushL1 4 lmid
                        have hl1_v : validL l1 = true := validL_pushL1 4 hlmid_v
                        have htail := sweep_C_R10_sound l1 e' rest2 hl1_v (validR_decR10 (e' + 1) hR_tail)
                        have hu01 : HalfUpdate specL L (push01 l1) 0 (3 * q + 6) false :=
                          hu_push01_pushL1_4_pushL011 q L
                        cases rest2 with
                        | nil =>
                            cases Option.some.inj hs_match
                            rcases htail with ⟨hv', nt, hnt, _, hret⟩
                            rw [hnt] at hret
                            have hreach := mstep_add hsw1 hret
                            have hR' : HalfUpdate specR [(.R1, d), (.R10, e' + 1)] []
                                (3 * q + 2 * e' + 6) 0 false := by
                              have h := hu_caseA specR [(.R1, d), (.R10, e' + 1)] [] []
                              rw [blR_pair_R1_R10,
                                show (d + 1) + 2 * (e' + 1 + 1) = 3 * q + 2 * e' + 6 by omega] at h
                              exact h
                            have hL'_ex : ∃ wr, HalfUpdate specL L (pushL1 3 (push01Rep e' l1)) 0 wr false ∧
                                wr ≤ 3 * q + 2 * e' + 7 := by
                              cases e' with
                              | zero =>
                                  exact ⟨3 * q + 7, hu_pushL1_3_pushL1_4_pushL011 q L, by omega⟩
                              | succ e'' =>
                                  have hpush : pushL1 3 (rep01List e'' ++ push01 l1) =
                                      (.L1, 2) :: (rep01List e'' ++ push01 l1) := by
                                    cases e'' with
                                    | zero =>
                                        have hp := pushBit0_head_cases (validL_pushL1 1 hl1_v)
                                        rcases hp with he | ⟨_, _, he | he⟩
                                        · exact absurd he push01_ne_nil
                                        · change pushL1 3 (pushBit0 (pushL1 1 l1)) =
                                            (.L1, 2) :: pushBit0 (pushL1 1 l1)
                                          rw [he]; rfl
                                        · change pushL1 3 (pushBit0 (pushL1 1 l1)) =
                                            (.L1, 2) :: pushBit0 (pushL1 1 l1)
                                          rw [he]; rfl
                                    | succ _ => rfl
                                  refine ⟨3 + 2 * e'' + (3 * q + 6), ?_, by omega⟩
                                  change HalfUpdate specL L (pushL1 3 (rep01List e'' ++ push01 l1)) _ _ _
                                  rw [hpush]
                                  have h := hu_prepend_out specL ((.L1, 2) :: rep01List e'') hu01
                                  have hbl : guardedStackBitLen specL ((.L1, 2) :: rep01List e'') =
                                      3 + 2 * e'' := by
                                    change guardedFrameBitLen specL (.L1, 2) +
                                      guardedStackBitLen specL (rep01List e'') = _
                                    rw [blL_L1, blL_rep01List]
                                  rw [hbl] at h; exact h
                            rcases hL'_ex with ⟨wrL, hL', hwrL⟩
                            have hres := mk_step_RR (s := ⟨.mCR, L, [(.R1, d), (.R10, e' + 1)]⟩)
                              (s' := ⟨.mCR, pushL1 3 (push01Rep e' l1), []⟩)
                              (n := 3 * q + 6 + (4 * e' + 3))
                              rfl rfl rfl rfl rfl rfl hv' (by omega) hL' hR'
                              (by omega) (by omega)
                              (by dsimp only; rw [blL_pushL1, blL_push01Rep, blL_pushL1, blL_pushL011]; omega)
                              (fun hf => absurd hf (by decide)) hreach
                            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩
                        | cons r₂ rest3 =>
                            cases Option.some.inj hs_match
                            rcases htail with ⟨hv', nt, hnt, _, hret⟩
                            rw [hnt] at hret
                            have hreach := mstep_add hsw1 hret
                            have hL' : HalfUpdate specL L (push01Rep (e' + 1) l1) 0 (2 * e' + (3 * q + 6)) false := by
                              have h := hu_prepend_out specL (rep01List e') hu01
                              rw [blL_rep01List] at h; exact h
                            have hR' : HalfUpdate specR ((.R1, d) :: (.R10, e' + 1) :: r₂ :: rest3)
                                (r₂ :: rest3) (3 * q + 2 * e' + 6) 0 false := by
                              have h := hu_caseA specR [(.R1, d), (.R10, e' + 1)] [] (r₂ :: rest3)
                              rw [blR_pair_R1_R10,
                                show (d + 1) + 2 * (e' + 1 + 1) = 3 * q + 2 * e' + 6 by omega] at h
                              exact h
                            have hres := mk_step_RR (s := ⟨.mCR, L, (.R1, d) :: (.R10, e' + 1) :: r₂ :: rest3⟩)
                              (s' := ⟨.mCR, push01Rep (e' + 1) l1, r₂ :: rest3⟩)
                              (n := 3 * q + 6 + 4 * (e' + 1))
                              rfl rfl rfl rfl rfl rfl hv' (by omega) hL' hR'
                              (by omega) (by omega)
                              (by dsimp only; rw [blL_push01Rep, blL_pushL1, blL_pushL011]; omega)
                              (fun hf => absurd hf (by decide)) hreach
                            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, hdl, _, hre⟩ => ⟨hj, hdl rfl, hre⟩⟩

private theorem sweep_F_11_L011 (d2 : ℕ) (ls2 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    let k_blk := d2 + 1
    let mm := k_blk / 2
    if k_blk % 2 == 1 then
      multiStep target_tm
        (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L011, d2) :: ls2)) <{{5}}
          encGuardedHalf specR R) (10 * mm + 4) =
        some (((1 : Fin 2) >> encGuardedHalf specL ls2) <{{5}}
          encGuardedHalf specR (pushRO2 (pushR50 mm R)))
    else
      multiStep target_tm
        (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L011, d2) :: ls2)) <{{5}}
          encGuardedHalf specR R) (10 * mm) =
        some (((1 : Fin 2) >> encGuardedHalf specL (pushL1 1 ls2)) <{{5}}
          encGuardedHalf specR (pushR50 mm R)) := by
  by_cases hodd : ((d2 + 1) % 2 == 1) = true
  · rw [if_pos hodd]
    have hmod : (d2 + 1) % 2 = 1 := beq_iff_eq.mp hodd
    have hpow : (([0, 1, 1] : List (Fin 2)) ^ (d2 + 1)) +> encGuardedHalf specL ls2 =
        (([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ ((d2 + 1) / 2)) +>
          ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls2) := by
      have he : ([0, 1, 1] : List (Fin 2)) ^ (d2 + 1) =
          ([0, 1, 1] : List (Fin 2)) ^ (2 * ((d2 + 1) / 2) + 1) :=
        congrArg (fun k => ([0, 1, 1] : List (Fin 2)) ^ k) (by omega)
      rw [he, append_pow_add ([0, 1, 1] : List (Fin 2)) (2 * ((d2 + 1) / 2)) 1,
        repeat_mul_two_011, lb_pow_011_one]
    rw [encL_cons_L011, hpow, encR_pushRO2, encR_pushR50]
    have h1 := sweep_F_11_pairs ((d2 + 1) / 2)
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls2)
      (encGuardedHalf specR R)
    have h2 := step_F_1101 ((1 : Fin 2) >> encGuardedHalf specL ls2)
      ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ ((d2 + 1) / 2)) +> encGuardedHalf specR R)
    exact mstep_add h1 h2
  · rw [if_neg hodd]
    have heven : (d2 + 1) % 2 = 0 := by
      have hf : ((d2 + 1) % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
      have hne : (d2 + 1) % 2 ≠ 1 := beq_eq_false_iff_ne.mp hf
      omega
    have hpow : (([0, 1, 1] : List (Fin 2)) ^ (d2 + 1)) +> encGuardedHalf specL ls2 =
        (([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ ((d2 + 1) / 2)) +> encGuardedHalf specL ls2 := by
      have he : ([0, 1, 1] : List (Fin 2)) ^ (d2 + 1) =
          ([0, 1, 1] : List (Fin 2)) ^ (2 * ((d2 + 1) / 2)) :=
        congrArg (fun k => ([0, 1, 1] : List (Fin 2)) ^ k) (by omega)
      rw [he, repeat_mul_two_011]
    rw [encL_cons_L011, hpow, encL_pushL1, lb_pow_1_one, encR_pushR50]
    exact sweep_F_11_pairs ((d2 + 1) / 2) (encGuardedHalf specL ls2) (encGuardedHalf specR R)

private theorem step_sound_mAL (L : List (TokL × ℕ)) (hL : validL L = true)
    (s' : GuardedStackState StackMode TokL TokR) (hs : stepAL L = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR false (modeIsRight s'.mode)
        0 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0
        L s'.L [] s'.R n ∧
      (modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAL, L, []⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mAL, L, []⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases L with
  | nil =>
      cases Option.some.inj hs
      have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, [], []⟩) 2 =
          some (evalStackCfg ⟨.mCR, [(.L1, 1)], []⟩) := by
        change multiStep target_tm (default <{{0}} default) 2 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> default) {{2}}> default)
        have h := step_A_0 default
        rw [cons_zero_default] at h; exact h
      have hdir := final_dir_to_C (by omega) hreach rfl
      have hres := mk_step_LR (s := ⟨.mAL, [], []⟩) (s' := ⟨.mCR, [(.L1, 1)], []⟩) (n := 2) (cL := 0)
        rfl rfl rfl rfl rfl rfl ((evalValid_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩)
        (by decide) (hu_caseA specL [] [(.L1, 1)] []) (hu_id specR [])
        (by decide) (by decide) (fun hf => absurd hf (by decide))
        (fun hf => absurd hf (by decide)) hdir hreach
      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
  | cons f ls =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          cases d with
          | zero =>
              cases Option.some.inj hs
              have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, (.L0, 0) :: ls, []⟩) 2 =
                  some (evalStackCfg ⟨.mCR, pushL1 2 ls, []⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L0, 0) :: ls) <{{0}} default) 2 =
                  some (encGuardedHalf specL (pushL1 2 ls) {{2}}> default)
                rw [encL_cons_L0, lb_pow_0_one, encL_pushL1]; exact step_A_0 (encGuardedHalf specL ls)
              have hdir := final_dir_to_C (by omega) hreach rfl
              have hres := mk_step_LR (s := ⟨.mAL, (.L0, 0) :: ls, []⟩)
                (s' := ⟨.mCR, pushL1 2 ls, []⟩) (n := 2) (cL := 0)
                rfl rfl rfl rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushL1 2 (validL_tail hL), rfl, rfl, rfl⟩)
                (by decide) (hu_prepend specL [(.L0, 0)] (hu_pushL1 2 ls)) (hu_id specR [])
                (by decide) (by decide) (fun hf => absurd hf (by decide))
                (fun hf => absurd hf (by decide)) hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | succ d' =>
              cases Option.some.inj hs
              have hL' : validL ((.L0, d') :: ls) = true := by
                cases ls with
                | nil => nomatch hL
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
              have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, (.L0, d' + 1) :: ls, []⟩) 2 =
                  some (evalStackCfg ⟨.mCR, (.L1, 1) :: (.L0, d') :: ls, []⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L0, d' + 1) :: ls) <{{0}} default) 2 =
                  some (encGuardedHalf specL ((.L1, 1) :: (.L0, d') :: ls) {{2}}> default)
                rw [encL_cons_L0, lb_pow_0_succ, ← encL_cons_L0, encL_cons_L1]
                exact step_A_0 (encGuardedHalf specL ((.L0, d') :: ls))
              have hdir := final_dir_to_C (by omega) hreach rfl
              have hhuL : HalfUpdate specL ((.L0, d' + 1) :: ls) ((.L1, 1) :: (.L0, d') :: ls)
                  1 2 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                refine Or.inr ⟨[], [(.L1, 1)], .L0, d' + 1, d', ls, rfl, rfl, by decide, ?_, ?_, rfl⟩
                · change 1 = 0 + (d' + 1 - d') * 1 * 1; omega
                · change 2 = 2 + (d' - (d' + 1)) * 1 * 1; omega
              have hres := mk_step_LR (s := ⟨.mAL, (.L0, d' + 1) :: ls, []⟩)
                (s' := ⟨.mCR, (.L1, 1) :: (.L0, d') :: ls, []⟩) (n := 2) (cL := 0)
                rfl rfl rfl rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushL1 2 hL', rfl, rfl, rfl⟩)
                (by omega) hhuL (hu_id specR []) (by omega) (by omega)
                (fun hf => absurd hf (by decide))
                (fun _ => by
                  change 0 + (guardedFrameBitLen specL (.L0, d' + 1) + guardedStackBitLen specL ls) + 0 ≤
                    (guardedFrameBitLen specL (.L1, 1) + (guardedFrameBitLen specL (.L0, d') + guardedStackBitLen specL ls)) + 0
                  rw [blL_L0, blL_L1, blL_L0]; omega) hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
      | L011 =>
          cases d with
          | zero =>
              cases Option.some.inj hs
              have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, (.L011, 0) :: ls, []⟩) 2 =
                  some (evalStackCfg ⟨.mCR, pushL1 4 ls, []⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L011, 0) :: ls) <{{0}} default) 2 =
                  some (encGuardedHalf specL (pushL1 4 ls) {{2}}> default)
                rw [encL_cons_L011, lb_pow_011_one, encL_pushL1]
                exact step_A_0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls)
              have hdir := final_dir_to_C (by omega) hreach rfl
              have hres := mk_step_LR (s := ⟨.mAL, (.L011, 0) :: ls, []⟩)
                (s' := ⟨.mCR, pushL1 4 ls, []⟩) (n := 2) (cL := 0)
                rfl rfl rfl rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushL1 4 (validL_tail hL), rfl, rfl, rfl⟩)
                (by decide) (hu_prepend specL [(.L011, 0)] (hu_pushL1 4 ls)) (hu_id specR [])
                (by decide) (by decide) (fun hf => absurd hf (by decide))
                (fun hf => absurd hf (by decide)) hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | succ d' =>
              cases Option.some.inj hs
              have hL' : validL ((.L011, d') :: ls) = true := by
                cases ls with
                | nil => rfl
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
              have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, (.L011, d' + 1) :: ls, []⟩) 2 =
                  some (evalStackCfg ⟨.mCR, (.L1, 3) :: (.L011, d') :: ls, []⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L011, d' + 1) :: ls) <{{0}} default) 2 =
                  some (encGuardedHalf specL ((.L1, 3) :: (.L011, d') :: ls) {{2}}> default)
                rw [encL_cons_L011, lb_pow_011_succ, ← encL_cons_L011, encL_cons_L1]
                exact step_A_0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L011, d') :: ls))
              have hdir := final_dir_to_C (by omega) hreach rfl
              have hhuL : HalfUpdate specL ((.L011, d' + 1) :: ls) ((.L1, 3) :: (.L011, d') :: ls)
                  3 4 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                refine Or.inr ⟨[], [(.L1, 3)], .L011, d' + 1, d', ls, rfl, rfl, by decide, ?_, ?_, rfl⟩
                · change 3 = 0 + (d' + 1 - d') * 1 * 3; omega
                · change 4 = 4 + (d' - (d' + 1)) * 1 * 3; omega
              have hres := mk_step_LR (s := ⟨.mAL, (.L011, d' + 1) :: ls, []⟩)
                (s' := ⟨.mCR, (.L1, 3) :: (.L011, d') :: ls, []⟩) (n := 2) (cL := 0)
                rfl rfl rfl rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushL1 4 hL', rfl, rfl, rfl⟩)
                (by omega) hhuL (hu_id specR []) (by omega) (by omega)
                (fun hf => absurd hf (by decide))
                (fun _ => by
                  change 0 + (guardedFrameBitLen specL (.L011, d' + 1) + guardedStackBitLen specL ls) + 0 ≤
                    (guardedFrameBitLen specL (.L1, 3) + (guardedFrameBitLen specL (.L011, d') + guardedStackBitLen specL ls)) + 0
                  rw [blL_L011, blL_L1, blL_L011]; omega) hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
      | L1 =>
          match d with
          | 0 =>
              cases Option.some.inj hs
              have hnot : ∀ d' r', ls ≠ (.L1, d') :: r' := fun d' r' hr => by
                rw [hr] at hL; nomatch hL
              have hmk : mkF ls [(.R1, 0), (.R10, 0)] = ⟨.mFL, ls, [(.R1, 0), (.R10, 0)]⟩ := by
                cases ls with
                | nil => rfl
                | cons g rest =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L0 => rfl
                    | L011 => rfl
                    | L1 => exact absurd rfl (hnot dg rest)
              rw [hmk]
              have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, (.L1, 0) :: ls, []⟩) 3 =
                  some (evalStackCfg ⟨.mFL, ls, [(.R1, 0), (.R10, 0)]⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L1, 0) :: ls) <{{0}} default) 3 =
                  some (encGuardedHalf specL ls <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default))
                rw [encL_cons_L1, lb_pow_1_one, cons_zero_default]
                exact step_A_1 (encGuardedHalf specL ls)
              have hres := mk_step_LL (s := ⟨.mAL, (.L1, 0) :: ls, []⟩)
                (s' := ⟨.mFL, ls, [(.R1, 0), (.R10, 0)]⟩) (n := 3) (cL := 0) (cL' := 0)
                rfl rfl rfl rfl rfl rfl
                (by rw [← hmk]; exact mkF_valid (validL_tail hL) rfl)
                (by decide) (hu_caseA specL [(.L1, 0)] [] ls)
                (hu_caseA specR [] [(.R1, 0), (.R10, 0)] []) (by decide) (by decide)
                (Nat.zero_le _) (fun hf => absurd hf (by decide)) hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | 1 =>
              cases Option.some.inj hs
              have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, (.L1, 1) :: ls, []⟩) 3 =
                  some (evalStackCfg ⟨.mF1, ls, [(.R1, 0), (.R10, 0)]⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L1, 1) :: ls) <{{0}} default) 3 =
                  some (((1 : Fin 2) >> encGuardedHalf specL ls) <{{5}}
                    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default))
                rw [encL_cons_L1, cons_zero_default]
                exact step_A_1 ((1 : Fin 2) >> encGuardedHalf specL ls)
              have hres := mk_step_LL (s := ⟨.mAL, (.L1, 1) :: ls, []⟩)
                (s' := ⟨.mF1, ls, [(.R1, 0), (.R10, 0)]⟩) (n := 3) (cL := 0) (cL' := 1)
                rfl rfl rfl rfl (effCushionL_eq .mF1 _) rfl
                ((evalValid_iff _).mpr ⟨validL_tail hL, rfl, rfl, rfl⟩)
                (by decide) (hu_caseA specL [(.L1, 1)] [] ls)
                (hu_caseA specR [] [(.R1, 0), (.R10, 0)] []) (by decide) (by decide)
                (Nat.zero_le _) (fun hf => absurd hf (by decide)) hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | 2 =>
              change stepAL_L1_2 ls = some s' at hs
              cases ls with
              | nil => nomatch hs
              | cons g2 ls2 =>
                  rcases g2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => nomatch hL
                  | L0 =>
                      cases d2 with
                      | succ _ => nomatch hs
                      | zero =>
                          cases ls2 with
                          | nil => nomatch hs
                          | cons g3 ls3 =>
                              rcases g3 with ⟨t3, d3⟩
                              cases t3 with
                              | L0 => nomatch hs
                              | L011 => nomatch hs
                              | L1 =>
                                  cases d3 with
                                  | succ _ => nomatch hs
                                  | zero =>
                                      cases Option.some.inj hs
                                      have hv_ls3 : validL ls3 = true :=
                                        validL_tail (validL_tail (validL_tail hL))
                                      have hnot3 : ∀ d' r', ls3 ≠ (.L1, d') :: r' := fun d' r' hr => by
                                        have ht := validL_tail (validL_tail hL)
                                        rw [hr] at ht; nomatch ht
                                      have hmk : mkF ls3 [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)] =
                                          ⟨.mFL, ls3, [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)]⟩ := by
                                        cases ls3 with
                                        | nil => rfl
                                        | cons g rest =>
                                            rcases g with ⟨tg, dg⟩
                                            cases tg with
                                            | L0 => rfl
                                            | L011 => rfl
                                            | L1 => exact absurd rfl (hnot3 dg rest)
                                      rw [hmk]
                                      have hreach : multiStep target_tm
                                          (evalStackCfg ⟨.mAL, (.L1, 2) :: (.L0, 0) :: (.L1, 0) :: ls3, []⟩) 7 =
                                          some (evalStackCfg ⟨.mFL, ls3, [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)]⟩) := by
                                        change multiStep target_tm
                                          (encGuardedHalf specL ((.L1, 2) :: (.L0, 0) :: (.L1, 0) :: ls3) <{{0}} default) 7 =
                                          some (encGuardedHalf specL ls3 <{{5}}
                                            encGuardedHalf specR [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)])
                                        rw [encL_cons_L1 2, encL_cons_L0 0, encL_cons_L1 0, encR_const_2_10_1_10]
                                        exact mstep_add
                                          (step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls3))
                                          (step_F_1101 (encGuardedHalf specL ls3) ((1 : Fin 2) >> (1 : Fin 2) >> default))
                                      have hres := mk_step_LL
                                        (s := ⟨.mAL, (.L1, 2) :: (.L0, 0) :: (.L1, 0) :: ls3, []⟩)
                                        (s' := ⟨.mFL, ls3, [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)]⟩)
                                        (n := 7) (cL := 0) (cL' := 0) rfl rfl rfl rfl rfl rfl
                                        (by rw [← hmk]; exact mkF_valid hv_ls3 rfl)
                                        (by decide)
                                        (hu_caseA specL [(.L1, 2), (.L0, 0), (.L1, 0)] [] ls3)
                                        (hu_caseA specR [] [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)] [])
                                        (by decide) (by decide) (Nat.zero_le _)
                                        (fun hf => absurd hf (by decide)) hreach
                                      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
                  | L011 =>
                      have hbase := step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L011, d2) :: ls2))
                      have hrt : encGuardedHalf specR [(.R1, 0), (.R10, 0)] =
                          (1 : Fin 2) >> (1 : Fin 2) >> default := by
                        change (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default = _; rw [cons_zero_default]
                      have hsw := sweep_F_11_L011 d2 ls2 [(.R1, 0), (.R10, 0)]
                      rw [stepAL_L1_2_L011] at hs
                      by_cases hodd : ((d2 + 1) % 2 == 1) = true
                      · rw [if_pos hodd] at hs
                        cases Option.some.inj hs
                        rw [if_pos hodd] at hsw
                        rw [hrt] at hsw
                        have hreach := mstep_add hbase hsw
                        have hmod : (d2 + 1) % 2 = 1 := beq_iff_eq.mp hodd
                        let mm := (d2 + 1) / 2
                        have hR' : HalfUpdate specR [] (pushRO2 (pushR50 mm [(.R1, 0), (.R10, 0)]))
                            0 (guardedStackBitLen specR (pushRO2 (pushR50 mm [(.R1, 0), (.R10, 0)]))) false :=
                          Or.inl ⟨[], pushRO2 (pushR50 mm [(.R1, 0), (.R10, 0)]), [], rfl,
                            (List.append_nil _).symm, rfl, rfl, rfl⟩
                        have hblR : guardedStackBitLen specR (pushRO2 (pushR50 mm [(.R1, 0), (.R10, 0)])) =
                            6 * mm + 7 := by rw [blR_pushRO2, blR_pushR50]; change 3 + 6 * mm + 4 = _; omega
                        have hblL : guardedStackBitLen specL [(.L1, 2), (.L011, d2)] = 3 + 3 * (d2 + 1) := by
                          change 3 + (guardedFrameBitLen specL (.L011, d2) + 0) = _
                          rw [blL_L011]; omega
                        have hv' : evalOneSidedValid guardSpec
                            ⟨.mF1, ls2, pushRO2 (pushR50 mm [(.R1, 0), (.R10, 0)])⟩ = true :=
                          (evalValid_iff _).mpr ⟨validL_tail (validL_tail hL),
                            validR_pushRO2 (validR_pushR50 mm rfl), rfl, rfl⟩
                        have hres := mk_step_LL (s := ⟨.mAL, (.L1, 2) :: (.L011, d2) :: ls2, []⟩)
                          (s' := ⟨.mF1, ls2, pushRO2 (pushR50 mm [(.R1, 0), (.R10, 0)])⟩)
                          (n := 3 + (10 * mm + 4)) (cL := 0) (cL' := 1)
                          rfl rfl rfl rfl (effCushionL_eq .mF1 _) rfl hv' (by omega)
                          (hu_caseA specL [(.L1, 2), (.L011, d2)] [] ls2) hR'
                          (by rw [hblL]; omega)
                          (by rw [hblR]; change 0 + (6 * mm + 7) ≤ 3 + (10 * mm + 4) + 16; omega)
                          (Nat.zero_le _) (fun hf => absurd hf (by decide)) hreach
                        exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
                      · rw [if_neg hodd] at hs
                        cases Option.some.inj hs
                        have hf : ((d2 + 1) % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
                        rw [if_neg hodd] at hsw
                        rw [hrt] at hsw
                        have hreach := mstep_add hbase hsw
                        have hne : (d2 + 1) % 2 ≠ 1 := beq_eq_false_iff_ne.mp hf
                        let mm := (d2 + 1) / 2
                        have hL' := hu_prepend specL [(.L1, 2), (.L011, d2)] (hu_pushL1 1 ls2)
                        have hR' : HalfUpdate specR [] (pushR50 mm [(.R1, 0), (.R10, 0)])
                            0 (guardedStackBitLen specR (pushR50 mm [(.R1, 0), (.R10, 0)])) false :=
                          Or.inl ⟨[], pushR50 mm [(.R1, 0), (.R10, 0)], [], rfl,
                            (List.append_nil _).symm, rfl, rfl, rfl⟩
                        have hblR : guardedStackBitLen specR (pushR50 mm [(.R1, 0), (.R10, 0)]) =
                            6 * mm + 3 := by rw [blR_pushR50]; change 3 + 6 * mm = _; omega
                        have hblL : guardedStackBitLen specL [(.L1, 2), (.L011, d2)] = 3 + 3 * (d2 + 1) := by
                          change 3 + (guardedFrameBitLen specL (.L011, d2) + 0) = _
                          rw [blL_L011]; omega
                        have hv' : evalOneSidedValid guardSpec
                            ⟨.mF1, pushL1 1 ls2, pushR50 mm [(.R1, 0), (.R10, 0)]⟩ = true :=
                          (evalValid_iff _).mpr ⟨validL_pushL1 1 (validL_tail (validL_tail hL)),
                            validR_pushR50 mm rfl, rfl, rfl⟩
                        have hres := mk_step_LL (s := ⟨.mAL, (.L1, 2) :: (.L011, d2) :: ls2, []⟩)
                          (s' := ⟨.mF1, pushL1 1 ls2, pushR50 mm [(.R1, 0), (.R10, 0)]⟩)
                          (n := 3 + 10 * mm) (cL := 0) (cL' := 1)
                          rfl rfl rfl rfl (effCushionL_eq .mF1 _) rfl hv' (by omega)
                          hL' hR' (by rw [hblL]; omega)
                          (by rw [hblR]; omega)
                          (Nat.zero_le _) (fun hf => absurd hf (by decide)) hreach
                        exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | 3 =>
              cases Option.some.inj hs
              have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, (.L1, 3) :: ls, []⟩) 6 =
                  some (evalStackCfg ⟨.mCR, pushBit0 ls, [(.R10, 0), (.R1, 0), (.R10, 0)]⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L1, 3) :: ls) <{{0}} default) 6 =
                  some (encGuardedHalf specL (pushBit0 ls) {{2}}>
                    encGuardedHalf specR [(.R10, 0), (.R1, 0), (.R10, 0)])
                rw [encL_cons_L1 3 ls, encL_pushBit0, encR_const_10_1_10]
                exact mstep_add
                  (step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls))
                  (step_F_111 (encGuardedHalf specL ls) ((1 : Fin 2) >> (1 : Fin 2) >> default))
              have hdir := final_dir_to_C (by omega) hreach rfl
              rcases hu_pushBit0 ls with ⟨rd, wr, p, hbu, hrd, hwr, _⟩
              have hL' := hu_prepend specL [(.L1, 3)] hbu
              have hR' := hu_caseA specR [] [(.R10, 0), (.R1, 0), (.R10, 0)] []
              have hres := mk_step_LR (s := ⟨.mAL, (.L1, 3) :: ls, []⟩)
                (s' := ⟨.mCR, pushBit0 ls, [(.R10, 0), (.R1, 0), (.R10, 0)]⟩) (n := 6) (cL := 0)
                rfl rfl rfl rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushBit0 (validL_tail hL), rfl, rfl, rfl⟩)
                (by omega) hL' hR' (by change 4 + rd + 0 ≤ 22; omega) (by change wr + 5 ≤ 22; omega)
                (fun hf => absurd hf (by decide))
                (fun _ => by
                  rw [blL_pushBit0_le]
                  cases ls with
                  | nil => change 0 + (4 + 0) + 0 ≤ 0 + 5; omega
                  | cons f r =>
                      change 0 + (4 + guardedStackBitLen specL (f :: r)) + 0 ≤
                        (guardedStackBitLen specL (f :: r) + 1) + 5
                      omega)
                hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | d' + 4 =>
              cases Option.some.inj hs
              have hLv : validL ((.L1, d') :: ls) = true := by
                cases ls with
                | nil => rfl
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
              have hreach : multiStep target_tm (evalStackCfg ⟨.mAL, (.L1, d' + 4) :: ls, []⟩) 6 =
                  some (evalStackCfg ⟨.mCR, pushBit0 ((.L1, d') :: ls), [(.R10, 0), (.R1, 0), (.R10, 0)]⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L1, d' + 4) :: ls) <{{0}} default) 6 =
                  some (encGuardedHalf specL (pushBit0 ((.L1, d') :: ls)) {{2}}>
                    encGuardedHalf specR [(.R10, 0), (.R1, 0), (.R10, 0)])
                rw [encL_cons_L1 (d' + 4) ls, encL_pushBit0, encL_cons_L1 d' ls,
                  show d' + 4 + 1 = 4 + (d' + 1) by omega,
                  append_pow_add ([1] : List (Fin 2)) 4 (d' + 1), encR_const_10_1_10]
                exact mstep_add
                  (step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    ((([1] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specL ls)))
                  (step_F_111 ((([1] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specL ls)
                    ((1 : Fin 2) >> (1 : Fin 2) >> default))
              have hdir := final_dir_to_C (by omega) hreach rfl
              rcases hu_AL_L1_d4 d' ls with ⟨rdL, wrL, pL, hL', hrdL, hwrL⟩
              have hres := mk_step_LR (s := ⟨.mAL, (.L1, d' + 4) :: ls, []⟩)
                (s' := ⟨.mCR, pushBit0 ((.L1, d') :: ls), [(.R10, 0), (.R1, 0), (.R10, 0)]⟩)
                (n := 6) (cL := 0) rfl rfl rfl rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushBit0 hLv, rfl, rfl, rfl⟩)
                (by decide) hL' (hu_caseA specR [] [(.R10, 0), (.R1, 0), (.R10, 0)] [])
                (by change rdL + 0 ≤ 6 + 16; omega) (by change wrL + 5 ≤ 6 + 16; omega)
                (fun hf => absurd hf (by decide))
                (fun _ => by
                  rw [blL_pushBit0_le]
                  change 0 + (guardedFrameBitLen specL (.L1, d' + 4) + guardedStackBitLen specL ls) + 0 ≤
                    (guardedFrameBitLen specL (.L1, d') + guardedStackBitLen specL ls + 1) + 5
                  rw [blL_L1, blL_L1]; omega)
                hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩

private theorem step_sound_mFL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hL : validL L = true) (hR : validR R = true)
    (hhL : okHeadL .mFL L = true)
    (s' : GuardedStackState StackMode TokL TokR) (hs : stepFL L R = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR false (modeIsRight s'.mode)
        0 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0
        L s'.L R s'.R n ∧
      (modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mFL, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases L with
  | nil =>
      cases Option.some.inj hs
      have hreach : multiStep target_tm (evalStackCfg ⟨.mFL, [], R⟩) 3 =
          some (evalStackCfg ⟨.mCR, [(.L1, 1)], R⟩) := by
        change multiStep target_tm (default <{{5}} encGuardedHalf specR R) 3 =
          some (((1 : Fin 2) >> (1 : Fin 2) >> default) {{2}}> encGuardedHalf specR R)
        have h := step_F_00 default (encGuardedHalf specR R)
        rw [cons_zero_default, cons_zero_default] at h; exact h
      have hdir := final_dir_to_C (by omega) hreach rfl
      have hres := mk_step_LR (s := ⟨.mFL, [], R⟩) (s' := ⟨.mCR, [(.L1, 1)], R⟩)
        (n := 3) (cL := 0) rfl rfl rfl rfl rfl rfl
        ((evalValid_iff _).mpr ⟨rfl, hR, rfl, rfl⟩)
        (by decide) (hu_caseA specL [] [(.L1, 1)] []) (hu_id specR R)
        (by decide) (by decide) (fun hf => absurd hf (by decide))
        (fun hf => absurd hf (by decide)) hdir hreach
      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
  | cons f ls =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => nomatch hhL
      | L0 =>
          match d with
          | 0 =>
              cases ls with
              | nil => nomatch hL
              | cons g ls2 =>
                  rcases g with ⟨t2, d2⟩
                  cases t2 with
                  | L0 => nomatch hL
                  | L1 =>
                      have hd2 : d2 = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hL).1
                      subst hd2
                      cases Option.some.inj hs
                      have hnot : ∀ d' r', ls2 ≠ (.L1, d') :: r' := fun d' r' hr => by
                        have ht := validL_tail hL; rw [hr] at ht; nomatch ht
                      have hmk : mkF ls2 (bumpR2 R) = ⟨.mFL, ls2, bumpR2 R⟩ := by
                        cases ls2 with
                        | nil => rfl
                        | cons h rest =>
                            rcases h with ⟨th, dh⟩
                            cases th with
                            | L0 => rfl
                            | L011 => rfl
                            | L1 => exact absurd rfl (hnot dh rest)
                      rw [hmk]
                      have hreach : multiStep target_tm (evalStackCfg ⟨.mFL, (.L0, 0) :: (.L1, 0) :: ls2, R⟩) 4 =
                          some (evalStackCfg ⟨.mFL, ls2, bumpR2 R⟩) := by
                        change multiStep target_tm
                          (encGuardedHalf specL ((.L0, 0) :: (.L1, 0) :: ls2) <{{5}} encGuardedHalf specR R) 4 =
                          some (encGuardedHalf specL ls2 <{{5}} encGuardedHalf specR (bumpR2 R))
                        rw [encL_cons_L0, lb_pow_0_one, encL_cons_L1, lb_pow_1_one, encR_bumpR2]
                        exact step_F_01 (encGuardedHalf specL ls2) (encGuardedHalf specR R)
                      rcases hu_bumpR2 R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
                      have hblR : guardedStackBitLen specR R < guardedStackBitLen specR (bumpR2 R) := by
                        have hge := blR_bumpR2_ge R; omega
                      have hres := mk_step_LL (s := ⟨.mFL, (.L0, 0) :: (.L1, 0) :: ls2, R⟩)
                        (s' := ⟨.mFL, ls2, bumpR2 R⟩) (n := 4) (cL := 0) (cL' := 0)
                        rfl rfl rfl rfl rfl rfl
                        (by rw [← hmk]; exact mkF_valid (validL_tail (validL_tail hL)) (validR_bumpR2 hR))
                        (by decide) (hu_caseA specL [(.L0, 0), (.L1, 0)] [] ls2) hR'
                        (by change 2 + rdR ≤ 4 + 16; omega) (by change 0 + wrR ≤ 4 + 16; omega)
                        (Nat.le_of_lt hblR) (fun _ => hblR) hreach
                      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
                  | L011 =>
                      cases d2 with
                      | zero =>
                          cases Option.some.inj hs
                          have hreach : multiStep target_tm
                              (evalStackCfg ⟨.mFL, (.L0, 0) :: (.L011, 0) :: ls2, R⟩) 3 =
                              some (evalStackCfg ⟨.mCR, pushL1 4 ls2, R⟩) := by
                            change multiStep target_tm
                              (encGuardedHalf specL ((.L0, 0) :: (.L011, 0) :: ls2) <{{5}} encGuardedHalf specR R) 3 =
                              some (encGuardedHalf specL (pushL1 4 ls2) {{2}}> encGuardedHalf specR R)
                            rw [encL_cons_L0, lb_pow_0_one, encL_cons_L011, lb_pow_011_one, encL_pushL1]
                            exact step_F_00 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls2)
                              (encGuardedHalf specR R)
                          have hdir := final_dir_to_C (by omega) hreach rfl
                          have hres := mk_step_LR (s := ⟨.mFL, (.L0, 0) :: (.L011, 0) :: ls2, R⟩)
                            (s' := ⟨.mCR, pushL1 4 ls2, R⟩) (n := 3) (cL := 0)
                            rfl rfl rfl rfl rfl rfl
                            ((evalValid_iff _).mpr ⟨validL_pushL1 4 (validL_tail (validL_tail hL)), hR, rfl, rfl⟩)
                            (by decide) (hu_prepend specL [(.L0, 0), (.L011, 0)] (hu_pushL1 4 ls2))
                            (hu_id specR R) (by decide) (by decide)
                            (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) hdir hreach
                          exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
                      | succ d2' =>
                          cases Option.some.inj hs
                          have hL' : validL ((.L011, d2') :: ls2) = true := by
                            have ht := validL_tail hL
                            cases ls2 with
                            | nil => rfl
                            | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact ht
                          have hreach : multiStep target_tm
                              (evalStackCfg ⟨.mFL, (.L0, 0) :: (.L011, d2' + 1) :: ls2, R⟩) 3 =
                              some (evalStackCfg ⟨.mCR, (.L1, 3) :: (.L011, d2') :: ls2, R⟩) := by
                            change multiStep target_tm
                              (encGuardedHalf specL ((.L0, 0) :: (.L011, d2' + 1) :: ls2) <{{5}} encGuardedHalf specR R) 3 =
                              some (encGuardedHalf specL ((.L1, 3) :: (.L011, d2') :: ls2) {{2}}> encGuardedHalf specR R)
                            rw [encL_cons_L0, lb_pow_0_one, encL_cons_L011, lb_pow_011_succ,
                              ← encL_cons_L011, encL_cons_L1]
                            exact step_F_00 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L011, d2') :: ls2))
                              (encGuardedHalf specR R)
                          have hdir := final_dir_to_C (by omega) hreach rfl
                          have hhuL : HalfUpdate specL ((.L0, 0) :: (.L011, d2' + 1) :: ls2)
                              ((.L1, 3) :: (.L011, d2') :: ls2) 4 4 (decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1)) := by
                            refine Or.inr ⟨[(.L0, 0)], [(.L1, 3)], .L011, d2' + 1, d2', ls2, rfl, rfl,
                              by decide, ?_, ?_, rfl⟩
                            · change 4 = 1 + (d2' + 1 - d2') * 1 * 3; omega
                            · change 4 = 4 + (d2' - (d2' + 1)) * 1 * 3; omega
                          have hres := mk_step_LR (s := ⟨.mFL, (.L0, 0) :: (.L011, d2' + 1) :: ls2, R⟩)
                            (s' := ⟨.mCR, (.L1, 3) :: (.L011, d2') :: ls2, R⟩) (n := 3) (cL := 0)
                            rfl rfl rfl rfl rfl rfl
                            ((evalValid_iff _).mpr ⟨validL_pushL1 4 hL', hR, rfl, rfl⟩)
                            (by omega) hhuL (hu_id specR R) (by omega) (by omega)
                            (fun hf => absurd hf (by decide))
                            (fun _ => by
                              change 0 + (1 + (guardedFrameBitLen specL (.L011, d2' + 1) + guardedStackBitLen specL ls2)) +
                                  guardedStackBitLen specR R ≤
                                (4 + (guardedFrameBitLen specL (.L011, d2') + guardedStackBitLen specL ls2)) +
                                  guardedStackBitLen specR R
                              rw [blL_L011, blL_L011]; omega) hdir hreach
                          exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | 1 =>
              cases Option.some.inj hs
              have hreach : multiStep target_tm (evalStackCfg ⟨.mFL, (.L0, 1) :: ls, R⟩) 3 =
                  some (evalStackCfg ⟨.mCR, pushL1 2 ls, R⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L0, 1) :: ls) <{{5}} encGuardedHalf specR R) 3 =
                  some (encGuardedHalf specL (pushL1 2 ls) {{2}}> encGuardedHalf specR R)
                rw [encL_cons_L0, encL_pushL1]
                exact step_F_00 (encGuardedHalf specL ls) (encGuardedHalf specR R)
              have hdir := final_dir_to_C (by omega) hreach rfl
              have hres := mk_step_LR (s := ⟨.mFL, (.L0, 1) :: ls, R⟩)
                (s' := ⟨.mCR, pushL1 2 ls, R⟩) (n := 3) (cL := 0)
                rfl rfl rfl rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushL1 2 (validL_tail hL), hR, rfl, rfl⟩)
                (by decide) (hu_prepend specL [(.L0, 1)] (hu_pushL1 2 ls)) (hu_id specR R)
                (by decide) (by decide) (fun hf => absurd hf (by decide))
                (fun hf => absurd hf (by decide)) hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | d' + 2 =>
              cases Option.some.inj hs
              have hL' : validL ((.L0, d') :: ls) = true := by
                cases ls with
                | nil => nomatch hL
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
              have hreach : multiStep target_tm (evalStackCfg ⟨.mFL, (.L0, d' + 2) :: ls, R⟩) 3 =
                  some (evalStackCfg ⟨.mCR, (.L1, 1) :: (.L0, d') :: ls, R⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L0, d' + 2) :: ls) <{{5}} encGuardedHalf specR R) 3 =
                  some (encGuardedHalf specL ((.L1, 1) :: (.L0, d') :: ls) {{2}}> encGuardedHalf specR R)
                rw [encL_cons_L0, show d' + 2 + 1 = 2 + (d' + 1) by omega,
                  append_pow_add ([0] : List (Fin 2)) 2 (d' + 1),
                  ← encL_cons_L0, encL_cons_L1]
                exact step_F_00 (encGuardedHalf specL ((.L0, d') :: ls)) (encGuardedHalf specR R)
              have hdir := final_dir_to_C (by omega) hreach rfl
              have hhuL : HalfUpdate specL ((.L0, d' + 2) :: ls) ((.L1, 1) :: (.L0, d') :: ls)
                  2 2 (decide (d' < d' + 2 ∧ 2 ≤ d' + 2)) := by
                refine Or.inr ⟨[], [(.L1, 1)], .L0, d' + 2, d', ls, rfl, rfl, by decide, ?_, ?_, rfl⟩
                · change 2 = 0 + (d' + 2 - d') * 1 * 1; omega
                · change 2 = 2 + (d' - (d' + 2)) * 1 * 1; omega
              have hres := mk_step_LR (s := ⟨.mFL, (.L0, d' + 2) :: ls, R⟩)
                (s' := ⟨.mCR, (.L1, 1) :: (.L0, d') :: ls, R⟩) (n := 3) (cL := 0)
                rfl rfl rfl rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushL1 2 hL', hR, rfl, rfl⟩)
                (by omega) hhuL (hu_id specR R) (by omega) (by omega)
                (fun hf => absurd hf (by decide))
                (fun _ => by
                  change 0 + (guardedFrameBitLen specL (.L0, d' + 2) + guardedStackBitLen specL ls) +
                      guardedStackBitLen specR R ≤
                    (2 + (guardedFrameBitLen specL (.L0, d') + guardedStackBitLen specL ls)) +
                      guardedStackBitLen specR R
                  rw [blL_L0, blL_L0]; omega) hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
      | L011 =>
          cases d with
          | zero =>
              cases Option.some.inj hs
              have hreach : multiStep target_tm (evalStackCfg ⟨.mFL, (.L011, 0) :: ls, R⟩) 4 =
                  some (evalStackCfg ⟨.mF1, ls, bumpR2 R⟩) := by
                change multiStep target_tm (encGuardedHalf specL ((.L011, 0) :: ls) <{{5}} encGuardedHalf specR R) 4 =
                  some (((1 : Fin 2) >> encGuardedHalf specL ls) <{{5}} encGuardedHalf specR (bumpR2 R))
                rw [encL_cons_L011, lb_pow_011_one, encR_bumpR2]
                exact step_F_01 ((1 : Fin 2) >> encGuardedHalf specL ls) (encGuardedHalf specR R)
              rcases hu_bumpR2 R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
              have hblR : guardedStackBitLen specR R < guardedStackBitLen specR (bumpR2 R) := by
                have hge := blR_bumpR2_ge R; omega
              have hres := mk_step_LL (s := ⟨.mFL, (.L011, 0) :: ls, R⟩)
                (s' := ⟨.mF1, ls, bumpR2 R⟩) (n := 4) (cL := 0) (cL' := 1)
                rfl rfl rfl rfl (effCushionL_eq .mF1 _) rfl
                ((evalValid_iff _).mpr ⟨validL_tail hL, validR_bumpR2 hR, rfl, rfl⟩)
                (by decide) (hu_caseA specL [(.L011, 0)] [] ls) hR'
                (by change 3 + rdR ≤ 4 + 16; omega) (by change 0 + wrR ≤ 4 + 16; omega)
                (Nat.le_of_lt hblR) (fun _ => hblR) hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | succ d' =>
              have hfirst : multiStep target_tm
                  (evalStackCfg ⟨.mFL, (.L011, d' + 1) :: ls, R⟩) 10 =
                  some (((1 : Fin 2) >> (1 : Fin 2) >>
                    ((([0, 1, 1] : List (Fin 2)) ^ d') +> encGuardedHalf specL ls)) <{{5}}
                      encGuardedHalf specR (bumpR4 R)) := by
                change multiStep target_tm
                  (encGuardedHalf specL ((.L011, d' + 1) :: ls) <{{5}} encGuardedHalf specR R) 10 = _
                rw [encL_cons_L011, show d' + 1 + 1 = 2 + d' by omega,
                  append_pow_add ([0, 1, 1] : List (Fin 2)) 2 d', encR_bumpR4]
                exact mstep_add
                  (step_F_01 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    ((([0, 1, 1] : List (Fin 2)) ^ d') +> encGuardedHalf specL ls))
                    (encGuardedHalf specR R))
                  (step_F_10 ((1 : Fin 2) >> (1 : Fin 2) >>
                    ((([0, 1, 1] : List (Fin 2)) ^ d') +> encGuardedHalf specL ls))
                    ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R))
              let mm := (d' + 2) / 2
              rw [stepFL_L011_succ] at hs
              by_cases heven : ((d' + 2) % 2 == 0) = true
              · rw [if_pos heven] at hs
                cases Option.some.inj hs
                have hmod : (d' + 2) % 2 = 0 := beq_iff_eq.mp heven
                have hd' : d' = 2 * (mm - 1) := by omega
                have hreach : multiStep target_tm
                    (evalStackCfg ⟨.mFL, (.L011, d' + 1) :: ls, R⟩) (10 + 10 * (mm - 1)) =
                    some (evalStackCfg ⟨.mF1, pushL1 1 ls, pushR50 (mm - 1) (bumpR4 R)⟩) := by
                  have hpow : (([0, 1, 1] : List (Fin 2)) ^ d') +> encGuardedHalf specL ls =
                      (([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ (mm - 1)) +> encGuardedHalf specL ls := by
                    have he : ([0, 1, 1] : List (Fin 2)) ^ d' =
                        ([0, 1, 1] : List (Fin 2)) ^ (2 * (mm - 1)) :=
                      congrArg (fun k => ([0, 1, 1] : List (Fin 2)) ^ k) hd'
                    rw [he, repeat_mul_two_011]
                  have hfirst' := hfirst
                  rw [hpow] at hfirst'
                  have h2 := sweep_F_11_pairs (mm - 1) (encGuardedHalf specL ls)
                    (encGuardedHalf specR (bumpR4 R))
                  have hm := mstep_add hfirst' h2
                  rw [← encR_pushR50 (mm - 1) (bumpR4 R)] at hm
                  have hl1 : (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls =
                      (1 : Fin 2) >> encGuardedHalf specL (pushL1 1 ls) := by
                    rw [encL_pushL1]; rfl
                  rw [hl1] at hm; exact hm
                rcases hu_pushR50_bumpR4 (mm - 1) R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
                have hblR : guardedStackBitLen specR R <
                    guardedStackBitLen specR (pushR50 (mm - 1) (bumpR4 R)) := by
                  rw [blR_pushR50]; have hge := blR_bumpR4_ge R; omega
                have hblL : guardedStackBitLen specL [(.L011, d' + 1)] = 3 * (d' + 2) := by
                  change guardedFrameBitLen specL (.L011, d' + 1) + 0 = _
                  rw [blL_L011]; omega
                have hres := mk_step_LL (s := ⟨.mFL, (.L011, d' + 1) :: ls, R⟩)
                  (s' := ⟨.mF1, pushL1 1 ls, pushR50 (mm - 1) (bumpR4 R)⟩)
                  (n := 10 + 10 * (mm - 1)) (cL := 0) (cL' := 1)
                  rfl rfl rfl rfl (effCushionL_eq .mF1 _) rfl
                  ((evalValid_iff _).mpr ⟨validL_pushL1 1 (validL_tail hL),
                    validR_pushR50 (mm - 1) (validR_bumpR4 hR), rfl, rfl⟩)
                  (by omega) (hu_prepend specL [(.L011, d' + 1)] (hu_pushL1 1 ls)) hR'
                  (by rw [hblL]; omega) (by omega) (Nat.le_of_lt hblR) (fun _ => hblR) hreach
                exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
              · rw [if_neg heven] at hs
                cases Option.some.inj hs
                have hf : ((d' + 2) % 2 == 0) = false := Bool.eq_false_iff.mpr heven
                have hne : (d' + 2) % 2 ≠ 0 := beq_eq_false_iff_ne.mp hf
                have hd' : d' = 2 * (mm - 1) + 1 := by omega
                have hreach : multiStep target_tm
                    (evalStackCfg ⟨.mFL, (.L011, d' + 1) :: ls, R⟩) (10 + (10 * (mm - 1) + 4)) =
                    some (evalStackCfg ⟨.mF1, ls, pushRO2 (pushR50 (mm - 1) (bumpR4 R))⟩) := by
                  have hpow : (([0, 1, 1] : List (Fin 2)) ^ d') +> encGuardedHalf specL ls =
                      (([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ (mm - 1)) +>
                        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls) := by
                    have he : ([0, 1, 1] : List (Fin 2)) ^ d' =
                        ([0, 1, 1] : List (Fin 2)) ^ (2 * (mm - 1) + 1) :=
                      congrArg (fun k => ([0, 1, 1] : List (Fin 2)) ^ k) hd'
                    rw [he, append_pow_add ([0, 1, 1] : List (Fin 2)) (2 * (mm - 1)) 1,
                      repeat_mul_two_011, lb_pow_011_one]
                  have hfirst' := hfirst
                  rw [hpow] at hfirst'
                  have h2 := sweep_F_11_pairs (mm - 1)
                    ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls)
                    (encGuardedHalf specR (bumpR4 R))
                  have h3 := step_F_1101 ((1 : Fin 2) >> encGuardedHalf specL ls)
                    ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (mm - 1)) +> encGuardedHalf specR (bumpR4 R))
                  have hm := mstep_add hfirst' (mstep_add h2 h3)
                  rw [← encR_pushR50 (mm - 1) (bumpR4 R), ← encR_pushRO2] at hm
                  exact hm
                rcases hu_pushR50_bumpR4 (mm - 1) R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
                have hR'' : HalfUpdate specR R (pushRO2 (pushR50 (mm - 1) (bumpR4 R))) rdR (4 + wrR) pR := by
                  have hpush : pushRO2 (pushR50 (mm - 1) (bumpR4 R)) =
                      (.R1, 1) :: (.R10, 0) :: pushR50 (mm - 1) (bumpR4 R) :=
                    pushRO2_eq_of_not_R10 (pushR50_not_R10 (mm - 1) (bumpR4_not_R10 R))
                  rw [hpush]; exact hu_prepend_out specR [(.R1, 1), (.R10, 0)] hR'
                have hblR : guardedStackBitLen specR R <
                    guardedStackBitLen specR (pushRO2 (pushR50 (mm - 1) (bumpR4 R))) := by
                  rw [blR_pushRO2, blR_pushR50]; have hge := blR_bumpR4_ge R; omega
                have hblL : guardedStackBitLen specL [(.L011, d' + 1)] = 3 * (d' + 2) := by
                  change guardedFrameBitLen specL (.L011, d' + 1) + 0 = _
                  rw [blL_L011]; omega
                have hres := mk_step_LL (s := ⟨.mFL, (.L011, d' + 1) :: ls, R⟩)
                  (s' := ⟨.mF1, ls, pushRO2 (pushR50 (mm - 1) (bumpR4 R))⟩)
                  (n := 10 + (10 * (mm - 1) + 4)) (cL := 0) (cL' := 1)
                  rfl rfl rfl rfl (effCushionL_eq .mF1 _) rfl
                  ((evalValid_iff _).mpr ⟨validL_tail hL,
                    validR_pushRO2 (validR_pushR50 (mm - 1) (validR_bumpR4 hR)), rfl, rfl⟩)
                  (by omega) (hu_caseA specL [(.L011, d' + 1)] [] ls) hR''
                  (by rw [hblL]; omega)
                  (by change 0 + (4 + wrR) ≤ 10 + (10 * (mm - 1) + 4) + 16; omega)
                  (Nat.le_of_lt hblR) (fun _ => hblR) hreach
                exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩

private theorem step_sound_mF1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hL : validL L = true) (hR : validR R = true)
    (s' : GuardedStackState StackMode TokL TokR) (hs : stepF1 L R = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR false (modeIsRight s'.mode)
        1 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0
        L s'.L R s'.R n ∧
      (modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mF1, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mF1, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases L with
  | nil =>
      cases Option.some.inj hs
      have hreach : multiStep target_tm (evalStackCfg ⟨.mF1, [], R⟩) 6 =
          some (evalStackCfg ⟨.mFL, [], bumpR2 R⟩) := by
        change multiStep target_tm (((1 : Fin 2) >> default) <{{5}} encGuardedHalf specR R) 6 =
          some (default <{{5}} encGuardedHalf specR (bumpR2 R))
        have h := step_F_10 default (encGuardedHalf specR R)
        rw [cons_zero_default] at h
        rw [encR_bumpR2]; exact h
      rcases hu_bumpR2 R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
      have hblR : guardedStackBitLen specR R < guardedStackBitLen specR (bumpR2 R) := by
        have hge := blR_bumpR2_ge R; omega
      have hres := mk_step_LL (s := ⟨.mF1, [], R⟩) (s' := ⟨.mFL, [], bumpR2 R⟩)
        (n := 6) (cL := 1) (cL' := 0) rfl rfl (effCushionL_eq .mF1 _) rfl rfl rfl
        ((evalValid_iff _).mpr ⟨rfl, validR_bumpR2 hR, rfl, rfl⟩)
        (by omega) (hu_id specL []) hR' (by omega) (by omega) (Nat.le_of_lt hblR) (fun _ => hblR) hreach
      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
  | cons f ls =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          match d with
          | 0 =>
              cases Option.some.inj hs
              have hv_ls := validL_tail hL
              have hreach : multiStep target_tm (evalStackCfg ⟨.mF1, (.L0, 0) :: ls, R⟩) 6 =
                  some (evalStackCfg (mkF ls (bumpR2 R))) := by
                rw [mkF_eval, encR_bumpR2]
                change multiStep target_tm
                  (((1 : Fin 2) >> encGuardedHalf specL ((.L0, 0) :: ls)) <{{5}} encGuardedHalf specR R) 6 = _
                rw [encL_cons_L0, lb_pow_0_one]
                exact step_F_10 (encGuardedHalf specL ls) (encGuardedHalf specR R)
              rcases hu_bumpR2 R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
              have hblR : guardedStackBitLen specR R < guardedStackBitLen specR (bumpR2 R) := by
                have hge := blR_bumpR2_ge R; omega
              cases ls with
              | nil => nomatch hL
              | cons g ls2 =>
                  rcases g with ⟨t2, d2⟩
                  cases t2 with
                  | L0 => nomatch hL
                  | L011 =>
                      have hres := mk_step_LL (s := ⟨.mF1, (.L0, 0) :: (.L011, d2) :: ls2, R⟩)
                        (s' := ⟨.mFL, (.L011, d2) :: ls2, bumpR2 R⟩) (n := 6) (cL := 1) (cL' := 0)
                        rfl rfl (effCushionL_eq .mF1 _) rfl rfl rfl
                        ((evalValid_iff _).mpr ⟨hv_ls, validR_bumpR2 hR, rfl, rfl⟩)
                        (by decide) (hu_caseA specL [(.L0, 0)] [] ((.L011, d2) :: ls2)) hR'
                        (by change 1 + rdR ≤ 6 + 16; omega) (by change 0 + wrR ≤ 6 + 16; omega)
                        (Nat.le_of_lt hblR) (fun _ => hblR) hreach
                      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
                  | L1 =>
                      have hd2 : d2 = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hL).1
                      subst hd2
                      have hres := mk_step_LL (s := ⟨.mF1, (.L0, 0) :: (.L1, 0) :: ls2, R⟩)
                        (s' := ⟨.mF1, ls2, bumpR2 R⟩) (n := 6) (cL := 1) (cL' := 1)
                        rfl rfl (effCushionL_eq .mF1 _) rfl (effCushionL_eq .mF1 _) rfl
                        ((evalValid_iff _).mpr ⟨validL_tail hv_ls, validR_bumpR2 hR, rfl, rfl⟩)
                        (by decide) (hu_caseA specL [(.L0, 0), (.L1, 0)] [] ls2) hR'
                        (by change 2 + rdR ≤ 6 + 16; omega) (by change 0 + wrR ≤ 6 + 16; omega)
                        (Nat.le_of_lt hblR) (fun _ => hblR) hreach
                      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | 1 =>
              cases Option.some.inj hs
              have hLv : validL ((.L0, 0) :: ls) = true := by
                cases ls with
                | nil => nomatch hL
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
              have hreach : multiStep target_tm (evalStackCfg ⟨.mF1, (.L0, 1) :: ls, R⟩) 6 =
                  some (evalStackCfg ⟨.mFL, (.L0, 0) :: ls, bumpR2 R⟩) := by
                change multiStep target_tm
                  (((1 : Fin 2) >> encGuardedHalf specL ((.L0, 1) :: ls)) <{{5}} encGuardedHalf specR R) 6 =
                  some (encGuardedHalf specL ((.L0, 0) :: ls) <{{5}} encGuardedHalf specR (bumpR2 R))
                rw [encL_cons_L0 1 ls, encL_cons_L0 0 ls, encR_bumpR2]
                exact step_F_10 ((0 : Fin 2) >> encGuardedHalf specL ls) (encGuardedHalf specR R)
              rcases hu_bumpR2 R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
              have hblR : guardedStackBitLen specR R < guardedStackBitLen specR (bumpR2 R) := by
                have hge := blR_bumpR2_ge R; omega
              have hres := mk_step_LL (s := ⟨.mF1, (.L0, 1) :: ls, R⟩)
                (s' := ⟨.mFL, (.L0, 0) :: ls, bumpR2 R⟩) (n := 6) (cL := 1) (cL' := 0)
                rfl rfl (effCushionL_eq .mF1 _) rfl rfl rfl
                ((evalValid_iff _).mpr ⟨hLv, validR_bumpR2 hR, rfl, rfl⟩)
                (by decide) (hu_caseA specL [(.L0, 1)] [(.L0, 0)] ls) hR'
                (by change 2 + rdR ≤ 6 + 16; omega) (by change 1 + wrR ≤ 6 + 16; omega)
                (Nat.le_of_lt hblR) (fun _ => hblR) hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | 2 =>
              cases Option.some.inj hs
              have hreach : multiStep target_tm (evalStackCfg ⟨.mF1, (.L0, 2) :: ls, R⟩) 9 =
                  some (evalStackCfg ⟨.mCR, pushL1 2 ls, bumpR2 R⟩) := by
                change multiStep target_tm
                  (((1 : Fin 2) >> encGuardedHalf specL ((.L0, 2) :: ls)) <{{5}} encGuardedHalf specR R) 9 =
                  some (encGuardedHalf specL (pushL1 2 ls) {{2}}> encGuardedHalf specR (bumpR2 R))
                rw [encL_cons_L0 2 ls, encL_pushL1, encR_bumpR2]
                exact mstep_add
                  (step_F_10 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ls) (encGuardedHalf specR R))
                  (step_F_00 (encGuardedHalf specL ls) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R))
              have hdir := final_dir_to_C (by omega) hreach rfl
              rcases hu_bumpR2 R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
              have hblR : guardedStackBitLen specR R < guardedStackBitLen specR (bumpR2 R) := by
                have hge := blR_bumpR2_ge R; omega
              have hres := mk_step_LR (s := ⟨.mF1, (.L0, 2) :: ls, R⟩)
                (s' := ⟨.mCR, pushL1 2 ls, bumpR2 R⟩) (n := 9) (cL := 1)
                rfl rfl (effCushionL_eq .mF1 _) rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushL1 2 (validL_tail hL), validR_bumpR2 hR, rfl, rfl⟩)
                (by decide) (hu_prepend specL [(.L0, 2)] (hu_pushL1 2 ls)) hR'
                (by change 3 + 0 + rdR ≤ 9 + 16; omega) (by omega)
                (fun _ => hblR) (fun hf => absurd hf (by decide)) hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | d' + 3 =>
              cases Option.some.inj hs
              have hLv : validL ((.L0, d') :: ls) = true := by
                cases ls with
                | nil => nomatch hL
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
              have hreach : multiStep target_tm (evalStackCfg ⟨.mF1, (.L0, d' + 3) :: ls, R⟩) 9 =
                  some (evalStackCfg ⟨.mCR, (.L1, 1) :: (.L0, d') :: ls, bumpR2 R⟩) := by
                change multiStep target_tm
                  (((1 : Fin 2) >> encGuardedHalf specL ((.L0, d' + 3) :: ls)) <{{5}} encGuardedHalf specR R) 9 =
                  some (encGuardedHalf specL ((.L1, 1) :: (.L0, d') :: ls) {{2}}> encGuardedHalf specR (bumpR2 R))
                rw [encL_cons_L0 (d' + 3) ls, show d' + 3 + 1 = 3 + (d' + 1) by omega,
                  append_pow_add ([0] : List (Fin 2)) 3 (d' + 1),
                  ← encL_cons_L0 d' ls, encL_cons_L1 1 ((.L0, d') :: ls), encR_bumpR2]
                exact mstep_add
                  (step_F_10 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ((.L0, d') :: ls))
                    (encGuardedHalf specR R))
                  (step_F_00 (encGuardedHalf specL ((.L0, d') :: ls))
                    ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R))
              have hdir := final_dir_to_C (by omega) hreach rfl
              rcases hu_bumpR2 R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
              have hblR : guardedStackBitLen specR R < guardedStackBitLen specR (bumpR2 R) := by
                have hge := blR_bumpR2_ge R; omega
              have hhuL : HalfUpdate specL ((.L0, d' + 3) :: ls) ((.L1, 1) :: (.L0, d') :: ls)
                  3 2 (decide (d' < d' + 3 ∧ 2 ≤ d' + 3)) := by
                refine Or.inr ⟨[], [(.L1, 1)], .L0, d' + 3, d', ls, rfl, rfl, by decide, ?_, ?_, rfl⟩
                · change 3 = 0 + (d' + 3 - d') * 1 * 1; omega
                · change 2 = 2 + (d' - (d' + 3)) * 1 * 1; omega
              have hcons : 1 + guardedStackBitLen specL ((.L0, d' + 3) :: ls) + guardedStackBitLen specR R ≤
                  guardedStackBitLen specL ((.L1, 1) :: (.L0, d') :: ls) + guardedStackBitLen specR (bumpR2 R) := by
                have hge := blR_bumpR2_ge R
                change 1 + (guardedFrameBitLen specL (.L0, d' + 3) + guardedStackBitLen specL ls) +
                    guardedStackBitLen specR R ≤
                  (2 + (guardedFrameBitLen specL (.L0, d') + guardedStackBitLen specL ls)) +
                    guardedStackBitLen specR (bumpR2 R)
                rw [blL_L0, blL_L0]; omega
              have hres := mk_step_LR (s := ⟨.mF1, (.L0, d' + 3) :: ls, R⟩)
                (s' := ⟨.mCR, (.L1, 1) :: (.L0, d') :: ls, bumpR2 R⟩) (n := 9) (cL := 1)
                rfl rfl (effCushionL_eq .mF1 _) rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushL1 2 hLv, validR_bumpR2 hR, rfl, rfl⟩)
                (by omega) hhuL hR' (by omega) (by omega)
                (fun _ => hblR) (fun _ => hcons) hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
      | L011 =>
          have hfirst : multiStep target_tm
              (evalStackCfg ⟨.mF1, (.L011, d) :: ls, R⟩) 6 =
              some (((1 : Fin 2) >> (1 : Fin 2) >>
                ((([0, 1, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specL ls)) <{{5}}
                  encGuardedHalf specR (bumpR2 R)) := by
            change multiStep target_tm
              (((1 : Fin 2) >> encGuardedHalf specL ((.L011, d) :: ls)) <{{5}} encGuardedHalf specR R) 6 = _
            rw [encL_cons_L011, lb_pow_011_succ, encR_bumpR2]
            exact step_F_10 ((1 : Fin 2) >> (1 : Fin 2) >>
              ((([0, 1, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specL ls)) (encGuardedHalf specR R)
          let mm := (d + 1) / 2
          rw [stepF1_L011] at hs
          by_cases hodd : ((d + 1) % 2 == 1) = true
          · rw [if_pos hodd] at hs
            cases Option.some.inj hs
            have hmod : (d + 1) % 2 = 1 := beq_iff_eq.mp hodd
            have hd' : d = 2 * mm := by omega
            have hreach : multiStep target_tm
                (evalStackCfg ⟨.mF1, (.L011, d) :: ls, R⟩) (6 + 10 * mm) =
                some (evalStackCfg ⟨.mF1, pushL1 1 ls, pushR50 mm (bumpR2 R)⟩) := by
              have hpow : (([0, 1, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specL ls =
                  (([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ mm) +> encGuardedHalf specL ls := by
                have he : ([0, 1, 1] : List (Fin 2)) ^ d =
                    ([0, 1, 1] : List (Fin 2)) ^ (2 * mm) :=
                  congrArg (fun k => ([0, 1, 1] : List (Fin 2)) ^ k) hd'
                rw [he, repeat_mul_two_011]
              have hfirst' := hfirst
              rw [hpow] at hfirst'
              have h2 := sweep_F_11_pairs mm (encGuardedHalf specL ls) (encGuardedHalf specR (bumpR2 R))
              have hm := mstep_add hfirst' h2
              rw [← encR_pushR50 mm (bumpR2 R)] at hm
              have hl1 : (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls =
                  (1 : Fin 2) >> encGuardedHalf specL (pushL1 1 ls) := by rw [encL_pushL1]; rfl
              rw [hl1] at hm; exact hm
            rcases hu_pushR50_bumpR2 mm R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
            have hblR : guardedStackBitLen specR R <
                guardedStackBitLen specR (pushR50 mm (bumpR2 R)) := by
              rw [blR_pushR50]; have hge := blR_bumpR2_ge R; omega
            have hblL : guardedStackBitLen specL [(.L011, d)] = 3 * (d + 1) := by
              change guardedFrameBitLen specL (.L011, d) + 0 = _
              rw [blL_L011]; omega
            have hres := mk_step_LL (s := ⟨.mF1, (.L011, d) :: ls, R⟩)
              (s' := ⟨.mF1, pushL1 1 ls, pushR50 mm (bumpR2 R)⟩)
              (n := 6 + 10 * mm) (cL := 1) (cL' := 1)
              rfl rfl (effCushionL_eq .mF1 _) rfl (effCushionL_eq .mF1 _) rfl
              ((evalValid_iff _).mpr ⟨validL_pushL1 1 (validL_tail hL),
                validR_pushR50 mm (validR_bumpR2 hR), rfl, rfl⟩)
              (by omega) (hu_prepend specL [(.L011, d)] (hu_pushL1 1 ls)) hR'
              (by rw [hblL]; omega) (by omega) (Nat.le_of_lt hblR) (fun _ => hblR) hreach
            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          · rw [if_neg hodd] at hs
            cases Option.some.inj hs
            have hf : ((d + 1) % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
            have hne : (d + 1) % 2 ≠ 1 := beq_eq_false_iff_ne.mp hf
            have hd' : d = 2 * (mm - 1) + 1 := by omega
            have hreach : multiStep target_tm
                (evalStackCfg ⟨.mF1, (.L011, d) :: ls, R⟩) (6 + (10 * (mm - 1) + 4)) =
                some (evalStackCfg ⟨.mF1, ls, pushRO2 (pushR50 (mm - 1) (bumpR2 R))⟩) := by
              have hpow : (([0, 1, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specL ls =
                  (([0, 1, 1, 0, 1, 1] : List (Fin 2)) ^ (mm - 1)) +>
                    ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls) := by
                have he : ([0, 1, 1] : List (Fin 2)) ^ d =
                    ([0, 1, 1] : List (Fin 2)) ^ (2 * (mm - 1) + 1) :=
                  congrArg (fun k => ([0, 1, 1] : List (Fin 2)) ^ k) hd'
                rw [he, append_pow_add ([0, 1, 1] : List (Fin 2)) (2 * (mm - 1)) 1,
                  repeat_mul_two_011, lb_pow_011_one]
              have hfirst' := hfirst
              rw [hpow] at hfirst'
              have h2 := sweep_F_11_pairs (mm - 1)
                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ls)
                (encGuardedHalf specR (bumpR2 R))
              have h3 := step_F_1101 ((1 : Fin 2) >> encGuardedHalf specL ls)
                ((([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ (mm - 1)) +> encGuardedHalf specR (bumpR2 R))
              have hm := mstep_add hfirst' (mstep_add h2 h3)
              rw [← encR_pushR50 (mm - 1) (bumpR2 R), ← encR_pushRO2] at hm
              exact hm
            rcases hu_pushR50_bumpR2 (mm - 1) R with ⟨rdR, wrR, pR, hR', hrdR, hwrR⟩
            have hR'' : HalfUpdate specR R (pushRO2 (pushR50 (mm - 1) (bumpR2 R)))
                rdR (4 + wrR) pR := by
              have hpush : pushRO2 (pushR50 (mm - 1) (bumpR2 R)) =
                  (.R1, 1) :: (.R10, 0) :: pushR50 (mm - 1) (bumpR2 R) :=
                pushRO2_eq_of_not_R10 (pushR50_not_R10 (mm - 1) (bumpR2_not_R10 R))
              rw [hpush]; exact hu_prepend_out specR [(.R1, 1), (.R10, 0)] hR'
            have hblR : guardedStackBitLen specR R <
                guardedStackBitLen specR (pushRO2 (pushR50 (mm - 1) (bumpR2 R))) := by
              rw [blR_pushRO2, blR_pushR50]; have hge := blR_bumpR2_ge R; omega
            have hblL : guardedStackBitLen specL [(.L011, d)] = 3 * (d + 1) := by
              change guardedFrameBitLen specL (.L011, d) + 0 = _
              rw [blL_L011]; omega
            have hres := mk_step_LL (s := ⟨.mF1, (.L011, d) :: ls, R⟩)
              (s' := ⟨.mF1, ls, pushRO2 (pushR50 (mm - 1) (bumpR2 R))⟩)
              (n := 6 + (10 * (mm - 1) + 4)) (cL := 1) (cL' := 1)
              rfl rfl (effCushionL_eq .mF1 _) rfl (effCushionL_eq .mF1 _) rfl
              ((evalValid_iff _).mpr ⟨validL_tail hL,
                validR_pushRO2 (validR_pushR50 (mm - 1) (validR_bumpR2 hR)), rfl, rfl⟩)
              (by omega) (hu_caseA specL [(.L011, d)] [] ls) hR''
              (by rw [hblL]; omega) (by change 0 + (4 + wrR) ≤ 6 + (10 * (mm - 1) + 4) + 16; omega)
              (Nat.le_of_lt hblR) (fun _ => hblR) hreach
            exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
      | L1 =>
          match d with
          | 0 =>
              cases ls with
              | nil => nomatch hs
              | cons g2 ls2 =>
                  rcases g2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => nomatch hL
                  | L0 =>
                      cases d2 with
                      | succ _ => nomatch hs
                      | zero =>
                          cases ls2 with
                          | nil => nomatch hs
                          | cons g3 ls3 =>
                              rcases g3 with ⟨t3, d3⟩
                              cases t3 with
                              | L0 => nomatch hs
                              | L011 => nomatch hs
                              | L1 =>
                                  cases d3 with
                                  | succ _ => nomatch hs
                                  | zero =>
                                      cases Option.some.inj hs
                                      have hnot3 : ∀ d' r', ls3 ≠ (.L1, d') :: r' := fun d' r' hr => by
                                        have ht := validL_tail (validL_tail hL)
                                        rw [hr] at ht; nomatch ht
                                      have hmk : mkF ls3 (pushRO2 R) = ⟨.mFL, ls3, pushRO2 R⟩ := by
                                        cases ls3 with
                                        | nil => rfl
                                        | cons g rest =>
                                            rcases g with ⟨tg, dg⟩
                                            cases tg with
                                            | L0 => rfl
                                            | L011 => rfl
                                            | L1 => exact absurd rfl (hnot3 dg rest)
                                      rw [hmk]
                                      have hreach : multiStep target_tm
                                          (evalStackCfg ⟨.mF1, (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: ls3, R⟩) 4 =
                                          some (evalStackCfg ⟨.mFL, ls3, pushRO2 R⟩) := by
                                        change multiStep target_tm
                                          (((1 : Fin 2) >> encGuardedHalf specL ((.L1, 0) :: (.L0, 0) :: (.L1, 0) :: ls3))
                                            <{{5}} encGuardedHalf specR R) 4 =
                                          some (encGuardedHalf specL ls3 <{{5}} encGuardedHalf specR (pushRO2 R))
                                        rw [encL_cons_L1, lb_pow_1_one, encL_cons_L0, lb_pow_0_one,
                                          encL_cons_L1, lb_pow_1_one, encR_pushRO2]
                                        exact step_F_1101 (encGuardedHalf specL ls3) (encGuardedHalf specR R)
                                      have hres := mk_step_LL
                                        (s := ⟨.mF1, (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: ls3, R⟩)
                                        (s' := ⟨.mFL, ls3, pushRO2 R⟩) (n := 4) (cL := 1) (cL' := 0)
                                        rfl rfl (effCushionL_eq .mF1 _) rfl rfl rfl
                                        (by rw [← hmk]; exact mkF_valid (validL_tail (validL_tail (validL_tail hL))) (validR_pushRO2 hR))
                                        (by decide)
                                        (hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 0)] [] ls3)
                                        (hu_pushRO2 R) (by decide) (by decide)
                                        (by dsimp only; rw [blR_pushRO2]; omega)
                                        (fun hf => absurd hf (by decide)) hreach
                                      exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
                  | L011 =>
                      have hsw := sweep_F_11_L011 d2 ls2 R
                      let mm := (d2 + 1) / 2
                      rw [stepF1_L1_0_L011] at hs
                      by_cases hodd : ((d2 + 1) % 2 == 1) = true
                      · rw [if_pos hodd] at hs
                        cases Option.some.inj hs
                        rw [if_pos hodd] at hsw
                        have hmod : (d2 + 1) % 2 = 1 := beq_iff_eq.mp hodd
                        have hreach : multiStep target_tm
                            (evalStackCfg ⟨.mF1, (.L1, 0) :: (.L011, d2) :: ls2, R⟩) (10 * mm + 4) =
                            some (evalStackCfg ⟨.mF1, ls2, pushRO2 (pushR50 mm R)⟩) := by
                          change multiStep target_tm
                            (((1 : Fin 2) >> encGuardedHalf specL ((.L1, 0) :: (.L011, d2) :: ls2))
                              <{{5}} encGuardedHalf specR R) _ = _
                          rw [encL_cons_L1 0 ((.L011, d2) :: ls2), lb_pow_1_one]
                          exact hsw
                        have hR' : HalfUpdate specR R (pushRO2 (pushR50 mm R)) 0 (6 * mm + 4) false :=
                          hu_pushRO2_pushR50 mm R
                        have hblL : guardedStackBitLen specL [(.L1, 0), (.L011, d2)] = 1 + 3 * (d2 + 1) := by
                          change 1 + (guardedFrameBitLen specL (.L011, d2) + 0) = _
                          rw [blL_L011]; omega
                        have hres := mk_step_LL (s := ⟨.mF1, (.L1, 0) :: (.L011, d2) :: ls2, R⟩)
                          (s' := ⟨.mF1, ls2, pushRO2 (pushR50 mm R)⟩) (n := 10 * mm + 4) (cL := 1) (cL' := 1)
                          rfl rfl (effCushionL_eq .mF1 _) rfl (effCushionL_eq .mF1 _) rfl
                          ((evalValid_iff _).mpr ⟨validL_tail (validL_tail hL),
                            validR_pushRO2 (validR_pushR50 mm hR), rfl, rfl⟩)
                          (by omega) (hu_caseA specL [(.L1, 0), (.L011, d2)] [] ls2) hR'
                          (by rw [hblL]; omega) (by change 0 + (6 * mm + 4) ≤ 10 * mm + 4 + 16; omega)
                          (by dsimp only; rw [blR_pushRO2, blR_pushR50]; omega)
                          (fun hf => absurd hf (by decide)) hreach
                        exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
                      · rw [if_neg hodd] at hs
                        cases Option.some.inj hs
                        have hf : ((d2 + 1) % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
                        rw [if_neg hodd] at hsw
                        have hne : (d2 + 1) % 2 ≠ 1 := beq_eq_false_iff_ne.mp hf
                        have hreach : multiStep target_tm
                            (evalStackCfg ⟨.mF1, (.L1, 0) :: (.L011, d2) :: ls2, R⟩) (10 * mm) =
                            some (evalStackCfg ⟨.mF1, pushL1 1 ls2, pushR50 mm R⟩) := by
                          change multiStep target_tm
                            (((1 : Fin 2) >> encGuardedHalf specL ((.L1, 0) :: (.L011, d2) :: ls2))
                              <{{5}} encGuardedHalf specR R) _ = _
                          rw [encL_cons_L1 0 ((.L011, d2) :: ls2), lb_pow_1_one]
                          exact hsw
                        have hblL : guardedStackBitLen specL [(.L1, 0), (.L011, d2)] = 1 + 3 * (d2 + 1) := by
                          change 1 + (guardedFrameBitLen specL (.L011, d2) + 0) = _
                          rw [blL_L011]; omega
                        have hres := mk_step_LL (s := ⟨.mF1, (.L1, 0) :: (.L011, d2) :: ls2, R⟩)
                          (s' := ⟨.mF1, pushL1 1 ls2, pushR50 mm R⟩) (n := 10 * mm) (cL := 1) (cL' := 1)
                          rfl rfl (effCushionL_eq .mF1 _) rfl (effCushionL_eq .mF1 _) rfl
                          ((evalValid_iff _).mpr ⟨validL_pushL1 1 (validL_tail (validL_tail hL)),
                            validR_pushR50 mm hR, rfl, rfl⟩)
                          (by omega) (hu_prepend specL [(.L1, 0), (.L011, d2)] (hu_pushL1 1 ls2))
                          (hu_pushR50 mm R) (by rw [hblL]; omega) (by omega)
                          (by dsimp only; rw [blR_pushR50]; omega)
                          (fun hf => absurd hf (by decide)) hreach
                        exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | 1 =>
              cases Option.some.inj hs
              have hreach : multiStep target_tm (evalStackCfg ⟨.mF1, (.L1, 1) :: ls, R⟩) 3 =
                  some (evalStackCfg ⟨.mCR, pushBit0 ls, pushR10 1 R⟩) := by
                change multiStep target_tm
                  (((1 : Fin 2) >> encGuardedHalf specL ((.L1, 1) :: ls)) <{{5}} encGuardedHalf specR R) 3 =
                  some (encGuardedHalf specL (pushBit0 ls) {{2}}> encGuardedHalf specR (pushR10 1 R))
                rw [encL_cons_L1, encL_pushBit0, encR_pushR10]
                exact step_F_111 (encGuardedHalf specL ls) (encGuardedHalf specR R)
              have hdir := final_dir_to_C (by omega) hreach rfl
              rcases hu_pushBit0 ls with ⟨rd, wr, p, hbu, hrd, hwr, hpne⟩
              have hL' := hu_prepend specL [(.L1, 1)] hbu
              have hres := mk_step_LR (s := ⟨.mF1, (.L1, 1) :: ls, R⟩)
                (s' := ⟨.mCR, pushBit0 ls, pushR10 1 R⟩) (n := 3) (cL := 1)
                rfl rfl (effCushionL_eq .mF1 _) rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushBit0 (validL_tail hL), validR_pushR10 1 hR, rfl, rfl⟩)
                (by omega) hL' (hu_pushR10 1 R)
                (by change 2 + rd + 0 ≤ 19; omega) (by omega)
                (fun hf => absurd hf (by decide))
                (fun hpt => by
                  dsimp only
                  rw [blL_pushBit0_le, blR_pushR10]
                  cases ls with
                  | nil => exact absurd rfl (hpne hpt)
                  | cons f r =>
                      change 1 + (2 + guardedStackBitLen specL (f :: r)) + guardedStackBitLen specR R ≤
                        (guardedStackBitLen specL (f :: r) + 1) + (guardedStackBitLen specR R + 2)
                      omega)
                hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩
          | d' + 2 =>
              cases Option.some.inj hs
              have hLv : validL ((.L1, d') :: ls) = true := by
                cases ls with
                | nil => rfl
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
              have hreach : multiStep target_tm (evalStackCfg ⟨.mF1, (.L1, d' + 2) :: ls, R⟩) 3 =
                  some (evalStackCfg ⟨.mCR, pushBit0 ((.L1, d') :: ls), pushR10 1 R⟩) := by
                change multiStep target_tm
                  (((1 : Fin 2) >> encGuardedHalf specL ((.L1, d' + 2) :: ls)) <{{5}} encGuardedHalf specR R) 3 =
                  some (encGuardedHalf specL (pushBit0 ((.L1, d') :: ls)) {{2}}> encGuardedHalf specR (pushR10 1 R))
                rw [encL_cons_L1 (d' + 2) ls, encL_pushBit0, encL_cons_L1 d' ls,
                  show d' + 2 + 1 = 2 + (d' + 1) by omega,
                  append_pow_add ([1] : List (Fin 2)) 2 (d' + 1), encR_pushR10]
                exact step_F_111 ((([1] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specL ls)
                  (encGuardedHalf specR R)
              have hdir := final_dir_to_C (by omega) hreach rfl
              rcases hu_F1_L1_d2 d' ls with ⟨rdL, wrL, pL, hL', hrdL, hwrL⟩
              have hres := mk_step_LR (s := ⟨.mF1, (.L1, d' + 2) :: ls, R⟩)
                (s' := ⟨.mCR, pushBit0 ((.L1, d') :: ls), pushR10 1 R⟩) (n := 3) (cL := 1)
                rfl rfl (effCushionL_eq .mF1 _) rfl rfl rfl
                ((evalValid_iff _).mpr ⟨validL_pushBit0 hLv, validR_pushR10 1 hR, rfl, rfl⟩)
                (by omega) hL' (hu_pushR10 1 R) (by omega) (by omega)
                (fun hf => absurd hf (by decide))
                (fun _ => by
                  dsimp only
                  rw [blL_pushBit0_le, blR_pushR10]
                  change 1 + (guardedFrameBitLen specL (.L1, d' + 2) + guardedStackBitLen specL ls) +
                      guardedStackBitLen specR R ≤
                    (guardedFrameBitLen specL (.L1, d') + guardedStackBitLen specL ls + 1) +
                      (guardedStackBitLen specR R + 2)
                  rw [blL_L1, blL_L1]; omega)
                hdir hreach
              exact ⟨hres.1, hres.2.imp fun _ ⟨hj, _, hdr, hre⟩ => ⟨hj, hdr rfl, hre⟩⟩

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
  intro s s' hv hs
  rcases s with ⟨m, L, R⟩
  have ⟨hL, hR, hhL, hhR⟩ := (evalValid_iff ⟨m, L, R⟩).mp hv
  cases m with
  | mCR =>
      have ⟨hv', n, hj, hdl, hre⟩ := step_sound_mCR L R hL hR s' hs
      refine ⟨hv', n, ?_, fun _ hf => hdl hf, (fun hf _ => by change true = false at hf; nomatch hf), hre⟩
      rw [effCushionL_eq .mCR L, effCushionR_eq .mCR R, effCushionR_eq s'.mode s'.R]
      exact hj
  | mAL =>
      cases R with
      | cons _ _ => nomatch hhR
      | nil =>
          have ⟨hv', n, hj, hdr, hre⟩ := step_sound_mAL L hL s' hs
          refine ⟨hv', n, ?_, (fun hf _ => by change false = true at hf; nomatch hf), fun _ ht => hdr ht, hre⟩
          rw [effCushionL_eq .mAL L, effCushionR_eq .mAL [], effCushionR_eq s'.mode s'.R]
          exact hj
  | mFL =>
      have ⟨hv', n, hj, hdr, hre⟩ := step_sound_mFL L R hL hR hhL s' hs
      refine ⟨hv', n, ?_, (fun hf _ => by change false = true at hf; nomatch hf), fun _ ht => hdr ht, hre⟩
      rw [effCushionL_eq .mFL L, effCushionR_eq .mFL R, effCushionR_eq s'.mode s'.R]
      exact hj
  | mF1 =>
      have ⟨hv', n, hj, hdr, hre⟩ := step_sound_mF1 L R hL hR s' hs
      refine ⟨hv', n, ?_, (fun hf _ => by change false = true at hf; nomatch hf), fun _ ht => hdr ht, hre⟩
      rw [effCushionL_eq .mF1 L, effCushionR_eq .mF1 R, effCushionR_eq s'.mode s'.R]
      exact hj

-- ============================================================================
-- Section 11: Halting Exit-Gate Soundness (`step_none_halts`, `n_h ≤ 6 ≤ 64`)
-- ============================================================================

private theorem encL_lead_00_of_halt : ∀ (ls : List (TokL × ℕ)),
    validL ((.L1, 0) :: ls) = true →
    (∀ d3 ls3, ls ≠ (.L0, 0) :: (.L1, d3) :: ls3) →
    (∀ d2 ls2, ls ≠ (.L011, d2) :: ls2) →
    ∃ t, encGuardedHalf specL ls = (0 : Fin 2) >> (0 : Fin 2) >> t
  | [], _, _, _ => ⟨default, by
      change (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> default
      rw [cons_zero_default, cons_zero_default]⟩
  | (.L1, _) :: _, hv, _, _ => nomatch hv
  | (.L011, d2) :: ls2, _, _, hno => absurd rfl (hno d2 ls2)
  | (.L0, d2) :: ls2, hv, hno01, _ => by
      cases d2 with
      | succ d2' =>
          refine ⟨(([0] : List (Fin 2)) ^ d2') +> encGuardedHalf specL ls2, ?_⟩
          rw [encL_cons_L0, show d2' + 1 + 1 = 2 + d2' by omega,
            append_pow_add ([0] : List (Fin 2)) 2 d2']; rfl
      | zero =>
          cases ls2 with
          | nil => have hbt := validL_tail hv; nomatch hbt
          | cons g ls3 =>
              rcases g with ⟨t3, d3⟩
              cases t3 with
              | L0 => have hbt := validL_tail hv; nomatch hbt
              | L1 => exact absurd rfl (hno01 d3 ls3)
              | L011 =>
                  refine ⟨(1 : Fin 2) >> (1 : Fin 2) >>
                    ((([0, 1, 1] : List (Fin 2)) ^ d3) +> encGuardedHalf specL ls3), ?_⟩
                  rw [encL_cons_L0, lb_pow_0_one, encL_cons_L011, lb_pow_011_succ]

private theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  intro ⟨m, L, R⟩ hv hnone
  have ⟨hL, hR, hhL, hhR⟩ := (evalValid_iff ⟨m, L, R⟩).mp hv
  cases m with
  | mCR =>
      cases R with
      | nil => nomatch hnone
      | cons hd rs =>
          rcases hd with ⟨t, d⟩
          cases t with
          | R10 => cases rs <;> nomatch hnone
          | R50 =>
              cases L with
              | nil => nomatch hnone
              | cons f ls =>
                  rcases f with ⟨tf, dL⟩
                  cases tf with
                  | L0 => nomatch hnone
                  | L011 => nomatch hnone
                  | L1 =>
                      change stepCR ((.L1, dL) :: ls) ((.R50, d) :: rs) = none at hnone
                      rw [stepCR_R50_L1] at hnone
                      by_cases ho : (d % 2 == 1) = true
                      · rw [if_pos ho] at hnone; nomatch hnone
                      · rw [if_neg ho] at hnone; nomatch hnone
          | R1 =>
              cases rs with
              | nil => nomatch hR
              | cons g rest2 =>
                  rcases g with ⟨tg, e⟩
                  cases tg with
                  | R1 => nomatch hR
                  | R50 => nomatch hR
                  | R10 =>
                      have hmn : stepCR L ((.R1, d) :: (.R10, e) :: rest2) = none := hnone
                      rw [stepCR_R1_R10] at hmn
                      have hm : (d + 1) % 3 = 0 ∨ (d + 1) % 3 = 1 ∨ (d + 1) % 3 = 2 := by omega
                      rcases hm with h0 | h1 | h2
                      · rw [h0] at hmn; cases e <;> cases rest2 <;> nomatch hmn
                      · rw [h1] at hmn; nomatch hmn
                      · rw [h2] at hmn
                        cases e with
                        | zero => nomatch hmn
                        | succ _ => cases rest2 <;> nomatch hmn
  | mFL =>
      cases L with
      | nil => nomatch hnone
      | cons f ls =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 => nomatch hhL
          | L011 =>
              cases d with
              | zero => nomatch hnone
              | succ d' =>
                  change stepFL ((.L011, d' + 1) :: ls) R = none at hnone
                  rw [stepFL_L011_succ] at hnone
                  by_cases he : ((d' + 2) % 2 == 0) = true
                  · rw [if_pos he] at hnone; nomatch hnone
                  · rw [if_neg he] at hnone; nomatch hnone
          | L0 =>
              match d with
              | 0 =>
                  cases ls with
                  | nil => nomatch hL
                  | cons g ls2 =>
                      rcases g with ⟨t2, d2⟩
                      cases t2 with
                      | L0 => nomatch hL
                      | L1 =>
                          have hd2 : d2 = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hL).1
                          subst hd2; nomatch hnone
                      | L011 => cases d2 <;> nomatch hnone
              | 1 => nomatch hnone
              | _ + 2 => nomatch hnone
  | mAL =>
      cases R with
      | cons _ _ => nomatch hhR
      | nil =>
          cases L with
          | nil => nomatch hnone
          | cons f ls =>
              rcases f with ⟨t, d⟩
              cases t with
              | L0 => cases d <;> nomatch hnone
              | L011 => cases d <;> nomatch hnone
              | L1 =>
                  match d with
                  | 0 => nomatch hnone
                  | 1 => nomatch hnone
                  | 3 => nomatch hnone
                  | _ + 4 => nomatch hnone
                  | 2 =>
                      have hv0 : validL ((.L1, 0) :: ls) = true := by
                        cases ls with
                        | nil => rfl
                        | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hL
                      have hno01 : ∀ d3 ls3, ls ≠ (.L0, 0) :: (.L1, d3) :: ls3 := by
                        intro d3 ls3 hls
                        rw [hls] at hv0
                        have hd3 : d3 = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (validL_tail hv0)).1
                        subst hd3
                        rw [hls] at hnone; nomatch hnone
                      have hno011 : ∀ d2 ls2, ls ≠ (.L011, d2) :: ls2 := by
                        intro d2 ls2 hls
                        rw [hls] at hnone
                        change stepAL_L1_2 ((.L011, d2) :: ls2) = none at hnone
                        rw [stepAL_L1_2_L011] at hnone
                        by_cases ho : ((d2 + 1) % 2 == 1) = true
                        · rw [if_pos ho] at hnone; nomatch hnone
                        · rw [if_neg ho] at hnone; nomatch hnone
                      rcases encL_lead_00_of_halt ls hv0 hno01 hno011 with ⟨t0, ht0⟩
                      rcases halt_F_1100 t0 ((1 : Fin 2) >> (1 : Fin 2) >> default) with ⟨cfg_h, hms, hstop⟩
                      refine ⟨6, cfg_h, by decide, ?_, hstop⟩
                      change multiStep target_tm (encGuardedHalf specL ((.L1, 2) :: ls) <{{0}} default) 6 = some cfg_h
                      rw [encL_cons_L1, ht0]
                      exact mstep_add
                        (step_A_1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> t0))
                        hms
  | mF1 =>
      cases L with
      | nil => nomatch hnone
      | cons f ls =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 =>
              cases d with
              | zero => nomatch hnone
              | succ d₁ =>
                  cases d₁ with
                  | zero => nomatch hnone
                  | succ d₂ =>
                      cases d₂ with
                      | zero => nomatch hnone
                      | succ _ => nomatch hnone
          | L011 =>
              change stepF1 ((.L011, d) :: ls) R = none at hnone
              rw [stepF1_L011] at hnone
              by_cases ho : ((d + 1) % 2 == 1) = true
              · rw [if_pos ho] at hnone; nomatch hnone
              · rw [if_neg ho] at hnone; nomatch hnone
          | L1 =>
              match d with
              | 1 => nomatch hnone
              | _ + 2 => nomatch hnone
              | 0 =>
                  have hno01 : ∀ d3 ls3, ls ≠ (.L0, 0) :: (.L1, d3) :: ls3 := by
                    intro d3 ls3 hls
                    rw [hls] at hL
                    have hd3 : d3 = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (validL_tail hL)).1
                    subst hd3
                    rw [hls] at hnone; nomatch hnone
                  have hno011 : ∀ d2 ls2, ls ≠ (.L011, d2) :: ls2 := by
                    intro d2 ls2 hls
                    rw [hls] at hnone
                    change stepF1 ((.L1, 0) :: (.L011, d2) :: ls2) R = none at hnone
                    rw [stepF1_L1_0_L011] at hnone
                    by_cases ho : ((d2 + 1) % 2 == 1) = true
                    · rw [if_pos ho] at hnone; nomatch hnone
                    · rw [if_neg ho] at hnone; nomatch hnone
                  rcases encL_lead_00_of_halt ls hL hno01 hno011 with ⟨t0, ht0⟩
                  rcases halt_F_1100 t0 (encGuardedHalf specR R) with ⟨cfg_h, hms, hstop⟩
                  refine ⟨3, cfg_h, by decide, ?_, hstop⟩
                  change multiStep target_tm
                    (((1 : Fin 2) >> encGuardedHalf specL ((.L1, 0) :: ls)) <{{5}} encGuardedHalf specR R) 3 =
                    some cfg_h
                  rw [encL_cons_L1, lb_pow_1_one, ht0]
                  exact hms

-- ============================================================================
-- Section 12: Structural Audits (`modes`, `toks`, `q_elim`, `s_depth`, `s_sweep`)
-- ============================================================================

private theorem specL_word_inj : Function.Injective specL.word := by
  intro t₁ t₂ h
  cases t₁ with
  | L0 =>
      cases t₂ with
      | L0 => rfl
      | L1 => exact absurd h (by decide)
      | L011 => exact absurd h (by decide)
  | L1 =>
      cases t₂ with
      | L0 => exact absurd h (by decide)
      | L1 => rfl
      | L011 => exact absurd h (by decide)
  | L011 =>
      cases t₂ with
      | L0 => exact absurd h (by decide)
      | L1 => exact absurd h (by decide)
      | L011 => rfl

private theorem specR_word_inj : Function.Injective specR.word := by
  intro t₁ t₂ h
  cases t₁ with
  | R1 =>
      cases t₂ with
      | R1 => rfl
      | R10 => exact absurd h (by decide)
      | R50 => exact absurd h (by decide)
  | R10 =>
      cases t₂ with
      | R1 => exact absurd h (by decide)
      | R10 => rfl
      | R50 => exact absurd h (by decide)
  | R50 =>
      cases t₂ with
      | R1 => exact absurd h (by decide)
      | R10 => exact absurd h (by decide)
      | R50 => rfl

private theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧
        ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mCR, .mFL, .mF1, .mAL], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.L0, .L1, .L011], [.R1, .R10, .R50],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L0 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L011 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
  · intro t
    cases t with
    | R1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R10 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩
    | R50 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩

private theorem audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mCR => exact ⟨2, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mFL => exact ⟨5, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mF1 => exact ⟨5, [1], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mAL => exact ⟨0, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_frame_hygiene :
    ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hv
  have ⟨hvL, hvR, _, _⟩ := (evalValid_iff s).mp hv
  exact ⟨merged_L hvL, merged_R hvR, noAdjStride0_L s.L, noAdjStride0_R s.R,
    noTripleCommute_L hvL, noTripleCommute_R hvR, noAdjNonPrim_L hvL, noAdjNonPrim_R hvR,
    no3Distinct_L s.L, no3Distinct_R s.R, anchored_L hvL, anchored_R hvR⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨4, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mCR => change (some (2 : Fin 6) ≠ some 4); decide
  | mFL => change (some (5 : Fin 6) ≠ some 4); decide
  | mF1 => change (some (5 : Fin 6) ≠ some 4); decide
  | mAL => change (some (0 : Fin 6) ≠ some 4); decide

private def depthRPair : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.R10, 0) :: (.R50, 0) :: depthRPair k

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
  refine ⟨fun D => ⟨.mCR, [], depthRPair D⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_depthRPair D, rfl, rfl⟩, ?_⟩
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
  refine ⟨fun D => ⟨.mCR, [], [(.R10, D)]⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  have ⟨_, n, hn, hj, hre⟩ := sweep_C_R10_sound [] D [] rfl rfl
  dsimp only at hn
  refine ⟨⟨.mCR, pushL1 3 (push01Rep D []), []⟩, n, rfl, by omega, ?_, ?_, ?_, hre, ?_⟩
  · rw [effCushionL_eq .mCR [], effCushionL_eq .mCR (pushL1 3 (push01Rep D [])),
      effCushionR_eq .mCR [(.R10, D)], effCushionR_eq .mCR []]
    exact hj
  · intro _ hf; change true = false at hf; nomatch hf
  · intro hf _; change true = false at hf; nomatch hf
  · right
    refine ⟨[(.R10, D)], [], [], rfl, rfl, ?_⟩
    change D + 0 ≤ guardedFrameBitLen specR (.R10, D) + 0
    rw [blR_R10]; omega

private theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨2, by decide, ?_⟩
  have h1 : step target_tm (init []) =
      some ⟨some 1, ⟨0, (1 : Fin 2) >> default, default⟩⟩ := by
    have hr := raw_A0 default default
    rw [head_default, tail_default] at hr
    exact hr
  have h2 : step target_tm ⟨some 1, ⟨0, (1 : Fin 2) >> default, default⟩⟩ =
      some (evalStackCfg s₀) := raw_B0 ((1 : Fin 2) >> default) default
  exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

-- Chunked blank-tape orbit checkpoints (`Δ ≤ 6` per `rfl` hop for fast kernel replay)
private def s_1 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 1)], []⟩
private def s_2 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [], [(.R1, 0), (.R10, 0)]⟩
private def s_3 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [], [(.R1, 2), (.R10, 0)]⟩
private def s_9 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_15 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 2), (.R10, 0)]⟩
private def s_18 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 1)], [(.R1, 1), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_24 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L1, 0), (.L0, 0), (.L011, 0), (.L1, 5)], [(.R1, 0), (.R10, 0)]⟩
private def s_30 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 1)], [(.R1, 0), (.R10, 0)]⟩
private def s_33 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 2)], [(.R1, 5), (.R10, 0), (.R1, 2), (.R10, 0)]⟩
private def s_39 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_45 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 1)], [(.R1, 7), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_51 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 2), (.L1, 1)], [(.R10, 0), (.R1, 1), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_56 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L011, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_62 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R10, 0), (.R1, 6), (.R10, 0)]⟩
private def s_68 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L011, 2), (.L1, 1)], [(.R1, 1), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 2), (.R10, 0)]⟩
private def s_69 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 1)], [(.R1, 1), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 2), (.R10, 0)]⟩
private def s_75 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L1, 3), (.L0, 0), (.L1, 0)], []⟩
private def s_81 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 3), (.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_87 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 0), (.R10, 0)]⟩
private def s_93 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_99 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L0, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 0), (.R10, 0)]⟩
private def s_105 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R1, 10), (.R10, 0)]⟩
private def s_111 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L011, 2), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_117 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R10, 0), (.R1, 1), (.R10, 0), (.R1, 8), (.R10, 0)]⟩
private def s_123 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R10, 0), (.R1, 1), (.R10, 0), (.R50, 0), (.R1, 0), (.R10, 0)]⟩
private def s_129 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 4), (.R10, 0)]⟩
private def s_135 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 2), (.R10, 0)]⟩
private def s_141 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 10), (.R10, 0)]⟩
private def s_147 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L011, 2), (.L0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 2), (.R10, 0)]⟩
private def s_153 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 9), (.R10, 0), (.R1, 8), (.R10, 0)]⟩
private def s_159 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L0, 0), (.L1, 0)], [(.R1, 7), (.R10, 0), (.R1, 13), (.R10, 0), (.R1, 8), (.R10, 0)]⟩
private def s_165 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 3), (.L011, 1), (.L1, 1)], [(.R1, 7), (.R10, 0), (.R1, 13), (.R10, 0), (.R1, 8), (.R10, 0)]⟩
private def s_171 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 4), (.L1, 3), (.L011, 1), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R10, 0), (.R1, 1), (.R10, 0), (.R50, 0), (.R1, 0), (.R10, 0)]⟩
private def s_177 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 4), (.L1, 3), (.L011, 1), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R1, 4), (.R10, 0)]⟩
private def s_183 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 4), (.L1, 3), (.L011, 1), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R1, 2), (.R10, 0)]⟩
private def s_189 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L011, 4), (.L1, 3), (.L011, 1), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R1, 10), (.R10, 0)]⟩
private def s_195 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L011, 2), (.L0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L011, 4), (.L1, 3), (.L011, 1), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R1, 2), (.R10, 0)]⟩
private def s_200 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L011, 4), (.L1, 3), (.L011, 1), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R1, 7), (.R10, 0), (.R1, 8), (.R10, 0)]⟩
private def s_206 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 4), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R1, 15), (.R10, 0), (.R1, 8), (.R10, 0)]⟩
private def s_212 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R50, 2), (.R1, 12), (.R10, 0)]⟩
private def s_218 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R50, 2), (.R1, 12), (.R10, 0)]⟩
private def s_224 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 5), (.R10, 0), (.R1, 7), (.R10, 0), (.R50, 0), (.R1, 12), (.R10, 0)]⟩
private def s_230 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 16), (.R10, 0)]⟩
private def s_236 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 0), (.L011, 4), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 2), (.R10, 0)]⟩
private def s_242 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L0, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 5), (.R10, 0), (.R50, 0), (.R1, 8), (.R10, 0)]⟩
private def s_248 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 1), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 12), (.R10, 0)]⟩
private def s_254 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L011, 1), (.L1, 7), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R50, 1), (.R1, 2), (.R10, 0)]⟩
private def s_260 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 3), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 4), (.R10, 0)]⟩
private def s_266 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 3), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 6), (.R10, 0)]⟩
private def s_272 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 3), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 5), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 2), (.R10, 0)]⟩
private def s_278 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.L011, 0), (.L1, 3), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], []⟩
private def s_284 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L0, 1), (.L1, 0), (.L011, 0), (.L1, 3), (.L011, 0), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R50, 0), (.R1, 5), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_290 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L011, 2), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 7), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_296 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L011, 2), (.L1, 1)], [(.R1, 1), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 5), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_302 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 3), (.L0, 0), (.L1, 0)], [(.R1, 5), (.R10, 0), (.R50, 0), (.R1, 5), (.R10, 0), (.R1, 5), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_308 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R10, 0), (.R1, 5), (.R10, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_314 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 0), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R1, 5), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_320 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L011, 0), (.L1, 5)], [(.R1, 7), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_326 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L011, 0), (.L1, 2)], [(.R1, 1), (.R10, 0), (.R50, 0), (.R1, 7), (.R10, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_332 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R1, 7), (.R10, 0), (.R1, 7), (.R10, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_338 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R1, 11), (.R10, 0), (.R1, 7), (.R10, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_344 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R50, 0), (.R1, 7), (.R10, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_350 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L011, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R50, 1), (.R1, 11), (.R10, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_356 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 1), (.L1, 3), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R50, 1), (.R1, 11), (.R10, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_362 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R1, 5), (.R10, 0), (.R1, 7), (.R10, 0), (.R1, 11), (.R10, 0), (.R1, 9), (.R10, 0), (.R1, 5), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_368 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L011, 3), (.L1, 3), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_374 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R1, 1), (.R10, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_380 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R50, 0), (.R1, 5), (.R10, 0), (.R50, 1), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_386 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 2)], [(.R1, 7), (.R10, 0), (.R50, 0), (.R1, 5), (.R10, 0), (.R50, 1), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_392 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R10, 0), (.R1, 9), (.R10, 0), (.R50, 1), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_398 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R50, 2), (.R1, 7), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_401 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 1)], [(.R50, 3), (.R1, 7), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_201 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L1, 3), (.L011, 1), (.L1, 3), (.L011, 1), (.L1, 1)], [(.R1, 1), (.R10, 0), (.R50, 0), (.R1, 11), (.R10, 0), (.R1, 8), (.R10, 0)]⟩
private def s_402 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 3), (.L011, 1), (.L0, 0), (.L1, 0), (.L011, 0), (.L1, 0), (.L011, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0)], [(.R1, 7), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)]⟩

private theorem iterStack_trans {a b : ℕ} {s₁ s₂ s₃ : GuardedStackState StackMode TokL TokR}
    (h1 : iterGuardedStack stepStack a s₁ = some s₂)
    (h2 : iterGuardedStack stepStack b s₂ = some s₃) :
    iterGuardedStack stepStack (a + b) s₁ = some s₃ := by
  induction a generalizing s₁ with
  | zero =>
      cases Option.some.inj h1
      rw [Nat.zero_add]
      exact h2
  | succ k ih =>
      rw [show (k + 1) + b = (k + b) + 1 by omega]
      rw [GuardedStack.iterGuardedStack_succ] at h1 ⊢
      cases hst : stepStack s₁ with
      | none => rw [hst] at h1; nomatch h1
      | some s' => rw [hst] at h1; exact ih h1

private theorem iterStack_trans_eq (a b c : ℕ)
    (s₁ s₂ s₃ : GuardedStackState StackMode TokL TokR)
    (hc : a + b = c)
    (h1 : iterGuardedStack stepStack a s₁ = some s₂)
    (h2 : iterGuardedStack stepStack b s₂ = some s₃) :
    iterGuardedStack stepStack c s₁ = some s₃ := by
  rw [← hc]
  exact iterStack_trans h1 h2

private theorem hop_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := rfl
private theorem hop_1_2 : iterGuardedStack stepStack 1 s_1 = some s_2 := rfl
private theorem hop_2_3 : iterGuardedStack stepStack 1 s_2 = some s_3 := rfl
private theorem hop_3_9 : iterGuardedStack stepStack 6 s_3 = some s_9 := rfl
private theorem hop_9_15 : iterGuardedStack stepStack 6 s_9 = some s_15 := rfl
private theorem hop_15_18 : iterGuardedStack stepStack 3 s_15 = some s_18 := rfl
private theorem hop_18_24 : iterGuardedStack stepStack 6 s_18 = some s_24 := rfl
private theorem hop_24_30 : iterGuardedStack stepStack 6 s_24 = some s_30 := rfl
private theorem hop_30_33 : iterGuardedStack stepStack 3 s_30 = some s_33 := rfl
private theorem hop_33_39 : iterGuardedStack stepStack 6 s_33 = some s_39 := rfl
private theorem hop_39_45 : iterGuardedStack stepStack 6 s_39 = some s_45 := rfl
private theorem hop_45_51 : iterGuardedStack stepStack 6 s_45 = some s_51 := rfl
private theorem hop_51_56 : iterGuardedStack stepStack 5 s_51 = some s_56 := rfl
private theorem hop_56_62 : iterGuardedStack stepStack 6 s_56 = some s_62 := rfl
private theorem hop_62_68 : iterGuardedStack stepStack 6 s_62 = some s_68 := rfl
private theorem hop_68_69 : iterGuardedStack stepStack 1 s_68 = some s_69 := rfl
private theorem hop_69_75 : iterGuardedStack stepStack 6 s_69 = some s_75 := rfl
private theorem hop_75_81 : iterGuardedStack stepStack 6 s_75 = some s_81 := rfl
private theorem hop_81_87 : iterGuardedStack stepStack 6 s_81 = some s_87 := rfl
private theorem hop_87_93 : iterGuardedStack stepStack 6 s_87 = some s_93 := rfl
private theorem hop_93_99 : iterGuardedStack stepStack 6 s_93 = some s_99 := rfl
private theorem hop_99_105 : iterGuardedStack stepStack 6 s_99 = some s_105 := rfl
private theorem hop_105_111 : iterGuardedStack stepStack 6 s_105 = some s_111 := rfl
private theorem hop_111_117 : iterGuardedStack stepStack 6 s_111 = some s_117 := rfl
private theorem hop_117_123 : iterGuardedStack stepStack 6 s_117 = some s_123 := rfl
private theorem hop_123_129 : iterGuardedStack stepStack 6 s_123 = some s_129 := rfl
private theorem hop_129_135 : iterGuardedStack stepStack 6 s_129 = some s_135 := rfl
private theorem hop_135_141 : iterGuardedStack stepStack 6 s_135 = some s_141 := rfl
private theorem hop_141_147 : iterGuardedStack stepStack 6 s_141 = some s_147 := rfl
private theorem hop_147_153 : iterGuardedStack stepStack 6 s_147 = some s_153 := rfl
private theorem hop_153_159 : iterGuardedStack stepStack 6 s_153 = some s_159 := rfl
private theorem hop_159_165 : iterGuardedStack stepStack 6 s_159 = some s_165 := rfl
private theorem hop_165_171 : iterGuardedStack stepStack 6 s_165 = some s_171 := rfl
private theorem hop_171_177 : iterGuardedStack stepStack 6 s_171 = some s_177 := rfl
private theorem hop_177_183 : iterGuardedStack stepStack 6 s_177 = some s_183 := rfl
private theorem hop_183_189 : iterGuardedStack stepStack 6 s_183 = some s_189 := rfl
private theorem hop_189_195 : iterGuardedStack stepStack 6 s_189 = some s_195 := rfl
private theorem hop_195_200 : iterGuardedStack stepStack 5 s_195 = some s_200 := rfl
private theorem hop_200_206 : iterGuardedStack stepStack 6 s_200 = some s_206 := rfl
private theorem hop_206_212 : iterGuardedStack stepStack 6 s_206 = some s_212 := rfl
private theorem hop_212_218 : iterGuardedStack stepStack 6 s_212 = some s_218 := rfl
private theorem hop_218_224 : iterGuardedStack stepStack 6 s_218 = some s_224 := rfl
private theorem hop_224_230 : iterGuardedStack stepStack 6 s_224 = some s_230 := rfl
private theorem hop_230_236 : iterGuardedStack stepStack 6 s_230 = some s_236 := rfl
private theorem hop_236_242 : iterGuardedStack stepStack 6 s_236 = some s_242 := rfl
private theorem hop_242_248 : iterGuardedStack stepStack 6 s_242 = some s_248 := rfl
private theorem hop_248_254 : iterGuardedStack stepStack 6 s_248 = some s_254 := rfl
private theorem hop_254_260 : iterGuardedStack stepStack 6 s_254 = some s_260 := rfl
private theorem hop_260_266 : iterGuardedStack stepStack 6 s_260 = some s_266 := rfl
private theorem hop_266_272 : iterGuardedStack stepStack 6 s_266 = some s_272 := rfl
private theorem hop_272_278 : iterGuardedStack stepStack 6 s_272 = some s_278 := rfl
private theorem hop_278_284 : iterGuardedStack stepStack 6 s_278 = some s_284 := rfl
private theorem hop_284_290 : iterGuardedStack stepStack 6 s_284 = some s_290 := rfl
private theorem hop_290_296 : iterGuardedStack stepStack 6 s_290 = some s_296 := rfl
private theorem hop_296_302 : iterGuardedStack stepStack 6 s_296 = some s_302 := rfl
private theorem hop_302_308 : iterGuardedStack stepStack 6 s_302 = some s_308 := rfl
private theorem hop_308_314 : iterGuardedStack stepStack 6 s_308 = some s_314 := rfl
private theorem hop_314_320 : iterGuardedStack stepStack 6 s_314 = some s_320 := rfl
private theorem hop_320_326 : iterGuardedStack stepStack 6 s_320 = some s_326 := rfl
private theorem hop_326_332 : iterGuardedStack stepStack 6 s_326 = some s_332 := rfl
private theorem hop_332_338 : iterGuardedStack stepStack 6 s_332 = some s_338 := rfl
private theorem hop_338_344 : iterGuardedStack stepStack 6 s_338 = some s_344 := rfl
private theorem hop_344_350 : iterGuardedStack stepStack 6 s_344 = some s_350 := rfl
private theorem hop_350_356 : iterGuardedStack stepStack 6 s_350 = some s_356 := rfl
private theorem hop_356_362 : iterGuardedStack stepStack 6 s_356 = some s_362 := rfl
private theorem hop_362_368 : iterGuardedStack stepStack 6 s_362 = some s_368 := rfl
private theorem hop_368_374 : iterGuardedStack stepStack 6 s_368 = some s_374 := rfl
private theorem hop_374_380 : iterGuardedStack stepStack 6 s_374 = some s_380 := rfl
private theorem hop_380_386 : iterGuardedStack stepStack 6 s_380 = some s_386 := rfl
private theorem hop_386_392 : iterGuardedStack stepStack 6 s_386 = some s_392 := rfl
private theorem hop_392_398 : iterGuardedStack stepStack 6 s_392 = some s_398 := rfl
private theorem hop_398_401 : iterGuardedStack stepStack 3 s_398 = some s_401 := rfl

private theorem orb_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := hop_0_1
private theorem orb_2 : iterGuardedStack stepStack 2 s₀ = some s_2 :=
  iterStack_trans_eq 1 1 2 s₀ s_1 s_2 rfl orb_1 hop_1_2
private theorem orb_3 : iterGuardedStack stepStack 3 s₀ = some s_3 :=
  iterStack_trans_eq 2 1 3 s₀ s_2 s_3 rfl orb_2 hop_2_3
private theorem orb_9 : iterGuardedStack stepStack 9 s₀ = some s_9 :=
  iterStack_trans_eq 3 6 9 s₀ s_3 s_9 rfl orb_3 hop_3_9
private theorem orb_15 : iterGuardedStack stepStack 15 s₀ = some s_15 :=
  iterStack_trans_eq 9 6 15 s₀ s_9 s_15 rfl orb_9 hop_9_15
private theorem orb_18 : iterGuardedStack stepStack 18 s₀ = some s_18 :=
  iterStack_trans_eq 15 3 18 s₀ s_15 s_18 rfl orb_15 hop_15_18
private theorem orb_24 : iterGuardedStack stepStack 24 s₀ = some s_24 :=
  iterStack_trans_eq 18 6 24 s₀ s_18 s_24 rfl orb_18 hop_18_24
private theorem orb_30 : iterGuardedStack stepStack 30 s₀ = some s_30 :=
  iterStack_trans_eq 24 6 30 s₀ s_24 s_30 rfl orb_24 hop_24_30
private theorem orb_33 : iterGuardedStack stepStack 33 s₀ = some s_33 :=
  iterStack_trans_eq 30 3 33 s₀ s_30 s_33 rfl orb_30 hop_30_33
private theorem orb_39 : iterGuardedStack stepStack 39 s₀ = some s_39 :=
  iterStack_trans_eq 33 6 39 s₀ s_33 s_39 rfl orb_33 hop_33_39
private theorem orb_45 : iterGuardedStack stepStack 45 s₀ = some s_45 :=
  iterStack_trans_eq 39 6 45 s₀ s_39 s_45 rfl orb_39 hop_39_45
private theorem orb_51 : iterGuardedStack stepStack 51 s₀ = some s_51 :=
  iterStack_trans_eq 45 6 51 s₀ s_45 s_51 rfl orb_45 hop_45_51
private theorem orb_56 : iterGuardedStack stepStack 56 s₀ = some s_56 :=
  iterStack_trans_eq 51 5 56 s₀ s_51 s_56 rfl orb_51 hop_51_56
private theorem orb_62 : iterGuardedStack stepStack 62 s₀ = some s_62 :=
  iterStack_trans_eq 56 6 62 s₀ s_56 s_62 rfl orb_56 hop_56_62
private theorem orb_68 : iterGuardedStack stepStack 68 s₀ = some s_68 :=
  iterStack_trans_eq 62 6 68 s₀ s_62 s_68 rfl orb_62 hop_62_68
private theorem orb_69 : iterGuardedStack stepStack 69 s₀ = some s_69 :=
  iterStack_trans_eq 68 1 69 s₀ s_68 s_69 rfl orb_68 hop_68_69
private theorem orb_75 : iterGuardedStack stepStack 75 s₀ = some s_75 :=
  iterStack_trans_eq 69 6 75 s₀ s_69 s_75 rfl orb_69 hop_69_75
private theorem orb_81 : iterGuardedStack stepStack 81 s₀ = some s_81 :=
  iterStack_trans_eq 75 6 81 s₀ s_75 s_81 rfl orb_75 hop_75_81
private theorem orb_87 : iterGuardedStack stepStack 87 s₀ = some s_87 :=
  iterStack_trans_eq 81 6 87 s₀ s_81 s_87 rfl orb_81 hop_81_87
private theorem orb_93 : iterGuardedStack stepStack 93 s₀ = some s_93 :=
  iterStack_trans_eq 87 6 93 s₀ s_87 s_93 rfl orb_87 hop_87_93
private theorem orb_99 : iterGuardedStack stepStack 99 s₀ = some s_99 :=
  iterStack_trans_eq 93 6 99 s₀ s_93 s_99 rfl orb_93 hop_93_99
private theorem orb_105 : iterGuardedStack stepStack 105 s₀ = some s_105 :=
  iterStack_trans_eq 99 6 105 s₀ s_99 s_105 rfl orb_99 hop_99_105
private theorem orb_111 : iterGuardedStack stepStack 111 s₀ = some s_111 :=
  iterStack_trans_eq 105 6 111 s₀ s_105 s_111 rfl orb_105 hop_105_111
private theorem orb_117 : iterGuardedStack stepStack 117 s₀ = some s_117 :=
  iterStack_trans_eq 111 6 117 s₀ s_111 s_117 rfl orb_111 hop_111_117
private theorem orb_123 : iterGuardedStack stepStack 123 s₀ = some s_123 :=
  iterStack_trans_eq 117 6 123 s₀ s_117 s_123 rfl orb_117 hop_117_123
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
private theorem orb_183 : iterGuardedStack stepStack 183 s₀ = some s_183 :=
  iterStack_trans_eq 177 6 183 s₀ s_177 s_183 rfl orb_177 hop_177_183
private theorem orb_189 : iterGuardedStack stepStack 189 s₀ = some s_189 :=
  iterStack_trans_eq 183 6 189 s₀ s_183 s_189 rfl orb_183 hop_183_189
private theorem orb_195 : iterGuardedStack stepStack 195 s₀ = some s_195 :=
  iterStack_trans_eq 189 6 195 s₀ s_189 s_195 rfl orb_189 hop_189_195
private theorem orb_200 : iterGuardedStack stepStack 200 s₀ = some s_200 :=
  iterStack_trans_eq 195 5 200 s₀ s_195 s_200 rfl orb_195 hop_195_200
private theorem orb_206 : iterGuardedStack stepStack 206 s₀ = some s_206 :=
  iterStack_trans_eq 200 6 206 s₀ s_200 s_206 rfl orb_200 hop_200_206
private theorem orb_212 : iterGuardedStack stepStack 212 s₀ = some s_212 :=
  iterStack_trans_eq 206 6 212 s₀ s_206 s_212 rfl orb_206 hop_206_212
private theorem orb_218 : iterGuardedStack stepStack 218 s₀ = some s_218 :=
  iterStack_trans_eq 212 6 218 s₀ s_212 s_218 rfl orb_212 hop_212_218
private theorem orb_224 : iterGuardedStack stepStack 224 s₀ = some s_224 :=
  iterStack_trans_eq 218 6 224 s₀ s_218 s_224 rfl orb_218 hop_218_224
private theorem orb_230 : iterGuardedStack stepStack 230 s₀ = some s_230 :=
  iterStack_trans_eq 224 6 230 s₀ s_224 s_230 rfl orb_224 hop_224_230
private theorem orb_236 : iterGuardedStack stepStack 236 s₀ = some s_236 :=
  iterStack_trans_eq 230 6 236 s₀ s_230 s_236 rfl orb_230 hop_230_236
private theorem orb_242 : iterGuardedStack stepStack 242 s₀ = some s_242 :=
  iterStack_trans_eq 236 6 242 s₀ s_236 s_242 rfl orb_236 hop_236_242
private theorem orb_248 : iterGuardedStack stepStack 248 s₀ = some s_248 :=
  iterStack_trans_eq 242 6 248 s₀ s_242 s_248 rfl orb_242 hop_242_248
private theorem orb_254 : iterGuardedStack stepStack 254 s₀ = some s_254 :=
  iterStack_trans_eq 248 6 254 s₀ s_248 s_254 rfl orb_248 hop_248_254
private theorem orb_260 : iterGuardedStack stepStack 260 s₀ = some s_260 :=
  iterStack_trans_eq 254 6 260 s₀ s_254 s_260 rfl orb_254 hop_254_260
private theorem orb_266 : iterGuardedStack stepStack 266 s₀ = some s_266 :=
  iterStack_trans_eq 260 6 266 s₀ s_260 s_266 rfl orb_260 hop_260_266
private theorem orb_272 : iterGuardedStack stepStack 272 s₀ = some s_272 :=
  iterStack_trans_eq 266 6 272 s₀ s_266 s_272 rfl orb_266 hop_266_272
private theorem orb_278 : iterGuardedStack stepStack 278 s₀ = some s_278 :=
  iterStack_trans_eq 272 6 278 s₀ s_272 s_278 rfl orb_272 hop_272_278
private theorem orb_284 : iterGuardedStack stepStack 284 s₀ = some s_284 :=
  iterStack_trans_eq 278 6 284 s₀ s_278 s_284 rfl orb_278 hop_278_284
private theorem orb_290 : iterGuardedStack stepStack 290 s₀ = some s_290 :=
  iterStack_trans_eq 284 6 290 s₀ s_284 s_290 rfl orb_284 hop_284_290
private theorem orb_296 : iterGuardedStack stepStack 296 s₀ = some s_296 :=
  iterStack_trans_eq 290 6 296 s₀ s_290 s_296 rfl orb_290 hop_290_296
private theorem orb_302 : iterGuardedStack stepStack 302 s₀ = some s_302 :=
  iterStack_trans_eq 296 6 302 s₀ s_296 s_302 rfl orb_296 hop_296_302
private theorem orb_308 : iterGuardedStack stepStack 308 s₀ = some s_308 :=
  iterStack_trans_eq 302 6 308 s₀ s_302 s_308 rfl orb_302 hop_302_308
private theorem orb_314 : iterGuardedStack stepStack 314 s₀ = some s_314 :=
  iterStack_trans_eq 308 6 314 s₀ s_308 s_314 rfl orb_308 hop_308_314
private theorem orb_320 : iterGuardedStack stepStack 320 s₀ = some s_320 :=
  iterStack_trans_eq 314 6 320 s₀ s_314 s_320 rfl orb_314 hop_314_320
private theorem orb_326 : iterGuardedStack stepStack 326 s₀ = some s_326 :=
  iterStack_trans_eq 320 6 326 s₀ s_320 s_326 rfl orb_320 hop_320_326
private theorem orb_332 : iterGuardedStack stepStack 332 s₀ = some s_332 :=
  iterStack_trans_eq 326 6 332 s₀ s_326 s_332 rfl orb_326 hop_326_332
private theorem orb_338 : iterGuardedStack stepStack 338 s₀ = some s_338 :=
  iterStack_trans_eq 332 6 338 s₀ s_332 s_338 rfl orb_332 hop_332_338
private theorem orb_344 : iterGuardedStack stepStack 344 s₀ = some s_344 :=
  iterStack_trans_eq 338 6 344 s₀ s_338 s_344 rfl orb_338 hop_338_344
private theorem orb_350 : iterGuardedStack stepStack 350 s₀ = some s_350 :=
  iterStack_trans_eq 344 6 350 s₀ s_344 s_350 rfl orb_344 hop_344_350
private theorem orb_356 : iterGuardedStack stepStack 356 s₀ = some s_356 :=
  iterStack_trans_eq 350 6 356 s₀ s_350 s_356 rfl orb_350 hop_350_356
private theorem orb_362 : iterGuardedStack stepStack 362 s₀ = some s_362 :=
  iterStack_trans_eq 356 6 362 s₀ s_356 s_362 rfl orb_356 hop_356_362
private theorem orb_368 : iterGuardedStack stepStack 368 s₀ = some s_368 :=
  iterStack_trans_eq 362 6 368 s₀ s_362 s_368 rfl orb_362 hop_362_368
private theorem orb_374 : iterGuardedStack stepStack 374 s₀ = some s_374 :=
  iterStack_trans_eq 368 6 374 s₀ s_368 s_374 rfl orb_368 hop_368_374
private theorem orb_380 : iterGuardedStack stepStack 380 s₀ = some s_380 :=
  iterStack_trans_eq 374 6 380 s₀ s_374 s_380 rfl orb_374 hop_374_380
private theorem orb_386 : iterGuardedStack stepStack 386 s₀ = some s_386 :=
  iterStack_trans_eq 380 6 386 s₀ s_380 s_386 rfl orb_380 hop_380_386
private theorem orb_392 : iterGuardedStack stepStack 392 s₀ = some s_392 :=
  iterStack_trans_eq 386 6 392 s₀ s_386 s_392 rfl orb_386 hop_386_392
private theorem orb_398 : iterGuardedStack stepStack 398 s₀ = some s_398 :=
  iterStack_trans_eq 392 6 398 s₀ s_392 s_398 rfl orb_392 hop_392_398
private theorem orb_401 : iterGuardedStack stepStack 401 s₀ = some s_401 :=
  iterStack_trans_eq 398 3 401 s₀ s_398 s_401 rfl orb_398 hop_398_401

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨18, 56, s_18, s_56, by decide, by decide, by decide, orb_18, orb_56,
    by decide, by decide, by decide⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.R.length ∧
       12 ≤ guardedStackBitLen specR s_nd1.R ∧
       guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) :=
  ⟨33, 69, s_33, s_69, by decide, by decide, by decide, orb_33, orb_69,
    by decide, by decide, by decide⟩

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L011, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨200, s_200, s_201, by decide, orb_200, rfl,
    4, [(.L1, 3), (.L011, 1), (.L1, 3), (.L011, 1), (.L1, 1)],
    rfl, by decide, ⟨(.L011, 4), rfl⟩⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R50, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨401, s_401, s_402, by decide, orb_401, rfl,
    3, [(.R1, 7), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R50, 0), (.R1, 9), (.R10, 0), (.R1, 0), (.R10, 0)],
    rfl, by decide, ⟨(.R50, 3), rfl⟩⟩

private theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mCR => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mAL => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mFL => exact ⟨3, s_3, by decide, orb_3, rfl⟩
  | mF1 => exact ⟨2, s_2, by decide, orb_2, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L011, .R50,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    right_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_L ((evalValid_iff s).mp hv).1⟩,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_R ((evalValid_iff s).mp hv).2.1⟩,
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

end BusyBeaver.M_1RB1RD_1RC1LD_0LA1RA_1LE0RC_HHH1LF_0LA0LB
