/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic

/-!
# Busy Beaver Machine `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_HHH1LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ### 1. Finite Enums, Structural Guard (`guardSpec`), and Pure Computable `stepStack` -/

/-- Six canonical macro-modes (`1..6`, eliminating TM control state `D = 5`). -/
inductive StackMode where
  | mAR
  | mER
  | mFR
  | mBL
  | mCL
  | mEL
  deriving DecidableEq, Repr

/-- Left half-tape word-run tokens (`O = [1]`, `Z1 = [0, 1]`, `WL = [1, 0, 1, 0, 1]`).
    Every token has zero `00` factors and ends in `1`, guaranteeing `NoFactor [0, 0, 1]`
    unconditionally on the entire `leftSide` (`ndDfaStates = 0`). -/
inductive TokL where
  | O
  | Z1
  | WL
  deriving DecidableEq, Repr

/-- Right half-tape word-run tokens (`Z = [0]`, `O = [1]`, `Z1 = [0, 1]`, `WR = [0, 0, 1, 0, 1]`). -/
inductive TokR where
  | Z
  | O
  | Z1
  | WR
  deriving DecidableEq, Repr

/-- Left word-run encoding spec (`stride = 1, offset = 1, base = []`). -/
def specL : GuardedStackSpec (Fin 2) TokL where
  word := fun
    | .O => [1]
    | .Z1 => [0, 1]
    | .WL => [1, 0, 1, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

/-- Right word-run encoding spec (`stride = 1, offset = 1, base = []`). -/
def specR : GuardedStackSpec (Fin 2) TokR where
  word := fun
    | .Z => [0]
    | .O => [1]
    | .Z1 => [0, 1]
    | .WR => [0, 0, 1, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

/-- Pure computable data-driven structural guard (`ndDfaStates = 0`, 1-state trivial `.leftSide` DFA).
    Strictly isolated from `stepStack` and `target_tm`. -/
def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 0 where
  headOkL := fun m headL =>
    match m, headL with
    | .mFR, (.O, _) :: _ => true
    | .mFR, (.WL, _) :: _ => true
    | .mFR, _ => false
    | .mEL, (.O, _) :: _ => true
    | .mEL, (.WL, _) :: _ => true
    | .mEL, _ => false
    | _, _ => true
  headOkR := fun m headR =>
    match m, headR with
    | .mER, (.O, _) :: _ => false
    | _, _ => true
  winOkL := fun f₁ f₂ _ =>
    f₁.1 != f₂.1 && !(f₁.1 == .O && f₂.1 == .Z1 && decide (1 ≤ f₂.2.1.val))
  winOkR := fun f₁ f₂ _ =>
    f₁.1 != f₂.1 &&
    !(f₁.1 == .Z && f₂.1 == .O) &&
    !(f₁.1 == .Z && f₂.1 == .Z1 && decide (1 ≤ f₂.2.1.val))
  tailOkL := fun _ => true
  tailOkR := fun f => f.1 != .Z
  dfa := .leftSide {
    topDown := true
    seed := fun _ _ _ => ⟨0, by decide⟩
    step := fun _ _ => ⟨0, by decide⟩
    acc := fun _ _ => true
  }

/-! #### Pure Computable Half-Tape Smart Constructors (Isolated from `guardSpec` and `target_tm`) -/

def pushWLL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.WL, d) :: rest => (.WL, d + k + 1) :: rest
  | k + 1, L => (.WL, k) :: L

def pushZ1L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.Z1, d) :: rest => (.Z1, d + k + 1) :: rest
  | k + 1, L => (.Z1, k) :: L

def push1L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.O, d) :: rest => (.O, d + k + 1) :: rest
  | k + 1, (.Z1, d + 1) :: rest =>
    let tail := match d with | 0 => rest | d' + 1 => (.Z1, d') :: rest
    let body := pushWLL 1 tail
    match k with
    | 0 => body
    | k' + 1 => (.O, k') :: body
  | k + 1, L => (.O, k) :: L

def push0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.O, 0) :: rest => pushZ1L 1 rest
  | (.O, d + 1) :: rest => pushZ1L 1 ((.O, d) :: rest)
  | (.WL, 0) :: rest => pushZ1L 3 rest
  | (.WL, d + 1) :: rest => pushZ1L 3 ((.WL, d) :: rest)
  | (.Z1, d) :: rest => (.Z1, d) :: rest

def push10L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, [] =>
    match k with
    | 0 => [(.O, 0)]
    | 1 => [(.O, 0), (.Z1, 0)]
    | k' + 2 =>
      match k' with
      | 0 => [(.WL, 0)]
      | j + 1 => [(.WL, 0), (.Z1, j)]
  | k + 1, (.O, 0) :: rest => push1L 1 (pushZ1L (k + 1) rest)
  | k + 1, (.O, d + 1) :: rest => push1L 1 (pushZ1L (k + 1) ((.O, d) :: rest))
  | k + 1, (.WL, 0) :: rest => push1L 1 (pushZ1L (k + 3) rest)
  | k + 1, (.WL, d + 1) :: rest => push1L 1 (pushZ1L (k + 3) ((.WL, d) :: rest))
  | _ + 1, (.Z1, d) :: rest => (.Z1, d) :: rest

def pushWRR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.WR, d) :: rest => (.WR, d + k + 1) :: rest
  | k + 1, R => (.WR, k) :: R

def push1R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.O, d) :: rest => (.O, d + k + 1) :: rest
  | k + 1, R => (.O, k) :: R

def pushZ1R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.Z1, d) :: rest => (.Z1, d + k + 1) :: rest
  | k + 1, R => (.Z1, k) :: R

def push0R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _ + 1, [] => []
  | k + 1, (.Z, d) :: rest => (.Z, d + k + 1) :: rest
  | k + 1, (.O, 0) :: rest => push0R k (pushZ1R 1 rest)
  | k + 1, (.O, d + 1) :: rest => push0R k (pushZ1R 1 ((.O, d) :: rest))
  | k + 1, (.Z1, d + 1) :: rest =>
    let tail := match d with | 0 => rest | d' + 1 => (.Z1, d') :: rest
    push0R k (pushWRR 1 tail)
  | k + 1, R => (.Z, k) :: R

def pushBitR (b : Bool) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  if b then push1R 1 R else push0R 1 R

def pushBitsR : List Bool → List (TokR × ℕ) → List (TokR × ℕ)
  | [], R => R
  | b :: bs, R => pushBitR b (pushBitsR bs R)

def push010R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => push0R 1 (push1R 1 (push0R 1 (push010R q R)))

def push001R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => push0R 1 (push0R 1 (push1R 1 (push001R q R)))

def push100R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => push1R 1 (push0R 1 (push0R 1 (push100R q R)))

def peelBitR : List (TokR × ℕ) → Bool × List (TokR × ℕ)
  | [] => (false, [])
  | (.Z, 0) :: rest => (false, rest)
  | (.Z, d + 1) :: rest => (false, (.Z, d) :: rest)
  | (.O, 0) :: rest => (true, rest)
  | (.O, d + 1) :: rest => (true, (.O, d) :: rest)
  | (.Z1, 0) :: rest => (false, push1R 1 rest)
  | (.Z1, d + 1) :: rest => (false, push1R 1 ((.Z1, d) :: rest))
  | (.WR, 0) :: rest => (false, pushBitsR [false, true, false, true] rest)
  | (.WR, d + 1) :: rest => (false, pushBitsR [false, true, false, true] ((.WR, d) :: rest))

def enterER (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match R with
  | (.O, 0) :: rest => ⟨.mBL, L, push0R 1 rest⟩
  | (.O, d + 1) :: rest => ⟨.mBL, L, push0R 1 ((.O, d) :: rest)⟩
  | _ => ⟨.mER, L, R⟩

def enterEL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match L with
  | [] => ⟨.mFR, [(.O, 0)], R⟩
  | (.Z1, 0) :: rest => ⟨.mFR, push1L 2 rest, R⟩
  | (.Z1, d + 1) :: rest => ⟨.mFR, push1L 2 ((.Z1, d) :: rest), R⟩
  | _ => ⟨.mEL, L, R⟩

/-- Pure computable one-sided word-stack macro step (`none` iff halting in `1` raw TM step!).
    Strictly isolated from `guardSpec` and `target_tm`. -/
def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => some ⟨.mBL, s.L, pushBitsR [false, true, true] []⟩
    | (.Z, 0) :: rest =>
      match rest with
      | (.Z1, 0) :: r2 => some ⟨.mCL, s.L, pushBitsR [true, false, false] r2⟩
      | (.WR, 0) :: r2 => some ⟨.mBL, s.L, pushBitsR [false, true, true, true, false, true] r2⟩
      | (.WR, d2 + 1) :: r2 =>
        some ⟨.mBL, s.L, pushBitsR [false, true, true, true, false, true] ((.WR, d2) :: r2)⟩
      | _ => none
    | (.Z, 1) :: rest =>
      let (_, r3) := peelBitR rest
      some ⟨.mBL, s.L, pushBitsR [false, true, true] r3⟩
    | (.Z, 2) :: rest => some ⟨.mBL, s.L, pushBitsR [false, true, true] rest⟩
    | (.Z, d + 3) :: rest => some ⟨.mBL, s.L, pushBitsR [false, true, true] ((.Z, d) :: rest)⟩
    | (.O, 0) :: rest => some ⟨.mFR, push1L 1 s.L, rest⟩
    | (.O, 1) :: rest => some (enterER (push1L 2 s.L) rest)
    | (.O, 2) :: rest => some ⟨.mBL, push1L 2 s.L, push0R 1 rest⟩
    | (.O, d + 3) :: rest => some ⟨.mBL, push1L 2 s.L, push0R 1 ((.O, d) :: rest)⟩
    | (.Z1, d) :: rest =>
      match s.L with
      | [] => some ⟨.mFR, [(.O, 0)], (.Z1, d) :: rest⟩
      | (.Z1, 0) :: restL =>
        some ⟨.mFR, push10L (d + 1) (push1L 2 restL), rest⟩
      | (.Z1, dL + 1) :: restL =>
        some ⟨.mFR, push10L (d + 1) (push1L 2 ((.Z1, dL) :: restL)), rest⟩
      | _ => some ⟨.mEL, s.L, (.Z1, d) :: rest⟩
    | (.WR, 0) :: rest => some ⟨.mCL, s.L, pushBitsR [true, false, false, false, true] rest⟩
    | (.WR, d + 1) :: rest =>
      some ⟨.mCL, s.L, pushBitsR [true, false, false, false, true] ((.WR, d) :: rest)⟩
  | .mER =>
    match s.R with
    | [] => some ⟨.mFR, push1L 1 s.L, []⟩
    | (.Z, 0) :: rest => some ⟨.mFR, push1L 1 s.L, rest⟩
    | (.Z, 1) :: rest => some ⟨.mAR, push0L (push1L 1 s.L), rest⟩
    | (.Z, 2) :: rest =>
      let (_, r3) := peelBitR rest
      let (b4, r4) := peelBitR r3
      let l1 := push0L (push1L 1 s.L)
      if b4 then some ⟨.mCL, l1, pushBitsR [true, false, false] r4⟩
      else some ⟨.mBL, l1, pushBitsR [false, true, true] r4⟩
    | (.Z, 3) :: rest =>
      let (_, r5) := peelBitR rest
      some ⟨.mBL, push0L (push1L 1 s.L), pushBitsR [false, true, true] r5⟩
    | (.Z, 4) :: rest =>
      some ⟨.mBL, push0L (push1L 1 s.L), pushBitsR [false, true, true] rest⟩
    | (.Z, d + 5) :: rest =>
      some ⟨.mBL, push0L (push1L 1 s.L), pushBitsR [false, true, true] ((.Z, d) :: rest)⟩
    | (.O, _) :: _ => none
    | (.Z1, d) :: rest => some (enterER (push1L (2 * (d + 1)) s.L) rest)
    | (.WR, d) :: rest => some ⟨.mFR, pushWLL (d + 1) s.L, rest⟩
  | .mFR =>
    match s.R with
    | [] => some ⟨.mAR, push0L s.L, []⟩
    | (.Z, 0) :: rest => some ⟨.mAR, push0L s.L, rest⟩
    | (.Z, 1) :: rest =>
      let (_, r2) := peelBitR rest
      let (b3, r3) := peelBitR r2
      let l1 := push0L s.L
      if b3 then some ⟨.mCL, l1, pushBitsR [true, false, false] r3⟩
      else some ⟨.mBL, l1, pushBitsR [false, true, true] r3⟩
    | (.Z, 2) :: rest =>
      let (_, r4) := peelBitR rest
      some ⟨.mBL, push0L s.L, pushBitsR [false, true, true] r4⟩
    | (.Z, 3) :: rest =>
      some ⟨.mBL, push0L s.L, pushBitsR [false, true, true] rest⟩
    | (.Z, d + 4) :: rest =>
      some ⟨.mBL, push0L s.L, pushBitsR [false, true, true] ((.Z, d) :: rest)⟩
    | (.O, 0) :: rest => some (enterER (push1L 1 s.L) rest)
    | (.O, 1) :: rest => some ⟨.mBL, push1L 1 s.L, push0R 1 rest⟩
    | (.O, d + 2) :: rest => some ⟨.mBL, push1L 1 s.L, push0R 1 ((.O, d) :: rest)⟩
    | (.Z1, d) :: rest => some ⟨.mFR, push10L (d + 1) s.L, rest⟩
    | (.WR, d) :: rest => some ⟨.mFR, pushWLL (d + 1) s.L, rest⟩
  | .mBL =>
    match s.L with
    | [] =>
      let (b, r1) := peelBitR s.R
      if b then some ⟨.mBL, [], pushBitsR [false, false] r1⟩
      else some (enterEL [] (pushBitsR [true, true] r1))
    | (.O, d) :: rest =>
      let m := d + 1
      let q := m / 3
      let rMid := push001R q s.R
      match m % 3 with
      | 0 => some ⟨.mBL, rest, rMid⟩
      | 1 => some ⟨.mCL, rest, push1R 1 rMid⟩
      | _ => some (enterEL rest (pushBitsR [false, true] rMid))
    | (.WL, d) :: rest => some ⟨.mBL, rest, pushWRR (d + 1) s.R⟩
    | (.Z1, d) :: rest =>
      let (b, r1) := peelBitR s.R
      if b then
        match d with
        | 0 => some ⟨.mCL, rest, pushBitsR [true, false, false] r1⟩
        | 1 => some (enterEL rest (pushBitsR [true, true, true, false, false] r1))
        | 2 => some ⟨.mBL, rest, pushBitsR [false, false, true, false, true, false, false] r1⟩
        | d' + 3 =>
          some ⟨.mBL, rest, push0R 1 (push1R (2 * (d' + 1))
            (pushBitsR [false, true, false, true, false, false] r1))⟩
      else
        some ⟨.mBL, rest, push0R 1 (push1R (2 * (d + 1)) r1)⟩
  | .mCL =>
    match s.L with
    | [] => none
    | (.O, d) :: rest =>
      let m := d + 1
      let q := m / 3
      let rMid := push100R q s.R
      match m % 3 with
      | 0 => some ⟨.mCL, rest, rMid⟩
      | 1 => some (enterEL rest (push0R 1 rMid))
      | _ => some ⟨.mBL, rest, pushBitsR [false, false] rMid⟩
    | (.WL, 0) :: rest =>
      some ⟨.mAR, pushZ1L 1 (push1L 1 (pushZ1L 1 rest)), s.R⟩
    | (.WL, d + 1) :: rest =>
      some ⟨.mAR, pushZ1L 1 (push1L 1 (pushZ1L 1 ((.WL, d) :: rest))), s.R⟩
    | (.Z1, 0) :: rest => some (enterEL rest (push1R 2 s.R))
    | (.Z1, 1) :: rest => some ⟨.mFR, push1L 2 rest, push1R 2 s.R⟩
    | (.Z1, d + 2) :: rest => some ⟨.mFR, push1L 2 ((.Z1, d) :: rest), push1R 2 s.R⟩
  | .mEL =>
    match s.L with
    | (.O, d) :: rest =>
      let m := d + 1
      let q := m / 3
      let rMid := push010R q s.R
      match m % 3 with
      | 0 => some (enterEL rest rMid)
      | 1 => some ⟨.mBL, rest, push0R 1 rMid⟩
      | _ => some ⟨.mCL, rest, pushBitsR [true, false] rMid⟩
    | (.WL, d) :: rest =>
      some ⟨.mBL, rest, pushWRR d (pushBitsR [false, true, true, true, true] s.R)⟩
    | _ => none

/-! ### 2. `modeIsRight`, `modePfx*`, `evalStackCfg`, and `IsInOneSidedWordStackSystem` -/

def modeIsRight : StackMode → Bool
  | .mAR | .mER | .mFR => true
  | .mBL | .mCL | .mEL => false

def modePfxL : StackMode → List (Fin 2) := fun _ => []
def modePfxR : StackMode → List (Fin 2) := fun _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let lbL := encGuardedHalf specL s.L
  let lbR := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => lbL {{(2 : Fin 6)}}> lbR
  | .mER => lbL {{(0 : Fin 6)}}> lbR
  | .mFR => lbL {{(1 : Fin 6)}}> lbR
  | .mBL => lbL <{{(3 : Fin 6)}} lbR
  | .mCL => lbL <{{(4 : Fin 6)}} lbR
  | .mEL => lbL <{{(0 : Fin 6)}} lbR

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

private theorem valid_modes_aux :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m
  · exact ⟨2, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  · exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  · exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  · exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · exact ⟨4, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · exact ⟨0, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem gsEffCushion_zero_L (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = 0 := rfl

private theorem gsEffCushion_zero_R (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := rfl

/-! ### 3. Structural Word-Stack Properties (`validL`, `validR`, Smart-Constructor Invariants) -/

private def validL (L : List (TokL × ℕ)) : Prop :=
  checkWordStackWindows guardSpec.winOkL L = true

private def validR (R : List (TokR × ℕ)) : Prop :=
  checkWordStackWindows guardSpec.winOkR R = true ∧
  checkWordStackTail guardSpec.tailOkR R = true

private def isHeadOneL : List (TokL × ℕ) → Prop
  | (.O, _) :: _ => True
  | (.WL, _) :: _ => True
  | _ => False

private def isHeadZeroR : List (TokR × ℕ) → Prop
  | (.O, _) :: _ => False
  | _ => True

private theorem evalOneSidedValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      (s.mode = .mFR → isHeadOneL s.L) ∧
      (s.mode = .mEL → isHeadOneL s.L) ∧
      (s.mode = .mER → isHeadZeroR s.R) ∧
      validL s.L ∧ validR s.R := by
  rcases s with ⟨m, L, R⟩
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  have htailL : checkWordStackTail guardSpec.tailOkL L = true := by
    induction L with
    | nil => rfl
    | cons _ r ih => cases r with | nil => rfl | cons _ _ => exact ih
  have hdfa : evalOneSidedDfa
      { topDown := true
        seed := fun _ _ _ => (⟨0, by decide⟩ : Fin 1)
        step := fun _ _ => (⟨0, by decide⟩ : Fin 1)
        acc := fun _ _ => true } m L R = true := rfl
  simp only [validL, validR]
  constructor
  · rintro ⟨hL, hR, hwL, hwR, _, htR, _⟩
    refine ⟨?_, ?_, ?_, hwL, hwR, htR⟩
    · intro hm; subst hm; cases L with
      | nil => simp [guardSpec] at hL
      | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [guardSpec, isHeadOneL] at hL ⊢
    · intro hm; subst hm; cases L with
      | nil => simp [guardSpec] at hL
      | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [guardSpec, isHeadOneL] at hL ⊢
    · intro hm; subst hm; cases R with
      | nil => trivial
      | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [guardSpec, isHeadZeroR] at hR ⊢
  · rintro ⟨hFR, hEL, hER, hwL, hwR, htR⟩
    refine ⟨?_, ?_, hwL, hwR, htailL, htR, hdfa⟩
    · cases m with
      | mAR | mER | mBL | mCL => rfl
      | mFR =>
        have hp := hFR rfl
        cases L with
        | nil => cases hp
        | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | rfl | cases hp
      | mEL =>
        have hp := hEL rfl
        cases L with
        | nil => cases hp
        | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | rfl | cases hp
    · cases m with
      | mAR | mFR | mBL | mCL | mEL => rfl
      | mER =>
        have hp := hER rfl
        cases R with
        | nil => rfl
        | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | rfl | cases hp

private theorem tagWordStackCount_ge1_iff (d : ℕ) :
    1 ≤ (tagWordStackCount d).1.val ↔ 1 ≤ d := by
  simp only [tagWordStackCount]
  constructor <;> intro h <;> omega

private theorem validL_cons_head {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest)) :
    t₁ ≠ t₂ ∧ ¬ (t₁ = .O ∧ t₂ = .Z1 ∧ 1 ≤ d₂) ∧ validL ((t₂, d₂) :: rest) := by
  have hwrest : validL ((t₂, d₂) :: rest) :=
    OneSidedWordStack.checkWordStackWindows_tail _ h
  have hloc : guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
      (match rest with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
    cases rest with
    | nil => exact h
    | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp h).1
  simp only [guardSpec, Bool.and_eq_true, Bool.not_eq_true'] at hloc
  refine ⟨by cases t₁ <;> cases t₂ <;> simp at hloc ⊢, ?_, hwrest⟩
  rintro ⟨rfl, rfl, hd⟩
  have htag : 1 ≤ (tagWordStackCount d₂).1.val := (tagWordStackCount_ge1_iff d₂).mpr hd
  simp [htag] at hloc

private theorem validL_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validL (f :: rest)) : validL rest :=
  OneSidedWordStack.checkWordStackWindows_tail _ h

private theorem validL_mk_cons {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (hne : t₁ ≠ t₂) (hno : ¬ (t₁ = .O ∧ t₂ = .Z1 ∧ 1 ≤ d₂))
    (h : validL ((t₂, d₂) :: rest)) :
    validL ((t₁, d₁) :: (t₂, d₂) :: rest) := by
  have hloc : ∀ opt, guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt = true := by
    intro opt
    dsimp only [guardSpec]
    have hb1 : (t₁ != t₂) = true := by cases t₁ <;> cases t₂ <;> simp_all
    have hb2 : (t₁ == .O && t₂ == .Z1 && decide (1 ≤ (tagWordStackCount d₂).1.val)) = false := by
      cases t₁ <;> cases t₂ <;> first | rfl | (
        simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
        intro h1; exact hno ⟨rfl, rfl, (tagWordStackCount_ge1_iff d₂).mp h1⟩)
    rw [hb1, hb2]; rfl
  cases rest with
  | nil => exact hloc none
  | cons _ _ =>
    change (guardSpec.winOkL _ _ (some _) && checkWordStackWindows guardSpec.winOkL _) = true
    rw [hloc _, h]; rfl

private theorem validR_cons_head {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest)) :
    t₁ ≠ t₂ ∧ ¬ (t₁ = .Z ∧ t₂ = .O) ∧ ¬ (t₁ = .Z ∧ t₂ = .Z1 ∧ 1 ≤ d₂) ∧
    validR ((t₂, d₂) :: rest) := by
  rcases h with ⟨hw, ht⟩
  have hwrest : checkWordStackWindows guardSpec.winOkR ((t₂, d₂) :: rest) = true :=
    OneSidedWordStack.checkWordStackWindows_tail _ hw
  have hloc : guardSpec.winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
      (match rest with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
    cases rest with
    | nil => exact hw
    | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hw).1
  simp only [guardSpec, Bool.and_eq_true, Bool.not_eq_true'] at hloc
  refine ⟨by cases t₁ <;> cases t₂ <;> simp at hloc ⊢,
          by rintro ⟨rfl, rfl⟩; simp at hloc,
          ?_, hwrest, ht⟩
  rintro ⟨rfl, rfl, hd⟩
  have htag : 1 ≤ (tagWordStackCount d₂).1.val := (tagWordStackCount_ge1_iff d₂).mpr hd
  simp [htag] at hloc

private theorem validR_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : validR (f :: rest)) : validR rest := by
  cases rest with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => exact (validR_cons_head h).2.2.2

private theorem validR_mk_cons {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (hne : t₁ ≠ t₂) (hno1 : ¬ (t₁ = .Z ∧ t₂ = .O)) (hno2 : ¬ (t₁ = .Z ∧ t₂ = .Z1 ∧ 1 ≤ d₂))
    (h : validR ((t₂, d₂) :: rest)) :
    validR ((t₁, d₁) :: (t₂, d₂) :: rest) := by
  have hloc : ∀ opt, guardSpec.winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt = true := by
    intro opt
    dsimp only [guardSpec]
    have hb1 : (t₁ != t₂) = true := by cases t₁ <;> cases t₂ <;> simp_all
    have hb2 : (t₁ == .Z && t₂ == .O) = false := by
      cases t₁ <;> cases t₂ <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hno1
    have hb3 : (t₁ == .Z && t₂ == .Z1 && decide (1 ≤ (tagWordStackCount d₂).1.val)) = false := by
      cases t₁ <;> cases t₂ <;> first | rfl | (
        simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
        intro h1; exact hno2 ⟨rfl, rfl, (tagWordStackCount_ge1_iff d₂).mp h1⟩)
    rw [hb1, hb2, hb3]; rfl
  rcases h with ⟨hw, ht⟩
  refine ⟨?_, ht⟩
  cases rest with
  | nil => exact hloc none
  | cons _ _ =>
    change (guardSpec.winOkR _ _ (some _) && checkWordStackWindows guardSpec.winOkR _) = true
    rw [hloc _, hw]; rfl

private theorem validR_singleton_ne_Z {t : TokR} {d : ℕ} (h : validR [(t, d)]) : t ≠ .Z := by
  intro ht; subst ht; simp [validR, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, guardSpec] at h

/-! #### Basic List-Power & `ListBlank` Helpers -/

private theorem list_pow_zero {α : Type} (w : List α) : (w ^ (0 : ℕ)) = [] := rfl
private theorem list_pow_succ {α : Type} (w : List α) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl
private theorem list_pow_add {α : Type} (w : List α) : ∀ m n : ℕ, w ^ (m + n) = w ^ m ++ w ^ n
  | 0, _ => by simp [list_pow_zero]
  | m + 1, n => by
    rw [Nat.succ_add, list_pow_succ, list_pow_succ, List.append_assoc, list_pow_add w m n]
private theorem list_pow_one {α : Type} (w : List α) : w ^ (1 : ℕ) = w := List.append_nil w
private theorem list_pow_succ' {α : Type} (w : List α) (n : ℕ) : w ^ (n + 1) = w ^ n ++ w := by
  have := list_pow_add w n 1; rwa [list_pow_one] at this
private theorem list_pow_length {α : Type} (w : List α) : ∀ n : ℕ, (w ^ n).length = n * w.length
  | 0 => by simp [list_pow_zero]
  | n + 1 => by
    rw [list_pow_succ, List.length_append, list_pow_length w n, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem lbAppend_append (xs ys : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    (xs ++ ys) +> lb = xs +> (ys +> lb) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (ListBlank.cons b) ih

private theorem encL_cons (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((t, d) :: rest) =
      ((specL.word t) ^ (d + 1)) +> encGuardedHalf specL rest := by
  simp only [encGuardedHalf_nil, encGuardedHalf_cons, specL, Nat.one_mul]

private theorem encR_cons (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((t, d) :: rest) =
      ((specR.word t) ^ (d + 1)) +> encGuardedHalf specR rest := by
  simp only [encGuardedHalf_nil, encGuardedHalf_cons, specR, Nat.one_mul]

private theorem lb_nth_cons_zero (a : Fin 2) (t : ListBlank (Fin 2)) : (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]

private theorem lb_nth_cons_succ (a : Fin 2) (t : ListBlank (Fin 2)) (i : ℕ) :
    (a >> t).nth (i + 1) = t.nth i := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem lb_nth_default : ∀ i : ℕ, (default : ListBlank (Fin 2)).nth i = 0
  | 0 => by rw [ListBlank.nth_zero]; rfl
  | i + 1 => by
    rw [ListBlank.nth_succ]
    have ht : (default : ListBlank (Fin 2)).tail = default := rfl
    rw [ht]; exact lb_nth_default i

private theorem lbPre_zeros_default : ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> default = default
  | 0 => rfl
  | n + 1 => by
    change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> default) = default
    rw [lbPre_zeros_default n]; exact ListBlank.cons_zero_default

/-! #### Smart-Constructor Validity & `encGuardedHalf` Equivalence (`L`) -/

private theorem pushWLL_valid (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    validL (pushWLL k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact validL_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) h
      · exact validL_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) h
      · cases rest with
        | nil => rfl
        | cons _ _ => exact validL_mk_cons (validL_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1) (validL_tail h)

private theorem pushWLL_headOne (k : ℕ) (L : List (TokL × ℕ)) :
    isHeadOneL (pushWLL (k + 1) L) := by
  cases L with
  | nil => trivial
  | cons f _ => rcases f with ⟨t, d⟩; cases t <;> trivial

private theorem encL_pushWLL (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushWLL k L) =
      (([1, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl
      · dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl
      · dsimp only [pushWLL]; rw [encL_cons, encL_cons]; dsimp only [specL]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([1, 0, 1, 0, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest)
          (by omega)

private theorem pushZ1L_valid (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    validL (pushZ1L k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact validL_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) h
      · cases rest with
        | nil => rfl
        | cons _ _ => exact validL_mk_cons (validL_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1) (validL_tail h)
      · exact validL_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) h

private theorem encL_pushZ1L (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushZ1L k L) =
      (([0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl
      · dsimp only [pushZ1L]; rw [encL_cons, encL_cons]; dsimp only [specL]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([0, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest) (by omega)
      · dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl

private theorem push1L_valid (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    validL (push1L k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · cases rest with
        | nil => rfl
        | cons _ _ =>
          rcases validL_cons_head h with ⟨hne, hno, ht⟩
          exact validL_mk_cons hne hno ht
      · cases d with
        | zero => exact validL_mk_cons (by decide) (by rintro ⟨_, _, h1⟩; omega) h
        | succ d' =>
          have hcons : ∀ {M : List (TokL × ℕ)}, validL (pushWLL 1 M) →
              ∀ k'' : ℕ, validL ((.O, k'') :: pushWLL 1 M) := by
            intro M hM k''
            cases M with
            | nil => exact validL_mk_cons (by decide) (by rintro ⟨_, h2, _⟩; cases h2) hM
            | cons g gr =>
              rcases g with ⟨gt, gd⟩
              cases gt <;> exact validL_mk_cons (by decide) (by rintro ⟨_, h2, _⟩; cases h2) hM
          cases d' with
          | zero =>
            have hbody := pushWLL_valid 1 (validL_tail h)
            cases k' with | zero => exact hbody | succ k'' => exact hcons hbody k''
          | succ j =>
            have htail : validL ((.Z1, j) :: rest) := by
              cases rest with
              | nil => rfl
              | cons _ _ =>
                exact validL_mk_cons (validL_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1) (validL_tail h)
            have hbody := pushWLL_valid 1 htail
            cases k' with | zero => exact hbody | succ k'' => exact hcons hbody k''
      · exact validL_mk_cons (by decide) (by rintro ⟨_, h2, _⟩; cases h2) h

private theorem push1L_headOne (k : ℕ) (L : List (TokL × ℕ)) :
    isHeadOneL (push1L (k + 1) L) := by
  cases L with
  | nil => trivial
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t
    · trivial
    · cases d with
      | zero => trivial
      | succ d' =>
        cases k with
        | zero => exact pushWLL_headOne 0 _
        | succ _ => trivial
    · trivial

private theorem encL_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push1L k L) =
      (([1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [push1L]; rw [encL_cons, encL_cons]; dsimp only [specL]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([1] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest) (by omega)
      · cases d with
        | zero => dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl
        | succ d' =>
          have hcore : encGuardedHalf specL (pushWLL 1 (match d' with | 0 => rest | j + 1 => (.Z1, j) :: rest)) =
              (1 : Fin 2) >> encGuardedHalf specL ((.Z1, d' + 1) :: rest) := by
            rw [encL_pushWLL]
            cases d' with
            | zero => rw [encL_cons]; rfl
            | succ j =>
              rw [encL_cons, encL_cons]; simp only [specL]
              change ([1, 0, 1, 0, 1] +> (([0, 1] : List (Fin 2)) ^ (j + 1) +> encGuardedHalf specL rest)) =
                (1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ (j + 3) +> encGuardedHalf specL rest)
              rfl
          cases k' with
          | zero => exact hcore
          | succ k'' =>
            change encGuardedHalf specL ((.O, k'') :: pushWLL 1 _) =
              (([1] : List (Fin 2)) ^ (k'' + 2)) +> encGuardedHalf specL ((.Z1, d' + 1) :: rest)
            rw [encL_cons, hcore]
            simp only [specL]
            rw [list_pow_succ' ([1] : List (Fin 2)) (k'' + 1), lbAppend_append]; rfl
      · dsimp only [pushWLL, pushZ1L, push1L]; rw [encL_cons]; rfl

private theorem push0L_valid {L : List (TokL × ℕ)} (h : validL L) :
    validL (push0L L) := by
  cases L with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t
    · cases d with
      | zero => exact pushZ1L_valid 1 (validL_tail h)
      | succ d' =>
        have hd : validL ((.O, d') :: rest) := by
          cases rest with
          | nil => rfl
          | cons _ _ =>
            rcases validL_cons_head h with ⟨hne, hno, ht⟩
            exact validL_mk_cons hne hno ht
        exact pushZ1L_valid 1 hd
    · exact h
    · cases d with
      | zero => exact pushZ1L_valid 3 (validL_tail h)
      | succ d' =>
        have hd : validL ((.WL, d') :: rest) := by
          cases rest with
          | nil => rfl
          | cons _ _ => exact validL_mk_cons (validL_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1) (validL_tail h)
        exact pushZ1L_valid 3 hd

private theorem encL_push0L {L : List (TokL × ℕ)} (h1 : L = [] ∨ isHeadOneL L) :
    encGuardedHalf specL (push0L L) = (0 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t
    · cases d with
      | zero => dsimp only [push0L]; rw [encL_pushZ1L, encL_cons]; rfl
      | succ d' => dsimp only [push0L]; rw [encL_pushZ1L, encL_cons, encL_cons]; rfl
    · rcases h1 with hnil | hho
      · cases hnil
      · cases hho
    · cases d with
      | zero => dsimp only [push0L]; rw [encL_pushZ1L, encL_cons]; rfl
      | succ d' => dsimp only [push0L]; rw [encL_pushZ1L, encL_cons, encL_cons]; rfl

private theorem push10L_valid (k : ℕ) {L : List (TokL × ℕ)} (h : validL L) :
    validL (push10L k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => rcases k' with _ | _ | _ | j <;> rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · cases d with
        | zero => exact push1L_valid 1 (pushZ1L_valid (k' + 1) (validL_tail h))
        | succ d' =>
          have hd : validL ((.O, d') :: rest) := by
            cases rest with
            | nil => rfl
            | cons _ _ => rcases validL_cons_head h with ⟨hne, hno, ht⟩; exact validL_mk_cons hne hno ht
          exact push1L_valid 1 (pushZ1L_valid (k' + 1) hd)
      · exact h
      · cases d with
        | zero => exact push1L_valid 1 (pushZ1L_valid (k' + 3) (validL_tail h))
        | succ d' =>
          have hd : validL ((.WL, d') :: rest) := by
            cases rest with
            | nil => rfl
            | cons _ _ => exact validL_mk_cons (validL_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1) (validL_tail h)
          exact push1L_valid 1 (pushZ1L_valid (k' + 3) hd)

private theorem push10L_headOne (k : ℕ) {L : List (TokL × ℕ)} (h : isHeadOneL L) :
    isHeadOneL (push10L (k + 1) L) := by
  cases L with
  | nil => cases h
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t
    · cases d with
      | zero => exact push1L_headOne 0 (pushZ1L (k + 1) rest)
      | succ d' => exact push1L_headOne 0 (pushZ1L (k + 1) ((.O, d') :: rest))
    · cases h
    · cases d with
      | zero => exact push1L_headOne 0 (pushZ1L (k + 3) rest)
      | succ d' => exact push1L_headOne 0 (pushZ1L (k + 3) ((.WL, d') :: rest))

private theorem list_10_pow_shift : ∀ (k : ℕ) (xs : ListBlank (Fin 2)),
    (([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> xs) =
      (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> xs)
  | 0, _ => rfl
  | k + 1, xs => by
    change (1 : Fin 2) >> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> xs))) = _
    rw [list_10_pow_shift k xs]; rfl

private theorem encL_push10L (k : ℕ) {L : List (TokL × ℕ)} (h : isHeadOneL L) :
    encGuardedHalf specL (push10L k L) =
      (([1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => cases h
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · cases d with
        | zero =>
          simp only [push10L]; rw [encL_push1L, encL_pushZ1L, encL_cons]
          change (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (k' + 1)) +> encGuardedHalf specL rest) = _
          rw [← list_10_pow_shift]; rfl
        | succ d' =>
          simp only [push10L]; rw [encL_push1L, encL_pushZ1L, encL_cons, encL_cons]
          change (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (k' + 1)) +> ((([1] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specL rest)) = _
          rw [← list_10_pow_shift]; rfl
      · cases h
      · cases d with
        | zero =>
          simp only [push10L]; rw [encL_push1L, encL_pushZ1L, encL_cons]
          change (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (k' + 3)) +> encGuardedHalf specL rest) = _
          rw [show k' + 3 = (k' + 1) + 2 from by omega, list_pow_add, lbAppend_append, ← list_10_pow_shift]
          rfl
        | succ d' =>
          simp only [push10L]; rw [encL_push1L, encL_pushZ1L, encL_cons, encL_cons]
          change (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (k' + 3)) +> ((([1, 0, 1, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specL rest)) = _
          rw [show k' + 3 = (k' + 1) + 2 from by omega, list_pow_add, lbAppend_append, ← list_10_pow_shift]
          rfl

/-! #### Smart-Constructor Validity & `encGuardedHalf` Equivalence (`R`) -/

private theorem pushWRR_valid (k : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushWRR k R) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h
      · cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ =>
          exact validR_mk_cons (validR_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1)
            (by rintro ⟨h1, _⟩; cases h1) (validR_tail h)

private theorem encR_pushWRR (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushWRR k R) =
      (([0, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil => dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
      · dsimp only [pushWRR]; rw [encR_cons, encR_cons]; dsimp only [specR]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([0, 0, 1, 0, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest)
          (by omega)

private theorem push1R_valid (k : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (push1R k R) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h
      · cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ =>
          exact validR_mk_cons (validR_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1)
            (by rintro ⟨h1, _⟩; cases h1) (validR_tail h)
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h

private theorem encR_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push1R k R) =
      (([1] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil => dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
      · dsimp only [push1R]; rw [encR_cons, encR_cons]; dsimp only [specR]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([1] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest) (by omega)
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl

private theorem pushZ1R_valid (k : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushZ1R k R) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h
      · cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ =>
          exact validR_mk_cons (validR_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1)
            (by rintro ⟨h1, _⟩; cases h1) (validR_tail h)
      · exact validR_mk_cons (by decide) (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) h

private theorem encR_pushZ1R (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushZ1R k R) =
      (([0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil => dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl
      · dsimp only [pushZ1R]; rw [encR_cons, encR_cons]; dsimp only [specR]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([0, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest) (by omega)
      · dsimp only [pushWRR, push1R, pushZ1R]; rw [encR_cons]; rfl

private theorem push0R_valid : ∀ (k : ℕ) {R : List (TokR × ℕ)}, validR R → validR (push0R k R)
  | 0, _, h => h
  | _ + 1, [], _ => ⟨rfl, rfl⟩
  | k' + 1, (.Z, d) :: rest, h => by
    cases rest with
    | nil => exact absurd rfl (validR_singleton_ne_Z h)
    | cons _ _ =>
      rcases validR_cons_head h with ⟨hne, hno1, hno2, ht⟩
      exact validR_mk_cons hne hno1 hno2 ht
  | k' + 1, (.O, 0) :: rest, h => push0R_valid k' (pushZ1R_valid 1 (validR_tail h))
  | k' + 1, (.O, d + 1) :: rest, h => by
    have hd : validR ((.O, d) :: rest) := by
      cases rest with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ =>
        exact validR_mk_cons (validR_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1)
          (by rintro ⟨h1, _⟩; cases h1) (validR_tail h)
    exact push0R_valid k' (pushZ1R_valid 1 hd)
  | k' + 1, (.Z1, 0) :: rest, h =>
    validR_mk_cons (by decide) (by rintro ⟨_, h2⟩; cases h2) (by rintro ⟨_, _, h1⟩; omega) h
  | k' + 1, (.Z1, 0 + 1) :: rest, h => push0R_valid k' (pushWRR_valid 1 (validR_tail h))
  | k' + 1, (.Z1, j + 1 + 1) :: rest, h => by
    have htail : validR ((.Z1, j) :: rest) := by
      cases rest with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ =>
        exact validR_mk_cons (validR_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1)
          (by rintro ⟨h1, _⟩; cases h1) (validR_tail h)
    exact push0R_valid k' (pushWRR_valid 1 htail)
  | k' + 1, (.WR, d) :: rest, h =>
    validR_mk_cons (by decide) (by rintro ⟨_, h2⟩; cases h2) (by rintro ⟨_, h2, _⟩; cases h2) h

private theorem encR_push0R : ∀ (k : ℕ) (R : List (TokR × ℕ)),
    encGuardedHalf specR (push0R k R) =
      (([0] : List (Fin 2)) ^ k) +> encGuardedHalf specR R
  | 0, _ => rfl
  | k' + 1, [] => by
    change default = (([0] : List (Fin 2)) ^ (k' + 1)) +> default
    exact (lbPre_zeros_default (k' + 1)).symm
  | k' + 1, (.Z, d) :: rest => by
    dsimp only [push0R]; rw [encR_cons, encR_cons]; dsimp only [specR]
    rw [← lbAppend_append, ← list_pow_add]
    exact congrArg (fun u => (([0] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest) (by omega)
  | k' + 1, (.O, 0) :: rest => by
    dsimp only [push0R]; rw [encR_push0R k', encR_pushZ1R, encR_cons]
    rw [list_pow_succ' ([0] : List (Fin 2)) k', lbAppend_append]; rfl
  | k' + 1, (.O, d + 1) :: rest => by
    dsimp only [push0R]; rw [encR_push0R k', encR_pushZ1R, encR_cons, encR_cons]
    rw [list_pow_succ' ([0] : List (Fin 2)) k', lbAppend_append]; rfl
  | k' + 1, (.Z1, 0) :: rest => by dsimp only [push0R]; rw [encR_cons]; rfl
  | k' + 1, (.Z1, d + 1) :: rest => by
    dsimp only [push0R]; rw [encR_push0R k', encR_pushWRR]
    rw [list_pow_succ' ([0] : List (Fin 2)) k', lbAppend_append]
    cases d with
    | zero => rw [encR_cons]; rfl
    | succ j => rw [encR_cons, encR_cons]; rfl
  | k' + 1, (.WR, d) :: rest => by dsimp only [push0R]; rw [encR_cons]; rfl

private theorem pushBitsR_valid (bs : List Bool) {R : List (TokR × ℕ)} (h : validR R) :
    validR (pushBitsR bs R) := by
  induction bs with
  | nil => exact h
  | cons b bs ih => cases b with | false => exact push0R_valid 1 ih | true => exact push1R_valid 1 ih

def boolsToFin2 : List Bool → List (Fin 2)
  | [] => []
  | false :: bs => 0 :: boolsToFin2 bs
  | true :: bs => 1 :: boolsToFin2 bs

private theorem encR_pushBitsR (bs : List Bool) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushBitsR bs R) = boolsToFin2 bs +> encGuardedHalf specR R := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change encGuardedHalf specR (push0R 1 (pushBitsR bs R)) = (0 : Fin 2) >> (boolsToFin2 bs +> _)
      rw [encR_push0R, ih]; rfl
    · change encGuardedHalf specR (push1R 1 (pushBitsR bs R)) = (1 : Fin 2) >> (boolsToFin2 bs +> _)
      rw [encR_push1R, ih]; rfl

private theorem push010R_valid (q : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (push010R q R) := by
  induction q with
  | zero => exact h
  | succ _ ih => exact push0R_valid 1 (push1R_valid 1 (push0R_valid 1 ih))

private theorem encR_push010R (q : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push010R q R) =
      (([0, 1, 0] : List (Fin 2)) ^ q) +> encGuardedHalf specR R := by
  induction q with
  | zero => rfl
  | succ q' ih =>
    change encGuardedHalf specR (push0R 1 (push1R 1 (push0R 1 (push010R q' R)))) = _
    rw [encR_push0R, encR_push1R, encR_push0R, ih]; rfl

private theorem push001R_valid (q : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (push001R q R) := by
  induction q with
  | zero => exact h
  | succ _ ih => exact push0R_valid 1 (push0R_valid 1 (push1R_valid 1 ih))

private theorem encR_push001R (q : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push001R q R) =
      (([0, 0, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specR R := by
  induction q with
  | zero => rfl
  | succ q' ih =>
    change encGuardedHalf specR (push0R 1 (push0R 1 (push1R 1 (push001R q' R)))) = _
    rw [encR_push0R, encR_push0R, encR_push1R, ih]; rfl

private theorem push100R_valid (q : ℕ) {R : List (TokR × ℕ)} (h : validR R) :
    validR (push100R q R) := by
  induction q with
  | zero => exact h
  | succ _ ih => exact push1R_valid 1 (push0R_valid 1 (push0R_valid 1 ih))

private theorem encR_push100R (q : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push100R q R) =
      (([1, 0, 0] : List (Fin 2)) ^ q) +> encGuardedHalf specR R := by
  induction q with
  | zero => rfl
  | succ q' ih =>
    change encGuardedHalf specR (push1R 1 (push0R 1 (push0R 1 (push100R q' R)))) = _
    rw [encR_push1R, encR_push0R, encR_push0R, ih]; rfl

private theorem peelBitR_valid {R : List (TokR × ℕ)} (h : validR R) :
    validR (peelBitR R).2 := by
  cases R with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases d with
    | zero =>
      cases t
      · exact validR_tail h
      · exact validR_tail h
      · exact push1R_valid 1 (validR_tail h)
      · exact pushBitsR_valid _ (validR_tail h)
    | succ d' =>
      have hsub : validR ((t, d') :: rest) := by
        cases rest with
        | nil => exact ⟨rfl, h.2⟩
        | cons _ _ =>
          rcases validR_cons_head h with ⟨hne, hno1, hno2, ht⟩
          exact validR_mk_cons hne hno1 hno2 ht
      cases t
      · exact hsub
      · exact hsub
      · exact push1R_valid 1 hsub
      · exact pushBitsR_valid _ hsub

private theorem encR_peelBitR (R : List (TokR × ℕ)) :
    encGuardedHalf specR R =
      (if (peelBitR R).1 then (1 : Fin 2) else 0) >> encGuardedHalf specR (peelBitR R).2 := by
  cases R with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t <;> cases d <;> dsimp only [peelBitR]; rw [encR_cons]; dsimp only [specR]
    all_goals first
      | rfl
      | (change _ = (0 : Fin 2) >> encGuardedHalf specR (push1R 1 _); rw [encR_push1R]; rfl)
      | (change _ = (0 : Fin 2) >> encGuardedHalf specR (pushBitsR _ _); rw [encR_pushBitsR]; rfl)

/-! #### One-Sided Topological Nowhere-Density (`NoFactor [0, 0, 1]` on `encGuardedHalf specL`) -/

private theorem no_001_word_O (k : ℕ) (xs : ListBlank (Fin 2))
    (hxs : ∀ i, ¬ (xs.nth i = 0 ∧ xs.nth (i + 1) = 0 ∧ xs.nth (i + 2) = 1)) :
    ∀ i, ¬ (((([1] : List (Fin 2)) ^ k) +> xs).nth i = 0 ∧
            ((([1] : List (Fin 2)) ^ k) +> xs).nth (i + 1) = 0 ∧
            ((([1] : List (Fin 2)) ^ k) +> xs).nth (i + 2) = 1) := by
  induction k with
  | zero => exact hxs
  | succ k ih =>
    intro i ⟨h0, h1, h2⟩
    cases i with
    | zero =>
      change ((1 : Fin 2) >> _).nth 0 = 0 at h0
      rw [lb_nth_cons_zero] at h0; exact absurd h0 (by decide)
    | succ j =>
      change ((1 : Fin 2) >> _).nth (j + 1) = 0 at h0
      change ((1 : Fin 2) >> _).nth (j + 2) = 0 at h1
      change ((1 : Fin 2) >> _).nth (j + 3) = 1 at h2
      rw [lb_nth_cons_succ] at h0 h1 h2
      exact ih j ⟨h0, h1, h2⟩

private theorem no_001_word_Z1 (k : ℕ) (xs : ListBlank (Fin 2))
    (hxs : ∀ i, ¬ (xs.nth i = 0 ∧ xs.nth (i + 1) = 0 ∧ xs.nth (i + 2) = 1)) :
    ∀ i, ¬ (((([0, 1] : List (Fin 2)) ^ k) +> xs).nth i = 0 ∧
            ((([0, 1] : List (Fin 2)) ^ k) +> xs).nth (i + 1) = 0 ∧
            ((([0, 1] : List (Fin 2)) ^ k) +> xs).nth (i + 2) = 1) := by
  induction k with
  | zero => exact hxs
  | succ k ih =>
    intro i ⟨h0, h1, h2⟩
    match i with
    | 0 =>
      change ((0 : Fin 2) >> ((1 : Fin 2) >> _)).nth 1 = 0 at h1
      rw [lb_nth_cons_succ, lb_nth_cons_zero] at h1; exact absurd h1 (by decide)
    | 1 =>
      change ((0 : Fin 2) >> ((1 : Fin 2) >> _)).nth 1 = 0 at h0
      rw [lb_nth_cons_succ, lb_nth_cons_zero] at h0; exact absurd h0 (by decide)
    | j + 2 =>
      change ((0 : Fin 2) >> ((1 : Fin 2) >> _)).nth (j + 2) = 0 at h0
      change ((0 : Fin 2) >> ((1 : Fin 2) >> _)).nth (j + 3) = 0 at h1
      change ((0 : Fin 2) >> ((1 : Fin 2) >> _)).nth (j + 4) = 1 at h2
      rw [lb_nth_cons_succ, lb_nth_cons_succ] at h0 h1 h2
      exact ih j ⟨h0, h1, h2⟩

private theorem no_001_word_WL (k : ℕ) (xs : ListBlank (Fin 2))
    (hxs : ∀ i, ¬ (xs.nth i = 0 ∧ xs.nth (i + 1) = 0 ∧ xs.nth (i + 2) = 1)) :
    ∀ i, ¬ (((([1, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> xs).nth i = 0 ∧
            ((([1, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> xs).nth (i + 1) = 0 ∧
            ((([1, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> xs).nth (i + 2) = 1) := by
  induction k with
  | zero => exact hxs
  | succ k ih =>
    intro i ⟨h0, h1, h2⟩
    match i with
    | 0 =>
      change ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _))))).nth 0 = 0 at h0
      rw [lb_nth_cons_zero] at h0; exact absurd h0 (by decide)
    | 1 =>
      change ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _))))).nth 2 = 0 at h1
      rw [lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_zero] at h1; exact absurd h1 (by decide)
    | 2 =>
      change ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _))))).nth 2 = 0 at h0
      rw [lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_zero] at h0; exact absurd h0 (by decide)
    | 3 =>
      change ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _))))).nth 4 = 0 at h1
      rw [lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_zero] at h1
      exact absurd h1 (by decide)
    | 4 =>
      change ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _))))).nth 4 = 0 at h0
      rw [lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_zero] at h0
      exact absurd h0 (by decide)
    | j + 5 =>
      change ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _))))).nth (j + 5) = 0 at h0
      change ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _))))).nth (j + 6) = 0 at h1
      change ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> _))))).nth (j + 7) = 1 at h2
      rw [lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_succ, lb_nth_cons_succ] at h0 h1 h2
      exact ih j ⟨h0, h1, h2⟩

private theorem encL_no_001_aux : ∀ (L : List (TokL × ℕ)) (i : ℕ),
    ¬ ((encGuardedHalf specL L).nth i = 0 ∧
       (encGuardedHalf specL L).nth (i + 1) = 0 ∧
       (encGuardedHalf specL L).nth (i + 2) = 1)
  | [], i => by
    intro ⟨_, _, h2⟩
    have : (encGuardedHalf specL []).nth (i + 2) = 0 := lb_nth_default (i + 2)
    rw [this] at h2; exact absurd h2 (by decide)
  | (t, d) :: rest, i => by
    rw [encL_cons]
    cases t
    · exact no_001_word_O (d + 1) _ (encL_no_001_aux rest) i
    · exact no_001_word_Z1 (d + 1) _ (encL_no_001_aux rest) i
    · exact no_001_word_WL (d + 1) _ (encL_no_001_aux rest) i

private theorem nowhere_dense_L :
    IsTrulyNowhereDenseFamily (fun s : GuardedStackState StackMode TokL TokR =>
      evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specL s.L) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  exact encL_no_001_aux s.L pos ⟨hmatch 0 (by decide), hmatch 1 (by decide), hmatch 2 (by decide)⟩

/-! #### Global Injectivity of `encGuardedHalf specL`, `specR`, and `evalStackCfg` -/

private def flatL : List (TokL × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest => (specL.word t) ^ (d + 1) ++ flatL rest

private def flatR : List (TokR × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest => (specR.word t) ^ (d + 1) ++ flatR rest

private theorem encL_eq_flatL : ∀ L : List (TokL × ℕ), encGuardedHalf specL L = flatL L +> default
  | [] => rfl
  | (t, d) :: rest => by rw [encL_cons, flatL, lbAppend_append, encL_eq_flatL rest]

private theorem encR_eq_flatR : ∀ R : List (TokR × ℕ), encGuardedHalf specR R = flatR R +> default
  | [] => rfl
  | (t, d) :: rest => by rw [encR_cons, flatR, lbAppend_append, encR_eq_flatR rest]

private theorem getLast?_append_ne_nil {α : Type} :
    ∀ {xs ys : List α}, ys ≠ [] → (xs ++ ys).getLast? = ys.getLast?
  | [], _, _ => rfl
  | a :: xs, ys, hne => by
    have hne' : xs ++ ys ≠ [] := by
      intro h; exact hne (List.append_eq_nil_iff.mp h).2
    cases h : xs ++ ys with
    | nil => exact absurd h hne'
    | cons b t =>
      have ih : (xs ++ ys).getLast? = ys.getLast? := getLast?_append_ne_nil hne
      calc (a :: xs ++ ys).getLast?
        _ = (a :: b :: t).getLast? := by rw [List.cons_append, h]
        _ = (b :: t).getLast? := rfl
        _ = (xs ++ ys).getLast? := by rw [h]
        _ = ys.getLast? := ih

private theorem getLast?_eq_get_last {α : Type} :
    ∀ (a : α) (xs : List α), (a :: xs).getLast? = some (a :: xs)[xs.length]
  | _, [] => rfl
  | _, b :: t => getLast?_eq_get_last b t

private theorem pow_last_one (w : List (Fin 2)) (hne : w ≠ []) (hlast : w.getLast? = some 1) :
    ∀ n : ℕ, (w ^ (n + 1)).getLast? = some 1
  | 0 => by simpa [list_pow_one] using hlast
  | n + 1 => by rw [list_pow_succ', getLast?_append_ne_nil hne]; exact hlast

private theorem flatL_getLast_ne_zero : ∀ L : List (TokL × ℕ), (flatL L).getLast? ≠ some 0
  | [] => by simp [flatL]
  | [(t, d)] => by
    cases t <;> simp only [flatL, specL, List.append_nil]
    · rw [pow_last_one [1] (by decide) rfl d]; decide
    · rw [pow_last_one [0, 1] (by decide) rfl d]; decide
    · rw [pow_last_one [1, 0, 1, 0, 1] (by decide) rfl d]; decide
  | _ :: f2 :: rest => by
    have hne : flatL (f2 :: rest) ≠ [] := by
      rcases f2 with ⟨t2, d2⟩
      cases t2 <;> simp [flatL, specL, list_pow_succ]
    change ((specL.word _ ^ (_ + 1)) ++ flatL (f2 :: rest)).getLast? ≠ some 0
    rw [getLast?_append_ne_nil hne]
    exact flatL_getLast_ne_zero (f2 :: rest)

private theorem flatR_getLast_ne_zero : ∀ {R : List (TokR × ℕ)}, validR R → (flatR R).getLast? ≠ some 0
  | [], _ => by simp [flatR]
  | [(t, d)], h => by
    cases t
    · exact absurd rfl (validR_singleton_ne_Z h)
    · simp only [flatR, specR, List.append_nil]; rw [pow_last_one [1] (by decide) rfl d]; decide
    · simp only [flatR, specR, List.append_nil]; rw [pow_last_one [0, 1] (by decide) rfl d]; decide
    · simp only [flatR, specR, List.append_nil]; rw [pow_last_one [0, 0, 1, 0, 1] (by decide) rfl d]; decide
  | _ :: f2 :: rest, h => by
    have hne : flatR (f2 :: rest) ≠ [] := by
      rcases f2 with ⟨t2, d2⟩
      cases t2 <;> simp [flatR, specR, list_pow_succ]
    change ((specR.word _ ^ (_ + 1)) ++ flatR (f2 :: rest)).getLast? ≠ some 0
    rw [getLast?_append_ne_nil hne]
    exact flatR_getLast_ne_zero (validR_tail h)

private theorem lbAppend_default_inj {xs ys : List (Fin 2)}
    (hx : xs.getLast? ≠ some 0) (hy : ys.getLast? ≠ some 0)
    (heq : xs +> (default : ListBlank (Fin 2)) = ys +> default) : xs = ys := by
  have hget : ∀ (l : List (Fin 2)) (i : ℕ) (hi : i < l.length),
      (l +> (default : ListBlank (Fin 2))).nth i = l[i] := by
    intro l; induction l with
    | nil => intro i hi; simp at hi
    | cons a t ih =>
      intro i hi; cases i with
      | zero => exact lb_nth_cons_zero a _
      | succ j => exact (lb_nth_cons_succ a _ j).trans (ih j (by simpa using hi))
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b yr =>
      exfalso
      have hi : ((b :: yr) +> (default : ListBlank (Fin 2))).nth yr.length = 0 := by
        rw [← heq]; exact lb_nth_default yr.length
      rw [hget (b :: yr) yr.length (by simp)] at hi
      have hgl : (b :: yr).getLast? = some (b :: yr)[yr.length] := getLast?_eq_get_last b yr
      rw [hi] at hgl; exact hy hgl
  | cons a xr ih =>
    cases ys with
    | nil =>
      exfalso
      have hi : ((a :: xr) +> (default : ListBlank (Fin 2))).nth xr.length = 0 := by
        rw [heq]; exact lb_nth_default xr.length
      rw [hget (a :: xr) xr.length (by simp)] at hi
      have hgl : (a :: xr).getLast? = some (a :: xr)[xr.length] := getLast?_eq_get_last a xr
      rw [hi] at hgl; exact hx hgl
    | cons b yr =>
      have hab : a = b := by
        have h : (a >> (xr +> (default : ListBlank (Fin 2)))).head = (b >> (yr +> default)).head :=
          congrArg ListBlank.head heq
        rwa [ListBlank.head_cons, ListBlank.head_cons] at h
      subst hab
      have htail : xr +> (default : ListBlank (Fin 2)) = yr +> default := by
        have h : (a >> (xr +> (default : ListBlank (Fin 2)))).tail = (a >> (yr +> default)).tail :=
          congrArg ListBlank.tail heq
        rwa [ListBlank.tail_cons, ListBlank.tail_cons] at h
      have hx' : xr.getLast? ≠ some 0 := by
        cases xr with | nil => simp | cons _ _ => simpa [List.getLast?] using hx
      have hy' : yr.getLast? ≠ some 0 := by
        cases yr with | nil => simp | cons _ _ => simpa [List.getLast?] using hy
      exact congrArg (a :: ·) (ih hx' hy' htail)

private def decL : List (Fin 2) → List (TokL × ℕ)
  | [] => []
  | 1 :: xs => push1L 1 (decL xs)
  | 0 :: xs => push0L (decL xs)

private def decR : List (Fin 2) → List (TokR × ℕ)
  | [] => []
  | 1 :: xs => push1R 1 (decR xs)
  | 0 :: xs => push0R 1 (decR xs)

private theorem push1L_add_one (k : ℕ) (L : List (TokL × ℕ)) :
    push1L 1 (push1L k L) = push1L (k + 1) L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => simp [push1L]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · simp [push1L]; omega
      · cases d with
        | zero => simp [push1L]
        | succ d' =>
          cases k' with
          | zero =>
            simp only [push1L]
            cases (match d' with | 0 => rest | j + 1 => (.Z1, j) :: rest) with
            | nil => rfl
            | cons g _ => rcases g with ⟨gt, gd⟩; cases gt <;> rfl
          | succ _ => simp [push1L]
      · simp [push1L]

private theorem decL_ones : ∀ (k : ℕ) (xs : List (Fin 2)),
    decL ((([1] : List (Fin 2)) ^ k) ++ xs) = push1L k (decL xs)
  | 0, _ => rfl
  | k + 1, xs => by
    change push1L 1 (decL ((([1] : List (Fin 2)) ^ k) ++ xs)) = push1L (k + 1) (decL xs)
    rw [decL_ones k xs, push1L_add_one]

private theorem decL_Z1_step (d : ℕ) (rest : List (TokL × ℕ)) (h : validL ((.Z1, d) :: rest)) :
    push0L (push1L 1 ((.Z1, d) :: rest)) = (.Z1, d + 1) :: rest := by
  cases d with
  | zero => rfl
  | succ d' =>
    cases d' with
    | zero =>
      cases rest with
      | nil => rfl
      | cons f r =>
        rcases f with ⟨t2, d2⟩
        have hne := (validL_cons_head h).1
        cases t2 <;> first | rfl | exact absurd rfl hne
    | succ j => rfl

private theorem decL_WL_step (L : List (TokL × ℕ)) (h : validL L) :
    push1L 1 (push0L (push1L 1 (push0L (push1L 1 L)))) = pushWLL 1 L := by
  cases L with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t
    · cases d <;> rfl
    · cases d with
      | zero =>
        cases rest with
        | nil => rfl
        | cons g r =>
          rcases g with ⟨tg, dg⟩
          have hne := (validL_cons_head h).1
          cases tg <;> first | rfl | exact absurd rfl hne
      | succ d' =>
        cases d' with
        | zero =>
          cases rest with
          | nil => rfl
          | cons g r =>
            rcases g with ⟨tg, dg⟩
            have hne := (validL_cons_head h).1
            cases tg <;> first | rfl | exact absurd rfl hne
        | succ _ => rfl
    · cases d <;> rfl

private theorem decL_flatL : ∀ (L : List (TokL × ℕ)), validL L → decL (flatL L) = L
  | [], _ => rfl
  | (.O, d) :: rest, h => by
    have hrest := validL_tail h
    change decL ((([1] : List (Fin 2)) ^ (d + 1)) ++ flatL rest) = (.O, d) :: rest
    rw [decL_ones, decL_flatL rest hrest]
    cases rest with
    | nil => rfl
    | cons f r =>
      rcases validL_cons_head h with ⟨hne, hno, _⟩
      rcases f with ⟨t2, d2⟩
      cases t2
      · exact absurd rfl hne
      · cases d2 with
        | zero => rfl
        | succ _ => exact absurd ⟨rfl, rfl, Nat.succ_pos _⟩ hno
      · rfl
  | (.Z1, d) :: rest, h => by
    have hrest := validL_tail h
    have hbase : decL (flatL rest) = rest := decL_flatL rest hrest
    induction d with
    | zero =>
      change push0L (push1L 1 (decL (flatL rest))) = (.Z1, 0) :: rest
      rw [hbase]
      cases rest with
      | nil => rfl
      | cons f r =>
        rcases f with ⟨t2, d2⟩
        have hne := (validL_cons_head h).1
        cases t2
        · cases d2 <;> rfl
        · exact absurd rfl hne
        · cases d2 <;> rfl
    | succ d' ih =>
      have hsub : validL ((.Z1, d') :: rest) := by
        cases rest with
        | nil => rfl
        | cons _ _ =>
          exact validL_mk_cons (validL_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1) hrest
      change push0L (push1L 1 (decL (flatL ((.Z1, d') :: rest)))) = (.Z1, d' + 1) :: rest
      rw [ih hsub]
      exact decL_Z1_step d' rest hsub
  | (.WL, d) :: rest, h => by
    have hrest := validL_tail h
    have hbase : decL (flatL rest) = rest := decL_flatL rest hrest
    induction d with
    | zero =>
      change push1L 1 (push0L (push1L 1 (push0L (push1L 1 (decL (flatL rest)))))) = (.WL, 0) :: rest
      rw [hbase, decL_WL_step rest hrest]
      cases rest with
      | nil => rfl
      | cons f _ =>
        rcases f with ⟨t2, d2⟩
        have hne := (validL_cons_head h).1
        cases t2 <;> first | rfl | exact absurd rfl hne
    | succ d' ih =>
      have hsub : validL ((.WL, d') :: rest) := by
        cases rest with
        | nil => rfl
        | cons _ _ =>
          exact validL_mk_cons (validL_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1) hrest
      change push1L 1 (push0L (push1L 1 (push0L (push1L 1 (decL (flatL ((.WL, d') :: rest))))))) =
        (.WL, d' + 1) :: rest
      rw [ih hsub, decL_WL_step _ hsub]; rfl

private theorem push0R_add (a b : ℕ) (R : List (TokR × ℕ)) :
    push0R a (push0R b R) = push0R (a + b) R := by
  induction b generalizing a R with
  | zero => simp [push0R]
  | succ b' ih =>
    cases R with
    | nil => cases a <;> rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t
      · cases a with
        | zero => simp [push0R]
        | succ a' => simp [push0R]; omega
      · cases d with
        | zero =>
          show push0R a (push0R b' (pushZ1R 1 rest)) = push0R (a + (b' + 1)) ((.O, 0) :: rest)
          rw [ih a (pushZ1R 1 rest), show a + (b' + 1) = (a + b') + 1 from by omega]; rfl
        | succ d' =>
          show push0R a (push0R b' (pushZ1R 1 ((.O, d') :: rest))) = push0R (a + (b' + 1)) ((.O, d' + 1) :: rest)
          rw [ih a (pushZ1R 1 ((.O, d') :: rest)), show a + (b' + 1) = (a + b') + 1 from by omega]; rfl
      · cases d with
        | zero =>
          cases a with
          | zero => simp [push0R]
          | succ a' => simp [push0R]; omega
        | succ d' =>
          show push0R a (push0R b' (pushWRR 1 _)) = push0R (a + (b' + 1)) ((.Z1, d' + 1) :: rest)
          rw [ih a _, show a + (b' + 1) = (a + b') + 1 from by omega]; rfl
      · cases a with
        | zero => simp [push0R]
        | succ a' => simp [push0R]; omega

private theorem decR_zeros : ∀ (k : ℕ) (xs : List (Fin 2)),
    decR ((([0] : List (Fin 2)) ^ k) ++ xs) = push0R k (decR xs)
  | 0, _ => rfl
  | k + 1, xs => by
    change push0R 1 (decR ((([0] : List (Fin 2)) ^ k) ++ xs)) = push0R (k + 1) (decR xs)
    rw [decR_zeros k xs, push0R_add, Nat.add_comm 1 k]

private theorem push1R_add_one (k : ℕ) (R : List (TokR × ℕ)) :
    push1R 1 (push1R k R) = push1R (k + 1) R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil => rfl
    | cons f _ => rcases f with ⟨t, d⟩; cases t <;> simp [push1R]; omega

private theorem decR_ones : ∀ (k : ℕ) (xs : List (Fin 2)),
    decR ((([1] : List (Fin 2)) ^ k) ++ xs) = push1R k (decR xs)
  | 0, _ => rfl
  | k + 1, xs => by
    change push1R 1 (decR ((([1] : List (Fin 2)) ^ k) ++ xs)) = push1R (k + 1) (decR xs)
    rw [decR_ones k xs, push1R_add_one]

private theorem decR_flatR : ∀ (R : List (TokR × ℕ)), validR R → decR (flatR R) = R
  | [], _ => rfl
  | (.Z, d) :: rest, h => by
    cases rest with
    | nil => exact absurd rfl (validR_singleton_ne_Z h)
    | cons f r =>
      rcases validR_cons_head h with ⟨hne, hno1, hno2, hrest⟩
      change decR ((([0] : List (Fin 2)) ^ (d + 1)) ++ flatR (f :: r)) = (.Z, d) :: f :: r
      rw [decR_zeros, decR_flatR (f :: r) hrest]
      rcases f with ⟨t2, d2⟩
      cases t2
      · exact absurd rfl hne
      · exact absurd ⟨rfl, rfl⟩ hno1
      · cases d2 with
        | zero => rfl
        | succ _ => exact absurd ⟨rfl, rfl, Nat.succ_pos _⟩ hno2
      · rfl
  | (.O, d) :: rest, h => by
    have hrest := validR_tail h
    change decR ((([1] : List (Fin 2)) ^ (d + 1)) ++ flatR rest) = (.O, d) :: rest
    rw [decR_ones, decR_flatR rest hrest]
    cases rest with
    | nil => rfl
    | cons f _ =>
      rcases f with ⟨t2, d2⟩
      have hne := (validR_cons_head h).1
      cases t2 <;> first | rfl | exact absurd rfl hne
  | (.Z1, d) :: rest, h => by
    have hrest := validR_tail h
    have hbase : decR (flatR rest) = rest := decR_flatR rest hrest
    induction d with
    | zero =>
      change push0R 1 (push1R 1 (decR (flatR rest))) = (.Z1, 0) :: rest
      rw [hbase]
      cases rest with
      | nil => rfl
      | cons f _ =>
        rcases f with ⟨t2, d2⟩
        have hne := (validR_cons_head h).1
        cases t2 <;> first | rfl | exact absurd rfl hne
    | succ d' ih =>
      have hsub : validR ((.Z1, d') :: rest) := by
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ =>
          exact validR_mk_cons (validR_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1)
            (by rintro ⟨h1, _⟩; cases h1) hrest
      change push0R 1 (push1R 1 (decR (flatR ((.Z1, d') :: rest)))) = (.Z1, d' + 1) :: rest
      rw [ih hsub]; rfl
  | (.WR, d) :: rest, h => by
    have hrest := validR_tail h
    have hbase : decR (flatR rest) = rest := decR_flatR rest hrest
    induction d with
    | zero =>
      change push0R 1 (push0R 1 (push1R 1 (push0R 1 (push1R 1 (decR (flatR rest)))))) = (.WR, 0) :: rest
      rw [hbase]
      cases rest with
      | nil => rfl
      | cons f _ =>
        rcases f with ⟨t2, d2⟩
        have hne := (validR_cons_head h).1
        cases t2
        · rfl
        · rfl
        · cases d2 <;> rfl
        · exact absurd rfl hne
    | succ d' ih =>
      have hsub : validR ((.WR, d') :: rest) := by
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ =>
          exact validR_mk_cons (validR_cons_head h).1 (by rintro ⟨h1, _⟩; cases h1)
            (by rintro ⟨h1, _⟩; cases h1) hrest
      change push0R 1 (push0R 1 (push1R 1 (push0R 1 (push1R 1 (decR (flatR ((.WR, d') :: rest))))))) =
        (.WR, d' + 1) :: rest
      rw [ih hsub]; rfl

private theorem encL_inj {L₁ L₂ : List (TokL × ℕ)} (h1 : validL L₁) (h2 : validL L₂)
    (heq : encGuardedHalf specL L₁ = encGuardedHalf specL L₂) : L₁ = L₂ := by
  rw [encL_eq_flatL, encL_eq_flatL] at heq
  have hf := lbAppend_default_inj (flatL_getLast_ne_zero L₁) (flatL_getLast_ne_zero L₂) heq
  rw [← decL_flatL L₁ h1, ← decL_flatL L₂ h2, hf]

private theorem encR_inj {R₁ R₂ : List (TokR × ℕ)} (h1 : validR R₁) (h2 : validR R₂)
    (heq : encGuardedHalf specR R₁ = encGuardedHalf specR R₂) : R₁ = R₂ := by
  rw [encR_eq_flatR, encR_eq_flatR] at heq
  have hf := lbAppend_default_inj (flatR_getLast_ne_zero h1) (flatR_getLast_ne_zero h2) heq
  rw [← decR_flatR R₁ h1, ← decR_flatR R₂ h2, hf]

private theorem encL_head_of_isHeadOneL {L : List (TokL × ℕ)} (h : isHeadOneL L) :
    (encGuardedHalf specL L).head = 1 := by
  cases L with
  | nil => cases h
  | cons f _ =>
    rcases f with ⟨t, d⟩
    cases t
    · rw [encL_cons]; exact ListBlank.head_cons _ _
    · cases h
    · rw [encL_cons]; exact ListBlank.head_cons _ _

private theorem encR_head_of_isHeadZeroR {R : List (TokR × ℕ)} (h : isHeadZeroR R) :
    (encGuardedHalf specR R).head = 0 := by
  cases R with
  | nil => rfl
  | cons f _ =>
    rcases f with ⟨t, d⟩
    cases t
    · rw [encR_cons]; exact ListBlank.head_cons _ _
    · cases h
    · rw [encR_cons]; exact ListBlank.head_cons _ _
    · rw [encR_cons]; exact ListBlank.head_cons _ _

private theorem evalStackCfg_inj (s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (h1 : evalOneSidedValid guardSpec s₁ = true) (h2 : evalOneSidedValid guardSpec s₂ = true)
    (heq : evalStackCfg s₁ = evalStackCfg s₂) : s₁ = s₂ := by
  rcases (evalOneSidedValid_iff s₁).mp h1 with ⟨_, hEL1, hER1, hL1, hR1⟩
  rcases (evalOneSidedValid_iff s₂).mp h2 with ⟨_, hEL2, hER2, hL2, hR2⟩
  rcases s₁ with ⟨m1, L1, R1⟩
  rcases s₂ with ⟨m2, L2, R2⟩
  have hq : (evalStackCfg ⟨m1, L1, R1⟩).q = (evalStackCfg ⟨m2, L2, R2⟩).q := congrArg Cfg.q heq
  have ht : (evalStackCfg ⟨m1, L1, R1⟩).tape = (evalStackCfg ⟨m2, L2, R2⟩).tape := congrArg Cfg.tape heq
  have hh := congrArg Tape.head ht
  have hl := congrArg Tape.left ht
  have hr := congrArg Tape.right ht
  cases m1 <;> cases m2
  all_goals first
    | (simp only [evalStackCfg] at hq; exact absurd hq (by decide))
    | (change (encGuardedHalf specR R1).head = (encGuardedHalf specR R2).head at hh
       change encGuardedHalf specL L1 = encGuardedHalf specL L2 at hl
       change (encGuardedHalf specR R1).tail = (encGuardedHalf specR R2).tail at hr
       have hR : encGuardedHalf specR R1 = encGuardedHalf specR R2 := by
         rw [← ListBlank.cons_head_tail (encGuardedHalf specR R1),
             ← ListBlank.cons_head_tail (encGuardedHalf specR R2), hh, hr]
       have hLeq := encL_inj hL1 hL2 hl
       have hReq := encR_inj hR1 hR2 hR
       subst hLeq; subst hReq; rfl)
    | (change (encGuardedHalf specL L1).head = (encGuardedHalf specL L2).head at hh
       change (encGuardedHalf specL L1).tail = (encGuardedHalf specL L2).tail at hl
       change encGuardedHalf specR R1 = encGuardedHalf specR R2 at hr
       have hL : encGuardedHalf specL L1 = encGuardedHalf specL L2 := by
         rw [← ListBlank.cons_head_tail (encGuardedHalf specL L1),
             ← ListBlank.cons_head_tail (encGuardedHalf specL L2), hh, hl]
       have hLeq := encL_inj hL1 hL2 hL
       have hReq := encR_inj hR1 hR2 hr
       subst hLeq; subst hReq; rfl)
    | (change (encGuardedHalf specR R1).head = (encGuardedHalf specL L2).head at hh
       rw [encR_head_of_isHeadZeroR (hER1 rfl), encL_head_of_isHeadOneL (hEL2 rfl)] at hh
       exact absurd hh (by decide))
    | (change (encGuardedHalf specL L1).head = (encGuardedHalf specR R2).head at hh
       rw [encL_head_of_isHeadOneL (hEL1 rfl), encR_head_of_isHeadZeroR (hER2 rfl)] at hh
       exact absurd hh (by decide))

/-! ### 4. Frame Hygiene (`NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedMergedFrames`, `GuardedAnchoredFrames`) -/

private theorem add_mod_swap (a b c n : ℕ) :
    ((a + b) % n + c) % n = ((a + c) % n + b) % n := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

private theorem gsIsProperPower_elim {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ p : ℕ, 1 ≤ p ∧ p < w.length ∧ w.length % p = 0 ∧ w.drop p ++ w.take p = w := by
  simp only [gsIsProperPower] at h
  by_cases hlt : w.length < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨i, hi, hmod, hrot⟩
    exact ⟨i + 1, by omega, by omega, hmod, hrot⟩

private theorem cyclic_shift_eq_get {w : List (Fin 2)} {p j : ℕ}
    (hp : p < w.length) (hrot : w.drop p ++ w.take p = w) (hj : j < w.length) :
    w[(j + p) % w.length]'(Nat.mod_lt _ (by omega)) = w[j]'hj := by
  have h1 : (w.drop p ++ w.take p)[j]'(by simp; omega) = w[j]'hj := by congr 1
  by_cases hc : j < w.length - p
  · rw [List.getElem_append_left (by simp; omega)] at h1
    simp only [List.getElem_drop] at h1
    have hmod : (j + p) % w.length = p + j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [hmod] using h1
  · rw [List.getElem_append_right (by simp; omega)] at h1
    simp only [List.getElem_take] at h1
    have hmod : (j + p) % w.length = j - (w.length - p) := by
      have : j + p = w.length + (j - (w.length - p)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simpa [hmod] using h1

private theorem list_count_eq_rotate_div {w : List (Fin 2)} {p : ℕ} (hp : 1 ≤ p) (hplt : p < w.length)
    (hdvd : w.length % p = 0) (hrot : w.drop p ++ w.take p = w) (b : Fin 2) :
    (w.length / p) * (w.take p).count b = w.count b := by
  have hwtl : (w.take p).length = p := by simp [Nat.min_eq_left (Nat.le_of_lt hplt)]
  have hper : ∀ (k : ℕ) (xs : List (Fin 2)), xs.length = k * p →
      (∀ i (hi : i < xs.length), xs[i]'hi = (w.take p)[i % p]'(by rw [hwtl]; exact Nat.mod_lt _ hp)) →
      xs.count b = k * (w.take p).count b := by
    intro k
    induction k with
    | zero => intro xs hl _; cases xs with | nil => simp | cons _ _ => simp at hl
    | succ k' ih =>
      intro xs hl hall
      have hgep : p ≤ xs.length := by rw [hl, Nat.succ_mul]; omega
      have hsplit : xs = xs.take p ++ xs.drop p := (List.take_append_drop p xs).symm
      have htp : xs.take p = w.take p := by
        apply List.ext_getElem (by simp [hwtl, Nat.min_eq_left hgep])
        intro i hi1 hi2
        have hip : i < p := by rwa [hwtl] at hi2
        rw [List.getElem_take, hall i (by omega)]
        congr 1; exact Nat.mod_eq_of_lt hip
      have hdr : (xs.drop p).length = k' * p := by simp [hl, Nat.succ_mul]
      have hall_dr : ∀ i (hi : i < (xs.drop p).length),
          (xs.drop p)[i]'hi = (w.take p)[i % p]'(by rw [hwtl]; exact Nat.mod_lt _ hp) := by
        intro i hi
        rw [List.getElem_drop, hall (p + i) (by simp at hi; omega)]
        have : (p + i) % p = i % p := Nat.add_mod_left p i
        congr 1
      have hcnt := congrArg (List.count b) hsplit
      rw [List.count_append, htp, ih (xs.drop p) hdr hall_dr] at hcnt
      rw [hcnt, Nat.succ_mul, Nat.add_comm]
  have hmod : ∀ i (hi : i < w.length),
      w[i]'hi = (w.take p)[i % p]'(by rw [hwtl]; exact Nat.mod_lt _ hp) := by
    intro i
    refine Nat.strongRecOn (motive := fun i => ∀ (hi : i < w.length),
      w[i]'hi = (w.take p)[i % p]'(by rw [hwtl]; exact Nat.mod_lt _ hp)) i ?_
    intro n ih hi
    by_cases hlt : n < p
    · have hm : n % p = n := Nat.mod_eq_of_lt hlt
      simp only [hm, List.getElem_take]
    · have hprev := cyclic_shift_eq_get hplt hrot (j := n - p) (by omega)
      have hsum : (n - p + p) % w.length = n := by
        rw [show n - p + p = n by omega, Nat.mod_eq_of_lt hi]
      simp only [hsum] at hprev
      rw [hprev, ih (n - p) (by omega) (by omega)]
      have hm : (n - p) % p = n % p := by
        have := Nat.add_mod_right (n - p) p
        rw [show n - p + p = n by omega] at this; exact this.symm
      simp only [hm]
  have hq : w.length = (w.length / p) * p := by
    have := Nat.div_add_mod w.length p
    rw [hdvd, Nat.add_zero] at this
    rw [Nat.mul_comm] at this; exact this.symm
  exact (hper (w.length / p) w hq hmod).symm

private theorem div_ge_two_of_mod_zero {n p : ℕ} (hp : p < n) (hmod : n % p = 0) :
    2 ≤ n / p := by
  have hd := Nat.div_add_mod n p
  rw [hmod, Nat.add_zero] at hd
  cases hq : n / p with
  | zero => simp [hq] at hd; omega
  | succ q' =>
    cases q' with
    | zero => simp [hq] at hd; omega
    | succ _ => omega

private theorem not_pp_of_count_diff_one {w : List (Fin 2)}
    (hdiff : w.count 0 + 1 = w.count 1 ∨ w.count 1 + 1 = w.count 0) :
    gsIsProperPower w ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  have h0 := list_count_eq_rotate_div hp1 hplt hmod hrot 0
  have h1 := list_count_eq_rotate_div hp1 hplt hmod hrot 1
  have hq2 : 2 ≤ w.length / p := div_ge_two_of_mod_zero hplt hmod
  rcases hdiff with hd | hd
  · rw [← h0, ← h1] at hd
    have hlt : (w.take p).count 0 < (w.take p).count 1 := by
      by_cases hle : (w.take p).count 1 ≤ (w.take p).count 0
      · have := Nat.mul_le_mul_left (w.length / p) hle; omega
      · omega
    have hge := Nat.mul_le_mul_left (w.length / p) hlt
    rw [Nat.mul_succ] at hge; omega
  · rw [← h0, ← h1] at hd
    have hlt : (w.take p).count 1 < (w.take p).count 0 := by
      by_cases hle : (w.take p).count 0 ≤ (w.take p).count 1
      · have := Nat.mul_le_mul_left (w.length / p) hle; omega
      · omega
    have hge := Nat.mul_le_mul_left (w.length / p) hlt
    rw [Nat.mul_succ] at hge; omega

private theorem list_count_pow (w : List (Fin 2)) (b : Fin 2) :
    ∀ n : ℕ, (w ^ n).count b = n * w.count b
  | 0 => by simp [list_pow_zero]
  | n + 1 => by
    rw [list_pow_succ, List.count_append, list_count_pow w b n, Nat.succ_mul, Nat.add_comm]

private theorem get_pow_const (b : Fin 2) : ∀ (n i : ℕ) (hi : i < (([b] : List (Fin 2)) ^ n).length),
    (([b] : List (Fin 2)) ^ n)[i]'hi = b
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, i + 1, hi => get_pow_const b n i (by simpa [list_pow_succ] using hi)

private theorem get_pow_01 : ∀ (n i : ℕ) (hi : i < (([0, 1] : List (Fin 2)) ^ n).length),
    (([0, 1] : List (Fin 2)) ^ n)[i]'hi = if i % 2 = 0 then 0 else 1
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, 1, _ => rfl
  | n + 1, i + 2, hi => by
    have ih := get_pow_01 n i (by simpa [list_pow_succ] using hi)
    have hm : ((i + 2) % 2 = 0) ↔ (i % 2 = 0) := by omega
    simpa [list_pow_succ, hm] using ih

private theorem get_pow_wl : ∀ (n i : ℕ) (hi : i < (([1, 0, 1, 0, 1] : List (Fin 2)) ^ n).length),
    (([1, 0, 1, 0, 1] : List (Fin 2)) ^ n)[i]'hi = if i % 5 = 1 ∨ i % 5 = 3 then 0 else 1
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, 1, _ => rfl
  | n + 1, 2, _ => rfl
  | n + 1, 3, _ => rfl
  | n + 1, 4, _ => rfl
  | n + 1, i + 5, hi => by
    have ih := get_pow_wl n i (by simpa [list_pow_succ] using hi)
    have hm : ((i + 5) % 5 = 1 ∨ (i + 5) % 5 = 3) ↔ (i % 5 = 1 ∨ i % 5 = 3) := by omega
    simpa [list_pow_succ, hm] using ih

private theorem get_pow_wr : ∀ (n i : ℕ) (hi : i < (([0, 0, 1, 0, 1] : List (Fin 2)) ^ n).length),
    (([0, 0, 1, 0, 1] : List (Fin 2)) ^ n)[i]'hi = if i % 5 = 2 ∨ i % 5 = 4 then 1 else 0
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, 1, _ => rfl
  | n + 1, 2, _ => rfl
  | n + 1, 3, _ => rfl
  | n + 1, 4, _ => rfl
  | n + 1, i + 5, hi => by
    have ih := get_pow_wr n i (by simpa [list_pow_succ] using hi)
    have hm : ((i + 5) % 5 = 2 ∨ (i + 5) % 5 = 4) ↔ (i % 5 = 2 ∨ i % 5 = 4) := by omega
    simpa [list_pow_succ, hm] using ih

private theorem not_pp_of_unique_run {w : List (Fin 2)} (hne : 0 < w.length) (b : Fin 2) (m idx : ℕ)
    (hidx : idx < w.length)
    (hrun : ∀ t < m, w[(idx + t) % w.length]'(Nat.mod_lt _ hne) = b)
    (huniq : ∀ j, j < w.length → j ≠ idx → ∃ t < m, w[(j + t) % w.length]'(Nat.mod_lt _ hne) ≠ b) :
    gsIsProperPower w ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, _, hrot⟩
  have hshift : ∀ t < m, w[((idx + p) % w.length + t) % w.length]'(Nat.mod_lt _ hne) = b := by
    intro t ht
    have h1 := cyclic_shift_eq_get hplt hrot (j := (idx + t) % w.length) (Nat.mod_lt _ hne)
    rw [hrun t ht] at h1
    have hmod := add_mod_swap idx t p w.length
    calc w[((idx + p) % w.length + t) % w.length]'(Nat.mod_lt _ hne)
      _ = w[((idx + t) % w.length + p) % w.length]'(Nat.mod_lt _ hne) := by congr 1; exact hmod.symm
      _ = b := h1
  have hne_idx : (idx + p) % w.length ≠ idx := by
    intro heq
    by_cases hc : idx + p < w.length
    · rw [Nat.mod_eq_of_lt hc] at heq; omega
    · have : idx + p = w.length + (idx + p - w.length) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq; omega
  rcases huniq ((idx + p) % w.length) (Nat.mod_lt _ hne) hne_idx with ⟨t, ht, hneq⟩
  exact hneq (hshift t ht)

private theorem gsIsProperPower_append_comm {u v : List (Fin 2)}
    (h : gsIsProperPower (u ++ v) = true) : gsIsProperPower (v ++ u) = true := by
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  have hlen : (v ++ u).length = (u ++ v).length := by simp [Nat.add_comm]
  have hne : 0 < (u ++ v).length := by omega
  have hmap : ∀ i (hi : i < (v ++ u).length),
      (v ++ u)[i]'hi = (u ++ v)[(i + u.length) % (u ++ v).length]'(Nat.mod_lt _ hne) := by
    intro i hi
    by_cases h1 : i < v.length
    · rw [List.getElem_append_left h1]
      have hm : (i + u.length) % (u ++ v).length = u.length + i := by
        rw [Nat.mod_eq_of_lt (by simp; omega)]; omega
      have hget : (u ++ v)[(i + u.length) % (u ++ v).length]'(Nat.mod_lt _ hne) =
          (u ++ v)[u.length + i]'(by simp; omega) := by congr 1
      rw [hget, List.getElem_append_right (by omega)]; simp
    · rw [List.getElem_append_right (by omega)]
      have hhi : i - v.length < u.length := by simp at hi; omega
      have hm : (i + u.length) % (u ++ v).length = i - v.length := by
        have : i + u.length = (u ++ v).length + (i - v.length) := by simp; omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp; omega)]
      have hget : (u ++ v)[(i + u.length) % (u ++ v).length]'(Nat.mod_lt _ hne) =
          (u ++ v)[i - v.length]'(by simp; omega) := by congr 1
      rw [hget, List.getElem_append_left hhi]
  have hget : ∀ j (hj : j < (v ++ u).length),
      (v ++ u)[(j + p) % (v ++ u).length]'(Nat.mod_lt _ (by omega)) = (v ++ u)[j]'hj := by
    intro j hj
    rw [hmap ((j + p) % (v ++ u).length) (Nat.mod_lt _ (by omega)), hmap j hj]
    have hshift := cyclic_shift_eq_get hplt hrot (j := (j + u.length) % (u ++ v).length) (Nat.mod_lt _ hne)
    have hmeq : ((j + p) % (v ++ u).length + u.length) % (u ++ v).length =
        ((j + u.length) % (u ++ v).length + p) % (u ++ v).length := by
      rw [hlen]; exact add_mod_swap j p u.length (u ++ v).length
    calc (u ++ v)[((j + p) % (v ++ u).length + u.length) % (u ++ v).length]'(Nat.mod_lt _ hne)
      _ = (u ++ v)[((j + u.length) % (u ++ v).length + p) % (u ++ v).length]'(Nat.mod_lt _ hne) := by
          congr 1
      _ = (u ++ v)[(j + u.length) % (u ++ v).length]'(Nat.mod_lt _ hne) := hshift
  simp only [gsIsProperPower]
  have hge2 : ¬ (v ++ u).length < 2 := by omega
  simp only [hge2, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨p - 1, by omega, ?_, ?_⟩
  · rw [show p - 1 + 1 = p by omega, hlen]; exact hmod
  · rw [show p - 1 + 1 = p by omega]
    apply List.ext_getElem (by simp; omega)
    intro j hj1 hj2
    by_cases hc : j < (v ++ u).length - p
    · rw [List.getElem_append_left (by simp only [List.length_drop]; exact hc), List.getElem_drop]
      have hm : (j + p) % (v ++ u).length = p + j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have := hget j hj2
      have hpj : p + j < (v ++ u).length := by omega
      calc (v ++ u)[p + j]'hpj
        _ = (v ++ u)[(j + p) % (v ++ u).length]'(Nat.mod_lt _ (by omega)) := by congr 1; exact hm.symm
        _ = (v ++ u)[j]'hj2 := this
    · rw [List.getElem_append_right (by simp only [List.length_drop]; omega), List.getElem_take]
      simp only [List.length_drop]
      have hm : (j + p) % (v ++ u).length = j - ((v ++ u).length - p) := by
        have : j + p = (v ++ u).length + (j - ((v ++ u).length - p)) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have := hget j hj2
      have hjp : j - ((v ++ u).length - p) < (v ++ u).length := by omega
      calc (v ++ u)[j - ((v ++ u).length - p)]'hjp
        _ = (v ++ u)[(j + p) % (v ++ u).length]'(Nat.mod_lt _ (by omega)) := by congr 1; exact hm.symm
        _ = (v ++ u)[j]'hj2 := this

private theorem not_pp_const_const {x y : Fin 2} (hxy : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) ≠ true := by
  have hlen : ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = a + b := by simp [list_pow_length]
  have hpos : 0 < ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
  refine not_pp_of_unique_run hpos x a 0 (by rw [hlen]; omega) ?_ ?_
  · intro t ht
    have hlt : t < (([x] : List (Fin 2)) ^ a ++ ([y] : List (Fin 2)) ^ b).length := by rw [hlen]; omega
    have hm : (0 + t) % (([x] : List (Fin 2)) ^ a ++ ([y] : List (Fin 2)) ^ b).length = t := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hlt
    simp only [hm]
    rw [List.getElem_append_left (by simp [list_pow_length]; exact ht)]
    exact get_pow_const x a t _
  · intro j hj hne
    by_cases h1 : j < a
    · refine ⟨a - j, by omega, ?_⟩
      have hm : (j + (a - j)) % ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = a := by
        rw [show j + (a - j) = a by omega, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
      have hg : ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b))[(j + (a - j)) % ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length]'(Nat.mod_lt _ hpos) =
          (([x] : List (Fin 2)) ^ a ++ ([y] : List (Fin 2)) ^ b)[a]'(by rw [hlen]; omega) := by congr 1
      rw [hg, List.getElem_append_right (by simp [list_pow_length]), get_pow_const y b _ _]
      exact hxy.symm
    · refine ⟨0, by omega, ?_⟩
      have hm : (j + 0) % ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length = j :=
        Nat.mod_eq_of_lt hj
      have hg : ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b))[(j + 0) % ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)).length]'(Nat.mod_lt _ hpos) =
          (([x] : List (Fin 2)) ^ a ++ ([y] : List (Fin 2)) ^ b)[j]'hj := by congr 1
      rw [hg, List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_const y b _ _]
      exact hxy.symm

private theorem not_pp_O_Z1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  by_cases ha1 : a = 1
  · subst ha1
    apply not_pp_of_count_diff_one
    left; simp [List.count_append, list_count_pow]
  · have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b := by
      simp [list_pow_length]; omega
    have hpos : 0 < ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
    refine not_pp_of_unique_run hpos 1 (a + 1) (a + 2 * b - 1) (by rw [hlen]; omega) ?_ ?_
    · intro t ht
      cases t with
      | zero =>
        have hm : (a + 2 * b - 1 + 0) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length =
            a + 2 * b - 1 := Nat.mod_eq_of_lt (by rw [hlen]; omega)
        simp only [hm]
        rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_01]
        simp [list_pow_length, show (a + 2 * b - 1 - a) % 2 ≠ 0 by omega]
      | succ t' =>
        have hm : (a + 2 * b - 1 + (t' + 1)) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = t' := by
          rw [show a + 2 * b - 1 + (t' + 1) = (a + 2 * b) + t' by omega, ← hlen,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
        simp only [hm]
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        exact get_pow_const 1 a t' _
    · intro j hj hne
      have hj' : j < a + 2 * b := by rwa [hlen] at hj
      by_cases hj1 : j < a
      · refine ⟨a - j, by omega, ?_⟩
        have hm : (j + (a - j)) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a := by
          rw [show j + (a - j) = a by omega, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
        simp only [hm]
        rw [List.getElem_append_right (by simp [list_pow_length]), get_pow_01]
        simp [list_pow_length]
      · by_cases hev : (j - a) % 2 = 0
        · refine ⟨0, by omega, ?_⟩
          have hm : (j + 0) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = j :=
            Nat.mod_eq_of_lt hj
          simp only [hm]
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_01]
          simp [list_pow_length, hev]
        · refine ⟨1, by omega, ?_⟩
          have hm : (j + 1) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = j + 1 :=
            Nat.mod_eq_of_lt (by rw [hlen]; omega)
          simp only [hm]
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_01]
          simp [list_pow_length, show (j + 1 - a) % 2 = 0 by omega]

private theorem not_pp_Z_Z1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  by_cases ha1 : a = 1
  · subst ha1
    apply not_pp_of_count_diff_one
    right; simp [List.count_append, list_count_pow]
  · have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b := by
      simp [list_pow_length]; omega
    have hpos : 0 < ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
    refine not_pp_of_unique_run hpos 0 (a + 1) 0 (by rw [hlen]; omega) ?_ ?_
    · intro t ht
      have hlt : 0 + t < ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
      have hm : (0 + t) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = t := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by simpa using hlt)
      simp only [hm]
      by_cases hta : t < a
      · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        exact get_pow_const 0 a t _
      · have hte : t = a := by omega
        subst hte
        rw [List.getElem_append_right (by simp [list_pow_length]), get_pow_01]
        simp [list_pow_length]
    · intro j hj hne
      have hj' : j < a + 2 * b := by rwa [hlen] at hj
      by_cases hj1 : j < a + 1
      · refine ⟨a + 1 - j, by omega, ?_⟩
        have hm : (j + (a + 1 - j)) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 1 := by
          rw [show j + (a + 1 - j) = a + 1 by omega, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
        simp only [hm]
        rw [List.getElem_append_right (by simp [list_pow_length]), get_pow_01]
        simp [list_pow_length]
      · by_cases hev : (j - a) % 2 = 1
        · refine ⟨0, by omega, ?_⟩
          have hm : (j + 0) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = j :=
            Nat.mod_eq_of_lt hj
          simp only [hm]
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_01]
          simp [list_pow_length, show (j - a) % 2 ≠ 0 by omega]
        · refine ⟨1, by omega, ?_⟩
          have hm : (j + 1) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = j + 1 :=
            Nat.mod_eq_of_lt (by rw [hlen]; omega)
          simp only [hm]
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_01]
          simp [list_pow_length, show (j + 1 - a) % 2 ≠ 0 by omega]

private theorem not_pp_O_WL (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = a + 5 * b := by
    simp [list_pow_length]; omega
  have hpos : 0 < ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
  refine not_pp_of_unique_run hpos 1 (a + 2) (a + 5 * b - 1) (by rw [hlen]; omega) ?_ ?_
  · intro t ht
    cases t with
    | zero =>
      have hm : (a + 5 * b - 1 + 0) % ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length =
          a + 5 * b - 1 := Nat.mod_eq_of_lt (by rw [hlen]; omega)
      simp only [hm]
      rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wl]
      simp [list_pow_length, show (a + 5 * b - 1 - a) % 5 = 4 by omega]
    | succ t' =>
      have hm : (a + 5 * b - 1 + (t' + 1)) % ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length =
          t' := by
        rw [show a + 5 * b - 1 + (t' + 1) = (a + 5 * b) + t' by omega, ← hlen,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
      simp only [hm]
      by_cases hta : t' < a
      · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        exact get_pow_const 1 a t' _
      · have hte : t' = a := by omega
        subst hte
        rw [List.getElem_append_right (by simp [list_pow_length]), get_pow_wl]
        simp [list_pow_length]
  · intro j hj hne
    have hj' : j < a + 5 * b := by rwa [hlen] at hj
    by_cases hj1 : j ≤ a
    · refine ⟨a + 1 - j, by omega, ?_⟩
      have hm : (j + (a + 1 - j)) % ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = a + 1 := by
        rw [show j + (a + 1 - j) = a + 1 by omega, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
      simp only [hm]
      rw [List.getElem_append_right (by simp [list_pow_length]), get_pow_wl]
      simp [list_pow_length]
    · by_cases hm0 : (j - a) % 5 = 1 ∨ (j - a) % 5 = 3
      · refine ⟨0, by omega, ?_⟩
        have hm : (j + 0) % ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = j :=
          Nat.mod_eq_of_lt hj
        simp only [hm]
        rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wl]
        simp [list_pow_length, hm0]
      · by_cases hm1 : (j - a) % 5 = 0 ∨ (j - a) % 5 = 2
        · refine ⟨1, by omega, ?_⟩
          have hm : (j + 1) % ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = j + 1 :=
            Nat.mod_eq_of_lt (by rw [hlen]; omega)
          simp only [hm]
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wl]
          simp [list_pow_length, show (j + 1 - a) % 5 = 1 ∨ (j + 1 - a) % 5 = 3 by omega]
        · refine ⟨2, by omega, ?_⟩
          have hm : (j + 2) % ((([1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = j + 2 :=
            Nat.mod_eq_of_lt (by rw [hlen]; omega)
          simp only [hm]
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wl]
          simp [list_pow_length, show (j + 2 - a) % 5 = 1 by omega]

private theorem not_pp_Z_WR (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = a + 5 * b := by
    simp [list_pow_length]; omega
  have hpos : 0 < ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
  refine not_pp_of_unique_run hpos 0 (a + 2) 0 (by rw [hlen]; omega) ?_ ?_
  · intro t ht
    have hlt : 0 + t < ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
    have hm : (0 + t) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = t := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by simpa using hlt)
    simp only [hm]
    by_cases hta : t < a
    · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
      exact get_pow_const 0 a t _
    · rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
      simp [list_pow_length, show ¬ ((t - a) % 5 = 2 ∨ (t - a) % 5 = 4) by omega]
  · intro j hj hne
    have hj' : j < a + 5 * b := by rwa [hlen] at hj
    by_cases hj1 : j ≤ a + 1
    · refine ⟨a + 2 - j, by omega, ?_⟩
      have hm : (j + (a + 2 - j)) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = a + 2 := by
        rw [show j + (a + 2 - j) = a + 2 by omega, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
      simp only [hm]
      rw [List.getElem_append_right (by simp [list_pow_length]), get_pow_wr]
      simp [list_pow_length]
    · by_cases hm0 : (j - a) % 5 = 2 ∨ (j - a) % 5 = 4
      · refine ⟨0, by omega, ?_⟩
        have hm : (j + 0) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = j :=
          Nat.mod_eq_of_lt hj
        simp only [hm]
        rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
        simp [list_pow_length, hm0]
      · by_cases hm1 : (j - a) % 5 = 1 ∨ (j - a) % 5 = 3
        · refine ⟨1, by omega, ?_⟩
          have hm : (j + 1) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = j + 1 :=
            Nat.mod_eq_of_lt (by rw [hlen]; omega)
          simp only [hm]
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
          simp [list_pow_length, show (j + 1 - a) % 5 = 2 ∨ (j + 1 - a) % 5 = 4 by omega]
        · refine ⟨2, by omega, ?_⟩
          have hm : (j + 2) % ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = j + 2 :=
            Nat.mod_eq_of_lt (by rw [hlen]; omega)
          simp only [hm]
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
          simp [list_pow_length, show (j + 2 - a) % 5 = 2 by omega]

private theorem not_pp_O_WR (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = a + 5 * b := by
    simp [list_pow_length]; omega
  have hpos : 0 < ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
  refine not_pp_of_unique_run hpos 1 (a + 1) (a + 5 * b - 1) (by rw [hlen]; omega) ?_ ?_
  · intro t ht
    cases t with
    | zero =>
      have hm : (a + 5 * b - 1 + 0) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length =
          a + 5 * b - 1 := Nat.mod_eq_of_lt (by rw [hlen]; omega)
      simp only [hm]
      rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
      simp [list_pow_length, show (a + 5 * b - 1 - a) % 5 = 4 by omega]
    | succ t' =>
      have hm : (a + 5 * b - 1 + (t' + 1)) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length =
          t' := by
        rw [show a + 5 * b - 1 + (t' + 1) = (a + 5 * b) + t' by omega, ← hlen,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
      simp only [hm]
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
      exact get_pow_const 1 a t' _
  · intro j hj hne
    have hj' : j < a + 5 * b := by rwa [hlen] at hj
    by_cases hj1 : j < a
    · refine ⟨a - j, by omega, ?_⟩
      have hm : (j + (a - j)) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = a := by
        rw [show j + (a - j) = a by omega, Nat.mod_eq_of_lt (by rw [hlen]; omega)]
      simp only [hm]
      rw [List.getElem_append_right (by simp [list_pow_length]), get_pow_wr]
      simp [list_pow_length]
    · by_cases hm0 : (j - a) % 5 = 0 ∨ (j - a) % 5 = 1 ∨ (j - a) % 5 = 3
      · refine ⟨0, by omega, ?_⟩
        have hm : (j + 0) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = j :=
          Nat.mod_eq_of_lt hj
        simp only [hm]
        rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
        simp [list_pow_length, show ¬ ((j - a) % 5 = 2 ∨ (j - a) % 5 = 4) by omega]
      · refine ⟨1, by omega, ?_⟩
        have hm : (j + 1) % ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = j + 1 :=
          Nat.mod_eq_of_lt (by rw [hlen]; omega)
        simp only [hm]
        rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
        simp [list_pow_length, show ¬ ((j + 1 - a) % 5 = 2 ∨ (j + 1 - a) % 5 = 4) by omega]

private theorem not_pp_Z1_WL (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, _, hrot⟩
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = 2 * a + 5 * b := by
    simp [list_pow_length]; omega
  have hplt' : p < 2 * a + 5 * b := by rwa [hlen] at hplt
  have hpos : 0 < ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length := by rw [hlen]; omega
  have hno11 : ∀ j (hj : j < 2 * a + 5 * b),
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[j]'(by rw [hlen]; omega) = 1 →
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[(j + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 1 →
      2 * a - 1 ≤ j ∧ j ≤ 2 * a + 5 * (b - 1) - 1 ∧ (j + 1 - 2 * a) % 5 = 0 := by
    intro j hj hj0 hj1
    by_cases hja : j + 1 < 2 * a
    · rw [List.getElem_append_left (by simp [list_pow_length]; omega), get_pow_01] at hj0
      have hm : (j + 1) % (2 * a + 5 * b) = j + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm] at hj1
      rw [List.getElem_append_left (by simp [list_pow_length]; omega), get_pow_01] at hj1
      by_cases he : j % 2 = 0
      · simp [he] at hj0
      · simp [show (j + 1) % 2 = 0 by omega] at hj1
    · by_cases hje : j = 2 * a - 1
      · refine ⟨by omega, by omega, by omega⟩
      · by_cases hjl : j = 2 * a + 5 * b - 1
        · have hm : (j + 1) % (2 * a + 5 * b) = 0 := by rw [show j + 1 = 2 * a + 5 * b by omega, Nat.mod_self]
          simp only [hm] at hj1
          rw [List.getElem_append_left (by simp [list_pow_length]; omega), get_pow_01] at hj1
          simp at hj1
        · rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wl] at hj0
          have hm : (j + 1) % (2 * a + 5 * b) = j + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hm] at hj1
          rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wl] at hj1
          have h01l : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by simp [list_pow_length]; omega
          rw [h01l] at hj0 hj1
          have h5 : (j - 2 * a) % 5 = 4 := by
            by_cases h4 : (j - 2 * a) % 5 = 4
            · exact h4
            · exfalso
              have hcases : (j - 2 * a) % 5 = 1 ∨ (j - 2 * a) % 5 = 3 ∨
                  ((j + 1 - 2 * a) % 5 = 1 ∨ (j + 1 - 2 * a) % 5 = 3) := by omega
              rcases hcases with h1 | h3 | hnext
              · simp [h1] at hj0
              · simp [h3] at hj0
              · simp [hnext] at hj1
          refine ⟨by omega, by omega, by omega⟩
  have his11 : ∀ t (ht : t < b),
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[2 * a - 1 + 5 * t]'(by rw [hlen]; omega) = 1 ∧
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[(2 * a - 1 + 5 * t + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 1 := by
    intro t ht
    cases t with
    | zero =>
      constructor
      · rw [List.getElem_append_left (by simp [list_pow_length]; omega), get_pow_01]
        simp [show (2 * a - 1) % 2 ≠ 0 by omega]
      · have hm : (2 * a - 1 + 5 * 0 + 1) % (2 * a + 5 * b) = 2 * a := by
          rw [show 2 * a - 1 + 5 * 0 + 1 = 2 * a by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [hm]
        have h01l : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by simp [list_pow_length]; omega
        rw [List.getElem_append_right (by rw [h01l]), get_pow_wl]; simp [h01l]
    | succ t' =>
      constructor
      · rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wl]
        have h01l : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by simp [list_pow_length]; omega
        rw [h01l]; simp [show (2 * a - 1 + 5 * (t' + 1) - 2 * a) % 5 = 4 by omega]
      · have hm : (2 * a - 1 + 5 * (t' + 1) + 1) % (2 * a + 5 * b) = 2 * a + 5 * (t' + 1) := by
          rw [show 2 * a - 1 + 5 * (t' + 1) + 1 = 2 * a + 5 * (t' + 1) by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [hm]
        rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wl]
        have h01l : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by simp [list_pow_length]; omega
        rw [h01l]; simp [show (2 * a + 5 * (t' + 1) - 2 * a) % 5 = 0 by omega]
  have shift11 : ∀ j (hj : j < 2 * a + 5 * b),
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[j]'(by rw [hlen]; omega) = 1 ∧
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[(j + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 1 →
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[(j + p) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 1 ∧
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[((j + p) % (2 * a + 5 * b) + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 1 := by
    intro j hj ⟨h0, h1⟩
    constructor
    · have hc := cyclic_shift_eq_get hplt hrot (j := j) (by rw [hlen]; omega)
      simp only [hlen] at hc; rw [hc]; exact h0
    · have hc := cyclic_shift_eq_get hplt hrot (j := (j + 1) % (2 * a + 5 * b)) (by rw [hlen]; exact Nat.mod_lt _ (by omega))
      simp only [hlen] at hc
      have hm := add_mod_swap j 1 p (2 * a + 5 * b)
      have heq : ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[((j + p) % (2 * a + 5 * b) + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) =
          ((([0, 1] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0, 1] : List (Fin 2)) ^ b))[((j + 1) % (2 * a + 5 * b) + p) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) := by
        congr 1; exact hm.symm
      rw [heq, hc]; exact h1
  have hs_pair := shift11 (2 * a - 1 + 5 * (b - 1)) (by omega) (his11 (b - 1) (by omega))
  have hs_last := hno11 _ (Nat.mod_lt _ (by omega)) hs_pair.1 hs_pair.2
  have hp6 : 6 ≤ p := by
    by_cases hc : p ≤ 5
    · have hm : (2 * a - 1 + 5 * (b - 1) + p) % (2 * a + 5 * b) = 2 * a - 1 + 5 * (b - 1) + p :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm] at hs_last; omega
    · omega
  have hwrap : (2 * a - 1 + 5 * (b - 1) + p) % (2 * a + 5 * b) = p - 6 := by
    have : 2 * a - 1 + 5 * (b - 1) + p = (2 * a + 5 * b) + (p - 6) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hwrap] at hs_last
  have hm_lt : (p - 5 - 2 * a) / 5 < b - 1 := by omega
  have hp_eq : p = 2 * a + 5 + 5 * ((p - 5 - 2 * a) / 5) := by omega
  have hpair2 := shift11 (2 * a - 1 + 5 * (b - 1 - ((p - 5 - 2 * a) / 5 + 1))) (by omega)
    (his11 _ (by omega))
  have hbad := hno11 _ (Nat.mod_lt _ (by omega)) hpair2.1 hpair2.2
  by_cases ha3 : 6 ≤ 2 * a
  · have hq : (2 * a - 1 + 5 * (b - 1 - ((p - 5 - 2 * a) / 5 + 1)) + p) % (2 * a + 5 * b) = 2 * a - 6 := by
      have : 2 * a - 1 + 5 * (b - 1 - ((p - 5 - 2 * a) / 5 + 1)) + p = (2 * a + 5 * b) + (2 * a - 6) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hq] at hbad; omega
  · have hq : (2 * a - 1 + 5 * (b - 1 - ((p - 5 - 2 * a) / 5 + 1)) + p) % (2 * a + 5 * b) =
        (2 * a + 5 * b) - (6 - 2 * a) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hq] at hbad; omega

private theorem not_pp_Z1_WR (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, _, hrot⟩
  have hlen : ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b)).length = 2 * a + 5 * b := by
    simp [list_pow_length]; omega
  have hplt' : p < 2 * a + 5 * b := by rwa [hlen] at hplt
  have hno00 : ∀ j (hj : j < 2 * a + 5 * b),
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[j]'(by rw [hlen]; omega) = 0 →
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[(j + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 0 →
      2 * a ≤ j ∧ j ≤ 2 * a + 5 * (b - 1) ∧ (j - 2 * a) % 5 = 0 := by
    intro j hj hj0 hj1
    by_cases hja : j < 2 * a
    · rw [List.getElem_append_left (by simp [list_pow_length]; omega), get_pow_01] at hj0
      by_cases hje : j + 1 = 2 * a
      · simp [show j % 2 ≠ 0 by omega] at hj0
      · have hm : (j + 1) % (2 * a + 5 * b) = j + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm] at hj1
        rw [List.getElem_append_left (by simp [list_pow_length]; omega), get_pow_01] at hj1
        by_cases he : j % 2 = 0
        · simp [show (j + 1) % 2 ≠ 0 by omega] at hj1
        · simp [he] at hj0
    · rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr] at hj0
      by_cases hjl : j = 2 * a + 5 * b - 1
      · have h01l : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by simp [list_pow_length]; omega
        rw [h01l] at hj0; simp [show (j - 2 * a) % 5 = 4 by omega] at hj0
      · have hm : (j + 1) % (2 * a + 5 * b) = j + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hm] at hj1
        rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr] at hj1
        have h01l : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by simp [list_pow_length]; omega
        rw [h01l] at hj0 hj1
        have h5 : (j - 2 * a) % 5 = 0 := by
          by_cases h0 : (j - 2 * a) % 5 = 0
          · exact h0
          · exfalso
            have hc : ((j - 2 * a) % 5 = 2 ∨ (j - 2 * a) % 5 = 4) ∨
                ((j + 1 - 2 * a) % 5 = 2 ∨ (j + 1 - 2 * a) % 5 = 4) := by omega
            rcases hc with hm1 | hm2
            · simp [hm1] at hj0
            · simp [hm2] at hj1
        refine ⟨by omega, by omega, h5⟩
  have his00 : ∀ t (ht : t < b),
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[2 * a + 5 * t]'(by rw [hlen]; omega) = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[(2 * a + 5 * t + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 0 := by
    intro t ht
    constructor
    · rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
      have h01l : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by simp [list_pow_length]; omega
      rw [h01l]; simp [show (2 * a + 5 * t - 2 * a) % 5 = 0 by omega]
    · have hm : (2 * a + 5 * t + 1) % (2 * a + 5 * b) = 2 * a + 5 * t + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm]
      rw [List.getElem_append_right (by simp [list_pow_length]; omega), get_pow_wr]
      have h01l : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by simp [list_pow_length]; omega
      rw [h01l]; simp [show (2 * a + 5 * t + 1 - 2 * a) % 5 = 1 by omega]
  have shift00 : ∀ j (hj : j < 2 * a + 5 * b),
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[j]'(by rw [hlen]; omega) = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[(j + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 0 →
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[(j + p) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[((j + p) % (2 * a + 5 * b) + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = 0 := by
    intro j hj ⟨h0, h1⟩
    constructor
    · have hc := cyclic_shift_eq_get hplt hrot (j := j) (by rw [hlen]; omega)
      simp only [hlen] at hc; rw [hc]; exact h0
    · have hc := cyclic_shift_eq_get hplt hrot (j := (j + 1) % (2 * a + 5 * b)) (by rw [hlen]; exact Nat.mod_lt _ (by omega))
      simp only [hlen] at hc
      have hm := add_mod_swap j 1 p (2 * a + 5 * b)
      have heq : ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[((j + p) % (2 * a + 5 * b) + 1) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) =
          ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 0, 1] : List (Fin 2)) ^ b))[((j + 1) % (2 * a + 5 * b) + p) % (2 * a + 5 * b)]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) := by
        congr 1; exact hm.symm
      rw [heq, hc]; exact h1
  have hs_pair := shift00 (2 * a + 5 * (b - 1)) (by omega) (his00 (b - 1) (by omega))
  have hs_last := hno00 _ (Nat.mod_lt _ (by omega)) hs_pair.1 hs_pair.2
  have hp5 : 5 ≤ p := by
    by_cases hlt : p < 5
    · have hm : (2 * a + 5 * (b - 1) + p) % (2 * a + 5 * b) = 2 * a + 5 * (b - 1) + p :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm] at hs_last; omega
    · omega
  have hwrap : (2 * a + 5 * (b - 1) + p) % (2 * a + 5 * b) = p - 5 := by
    have : 2 * a + 5 * (b - 1) + p = (2 * a + 5 * b) + (p - 5) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hwrap] at hs_last
  have hpair2 := shift00 (2 * a + 5 * (b - 1 - ((p - 5 - 2 * a) / 5 + 1))) (by omega)
    (his00 _ (by omega))
  have hbad := hno00 _ (Nat.mod_lt _ (by omega)) hpair2.1 hpair2.2
  by_cases ha3 : 5 ≤ 2 * a
  · have hq : (2 * a + 5 * (b - 1 - ((p - 5 - 2 * a) / 5 + 1)) + p) % (2 * a + 5 * b) = 2 * a - 5 := by
      have : 2 * a + 5 * (b - 1 - ((p - 5 - 2 * a) / 5 + 1)) + p = (2 * a + 5 * b) + (2 * a - 5) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hq] at hbad; omega
  · have hq : (2 * a + 5 * (b - 1 - ((p - 5 - 2 * a) / 5 + 1)) + p) % (2 * a + 5 * b) =
        (2 * a + 5 * b) - (5 - 2 * a) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hq] at hbad; omega

private theorem valid_frames_L : ∀ {L : List (TokL × ℕ)}, validL L →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
    NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, d)], _ => by
    refine ⟨?_, trivial, trivial, trivial, trivial, ?_⟩
    · intro hs; cases hs
    · cases t <;> exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
    rcases validL_cons_head h with ⟨hne, _, htail⟩
    rcases valid_frames_L htail with ⟨hm, hns, hnt, hnp, hn3, ha⟩
    refine ⟨⟨(fun hs => by cases hs), (fun _ => hne), hm⟩,
            ⟨(fun hs => by cases hs), hns⟩, ?_, ?_, ?_, ha⟩
    · cases rest with
      | nil => trivial
      | cons f3 r3 =>
        refine ⟨?_, hnt⟩
        rintro ⟨hc, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | exact absurd hc (by decide)
    · refine ⟨?_, hnp⟩
      rintro ⟨_, hpp⟩
      simp only [specL, Nat.one_mul] at hpp
      cases t₁ <;> cases t₂
      · exact absurd rfl hne
      · exact not_pp_O_Z1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_O_WL (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_O_Z1 (d₂ + 1) (d₁ + 1) (by omega) (by omega) (gsIsProperPower_append_comm hpp)
      · exact absurd rfl hne
      · exact not_pp_Z1_WL (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_O_WL (d₂ + 1) (d₁ + 1) (by omega) (by omega) (gsIsProperPower_append_comm hpp)
      · exact not_pp_Z1_WL (d₂ + 1) (d₁ + 1) (by omega) (by omega) (gsIsProperPower_append_comm hpp)
      · exact absurd rfl hne
    · cases rest with
      | nil => trivial
      | cons f3 r3 =>
        refine ⟨?_, hn3⟩
        rintro ⟨h1, h2, h3, h12, h23, h13, _⟩
        rcases f3 with ⟨t3, d3⟩; dsimp only at h3 h23 h13
        cases t₁ <;> cases t₂ <;> cases t3 <;>
          first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
                  exact absurd h3 (by decide) | exact absurd rfl h12 |
                  exact absurd rfl h23 | exact absurd rfl h13

private theorem valid_frames_R : ∀ {R : List (TokR × ℕ)}, validR R →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
    NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, d)], h => by
    refine ⟨?_, trivial, trivial, trivial, trivial, ?_⟩
    · intro hs; cases hs
    · cases t
      · exact absurd rfl (validR_singleton_ne_Z h)
      · exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
      · exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
      · exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
    rcases validR_cons_head h with ⟨hne, _, _, htail⟩
    rcases valid_frames_R htail with ⟨hm, hns, hnt, hnp, hn3, ha⟩
    refine ⟨⟨(fun hs => by cases hs), (fun _ => hne), hm⟩,
            ⟨(fun hs => by cases hs), hns⟩, ?_, ?_, ?_, ha⟩
    · cases rest with
      | nil => trivial
      | cons f3 r3 =>
        refine ⟨?_, hnt⟩
        rintro ⟨hc, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | exact absurd hc (by decide)
    · refine ⟨?_, hnp⟩
      rintro ⟨_, hpp⟩
      simp only [specR, Nat.one_mul] at hpp
      cases t₁ <;> cases t₂
      · exact absurd rfl hne
      · exact not_pp_const_const (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_Z_Z1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_Z_WR (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_const_const (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact absurd rfl hne
      · exact not_pp_O_Z1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_O_WR (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_Z_Z1 (d₂ + 1) (d₁ + 1) (by omega) (by omega) (gsIsProperPower_append_comm hpp)
      · exact not_pp_O_Z1 (d₂ + 1) (d₁ + 1) (by omega) (by omega) (gsIsProperPower_append_comm hpp)
      · exact absurd rfl hne
      · exact not_pp_Z1_WR (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_Z_WR (d₂ + 1) (d₁ + 1) (by omega) (by omega) (gsIsProperPower_append_comm hpp)
      · exact not_pp_O_WR (d₂ + 1) (d₁ + 1) (by omega) (by omega) (gsIsProperPower_append_comm hpp)
      · exact not_pp_Z1_WR (d₂ + 1) (d₁ + 1) (by omega) (by omega) (gsIsProperPower_append_comm hpp)
      · exact absurd rfl hne
    · cases rest with
      | nil => trivial
      | cons f3 r3 =>
        refine ⟨?_, hn3⟩
        rintro ⟨h1, h2, h3, h12, h23, h13, _⟩
        rcases f3 with ⟨t3, d3⟩; dsimp only at h3 h23 h13
        cases t₁ <;> cases t₂ <;> cases t3 <;>
          first | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
                  exact absurd h3 (by decide) | exact absurd rfl h12 |
                  exact absurd rfl h23 | exact absurd rfl h13

/-! ### 5. Bilateral `GuardedCoalescedWord` (`tL := .WL`, `tR := .WR`) -/

private theorem list_take_infix {α : Type} {w xs : List α} {fuel : ℕ}
    (h : w <:+: xs.take fuel) : w <:+: xs := by
  rcases h with ⟨p, s, hp⟩
  refine ⟨p, s ++ xs.drop fuel, ?_⟩
  rw [← List.append_assoc, hp, List.take_append_drop]

private def flatNoTw {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok) (tw : Tok) :
    List (Tok × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest =>
      if spec.word t ≠ spec.word tw then
        ((spec.word t) ^ (spec.stride t * d + spec.offset t)) ++ flatNoTw spec tw rest
      else []

private theorem takeNonTwPrefix_eq_take_flatNoTw {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) : ∀ (xs : List (Tok × ℕ)) (fuel : ℕ),
    takeNonTwPrefix spec tw xs fuel = (flatNoTw spec tw xs).take fuel
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | (_, _) :: _, 0 => rfl
  | (t, d) :: rest, fuel + 1 => by
    simp only [takeNonTwPrefix, flatNoTw]
    split
    · rw [List.take_append, takeNonTwPrefix_eq_take_flatNoTw spec tw rest]
      have hlen : (((spec.word t) ^ (spec.stride t * d + spec.offset t)).take (fuel + 1)).length =
          min (fuel + 1) ((spec.word t) ^ (spec.stride t * d + spec.offset t)).length := by
        simp
      by_cases hle : ((spec.word t) ^ (spec.stride t * d + spec.offset t)).length ≤ fuel + 1
      · have hmin : min (fuel + 1) ((spec.word t) ^ (spec.stride t * d + spec.offset t)).length =
            ((spec.word t) ^ (spec.stride t * d + spec.offset t)).length := Nat.min_eq_right hle
        rw [hlen, hmin]
      · have hmin : min (fuel + 1) ((spec.word t) ^ (spec.stride t * d + spec.offset t)).length =
            fuel + 1 := Nat.min_eq_left (by omega)
        rw [hlen, hmin, Nat.sub_self, show (fuel + 1) - ((spec.word t) ^ (spec.stride t * d + spec.offset t)).length = 0 by omega]
    · simp

private theorem infix_drop_prefix {α : Type} {xs ys w p s : List α}
    (hp : p ++ w ++ s = xs ++ ys) (hle : xs.length ≤ p.length) :
    w <:+: ys := by
  refine ⟨p.drop xs.length, s, ?_⟩
  have hd := congrArg (List.drop xs.length) hp
  rw [List.append_assoc, List.drop_append_of_le_length hle] at hd
  have hr : (xs ++ ys).drop xs.length = ys := by
    simp
  rw [hr] at hd
  simpa [List.append_assoc] using hd

/-- `flatNoTw specL .WL` has NO infix `[1, 1, 0, 1, 0, 1]`. -/
private theorem no_110101_flatNoWL : ∀ (L : List (TokL × ℕ)), validL L →
    ¬ (([1, 1, 0, 1, 0, 1] : List (Fin 2)) <:+: flatNoTw specL .WL L)
  | [], _ => by rintro ⟨p, s, hp⟩; have := congrArg List.length hp; simp [flatNoTw] at this
  | (.WL, _) :: _, _ => by
    rintro ⟨p, s, hp⟩; have := congrArg List.length hp; simp [flatNoTw, specL] at this
  | (.O, d) :: rest, hv => by
    have hrest := validL_tail hv
    have hflat : flatNoTw specL .WL ((.O, d) :: rest) =
        (([1] : List (Fin 2)) ^ (d + 1)) ++ flatNoTw specL .WL rest := by
      simp [flatNoTw, specL]
    rintro ⟨p, s, hp⟩; rw [hflat] at hp
    by_cases hpc : d + 1 ≤ p.length
    · exact no_110101_flatNoWL rest hrest (infix_drop_prefix hp (by simp [list_pow_length]; exact hpc))
    · have hget2 : p.length + 2 ≥ d + 1 := by
        by_cases hlt : p.length + 2 < d + 1
        · exfalso
          have hg := congrArg (fun xs : List (Fin 2) => xs[p.length + 2]?) hp
          have hl : (p ++ [1, 1, 0, 1, 0, 1] ++ s)[p.length + 2]? = some 0 := by
            simp [List.append_assoc]
          have hr : ((([1] : List (Fin 2)) ^ (d + 1)) ++ flatNoTw specL .WL rest)[p.length + 2]? = some 1 := by
            rw [List.getElem?_append_left (by simp [list_pow_length]; omega),
                List.getElem?_eq_getElem (by simp [list_pow_length]; omega),
                get_pow_const 1 (d + 1)]
          rw [hl, hr] at hg; cases hg
        · omega
      -- Now `rest` is `[]`, `(.WL, _)`, or `(.Z1, 0) :: r2`!
      cases rest with
      | nil =>
        have hln := congrArg List.length hp; simp [flatNoTw, list_pow_length] at hln; omega
      | cons f2 r2 =>
        rcases f2 with ⟨t2, d2⟩
        rcases validL_cons_head hv with ⟨hne, hno, hr2⟩
        cases t2 with
        | O => exact absurd rfl hne
        | WL =>
          have hln := congrArg List.length hp; simp [flatNoTw, specL, list_pow_length] at hln; omega
        | Z1 =>
          have hd2 : d2 = 0 := by by_cases h0 : d2 = 0; exact h0; exact absurd ⟨rfl, rfl, by omega⟩ hno
          subst hd2
          have hfx : flatNoTw specL .WL ((.Z1, 0) :: r2) = 0 :: 1 :: flatNoTw specL .WL r2 := by
            simp [flatNoTw, specL, list_pow_one]
          rw [hfx] at hp
          have hpd : p.length + 2 = d + 1 := by
            by_cases he : p.length + 2 = d + 1
            · exact he
            · exfalso
              have he1 : p.length + 1 = d + 1 := by omega
              have hg := congrArg (fun xs : List (Fin 2) => xs[d + 1]?) hp
              have hl : (p ++ [1, 1, 0, 1, 0, 1] ++ s)[d + 1]? = some 1 := by
                rw [← he1]; simp [List.append_assoc]
              have hr : ((([1] : List (Fin 2)) ^ (d + 1)) ++ 0 :: 1 :: flatNoTw specL .WL r2)[d + 1]? = some 0 := by
                rw [List.getElem?_append_right (by simp [list_pow_length])]
                simp [list_pow_length]
              rw [hl, hr] at hg; cases hg
          have hg2 := congrArg (fun xs : List (Fin 2) => xs[d + 3]?) hp
          have hl : (p ++ [1, 1, 0, 1, 0, 1] ++ s)[d + 3]? = some 0 := by
            rw [show d + 3 = p.length + 4 by omega]
            simp [List.append_assoc]
          have hr : ((([1] : List (Fin 2)) ^ (d + 1)) ++ 0 :: 1 :: flatNoTw specL .WL r2)[d + 3]? =
              (flatNoTw specL .WL r2)[0]? := by
            rw [List.getElem?_append_right (by simp [list_pow_length])]
            simp [list_pow_length, show d + 3 - (d + 1) = 2 by omega]
          rw [hl, hr] at hg2
          cases r2 with
          | nil => simp [flatNoTw] at hg2
          | cons f3 r3 =>
            rcases f3 with ⟨t3, d3⟩
            have hne3 := (validL_cons_head hr2).1
            cases t3 with
            | Z1 => exact absurd rfl hne3
            | WL => simp [flatNoTw, specL] at hg2
            | O =>
              simp [flatNoTw, specL, list_pow_succ] at hg2
  | (.Z1, d) :: rest, hv => by
    have hrest := validL_tail hv
    have hflat : flatNoTw specL .WL ((.Z1, d) :: rest) =
        (([0, 1] : List (Fin 2)) ^ (d + 1)) ++ flatNoTw specL .WL rest := by
      simp [flatNoTw, specL]
    rintro ⟨p, s, hp⟩; rw [hflat] at hp
    have hlen1 : (([0, 1] : List (Fin 2)) ^ (d + 1)).length = 2 * (d + 1) := by simp [list_pow_length]; omega
    by_cases hpc : 2 * (d + 1) ≤ p.length
    · exact no_110101_flatNoWL rest hrest (infix_drop_prefix hp (by rw [hlen1]; exact hpc))
    · by_cases h1 : p.length + 1 < 2 * (d + 1)
      · have hg0 := congrArg (fun xs : List (Fin 2) => xs[p.length]?) hp
        have hg1 := congrArg (fun xs : List (Fin 2) => xs[p.length + 1]?) hp
        have hl0 : (p ++ [1, 1, 0, 1, 0, 1] ++ s)[p.length]? = some 1 := by simp [List.append_assoc]
        have hl1 : (p ++ [1, 1, 0, 1, 0, 1] ++ s)[p.length + 1]? = some 1 := by simp [List.append_assoc]
        rw [hl0, List.getElem?_append_left (by rw [hlen1]; omega),
            List.getElem?_eq_getElem (by rw [hlen1]; omega), get_pow_01] at hg0
        rw [hl1, List.getElem?_append_left (by rw [hlen1]; omega),
            List.getElem?_eq_getElem (by rw [hlen1]; omega), get_pow_01] at hg1
        by_cases he : p.length % 2 = 0
        · simp [he] at hg0
        · simp [show (p.length + 1) % 2 = 0 by omega] at hg1
      · have hpe : p.length + 1 = 2 * (d + 1) := by omega
        -- `flatNoTw specL .WL rest` starts with `[1, 0, 1, 0, 1]`!
        have hd := congrArg (List.drop (2 * (d + 1))) hp
        have hdr : List.drop (2 * (d + 1)) (([0, 1] : List (Fin 2)) ^ (d + 1) ++ flatNoTw specL .WL rest) =
            flatNoTw specL .WL rest := by
          rw [List.drop_append, hlen1, Nat.sub_self, List.drop_eq_nil_of_le (by rw [hlen1])]; rfl
        have hdl : List.drop (2 * (d + 1)) (p ++ [1, 1, 0, 1, 0, 1] ++ s) = [1, 0, 1, 0, 1] ++ s := by
          rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
              show 2 * (d + 1) - p.length = 1 by omega]; rfl
        rw [hdr, hdl] at hd
        cases rest with
        | nil => simp [flatNoTw] at hd
        | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          rcases validL_cons_head hv with ⟨hne, _, hr2⟩
          cases t2 with
          | Z1 => exact absurd rfl hne
          | WL => simp [flatNoTw, specL] at hd
          | O =>
            cases d2 with
            | succ d2' => simp [flatNoTw, specL, list_pow_succ] at hd
            | zero =>
              simp only [flatNoTw, specL, Nat.one_mul, Nat.zero_add, list_pow_one,
                ne_eq, not_false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at hd
              cases r2 with
              | nil => simp [flatNoTw] at hd
              | cons f3 r3 =>
                rcases f3 with ⟨t3, d3⟩
                rcases validL_cons_head hr2 with ⟨hne3, hno3, hr3⟩
                cases t3 with
                | O => exact absurd rfl hne3
                | WL => simp [flatNoTw, specL] at hd
                | Z1 =>
                  have hd3 : d3 = 0 := by
                    by_cases h0 : d3 = 0; exact h0; exact absurd ⟨rfl, rfl, by omega⟩ hno3
                  subst hd3
                  simp only [flatNoTw, specL, Nat.one_mul, Nat.zero_add, list_pow_one,
                    ne_eq, not_false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
                    List.cons.injEq, true_and] at hd
                  cases r3 with
                  | nil => simp [flatNoTw] at hd
                  | cons f4 r4 =>
                    rcases f4 with ⟨t4, d4⟩
                    have hne4 := (validL_cons_head hr3).1
                    cases t4 with
                    | Z1 => exact absurd rfl hne4
                    | WL => simp [flatNoTw, specL] at hd
                    | O => simp [flatNoTw, specL, list_pow_succ] at hd

private theorem coalesced_L : ∀ {L : List (TokL × ℕ)}, validL L → GuardedCoalescedWord specL .WL L
  | [], _ => trivial
  | f :: rest, hv => by
    refine ⟨?_, coalesced_L (validL_tail hv)⟩
    intro hinf
    rw [takeNonTwPrefix_eq_take_flatNoTw] at hinf
    rcases list_take_infix hinf with ⟨p, s, hp⟩
    apply no_110101_flatNoWL (f :: rest) hv
    refine ⟨p ++ [1, 0, 1, 0], s, ?_⟩
    simpa [specL, list_pow_succ, list_pow_zero, List.append_assoc] using hp

/-- `flatNoTw specR .WR` has NO infix `[0, 0, 1, 0, 1]`. -/
private theorem no_00101_flatNoWR : ∀ (R : List (TokR × ℕ)), validR R →
    ¬ (([0, 0, 1, 0, 1] : List (Fin 2)) <:+: flatNoTw specR .WR R)
  | [], _ => by rintro ⟨p, s, hp⟩; have := congrArg List.length hp; simp [flatNoTw] at this
  | (.WR, _) :: _, _ => by
    rintro ⟨p, s, hp⟩; have := congrArg List.length hp; simp [flatNoTw, specR] at this
  | (.O, d) :: rest, hv => by
    have hrest := validR_tail hv
    have hflat : flatNoTw specR .WR ((.O, d) :: rest) =
        (([1] : List (Fin 2)) ^ (d + 1)) ++ flatNoTw specR .WR rest := by
      simp [flatNoTw, specR]
    rintro ⟨p, s, hp⟩; rw [hflat] at hp
    have hlen1 : (([1] : List (Fin 2)) ^ (d + 1)).length = d + 1 := by simp [list_pow_length]
    have hpc : d + 1 ≤ p.length := by
      by_cases hlt : p.length < d + 1
      · exfalso
        have hg := congrArg (fun xs : List (Fin 2) => xs[p.length]?) hp
        have hl : (p ++ [0, 0, 1, 0, 1] ++ s)[p.length]? = some 0 := by
          simp [List.append_assoc]
        have hr : ((([1] : List (Fin 2)) ^ (d + 1)) ++ flatNoTw specR .WR rest)[p.length]? = some 1 := by
          rw [List.getElem?_append_left (by rw [hlen1]; omega),
              List.getElem?_eq_getElem (by rw [hlen1]; omega), get_pow_const 1 (d + 1)]
        rw [hl, hr] at hg; cases hg
      · omega
    exact no_00101_flatNoWR rest hrest (infix_drop_prefix hp (by rw [hlen1]; exact hpc))
  | (.Z1, d) :: rest, hv => by
    have hrest := validR_tail hv
    have hflat : flatNoTw specR .WR ((.Z1, d) :: rest) =
        (([0, 1] : List (Fin 2)) ^ (d + 1)) ++ flatNoTw specR .WR rest := by
      simp [flatNoTw, specR]
    rintro ⟨p, s, hp⟩; rw [hflat] at hp
    have hlen1 : (([0, 1] : List (Fin 2)) ^ (d + 1)).length = 2 * (d + 1) := by simp [list_pow_length]; omega
    by_cases hpc : 2 * (d + 1) ≤ p.length
    · exact no_00101_flatNoWR rest hrest (infix_drop_prefix hp (by rw [hlen1]; exact hpc))
    · by_cases h1 : p.length + 1 < 2 * (d + 1)
      · have hg0 := congrArg (fun xs : List (Fin 2) => xs[p.length]?) hp
        have hg1 := congrArg (fun xs : List (Fin 2) => xs[p.length + 1]?) hp
        have hl0 : (p ++ [0, 0, 1, 0, 1] ++ s)[p.length]? = some 0 := by simp [List.append_assoc]
        have hl1 : (p ++ [0, 0, 1, 0, 1] ++ s)[p.length + 1]? = some 0 := by simp [List.append_assoc]
        rw [hl0, List.getElem?_append_left (by rw [hlen1]; omega),
            List.getElem?_eq_getElem (by rw [hlen1]; omega), get_pow_01] at hg0
        rw [hl1, List.getElem?_append_left (by rw [hlen1]; omega),
            List.getElem?_eq_getElem (by rw [hlen1]; omega), get_pow_01] at hg1
        by_cases he : p.length % 2 = 0
        · simp [show (p.length + 1) % 2 ≠ 0 by omega] at hg1
        · simp [he] at hg0
      · have hpe : p.length = 2 * d + 1 := by omega
        have hg0 := congrArg (fun xs : List (Fin 2) => xs[p.length]?) hp
        have hl0 : (p ++ [0, 0, 1, 0, 1] ++ s)[p.length]? = some 0 := by
          simp [List.append_assoc]
        rw [hl0, List.getElem?_append_left (by rw [hlen1]; omega),
            List.getElem?_eq_getElem (by rw [hlen1]; omega), get_pow_01] at hg0
        simp [show p.length % 2 ≠ 0 by omega] at hg0
  | (.Z, d) :: rest, hv => by
    have hrest := validR_tail hv
    have hflat : flatNoTw specR .WR ((.Z, d) :: rest) =
        (([0] : List (Fin 2)) ^ (d + 1)) ++ flatNoTw specR .WR rest := by
      simp [flatNoTw, specR]
    rintro ⟨p, s, hp⟩; rw [hflat] at hp
    have hlen1 : (([0] : List (Fin 2)) ^ (d + 1)).length = d + 1 := by simp [list_pow_length]
    by_cases hpc : d + 1 ≤ p.length
    · exact no_00101_flatNoWR rest hrest (infix_drop_prefix hp (by rw [hlen1]; exact hpc))
    · have h1pos : d + 1 ≤ p.length + 2 := by
        by_cases hlt : p.length + 2 < d + 1
        · exfalso
          have hg := congrArg (fun xs : List (Fin 2) => xs[p.length + 2]?) hp
          have hl : (p ++ [0, 0, 1, 0, 1] ++ s)[p.length + 2]? = some 1 := by
            simp [List.append_assoc]
          have hr : ((([0] : List (Fin 2)) ^ (d + 1)) ++ flatNoTw specR .WR rest)[p.length + 2]? = some 0 := by
            rw [List.getElem?_append_left (by rw [hlen1]; omega),
                List.getElem?_eq_getElem (by rw [hlen1]; omega), get_pow_const 0 (d + 1)]
          rw [hl, hr] at hg; cases hg
        · omega
      cases rest with
      | nil => exact absurd rfl (validR_singleton_ne_Z hv)
      | cons f2 r2 =>
        rcases f2 with ⟨t2, d2⟩
        rcases validR_cons_head hv with ⟨hne, hno1, hno2, hr2⟩
        cases t2 with
        | Z => exact absurd rfl hne
        | O => exact absurd ⟨rfl, rfl⟩ hno1
        | WR => have hln := congrArg List.length hp; simp [flatNoTw, specR, list_pow_length] at hln; omega
        | Z1 =>
          have hd2 : d2 = 0 := by by_cases h0 : d2 = 0; exact h0; exact absurd ⟨rfl, rfl, by omega⟩ hno2
          subst hd2
          have hd := congrArg (List.drop (d + 1)) hp
          have hdr : List.drop (d + 1) (([0] : List (Fin 2)) ^ (d + 1) ++ flatNoTw specR .WR ((.Z1, 0) :: r2)) =
              0 :: 1 :: flatNoTw specR .WR r2 := by
            rw [List.drop_append, hlen1, Nat.sub_self, List.drop_eq_nil_of_le (by rw [hlen1]), List.nil_append, List.drop_zero]; simp [flatNoTw, specR, list_pow_one]
          by_cases he2 : p.length + 2 = d + 1
          · rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
                List.nil_append, show d + 1 - p.length = 2 by omega] at hd
            rw [hdr] at hd; cases hd
          · have he1 : p.length + 1 = d + 1 := by omega
            rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
                List.nil_append, show d + 1 - p.length = 1 by omega] at hd
            rw [hdr] at hd
            change 0 :: 1 :: 0 :: 1 :: s = 0 :: 1 :: flatNoTw specR .WR r2 at hd
            injection hd with _ hd; injection hd with _ hd
            cases r2 with
            | nil => simp [flatNoTw] at hd
            | cons f3 r3 =>
              rcases f3 with ⟨t3, d3⟩
              rcases validR_cons_head hr2 with ⟨hne3, _, _, hr3⟩
              cases t3 with
              | Z1 => exact absurd rfl hne3
              | WR => simp [flatNoTw, specR] at hd
              | O => simp [flatNoTw, specR, list_pow_succ] at hd
              | Z =>
                cases d3 with
                | succ d3' => simp [flatNoTw, specR, list_pow_succ] at hd
                | zero =>
                  simp only [flatNoTw, specR, Nat.one_mul, Nat.zero_add, list_pow_one,
                    ne_eq, not_false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
                    List.cons.injEq, true_and] at hd
                  cases r3 with
                  | nil => exact absurd rfl (validR_singleton_ne_Z hr3)
                  | cons f4 r4 =>
                    rcases f4 with ⟨t4, d4⟩
                    rcases validR_cons_head hr3 with ⟨hne4, hno4, _, _⟩
                    cases t4 with
                    | Z => exact absurd rfl hne4
                    | O => exact absurd ⟨rfl, rfl⟩ hno4
                    | WR => simp [flatNoTw, specR] at hd
                    | Z1 => simp [flatNoTw, specR, list_pow_succ] at hd

private theorem coalesced_R : ∀ {R : List (TokR × ℕ)}, validR R → GuardedCoalescedWord specR .WR R
  | [], _ => trivial
  | f :: rest, hv => by
    refine ⟨?_, coalesced_R (validR_tail hv)⟩
    intro hinf
    rw [takeNonTwPrefix_eq_take_flatNoTw] at hinf
    rcases list_take_infix hinf with ⟨p, s, hp⟩
    apply no_00101_flatNoWR (f :: rest) hv
    refine ⟨p, [0, 0, 1, 0, 1] ++ s, ?_⟩
    simpa [specR, list_pow_succ, list_pow_zero, List.append_assoc] using hp

/-! ### 6. Concrete TM Transition & Parametric Macro-Sweep Rules (`target_tm`) -/

private theorem ms_zero (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢^{0} c := rfl

private theorem ms_add {a b c : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : a [target_tm]⊢^{m} b) (h2 : b [target_tm]⊢^{n} c) :
    a [target_tm]⊢^{m + n} c :=
  BusyBeaver.multiStep_trans h1 h2

private theorem gsDir_one {c : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (hd : gsStepMoveDir target_tm c = some d) :
    GSFinalStepDir target_tm c 1 d :=
  ⟨c, rfl, hd⟩

private theorem gsDir_trans {a b : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d : Dir}
    (hn : 1 ≤ n) (h1 : a [target_tm]⊢^{m} b) (h2 : GSFinalStepDir target_tm b n d) :
    GSFinalStepDir target_tm a (m + n) d := by
  rcases h2 with ⟨cp, hcp, hdir⟩
  refine ⟨cp, ?_, hdir⟩
  have heq : m + n - 1 = m + (n - 1) := by omega
  rw [heq]; exact ms_add h1 hcp

private theorem lb_default_eq : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default :=
  ListBlank.cons_zero_default.symm

private theorem step_mk_R {q q' : Fin 6} {b w : Fin 2} {L R : ListBlank (Fin 2)}
    (h : target_tm q b = some (some q', Stmt.write w Dir.right)) :
    ((L {{q}}> (b >> R)) [target_tm]⊢^{1} ((w >> L) {{q'}}> R)) ∧
    gsStepMoveDir target_tm (L {{q}}> (b >> R)) = some Dir.right := by
  have hcfg : (L {{q}}> (b >> R)) = ⟨some q, ⟨b, L, R⟩⟩ := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]
  rw [hcfg]
  exact ⟨by change (step target_tm ⟨some q, ⟨b, L, R⟩⟩) = _; simp [step, h, Tape.write, Tape.move],
         by simp only [gsStepMoveDir_none, gsStepMoveDir_some, h, Option.map_some]⟩

private theorem step_mk_RL {q q' : Fin 6} {b w : Fin 2} {L R : ListBlank (Fin 2)}
    (h : target_tm q b = some (some q', Stmt.write w Dir.left)) :
    ((L {{q}}> (b >> R)) [target_tm]⊢^{1} (L <{{q'}} (w >> R))) ∧
    gsStepMoveDir target_tm (L {{q}}> (b >> R)) = some Dir.left := by
  have hcfg : (L {{q}}> (b >> R)) = ⟨some q, ⟨b, L, R⟩⟩ := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]
  rw [hcfg]
  exact ⟨by change (step target_tm ⟨some q, ⟨b, L, R⟩⟩) = _; simp [step, h, Tape.write, Tape.move],
         by simp only [gsStepMoveDir_none, gsStepMoveDir_some, h, Option.map_some]⟩

private theorem step_mk_LR {q q' : Fin 6} {b w : Fin 2} {L R : ListBlank (Fin 2)}
    (h : target_tm q b = some (some q', Stmt.write w Dir.right)) :
    (((b >> L) <{{q}} R) [target_tm]⊢^{1} ((w >> L) {{q'}}> R)) ∧
    gsStepMoveDir target_tm ((b >> L) <{{q}} R) = some Dir.right := by
  have hcfg : ((b >> L) <{{q}} R) = ⟨some q, ⟨b, L, R⟩⟩ := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]
  rw [hcfg]
  exact ⟨by change (step target_tm ⟨some q, ⟨b, L, R⟩⟩) = _; simp [step, h, Tape.write, Tape.move],
         by simp only [gsStepMoveDir_none, gsStepMoveDir_some, h, Option.map_some]⟩

private theorem step_mk_L {q q' : Fin 6} {b w : Fin 2} {L R : ListBlank (Fin 2)}
    (h : target_tm q b = some (some q', Stmt.write w Dir.left)) :
    (((b >> L) <{{q}} R) [target_tm]⊢^{1} (L <{{q'}} (w >> R))) ∧
    gsStepMoveDir target_tm ((b >> L) <{{q}} R) = some Dir.left := by
  have hcfg : ((b >> L) <{{q}} R) = ⟨some q, ⟨b, L, R⟩⟩ := by
    rw [ListBlank.head_cons, ListBlank.tail_cons]
  rw [hcfg]
  exact ⟨by change (step target_tm ⟨some q, ⟨b, L, R⟩⟩) = _; simp [step, h, Tape.write, Tape.move],
         by simp only [gsStepMoveDir_none, gsStepMoveDir_some, h, Option.map_some]⟩

/-- Combined transition helper bundling both `multiStep` and `GSFinalStepDir`. -/
private def RawTo (c₁ c₂ : Cfg (Fin 2) (Fin 6)) (n : ℕ) (d : Dir) : Prop :=
  1 ≤ n ∧ (c₁ [target_tm]⊢^{n} c₂) ∧ GSFinalStepDir target_tm c₁ n d

private theorem RawTo.seq {a b c : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d₁ d₂ : Dir}
    (h1 : RawTo a b m d₁) (h2 : RawTo b c n d₂) : RawTo a c (m + n) d₂ :=
  ⟨by have := h1.1; omega, ms_add h1.2.1 h2.2.1, gsDir_trans h2.1 h1.2.1 h2.2.2⟩

private theorem rt_A0R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(2 : Fin 6)}}> ((0 : Fin 2) >> R)) (((1 : Fin 2) >> L) {{(3 : Fin 6)}}> R) 1 Dir.right := by
  have h := step_mk_R (L := L) (R := R) (q := 2) (q' := 3) (b := 0) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_A1R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(2 : Fin 6)}}> ((1 : Fin 2) >> R)) (((1 : Fin 2) >> L) {{(1 : Fin 6)}}> R) 1 Dir.right := by
  have h := step_mk_R (L := L) (R := R) (q := 2) (q' := 1) (b := 1) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_B0R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(3 : Fin 6)}}> ((0 : Fin 2) >> R)) (((1 : Fin 2) >> L) {{(4 : Fin 6)}}> R) 1 Dir.right := by
  have h := step_mk_R (L := L) (R := R) (q := 3) (q' := 4) (b := 0) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_B1R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(3 : Fin 6)}}> ((1 : Fin 2) >> R)) (L <{{(4 : Fin 6)}} ((1 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_RL (L := L) (R := R) (q := 3) (q' := 4) (b := 1) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_B0L (L R : ListBlank (Fin 2)) :
    RawTo (((0 : Fin 2) >> L) <{{(3 : Fin 6)}} R) (((1 : Fin 2) >> L) {{(4 : Fin 6)}}> R) 1 Dir.right := by
  have h := step_mk_LR (L := L) (R := R) (q := 3) (q' := 4) (b := 0) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_B1L (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> L) <{{(3 : Fin 6)}} R) (L <{{(4 : Fin 6)}} ((1 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_L (L := L) (R := R) (q := 3) (q' := 4) (b := 1) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_C0R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(4 : Fin 6)}}> ((0 : Fin 2) >> R)) (L <{{(5 : Fin 6)}} ((1 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_RL (L := L) (R := R) (q := 4) (q' := 5) (b := 0) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_C1R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(4 : Fin 6)}}> ((1 : Fin 2) >> R)) (L <{{(0 : Fin 6)}} ((0 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_RL (L := L) (R := R) (q := 4) (q' := 0) (b := 1) (w := 0) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_C0L (L R : ListBlank (Fin 2)) :
    RawTo (((0 : Fin 2) >> L) <{{(4 : Fin 6)}} R) (L <{{(5 : Fin 6)}} ((1 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_L (L := L) (R := R) (q := 4) (q' := 5) (b := 0) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_C1L (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> L) <{{(4 : Fin 6)}} R) (L <{{(0 : Fin 6)}} ((0 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_L (L := L) (R := R) (q := 4) (q' := 0) (b := 1) (w := 0) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_D1L (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> L) <{{(5 : Fin 6)}} R) (L <{{(0 : Fin 6)}} ((1 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_L (L := L) (R := R) (q := 5) (q' := 0) (b := 1) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_E0R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(0 : Fin 6)}}> ((0 : Fin 2) >> R)) (((1 : Fin 2) >> L) {{(1 : Fin 6)}}> R) 1 Dir.right := by
  have h := step_mk_R (L := L) (R := R) (q := 0) (q' := 1) (b := 0) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_E1R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(0 : Fin 6)}}> ((1 : Fin 2) >> R)) (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_RL (L := L) (R := R) (q := 0) (q' := 3) (b := 1) (w := 0) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_E0L (L R : ListBlank (Fin 2)) :
    RawTo (((0 : Fin 2) >> L) <{{(0 : Fin 6)}} R) (((1 : Fin 2) >> L) {{(1 : Fin 6)}}> R) 1 Dir.right := by
  have h := step_mk_LR (L := L) (R := R) (q := 0) (q' := 1) (b := 0) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_E1L (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> L) <{{(0 : Fin 6)}} R) (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> R)) 1 Dir.left := by
  have h := step_mk_L (L := L) (R := R) (q := 0) (q' := 3) (b := 1) (w := 0) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_F0R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(1 : Fin 6)}}> ((0 : Fin 2) >> R)) (((0 : Fin 2) >> L) {{(2 : Fin 6)}}> R) 1 Dir.right := by
  have h := step_mk_R (L := L) (R := R) (q := 1) (q' := 2) (b := 0) (w := 0) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

private theorem rt_F1R (L R : ListBlank (Fin 2)) :
    RawTo (L {{(1 : Fin 6)}}> ((1 : Fin 2) >> R)) (((1 : Fin 2) >> L) {{(0 : Fin 6)}}> R) 1 Dir.right := by
  have h := step_mk_R (L := L) (R := R) (q := 1) (q' := 0) (b := 1) (w := 1) rfl
  exact ⟨by decide, h.1, gsDir_one h.2⟩

/-! #### Small Multi-Step Gadgets -/

private theorem rt_A_000 (L R : ListBlank (Fin 2)) :
    RawTo (L {{(2 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R))
      (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 5 Dir.left :=
  ((((rt_A0R L _).seq (rt_B0R _ _)).seq (rt_C0R _ _)).seq (rt_D1L _ _)).seq (rt_E1L _ _)

private theorem rt_A_001 (L R : ListBlank (Fin 2)) :
    RawTo (L {{(2 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R))
      (L <{{(4 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 5 Dir.left :=
  ((((rt_A0R L _).seq (rt_B0R _ _)).seq (rt_C1R _ _)).seq (rt_E1L _ _)).seq (rt_B1L _ _)

private theorem rt_A_01 (L R : ListBlank (Fin 2)) :
    RawTo (L {{(2 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> R))
      (L <{{(0 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> R)) 3 Dir.left :=
  ((rt_A0R L _).seq (rt_B1R _ _)).seq (rt_C1L _ _)

private theorem rt_F_000 (L R : ListBlank (Fin 2)) :
    RawTo (L {{(1 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R))
      (((0 : Fin 2) >> L) <{{(3 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 6 Dir.left :=
  (rt_F0R L _).seq (rt_A_000 ((0 : Fin 2) >> L) R)

private theorem rt_F_001 (L R : ListBlank (Fin 2)) :
    RawTo (L {{(1 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R))
      (((0 : Fin 2) >> L) <{{(4 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 6 Dir.left :=
  (rt_F0R L _).seq (rt_A_001 ((0 : Fin 2) >> L) R)

private theorem rt_E_0000 (L R : ListBlank (Fin 2)) :
    RawTo (L {{(0 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R))
      (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{(3 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 7 Dir.left :=
  (rt_E0R L _).seq (rt_F_000 ((1 : Fin 2) >> L) R)

private theorem rt_E_0001 (L R : ListBlank (Fin 2)) :
    RawTo (L {{(0 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R))
      (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{(4 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 7 Dir.left :=
  (rt_E0R L _).seq (rt_F_001 ((1 : Fin 2) >> L) R)

private theorem rt_E_Z1_one (L R : ListBlank (Fin 2)) :
    RawTo (L {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> R))
      (((1 : Fin 2) >> (1 : Fin 2) >> L) {{(0 : Fin 6)}}> R) 2 Dir.right :=
  (rt_E0R L _).seq (rt_F1R _ _)

private theorem rt_F_Z1_one (L R : ListBlank (Fin 2)) :
    RawTo (L {{(1 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> R))
      (((1 : Fin 2) >> (0 : Fin 2) >> L) {{(1 : Fin 6)}}> R) 2 Dir.right :=
  (rt_F0R L _).seq ((rt_A1R _ _))

private theorem rt_E_WR_one (L R : ListBlank (Fin 2)) :
    RawTo (L {{(0 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R))
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) {{(1 : Fin 6)}}> R) 5 Dir.right :=
  ((((rt_E0R L _).seq (rt_F0R _ _)).seq (rt_A1R _ _)).seq (rt_F0R _ _)).seq (rt_A1R _ _)

private theorem rt_F_WR_one (L R : ListBlank (Fin 2)) :
    RawTo (L {{(1 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R))
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) {{(1 : Fin 6)}}> R) 9 Dir.right :=
  ((((((rt_F0R L _).seq (rt_A_01 _ _)).seq (rt_E0L _ _)).seq (rt_F0R _ _)).seq (rt_A1R _ _)).seq (rt_F0R _ _)).seq (rt_A1R _ _)

private theorem rt_B_WL_one (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{(3 : Fin 6)}} R)
      (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 9 Dir.left :=
  ((((((((rt_B1L _ R).seq (rt_C0L _ _)).seq (rt_D1L _ _)).seq (rt_E0L _ _)).seq (rt_F1R _ _)).seq
    (rt_E1R _ _)).seq (rt_B1L _ _)).seq (rt_C1L _ _)).seq (rt_E1L _ _)

private theorem rt_E_WL_one (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{(0 : Fin 6)}} R)
      (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 9 Dir.left :=
  ((((((((rt_E1L _ R).seq (rt_B0L _ _)).seq (rt_C0R _ _)).seq (rt_D1L _ _)).seq (rt_E1L _ _)).seq
    (rt_B0L _ _)).seq (rt_C0R _ _)).seq (rt_D1L _ _)).seq (rt_E1L _ _)

private theorem rt_C_WL_one (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{(4 : Fin 6)}} R)
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) {{(2 : Fin 6)}}> R) 3 Dir.right :=
  ((rt_C1L _ R).seq (rt_E0L _ _)).seq (rt_F0R _ _)

private theorem rt_C_Z1_one (L R : ListBlank (Fin 2)) :
    RawTo (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{(4 : Fin 6)}} R)
      (L <{{(0 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) 2 Dir.left :=
  (rt_C0L _ R).seq (rt_D1L _ _)

private theorem rt_B_empty_0 (R : ListBlank (Fin 2)) :
    RawTo ((default : ListBlank (Fin 2)) <{{(3 : Fin 6)}} ((0 : Fin 2) >> R))
      (default <{{(0 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) 3 Dir.left := by
  have hd : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := lb_default_eq
  have h := ((rt_B0L default ((0 : Fin 2) >> R)).seq (rt_C0R _ R)).seq (rt_D1L _ _)
  simpa [← hd] using h

private theorem rt_B_empty_1 (R : ListBlank (Fin 2)) :
    RawTo ((default : ListBlank (Fin 2)) <{{(3 : Fin 6)}} ((1 : Fin 2) >> R))
      (default <{{(3 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> R)) 3 Dir.left := by
  have hd : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := lb_default_eq
  have h := ((rt_B0L default ((1 : Fin 2) >> R)).seq (rt_C1R _ R)).seq (rt_E1L _ _)
  simpa [← hd] using h

private theorem rt_B_Z1_0_one (L R : ListBlank (Fin 2)) :
    RawTo (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{(3 : Fin 6)}} ((0 : Fin 2) >> R))
      (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 4 Dir.left :=
  (((rt_B0L _ _).seq (rt_C0R _ _)).seq (rt_D1L _ _)).seq (rt_E1L _ _)

private theorem rt_B_Z1_1_0 (L R : ListBlank (Fin 2)) :
    RawTo (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{(3 : Fin 6)}} ((1 : Fin 2) >> R))
      (L <{{(4 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 4 Dir.left :=
  (((rt_B0L _ _).seq (rt_C1R _ _)).seq (rt_E1L _ _)).seq (rt_B1L _ _)

private theorem rt_B_Z1_1_1 (L R : ListBlank (Fin 2)) :
    RawTo (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{(3 : Fin 6)}} ((1 : Fin 2) >> R))
      (L <{{(0 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 6 Dir.left :=
  (rt_B_Z1_1_0 _ R).seq (rt_C_Z1_one L _)

private theorem rt_B_Z1_1_2 (L R : ListBlank (Fin 2)) :
    RawTo (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{(3 : Fin 6)}} ((1 : Fin 2) >> R))
      (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 12 Dir.left :=
  ((((((rt_B_Z1_1_1 _ R).seq (rt_E0L _ _)).seq (rt_F1R _ _)).seq (rt_E1R _ _)).seq
    (rt_B1L _ _)).seq (rt_C1L _ _)).seq (rt_E1L _ _)

private theorem rt_B_O3_one (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{(3 : Fin 6)}} R)
      (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 3 Dir.left :=
  ((rt_B1L _ R).seq (rt_C1L _ _)).seq (rt_E1L _ _)

private theorem rt_C_O3_one (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{(4 : Fin 6)}} R)
      (L <{{(4 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 3 Dir.left :=
  ((rt_C1L _ R).seq (rt_E1L _ _)).seq (rt_B1L _ _)

private theorem rt_E_O3_one (L R : ListBlank (Fin 2)) :
    RawTo (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{(0 : Fin 6)}} R)
      (L <{{(0 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 3 Dir.left :=
  ((rt_E1L _ R).seq (rt_B1L _ _)).seq (rt_C1L _ _)

/-! #### Parametric Inductive `Nat.rec` Sweeps (`reach_*`) -/

private theorem reach_ER_Z1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{(0 : Fin 6)}}> ((([0, 1] : List (Fin 2)) ^ k) +> R))
      [target_tm]⊢^{2 * k}
    (((([1] : List (Fin 2)) ^ (2 * k)) +> L) {{(0 : Fin 6)}}> R) := by
  induction k generalizing L with
  | zero => exact rfl
  | succ k' ih =>
    have h1 := (rt_E_Z1_one L ((([0, 1] : List (Fin 2)) ^ k') +> R)).2.1
    have h2 := ih ((1 : Fin 2) >> (1 : Fin 2) >> L)
    have hpow : ([1] : List (Fin 2)) ^ (2 * (k' + 1)) +> L =
        ([1] : List (Fin 2)) ^ (2 * k') +> ((1 : Fin 2) >> (1 : Fin 2) >> L) := by
      rw [show 2 * (k' + 1) = 2 * k' + 2 by omega, list_pow_add, lbAppend_append]; rfl
    rw [hpow, show 2 * (k' + 1) = 2 + 2 * k' by omega]
    exact ms_add h1 h2

private theorem reach_FR_Z1_rt (d : ℕ) (L R : ListBlank (Fin 2)) :
    RawTo (L {{(1 : Fin 6)}}> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> R))
      (((([1, 0] : List (Fin 2)) ^ (d + 1)) +> L) {{(1 : Fin 6)}}> R)
      (2 * (d + 1)) Dir.right := by
  induction d generalizing L with
  | zero => exact rt_F_Z1_one L R
  | succ d' ih =>
    have h1 := rt_F_Z1_one L ((([0, 1] : List (Fin 2)) ^ (d' + 1)) +> R)
    have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> L)
    have hseq := h1.seq h2
    have hpow : ([1, 0] : List (Fin 2)) ^ (d' + 1) +> ((1 : Fin 2) >> (0 : Fin 2) >> L) =
        ([1, 0] : List (Fin 2)) ^ (d' + 2) +> L := by
      have h : ([1, 0] : List (Fin 2)) ^ (d' + 2) = ([1, 0] : List (Fin 2)) ^ (d' + 1) ++ [1, 0] :=
        list_pow_succ' [1, 0] (d' + 1)
      rw [h, lbAppend_append]; rfl
    rw [hpow, show 2 + 2 * (d' + 1) = 2 * (d' + 2) by omega] at hseq
    exact hseq

private theorem reach_ER_Z1_rt (d : ℕ) (L R : ListBlank (Fin 2)) :
    RawTo (L {{(0 : Fin 6)}}> ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> R))
      (((([1] : List (Fin 2)) ^ (2 * (d + 1))) +> L) {{(0 : Fin 6)}}> R)
      (2 * (d + 1)) Dir.right := by
  induction d generalizing L with
  | zero => exact rt_E_Z1_one L R
  | succ d' ih =>
    have h1 := rt_E_Z1_one L ((([0, 1] : List (Fin 2)) ^ (d' + 1)) +> R)
    have h2 := ih ((1 : Fin 2) >> (1 : Fin 2) >> L)
    have hseq := h1.seq h2
    have hpow : ([1] : List (Fin 2)) ^ (2 * (d' + 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> L) =
        ([1] : List (Fin 2)) ^ (2 * (d' + 2)) +> L := by
      rw [show 2 * (d' + 2) = 2 * (d' + 1) + 2 by omega, list_pow_add, lbAppend_append]; rfl
    rw [hpow, show 2 + 2 * (d' + 1) = 2 * (d' + 2) by omega] at hseq
    exact hseq

private theorem reach_FR_WR (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{(1 : Fin 6)}}> ((([0, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> R))
      [target_tm]⊢^{9 * k}
    (((([1, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> L) {{(1 : Fin 6)}}> R) := by
  induction k generalizing L with
  | zero => exact rfl
  | succ k' ih =>
    have h1 := (rt_F_WR_one L ((([0, 0, 1, 0, 1] : List (Fin 2)) ^ k') +> R)).2.1
    have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L)
    have hpow : ([1, 0, 1, 0, 1] : List (Fin 2)) ^ (k' + 1) +> L =
        ([1, 0, 1, 0, 1] : List (Fin 2)) ^ k' +> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) := by
      rw [list_pow_succ', lbAppend_append]; rfl
    rw [hpow, show 9 * (k' + 1) = 9 + 9 * k' by omega]
    exact ms_add h1 h2

private theorem reach_ER_WR (d : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{(0 : Fin 6)}}> ((([0, 0, 1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> R))
      [target_tm]⊢^{5 + 9 * d}
    (((([1, 0, 1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> L) {{(1 : Fin 6)}}> R) := by
  have h1 := (rt_E_WR_one L ((([0, 0, 1, 0, 1] : List (Fin 2)) ^ d) +> R)).2.1
  have h2 := reach_FR_WR d ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) R
  have hpow : ([1, 0, 1, 0, 1] : List (Fin 2)) ^ (d + 1) +> L =
      ([1, 0, 1, 0, 1] : List (Fin 2)) ^ d +> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) := by
    rw [list_pow_succ', lbAppend_append]; rfl
  rw [hpow]; exact ms_add h1 h2

private theorem reach_BL_WL (k : ℕ) (L R : ListBlank (Fin 2)) :
    (((([1, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> L) <{{(3 : Fin 6)}} R)
      [target_tm]⊢^{9 * k}
    (L <{{(3 : Fin 6)}} ((([0, 0, 1, 0, 1] : List (Fin 2)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => exact rfl
  | succ k' ih =>
    have h1 := (rt_B_WL_one ((([1, 0, 1, 0, 1] : List (Fin 2)) ^ k') +> L) R).2.1
    have h2 := ih ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)
    have hpow : ([0, 0, 1, 0, 1] : List (Fin 2)) ^ (k' + 1) +> R =
        ([0, 0, 1, 0, 1] : List (Fin 2)) ^ k' +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R) := by
      rw [list_pow_succ', lbAppend_append]; rfl
    rw [hpow, show 9 * (k' + 1) = 9 + 9 * k' by omega]
    exact ms_add h1 h2

private theorem reach_EL_WL (d : ℕ) (L R : ListBlank (Fin 2)) :
    (((([1, 0, 1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> L) <{{(0 : Fin 6)}} R)
      [target_tm]⊢^{9 + 9 * d}
    (L <{{(3 : Fin 6)}} ((([0, 0, 1, 0, 1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 := (rt_E_WL_one ((([1, 0, 1, 0, 1] : List (Fin 2)) ^ d) +> L) R).2.1
  exact ms_add h1 (reach_BL_WL d L ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))

private theorem reach_BL_Z1_zero (k : ℕ) (L R : ListBlank (Fin 2)) :
    (((([0, 1] : List (Fin 2)) ^ k) +> L) <{{(3 : Fin 6)}} ((0 : Fin 2) >> R))
      [target_tm]⊢^{4 * k}
    (L <{{(3 : Fin 6)}} ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * k)) +> R))) := by
  induction k generalizing R with
  | zero => exact rfl
  | succ k' ih =>
    have h1 := (rt_B_Z1_0_one ((([0, 1] : List (Fin 2)) ^ k') +> L) R).2.1
    have h2 := ih ((1 : Fin 2) >> (1 : Fin 2) >> R)
    have hpow : ([1] : List (Fin 2)) ^ (2 * (k' + 1)) +> R =
        ([1] : List (Fin 2)) ^ (2 * k') +> ((1 : Fin 2) >> (1 : Fin 2) >> R) := by
      rw [show 2 * (k' + 1) = 2 * k' + 2 by omega, list_pow_add, lbAppend_append]; rfl
    rw [hpow, show 4 * (k' + 1) = 4 + 4 * k' by omega]
    exact ms_add h1 h2

private theorem reach_BL_O3 (q : ℕ) (L R : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ (3 * q)) +> L) <{{(3 : Fin 6)}} R)
      [target_tm]⊢^{3 * q}
    (L <{{(3 : Fin 6)}} ((([0, 0, 1] : List (Fin 2)) ^ q) +> R)) := by
  induction q generalizing R with
  | zero => exact rfl
  | succ q' ih =>
    have hl : ([1] : List (Fin 2)) ^ (3 * (q' + 1)) +> L =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (3 * q') +> L) := by
      rw [show 3 * (q' + 1) = 3 + 3 * q' by omega, list_pow_add, lbAppend_append]; rfl
    have hr : ([0, 0, 1] : List (Fin 2)) ^ (q' + 1) +> R =
        ([0, 0, 1] : List (Fin 2)) ^ q' +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R) := by
      rw [list_pow_succ', lbAppend_append]; rfl
    rw [hl, hr, show 3 * (q' + 1) = 3 + 3 * q' by omega]
    exact ms_add (rt_B_O3_one _ R).2.1 (ih ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R))

private theorem reach_CL_O3 (q : ℕ) (L R : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ (3 * q)) +> L) <{{(4 : Fin 6)}} R)
      [target_tm]⊢^{3 * q}
    (L <{{(4 : Fin 6)}} ((([1, 0, 0] : List (Fin 2)) ^ q) +> R)) := by
  induction q generalizing R with
  | zero => exact rfl
  | succ q' ih =>
    have hl : ([1] : List (Fin 2)) ^ (3 * (q' + 1)) +> L =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (3 * q') +> L) := by
      rw [show 3 * (q' + 1) = 3 + 3 * q' by omega, list_pow_add, lbAppend_append]; rfl
    have hr : ([1, 0, 0] : List (Fin 2)) ^ (q' + 1) +> R =
        ([1, 0, 0] : List (Fin 2)) ^ q' +> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R) := by
      rw [list_pow_succ', lbAppend_append]; rfl
    rw [hl, hr, show 3 * (q' + 1) = 3 + 3 * q' by omega]
    exact ms_add (rt_C_O3_one _ R).2.1 (ih ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R))

private theorem reach_EL_O3 (q : ℕ) (L R : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ (3 * q)) +> L) <{{(0 : Fin 6)}} R)
      [target_tm]⊢^{3 * q}
    (L <{{(0 : Fin 6)}} ((([0, 1, 0] : List (Fin 2)) ^ q) +> R)) := by
  induction q generalizing R with
  | zero => exact rfl
  | succ q' ih =>
    have hl : ([1] : List (Fin 2)) ^ (3 * (q' + 1)) +> L =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (3 * q') +> L) := by
      rw [show 3 * (q' + 1) = 3 + 3 * q' by omega, list_pow_add, lbAppend_append]; rfl
    have hr : ([0, 1, 0] : List (Fin 2)) ^ (q' + 1) +> R =
        ([0, 1, 0] : List (Fin 2)) ^ q' +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R) := by
      rw [list_pow_succ', lbAppend_append]; rfl
    rw [hl, hr, show 3 * (q' + 1) = 3 + 3 * q' by omega]
    exact ms_add (rt_E_O3_one _ R).2.1 (ih ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R))

/-! ### 7. Exact `bitLen`, `HalfUpdate` Budget Helpers, and `one_sided_word_stack_step_sound` -/

private abbrev bitL (L : List (TokL × ℕ)) : ℕ := guardedStackBitLen specL L
private abbrev bitR (R : List (TokR × ℕ)) : ℕ := guardedStackBitLen specR R

private theorem bitL_nil : bitL [] = 0 := rfl
private theorem bitL_cons (t : TokL) (d : ℕ) (r : List (TokL × ℕ)) :
    bitL ((t, d) :: r) = (d + 1) * (specL.word t).length + bitL r := by
  change (specL.word t).length * (1 * d + 1) + bitL r = _
  rw [Nat.one_mul, Nat.mul_comm]

private theorem bitL_append (u v : List (TokL × ℕ)) : bitL (u ++ v) = bitL u + bitL v := by
  induction u with
  | nil => simp [bitL_nil]
  | cons f t ih => rcases f with ⟨tk, d⟩; simp [bitL_cons, ih]; omega

private theorem bitR_nil : bitR [] = 0 := rfl
private theorem bitR_cons (t : TokR) (d : ℕ) (r : List (TokR × ℕ)) :
    bitR ((t, d) :: r) = (d + 1) * (specR.word t).length + bitR r := by
  change (specR.word t).length * (1 * d + 1) + bitR r = _
  rw [Nat.one_mul, Nat.mul_comm]

private theorem bitR_append (u v : List (TokR × ℕ)) : bitR (u ++ v) = bitR u + bitR v := by
  induction u with
  | nil => simp [bitR_nil]
  | cons f t ih => rcases f with ⟨tk, d⟩; simp [bitR_cons, ih]; omega

private theorem bitL_pushWLL (k : ℕ) (L : List (TokL × ℕ)) :
    bitL (pushWLL k L) = bitL L + 5 * k := by
  cases k with
  | zero => simp [pushWLL]
  | succ k' =>
    cases L with
    | nil => simp [pushWLL, bitL_cons, specL]; omega
    | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp [pushWLL, bitL_cons, specL] <;> omega

private theorem bitL_pushZ1L (k : ℕ) (L : List (TokL × ℕ)) :
    bitL (pushZ1L k L) = bitL L + 2 * k := by
  cases k with
  | zero => simp [pushZ1L]
  | succ k' =>
    cases L with
    | nil => simp [pushZ1L, bitL_cons, specL]; omega
    | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp [pushZ1L, bitL_cons, specL] <;> omega

private theorem bitL_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    bitL (push1L k L) = bitL L + k := by
  cases k with
  | zero => simp [push1L]
  | succ k' =>
    cases L with
    | nil => simp [push1L, bitL_cons, specL]; omega
    | cons f r =>
      rcases f with ⟨t, d⟩
      cases t
      · simp [push1L, bitL_cons, specL]; omega
      · cases d with
        | zero => simp [push1L, bitL_cons, specL]; omega
        | succ d' =>
          cases d' with
          | zero => cases k' <;> simp [push1L, bitL_cons, bitL_pushWLL, specL] <;> omega
          | succ j => cases k' <;> simp [push1L, bitL_cons, bitL_pushWLL, specL] <;> omega
      · simp [push1L, bitL_cons, specL]; omega

private theorem bitL_push0L {L : List (TokL × ℕ)} (h : isHeadOneL L) :
    bitL (push0L L) = bitL L + 1 := by
  cases L with
  | nil => cases h
  | cons f r =>
    rcases f with ⟨t, d⟩
    cases t
    · cases d <;> simp [push0L, bitL_cons, bitL_pushZ1L, specL] <;> omega
    · cases h
    · cases d <;> simp [push0L, bitL_cons, bitL_pushZ1L, specL] <;> omega

private theorem push0L_push1L_eq {L : List (TokL × ℕ)} (hv : validL L) :
    push0L (push1L 1 L) = pushZ1L 1 L := by
  cases L with
  | nil => rfl
  | cons f r =>
    rcases f with ⟨t, d⟩
    cases t
    · rfl
    · cases d with
      | zero => rfl
      | succ d' =>
        cases d' with
        | zero =>
          cases r with
          | nil => rfl
          | cons g r2 => rcases g with ⟨gt, gd⟩; have hne := (validL_cons_head hv).1; cases gt <;> first | rfl | exact absurd rfl hne
        | succ j => rfl
    · rfl

private theorem bitL_push10L (k : ℕ) {L : List (TokL × ℕ)} (h : isHeadOneL L) :
    bitL (push10L k L) = bitL L + 2 * k := by
  cases k with
  | zero => simp [push10L]
  | succ k' =>
    cases L with
    | nil => cases h
    | cons f r =>
      rcases f with ⟨t, d⟩
      cases t
      · cases d <;> simp [push10L, bitL_push1L, bitL_pushZ1L, bitL_cons, specL] <;> omega
      · cases h
      · cases d <;> simp [push10L, bitL_push1L, bitL_pushZ1L, bitL_cons, specL] <;> omega

private theorem bitR_pushWRR (k : ℕ) (R : List (TokR × ℕ)) :
    bitR (pushWRR k R) = bitR R + 5 * k := by
  cases k with
  | zero => simp [pushWRR]
  | succ k' =>
    cases R with
    | nil => simp [pushWRR, bitR_cons, specR]; omega
    | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp [pushWRR, bitR_cons, specR] <;> omega

private theorem bitR_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    bitR (push1R k R) = bitR R + k := by
  cases k with
  | zero => simp [push1R]
  | succ k' =>
    cases R with
    | nil => simp [push1R, bitR_cons, specR]; omega
    | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp [push1R, bitR_cons, specR] <;> omega

private theorem bitR_pushZ1R (k : ℕ) (R : List (TokR × ℕ)) :
    bitR (pushZ1R k R) = bitR R + 2 * k := by
  cases k with
  | zero => simp [pushZ1R]
  | succ k' =>
    cases R with
    | nil => simp [pushZ1R, bitR_cons, specR]; omega
    | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp [pushZ1R, bitR_cons, specR] <;> omega

private theorem pushWRR_ne_nil (k : ℕ) (R : List (TokR × ℕ)) : pushWRR (k + 1) R ≠ [] := by
  cases R with
  | nil => intro h; cases h
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> intro h <;> cases h

private theorem pushZ1R_ne_nil (k : ℕ) (R : List (TokR × ℕ)) : pushZ1R (k + 1) R ≠ [] := by
  cases R with
  | nil => intro h; cases h
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> intro h <;> cases h

private theorem push1R_ne_nil (k : ℕ) (R : List (TokR × ℕ)) : push1R (k + 1) R ≠ [] := by
  cases R with
  | nil => intro h; cases h
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> intro h <;> cases h

private theorem push0R_one_ne_nil {R : List (TokR × ℕ)} (h : R ≠ []) : push0R 1 R ≠ [] := by
  cases R with
  | nil => exact absurd rfl h
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t
    · intro hm; cases hm
    · cases d with
      | zero => exact pushZ1R_ne_nil 0 rest
      | succ d' => exact pushZ1R_ne_nil 0 ((.O, d') :: rest)
    · cases d with
      | zero => intro hm; cases hm
      | succ d' =>
        cases d' with
        | zero => exact pushWRR_ne_nil 0 rest
        | succ j => exact pushWRR_ne_nil 0 ((.Z1, j) :: rest)
    · intro hm; cases hm

private theorem bitR_push0R_one {R : List (TokR × ℕ)} (h : R ≠ []) :
    bitR (push0R 1 R) = bitR R + 1 := by
  cases R with
  | nil => exact absurd rfl h
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t
    · simp [push0R, bitR_cons, specR]; omega
    · cases d <;> simp [push0R, bitR_pushZ1R, bitR_cons, specR] <;> omega
    · cases d with
      | zero => simp [push0R, bitR_cons, specR]; omega
      | succ d' => cases d' <;> simp [push0R, bitR_pushWRR, bitR_cons, specR] <;> omega
    · simp [push0R, bitR_cons, specR]; omega

private theorem push0R_ne_nil {k : ℕ} {R : List (TokR × ℕ)} (h : R ≠ []) : push0R k R ≠ [] := by
  induction k generalizing R with
  | zero => exact h
  | succ k' ih => rw [← push0R_add k' 1 R]; exact ih (push0R_one_ne_nil h)

private theorem bitR_push0R {k : ℕ} {R : List (TokR × ℕ)} (h : R ≠ []) :
    bitR (push0R k R) = bitR R + k := by
  induction k generalizing R with
  | zero => simp [push0R]
  | succ k' ih =>
    rw [show k' + 1 = k' + 1 from rfl, ← push0R_add k' 1 R, ih (push0R_one_ne_nil h),
        bitR_push0R_one h]; omega

private theorem bitR_push001R (q : ℕ) (R : List (TokR × ℕ)) :
    bitR (push001R q R) = bitR R + 3 * q := by
  induction q with
  | zero => simp [push001R]
  | succ q' ih =>
    have h1 := push1R_ne_nil 0 (push001R q' R)
    have h2 := push0R_one_ne_nil h1
    change bitR (push0R 1 (push0R 1 (push1R 1 (push001R q' R)))) = _
    rw [bitR_push0R_one h2, bitR_push0R_one h1, bitR_push1R, ih]; omega

private theorem bitR_push010R {q : ℕ} {R : List (TokR × ℕ)} (h : R ≠ []) :
    bitR (push010R q R) = bitR R + 3 * q ∧ push010R q R ≠ [] := by
  induction q with
  | zero => exact ⟨by simp [push010R], h⟩
  | succ q' ih =>
    rcases ih with ⟨hb, hne⟩
    have h0 := push0R_one_ne_nil hne
    have h1 := push1R_ne_nil 0 (push0R 1 (push010R q' R))
    have h2 := push0R_one_ne_nil h1
    refine ⟨?_, h2⟩
    change bitR (push0R 1 (push1R 1 (push0R 1 (push010R q' R)))) = _
    rw [bitR_push0R_one h1, bitR_push1R, bitR_push0R_one hne, hb]; omega

private theorem bitR_push100R {q : ℕ} {R : List (TokR × ℕ)} (h : R ≠ []) :
    bitR (push100R q R) = bitR R + 3 * q ∧ push100R q R ≠ [] := by
  induction q with
  | zero => exact ⟨by simp [push100R], h⟩
  | succ q' ih =>
    rcases ih with ⟨hb, hne⟩
    have h0 := push0R_one_ne_nil hne
    have h00 := push0R_one_ne_nil h0
    have h1 := push1R_ne_nil 0 (push0R 1 (push0R 1 (push100R q' R)))
    refine ⟨?_, h1⟩
    change bitR (push1R 1 (push0R 1 (push0R 1 (push100R q' R)))) = _
    rw [bitR_push1R, bitR_push0R_one h0, bitR_push0R_one hne, hb]; omega

private theorem bitR_peelBitR {R : List (TokR × ℕ)} (h : R ≠ []) :
    bitR (peelBitR R).2 + 1 = bitR R := by
  cases R with
  | nil => exact absurd rfl h
  | cons f rest =>
    rcases f with ⟨t, d⟩
    have h4 : ∀ (X : List (TokR × ℕ)),
        bitR (pushBitsR ([false, true, false, true]) X) = bitR X + 4 := by
      intro X
      have ha := push1R_ne_nil 0 X
      have hb := push0R_one_ne_nil ha
      have hc := push1R_ne_nil 0 (push0R 1 (push1R 1 X))
      change bitR (push0R 1 (push1R 1 (push0R 1 (push1R 1 X)))) = _
      rw [bitR_push0R_one hc, bitR_push1R, bitR_push0R_one ha, bitR_push1R]
    cases t <;> cases d <;> simp [peelBitR, bitR_cons, bitR_push1R, h4, specR] <;> omega

/-! #### Generic `HalfUpdate` Constructors -/

private theorem hu_refl {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_pfx {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    HalfUpdate spec (u ++ rest) (v ++ rest)
      (guardedStackBitLen spec u) (guardedStackBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_prepend_u {Tok : Type} {spec : GuardedStackSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (w : List (Tok × ℕ))
    (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec (w ++ xs) xs' (guardedStackBitLen spec w + rd) wr p := by
  have hlen : ∀ (a b : List (Tok × ℕ)),
      guardedStackBitLen spec (a ++ b) = guardedStackBitLen spec a + guardedStackBitLen spec b := by
    intro a b; induction a with
    | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
    | cons _ _ ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih]; omega
  rcases h with ⟨u, v, rest, hx, hy, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hx, hy, hs, hrd, hwr, hp⟩
  · left; exact ⟨w ++ u, v, rest, by rw [hx, List.append_assoc], hy,
      by rw [hlen, hrd], hwr, hp⟩
  · right; exact ⟨w ++ u, v, t, d, d', rest, by rw [hx, List.append_assoc], hy, hs,
      by rw [hlen, hrd]; omega, hwr, hp⟩

private theorem hu_prepend_v {Tok : Type} {spec : GuardedStackSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (w : List (Tok × ℕ))
    (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec xs (w ++ xs') rd (guardedStackBitLen spec w + wr) p := by
  have hlen : ∀ (a b : List (Tok × ℕ)),
      guardedStackBitLen spec (a ++ b) = guardedStackBitLen spec a + guardedStackBitLen spec b := by
    intro a b; induction a with
    | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
    | cons _ _ ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih]; omega
  rcases h with ⟨u, v, rest, hx, hy, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hx, hy, hs, hrd, hwr, hp⟩
  · left; exact ⟨u, w ++ v, rest, hx, by rw [hy, List.append_assoc], hrd,
      by rw [hlen, hwr], hp⟩
  · right; exact ⟨u, w ++ v, t, d, d', rest, hx, by rw [hy, List.append_assoc], hs,
      hrd, by rw [hlen, hwr]; omega, hp⟩

private theorem huL_same_grow (t : TokL) (u v rest : List (TokL × ℕ)) (d k : ℕ) :
    HalfUpdate specL (u ++ (t, d) :: rest) (v ++ (t, d + k) :: rest)
      (bitL u) (bitL v + k * (specL.word t).length) false := by
  right
  refine ⟨u, v, t, d, d + k, rest, rfl, rfl, Nat.le_refl 1, ?_, ?_, ?_⟩
  · change bitL u = bitL u + (d - (d + k)) * 1 * (specL.word t).length
    rw [show d - (d + k) = 0 by omega]; simp
  · change bitL v + k * (specL.word t).length = bitL v + (d + k - d) * 1 * (specL.word t).length
    rw [show d + k - d = k by omega, Nat.mul_one]
  · simp [show ¬ (d + k < d ∧ 2 ≤ d) by omega]

private theorem huL_same_shrink (t : TokL) (u v rest : List (TokL × ℕ)) (d k : ℕ) :
    HalfUpdate specL (u ++ (t, d + k) :: rest) (v ++ (t, d) :: rest)
      (bitL u + k * (specL.word t).length) (bitL v) (decide (0 < k ∧ 2 ≤ d + k)) := by
  right
  refine ⟨u, v, t, d + k, d, rest, rfl, rfl, Nat.le_refl 1, ?_, ?_, ?_⟩
  · change bitL u + k * (specL.word t).length = bitL u + (d + k - d) * 1 * (specL.word t).length
    rw [show d + k - d = k by omega, Nat.mul_one]
  · change bitL v = bitL v + (d - (d + k)) * 1 * (specL.word t).length
    rw [show d - (d + k) = 0 by omega]; simp
  · by_cases h1 : 0 < k ∧ 2 ≤ d + k
    · simp [h1, show d < d + k by omega]
    · simp [h1, show ¬ (d < d + k ∧ 2 ≤ d + k) by omega]

private theorem huR_same_grow (t : TokR) (u v rest : List (TokR × ℕ)) (d k : ℕ) :
    HalfUpdate specR (u ++ (t, d) :: rest) (v ++ (t, d + k) :: rest)
      (bitR u) (bitR v + k * (specR.word t).length) false := by
  right
  refine ⟨u, v, t, d, d + k, rest, rfl, rfl, Nat.le_refl 1, ?_, ?_, ?_⟩
  · change bitR u = bitR u + (d - (d + k)) * 1 * (specR.word t).length
    rw [show d - (d + k) = 0 by omega]; simp
  · change bitR v + k * (specR.word t).length = bitR v + (d + k - d) * 1 * (specR.word t).length
    rw [show d + k - d = k by omega, Nat.mul_one]
  · simp [show ¬ (d + k < d ∧ 2 ≤ d) by omega]

private theorem huR_same_shrink (t : TokR) (u v rest : List (TokR × ℕ)) (d k : ℕ) :
    HalfUpdate specR (u ++ (t, d + k) :: rest) (v ++ (t, d) :: rest)
      (bitR u + k * (specR.word t).length) (bitR v) (decide (0 < k ∧ 2 ≤ d + k)) := by
  right
  refine ⟨u, v, t, d + k, d, rest, rfl, rfl, Nat.le_refl 1, ?_, ?_, ?_⟩
  · change bitR u + k * (specR.word t).length = bitR u + (d + k - d) * 1 * (specR.word t).length
    rw [show d + k - d = k by omega, Nat.mul_one]
  · change bitR v = bitR v + (d - (d + k)) * 1 * (specR.word t).length
    rw [show d - (d + k) = 0 by omega]; simp
  · by_cases h1 : 0 < k ∧ 2 ≤ d + k
    · simp [h1, show d < d + k by omega]
    · simp [h1, show ¬ (d < d + k ∧ 2 ≤ d + k) by omega]

/-! #### `HalfUpdate` Bounds for Left Smart Constructors -/

private theorem bitL_len_O : (specL.word .O).length = 1 := rfl
private theorem bitL_len_Z1 : (specL.word .Z1).length = 2 := rfl
private theorem bitL_len_WL : (specL.word .WL).length = 5 := rfl
private theorem bitR_len_Z : (specR.word .Z).length = 1 := rfl
private theorem bitR_len_O : (specR.word .O).length = 1 := rfl
private theorem bitR_len_Z1 : (specR.word .Z1).length = 2 := rfl
private theorem bitR_len_WR : (specR.word .WR).length = 5 := rfl
private theorem hu_rew {Tok : Type} {spec : GuardedStackSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd₁ wr₁ rd₂ wr₂ : ℕ} {p : Bool}
    (hr : rd₁ = rd₂) (hw : wr₁ = wr₂)
    (h : HalfUpdate spec xs xs' rd₁ wr₁ p) :
    HalfUpdate spec xs xs' rd₂ wr₂ p := hr ▸ hw ▸ h

private theorem huL_pushWLL (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushWLL k L) 0 (5 * k) false := by
  cases k with
  | zero => exact hu_refl specL L
  | succ k' =>
    cases L with
    | nil =>
      simpa [pushWLL, bitL_cons, bitL_nil, bitL_len_WL, Nat.mul_comm] using hu_pfx specL [] [(.WL, k')] []
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | WL =>
        have h := huL_same_grow .WL [] [] rest d (k' + 1)
        simpa [pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitL_nil, Nat.mul_comm, Nat.add_assoc] using h
      | _ =>
        simpa [pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, Nat.mul_comm] using hu_pfx specL [] [(.WL, k')] ((_, d) :: rest)

private theorem huL_pushZ1L (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushZ1L k L) 0 (2 * k) false := by
  cases k with
  | zero => exact hu_refl specL L
  | succ k' =>
    cases L with
    | nil => simpa [pushZ1L, bitL_cons, bitL_nil, bitL_len_Z1, Nat.mul_comm] using hu_pfx specL [] [(.Z1, k')] []
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z1 =>
        have h := huL_same_grow .Z1 [] [] rest d (k' + 1)
        simpa [pushZ1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitL_nil, Nat.mul_comm, Nat.add_assoc] using h
      | _ =>
        simpa [pushZ1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, Nat.mul_comm] using hu_pfx specL [] [(.Z1, k')] ((_, d) :: rest)

private theorem huL_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL L (push1L k L) rd wr p ∧ rd ≤ 4 ∧ wr ≤ k + 4 := by
  cases k with
  | zero => exact ⟨0, 0, false, hu_refl specL L, by omega, by omega⟩
  | succ k' =>
    cases L with
    | nil => exact ⟨0, k' + 1, false, by simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [] [(.O, k')] [], by omega, by omega⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O =>
        exact ⟨0, k' + 1, false,
          by simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitL_nil, Nat.add_assoc] using huL_same_grow .O [] [] rest d (k' + 1),
          by omega, by omega⟩
      | WL =>
        exact ⟨0, k' + 1, false,
          by simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [] [(.O, k')] ((.WL, d) :: rest),
          by omega, by omega⟩
      | Z1 =>
        cases d with
        | zero =>
          exact ⟨0, k' + 1, false,
            by simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [] [(.O, k')] ((.Z1, 0) :: rest),
            by omega, by omega⟩
        | succ d' =>
          cases d' with
          | zero =>
            have h1 : HalfUpdate specL ((.Z1, 1) :: rest) (pushWLL 1 rest) 4 5 false := by
              simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_u ([(.Z1, 1)]) (huL_pushWLL 1 rest)
            cases k' with
            | zero => exact ⟨4, 5, false, h1, by omega, by omega⟩
            | succ k'' =>
              refine ⟨4, k'' + 6, false, ?_, by omega, by omega⟩
              simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_v ([(.O, k'')] : List (TokL × ℕ)) h1
          | succ j =>
            have h1 : HalfUpdate specL ((.Z1, j + 2) :: rest) ([(.WL, 0)] ++ (.Z1, j) :: rest)
                4 5 (decide (0 < 2 ∧ 2 ≤ j + 2)) := by
              simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitL_nil] using huL_same_shrink .Z1 [] [(.WL, 0)] rest j 2
            cases k' with
            | zero => exact ⟨4, 5, _, h1, by omega, by omega⟩
            | succ k'' =>
              exact ⟨4, (k'' + 1) + 5, _, hu_prepend_v ([(.O, k'')] : List (TokL × ℕ)) h1 |>
                hu_rew rfl (by simp [bitL_cons, bitL_nil, bitL_len_O]), by omega, by omega⟩

private theorem huL_push0L {L : List (TokL × ℕ)} (h : isHeadOneL L) :
    ∃ rd wr p, HalfUpdate specL L (push0L L) rd wr p ∧ rd ≤ 5 ∧ wr ≤ 6 := by
  cases L with
  | nil => cases h
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z1 => cases h
    | O =>
      cases d with
      | zero =>
        exact ⟨1, 2, false, by simpa [push0L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_u ([(.O, 0)]) (huL_pushZ1L 1 rest), by omega, by omega⟩
      | succ d' =>
        exact ⟨1, 2, _, by simpa [push0L, pushZ1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitL_nil] using huL_same_shrink .O [] [(.Z1, 0)] rest d' 1, by omega, by omega⟩
    | WL =>
      cases d with
      | zero =>
        exact ⟨5, 6, false, by simpa [push0L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_u ([(.WL, 0)]) (huL_pushZ1L 3 rest), by omega, by omega⟩
      | succ d' =>
        exact ⟨5, 6, _, by simpa [push0L, pushZ1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitL_nil] using huL_same_shrink .WL [] [(.Z1, 2)] rest d' 1, by omega, by omega⟩

private theorem huL_push10L (k : ℕ) {L : List (TokL × ℕ)} (h : isHeadOneL L) :
    ∃ rd wr p, HalfUpdate specL L (push10L (k + 1) L) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 2 * (k + 1) + 5 := by
  cases L with
  | nil => cases h
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z1 => cases h
    | O =>
      cases d with
      | zero =>
        change ∃ rd wr p, HalfUpdate specL ((.O, 0) :: rest)
          (push1L 1 (pushZ1L (k + 1) rest)) rd wr p ∧ _
        cases k with
        | zero =>
          cases rest with
          | nil =>
            exact ⟨1, 3, false, by simpa [pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, 0)] [(.O, 0), (.Z1, 0)] [], by omega, by omega⟩
          | cons g r2 =>
            rcases g with ⟨gt, gd⟩
            cases gt with
            | Z1 =>
              cases gd with
              | zero =>
                exact ⟨3, 5, false, by simpa [pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_u ([(.O, 0), (.Z1, 0)]) (huL_pushWLL 1 r2), by omega, by omega⟩
              | succ gd' =>
                exact ⟨3, 5, _, by
                  simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_shrink .Z1 [(.O, 0)] [(.WL, 0)] r2 gd' 1,
                  by omega, by omega⟩
            | O =>
              exact ⟨1, 3, false, by simpa [pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, 0)] [(.O, 0), (.Z1, 0)] ((.O, gd) :: r2), by omega, by omega⟩
            | WL =>
              exact ⟨1, 3, false, by simpa [pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, 0)] [(.O, 0), (.Z1, 0)] ((.WL, gd) :: r2), by omega, by omega⟩
        | succ k' =>
          cases k' with
          | zero =>
            cases rest with
            | nil =>
              exact ⟨1, 5, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, 0)] [(.WL, 0)] [], by omega, by omega⟩
            | cons g r2 =>
              rcases g with ⟨gt, gd⟩
              cases gt with
              | Z1 =>
                exact ⟨1, 5, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, 0)] [(.WL, 0)] ((.Z1, gd) :: r2), by omega, by omega⟩
              | WL =>
                exact ⟨1, 5, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_grow .WL [(.O, 0)] [] r2 gd 1, by omega, by omega⟩
              | O =>
                exact ⟨1, 5, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, 0)] [(.WL, 0)] ((.O, gd) :: r2), by omega, by omega⟩
          | succ j =>
            cases rest with
            | nil =>
              exact ⟨1, 5 + (j + 1) * 2, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, 0)] [(.WL, 0), (.Z1, j)] [], by omega, by omega⟩
            | cons g r2 =>
              rcases g with ⟨gt, gd⟩
              cases gt with
              | Z1 =>
                exact ⟨1, 5 + (j + 1) * 2, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, Nat.add_assoc] using huL_same_grow .Z1 [(.O, 0)] [(.WL, 0)] r2 gd (j + 1), by omega, by omega⟩
              | _ =>
                exact ⟨1, 5 + (j + 1) * 2, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, 0)] [(.WL, 0), (.Z1, j)] ((_, gd) :: r2), by omega, by omega⟩
      | succ d' =>
        cases k with
        | zero =>
          exact ⟨1, 3, _, by simpa [push10L, pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_shrink .O [] [(.O, 0), (.Z1, 0)] rest d' 1, by omega, by omega⟩
        | succ k' =>
          cases k' with
          | zero =>
            exact ⟨1, 5, _, by simpa [push10L, pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_shrink .O [] [(.WL, 0)] rest d' 1, by omega, by omega⟩
          | succ j =>
            exact ⟨1, 5 + (j + 1) * 2, _, by simpa [push10L, pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_shrink .O [] [(.WL, 0), (.Z1, j)] rest d' 1, by omega, by omega⟩
    | WL =>
      cases d with
      | zero =>
        change ∃ rd wr p, HalfUpdate specL ((.WL, 0) :: rest)
          (push1L 1 (pushZ1L (k + 3) rest)) rd wr p ∧ _
        cases rest with
        | nil =>
          exact ⟨5, 5 + (k + 1) * 2, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.WL, 0)] [(.WL, 0), (.Z1, k)] [], by omega, by omega⟩
        | cons g r2 =>
          rcases g with ⟨gt, gd⟩
          cases gt with
          | Z1 =>
            exact ⟨5, 5 + (k + 1) * 2, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, Nat.add_assoc] using huL_same_grow .Z1 [(.WL, 0)] [(.WL, 0)] r2 gd (k + 1), by omega, by omega⟩
          | _ =>
            exact ⟨5, 5 + (k + 1) * 2, false, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.WL, 0)] [(.WL, 0), (.Z1, k)] ((_, gd) :: r2), by omega, by omega⟩
      | succ d' =>
        exact ⟨5, 5 + (k + 1) * 2, _, by simpa [push10L, pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_shrink .WL [] [(.WL, 0), (.Z1, k)] rest d' 1, by omega, by omega⟩

/-! #### `HalfUpdate` Bounds for Right Smart Constructors -/

private theorem huR_pushWRR (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushWRR k R) 0 (5 * k) false := by
  cases k with
  | zero => exact hu_refl specR R
  | succ k' =>
    cases R with
    | nil => simpa [pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [] [(.WR, k')] []
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | WR =>
        simpa [pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.mul_comm, Nat.add_assoc] using huR_same_grow .WR [] [] rest d (k' + 1)
      | _ =>
        simpa [pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [] [(.WR, k')] ((_, d) :: rest)

private theorem huR_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (push1R k R) 0 k false := by
  cases k with
  | zero => exact hu_refl specR R
  | succ k' =>
    cases R with
    | nil => simpa [push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.O, k')] []
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O =>
        simpa [push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.add_assoc] using huR_same_grow .O [] [] rest d (k' + 1)
      | _ =>
        simpa [push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.O, k')] ((_, d) :: rest)

private theorem huR_pushZ1R (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushZ1R k R) 0 (2 * k) false := by
  cases k with
  | zero => exact hu_refl specR R
  | succ k' =>
    cases R with
    | nil => simpa [pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [] [(.Z1, k')] []
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z1 =>
        simpa [pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.mul_comm, Nat.add_assoc] using huR_same_grow .Z1 [] [] rest d (k' + 1)
      | _ =>
        simpa [pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [] [(.Z1, k')] ((_, d) :: rest)

private theorem huR_push0R1 (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push0R 1 R) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 5 ∧
      (R = [] → p = false ∧ rd = 0 ∧ wr = 0) := by
  cases R with
  | nil => exact ⟨0, 0, false, hu_refl specR [], by omega, by omega, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z =>
      exact ⟨0, 1, false,
        by simpa [push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.add_assoc] using huR_same_grow .Z [] [] rest d 1,
        by omega, by omega, (fun h => by cases h)⟩
    | WR =>
      exact ⟨0, 1, false,
        by simpa [push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0)] ((.WR, d) :: rest),
        by omega, by omega, (fun h => by cases h)⟩
    | O =>
      cases d with
      | zero =>
        exact ⟨1, 2, false,
          by simpa [push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 0)]) (huR_pushZ1R 1 rest),
          by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        exact ⟨1, 2, _,
          by simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.Z1, 0)] rest d' 1,
          by omega, by omega, (fun h => by cases h)⟩
    | Z1 =>
      cases d with
      | zero =>
        exact ⟨0, 1, false,
          by simpa [push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0)] ((.Z1, 0) :: rest),
          by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        cases d' with
        | zero =>
          exact ⟨4, 5, false,
            by simpa [push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z1, 1)]) (huR_pushWRR 1 rest),
            by omega, by omega, (fun h => by cases h)⟩
        | succ j =>
          exact ⟨4, 5, _,
            by simpa [push0R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z1 [] [(.WR, 0)] rest j 2,
            by omega, by omega, (fun h => by cases h)⟩

private theorem push0R1_push0R1_eq (R : List (TokR × ℕ)) :
    push0R 1 (push0R 1 R) = push0R 2 R :=
  push0R_add 1 1 R

private def isRTopSafe : List (TokR × ℕ) → Prop
  | [] => True
  | (.Z, _) :: _ => True
  | (.WR, _) :: _ => True
  | _ => False

private theorem pushWRR_topSafe (k : ℕ) (R : List (TokR × ℕ)) : isRTopSafe (pushWRR (k + 1) R) := by
  cases R with
  | nil => trivial
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> trivial

private theorem push0R2_topSafe (R : List (TokR × ℕ)) : isRTopSafe (push0R 2 R) := by
  cases R with
  | nil => trivial
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z | WR => trivial
    | Z1 =>
      cases d with
      | zero => trivial
      | succ d' =>
        cases d' with
        | zero =>
          cases rest with
          | nil => trivial
          | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> trivial
        | succ _ => trivial
    | O =>
      cases d with
      | succ _ => trivial
      | zero =>
        change isRTopSafe (push0R 1 (pushZ1R 1 rest))
        cases rest with
        | nil => trivial
        | cons g r2 =>
          rcases g with ⟨gt, gd⟩
          cases gt with
          | Z1 => cases gd with
            | zero => exact pushWRR_topSafe 0 r2
            | succ j => exact pushWRR_topSafe 0 ((.Z1, j) :: r2)
          | _ => trivial

private theorem huR_push0R2 (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push0R 2 R) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 6 ∧
      (R = [] → p = false ∧ rd = 0 ∧ wr = 0) := by
  cases R with
  | nil => exact ⟨0, 0, false, hu_refl specR [], by omega, by omega, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z =>
      exact ⟨0, 2, false,
        by simpa [push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.add_assoc] using huR_same_grow .Z [] [] rest d 2,
        by omega, by omega, (fun h => by cases h)⟩
    | WR =>
      exact ⟨0, 2, false,
        by simpa [push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 1)] ((.WR, d) :: rest),
        by omega, by omega, (fun h => by cases h)⟩
    | Z1 =>
      cases d with
      | zero =>
        exact ⟨0, 2, false,
          by simpa [push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 1)] ((.Z1, 0) :: rest),
          by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        cases d' with
        | zero =>
          change ∃ rd wr p, HalfUpdate specR ((.Z1, 1) :: rest) (push0R 1 (pushWRR 1 rest)) rd wr p ∧ _
          have h1 := hu_prepend_u ([(.Z1, 1)]) (huR_pushWRR 1 rest)
          have hwr : push0R 1 (pushWRR 1 rest) = (.Z, 0) :: pushWRR 1 rest := by
            cases rest with
            | nil => rfl
            | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl
          rw [hwr]
          exact ⟨4, 6, false, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.Z, 0)]) h1,
            by omega, by omega, (fun h => by cases h)⟩
        | succ j =>
          exact ⟨4, 6, _, by
            simpa [push0R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z1 [] [(.Z, 0), (.WR, 0)] rest j 2,
            by omega, by omega, (fun h => by cases h)⟩
    | O =>
      cases d with
      | succ d' =>
        exact ⟨1, 3, _, by
          simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.Z, 0), (.Z1, 0)] rest d' 1,
          by omega, by omega, (fun h => by cases h)⟩
      | zero =>
        change ∃ rd wr p, HalfUpdate specR ((.O, 0) :: rest) (push0R 1 (pushZ1R 1 rest)) rd wr p ∧ _
        cases rest with
        | nil =>
          exact ⟨1, 3, false, by simpa [pushZ1R, push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.Z, 0), (.Z1, 0)] [], by omega, by omega, (fun h => by cases h)⟩
        | cons g r2 =>
          rcases g with ⟨gt, gd⟩
          cases gt with
          | Z1 =>
            cases gd with
            | zero =>
              exact ⟨3, 5, false, by simpa [pushZ1R, push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 0), (.Z1, 0)]) (huR_pushWRR 1 r2),
                by omega, by omega, (fun h => by cases h)⟩
            | succ j =>
              exact ⟨3, 5, _, by
                simpa [pushZ1R, push0R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .Z1 [(.O, 0)] [(.WR, 0)] r2 j 1,
                by omega, by omega, (fun h => by cases h)⟩
          | _ =>
            exact ⟨1, 3, false, by simpa [pushZ1R, push0R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.Z, 0), (.Z1, 0)] ((_, gd) :: r2),
              by omega, by omega, (fun h => by cases h)⟩

/-- Structural `push0R 1 (pushZ1R 1 R) = push001R 1 R`. -/
private theorem huR_push001R_one (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push001R 1 R) rd wr p ∧ rd ≤ 2 ∧ wr ≤ 5 ∧
      isRTopSafe (push001R 1 R) := by
  have heq : push001R 1 R = push0R 1 (push0R 1 (push1R 1 R)) := rfl
  cases R with
  | nil =>
    exact ⟨0, 3, false, by simpa [push001R, push1R, push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0), (.Z1, 0)] [], by omega, by omega, trivial⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z1 =>
      cases d with
      | zero =>
        refine ⟨2, 5, false, ?_, by omega, by omega, pushWRR_topSafe 0 rest⟩
        simpa [push001R, push1R, push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z1, 0)]) (huR_pushWRR 1 rest)
      | succ j =>
        exact ⟨2, 5, _, by
          simpa [push001R, push1R, push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .Z1 [] [(.WR, 0)] rest j 1,
          by omega, by omega, pushWRR_topSafe 0 ((.Z1, j) :: rest)⟩
    | O =>
      exact ⟨0, 3, false, by
        simpa [push001R, push1R, push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0), (.Z1, 0)] ((.O, d) :: rest), by omega, by omega, trivial⟩
    | Z =>
      exact ⟨0, 3, false, by
        simpa [push001R, push1R, push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0), (.Z1, 0)] ((.Z, d) :: rest), by omega, by omega, trivial⟩
    | WR =>
      exact ⟨0, 3, false, by
        simpa [push001R, push1R, push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0), (.Z1, 0)] ((.WR, d) :: rest), by omega, by omega, trivial⟩

private def altZZ1R : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.Z, 0) :: (.Z1, 0) :: altZZ1R k

private theorem bitR_altZZ1R (k : ℕ) : bitR (altZZ1R k) = 3 * k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [altZZ1R, bitR_cons, specR, ih]; omega

private theorem push001R_topSafe {R : List (TokR × ℕ)} (h : isRTopSafe R) :
    push001R 1 R = (.Z, 0) :: (.Z1, 0) :: R := by
  cases R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | rfl | cases h

private theorem push001R_succ_eq (q : ℕ) (R : List (TokR × ℕ)) :
    push001R (q + 1) R = altZZ1R q ++ push001R 1 R := by
  have hs : isRTopSafe (push001R 1 R) := (huR_push001R_one R).choose_spec.choose_spec.choose_spec.2.2.2
  induction q with
  | zero => rfl
  | succ q' ih =>
    change push001R 1 (push001R (q' + 1) R) = (.Z, 0) :: (.Z1, 0) :: (altZZ1R q' ++ push001R 1 R)
    rw [ih]
    cases q' with
    | zero => exact push001R_topSafe hs
    | succ _ => rfl

private theorem huR_push001R (q : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push001R q R) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 * q + 2 ∧ (q = 0 → p = false) := by
  cases q with
  | zero => exact ⟨0, 0, false, hu_refl specR R, by omega, by omega, fun _ => rfl⟩
  | succ q' =>
    rcases huR_push001R_one R with ⟨rd, wr, p, hhu, hrd, hwr, _⟩
    rw [push001R_succ_eq q' R]
    refine ⟨rd, bitR (altZZ1R q') + wr, p, hu_prepend_v (altZZ1R q') hhu, hrd, ?_, (fun h => by cases h)⟩
    rw [bitR_altZZ1R]; omega

private theorem push100R_eq_push0R2 (R : List (TokR × ℕ)) :
    push100R 1 R = (.O, 0) :: push0R 2 R := by
  change push1R 1 (push0R 1 (push0R 1 R)) = (.O, 0) :: push0R 2 R
  rw [push0R1_push0R1_eq]
  have hs := push0R2_topSafe R
  cases h : push0R 2 R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; rw [h] at hs; cases t <;> first | rfl | cases hs

private theorem push100R_succ_eq (q : ℕ) (R : List (TokR × ℕ)) :
    push100R (q + 1) R = (.O, 0) :: (altZZ1R q ++ push0R 2 R) := by
  induction q with
  | zero => simpa [altZZ1R] using push100R_eq_push0R2 R
  | succ q' ih =>
    change push1R 1 (push0R 1 (push0R 1 (push100R (q' + 1) R))) = _
    rw [ih]
    cases q' with
    | zero =>
      have hs := push0R2_topSafe R
      cases h : push0R 2 R with
      | nil => rfl
      | cons f _ => rcases f with ⟨t, _⟩; rw [h] at hs; cases t <;> first | rfl | cases hs
    | succ _ => rfl

private theorem huR_push100R (q : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push100R q R) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 3 * q + 4 ∧ (R = [] → p = false) := by
  cases q with
  | zero => exact ⟨0, 0, false, hu_refl specR R, by omega, by omega, fun _ => rfl⟩
  | succ q' =>
    rcases huR_push0R2 R with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
    rw [push100R_succ_eq q' R]
    refine ⟨rd, bitR ((.O, 0) :: altZZ1R q') + wr, p,
      by simpa [List.cons_append] using hu_prepend_v ((.O, 0) :: altZZ1R q') hhu,
      hrd, ?_, fun he => (hnil he).1⟩
    simp [bitR_cons, bitR_altZZ1R, specR]; omega

private def altZ1ZR : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.Z1, 0) :: (.Z, 0) :: altZ1ZR k

private theorem bitR_altZ1ZR (k : ℕ) : bitR (altZ1ZR k) = 3 * k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [altZ1ZR, bitR_cons, specR, ih]; omega

private theorem push010R_one_eq (R : List (TokR × ℕ)) :
    push010R 1 R = pushZ1R 1 (push0R 1 R) := by
  change push0R 1 (push1R 1 (push0R 1 R)) = pushZ1R 1 (push0R 1 R)
  cases h : push0R 1 R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

private theorem huR_push010R_one (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push010R 1 R) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 7 ∧
      (R = [] → p = false) := by
  rw [push010R_one_eq]
  cases R with
  | nil => exact ⟨0, 2, false, by simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z1, 0)] [], by omega, by omega, fun _ => rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z =>
      exact ⟨0, 3, false, by
        simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.add_assoc] using huR_same_grow .Z [] [(.Z1, 0)] rest d 1, by omega, by omega, (fun h => by cases h)⟩
    | WR =>
      exact ⟨0, 3, false, by
        simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z1, 0), (.Z, 0)] ((.WR, d) :: rest), by omega, by omega, (fun h => by cases h)⟩
    | Z1 =>
      cases d with
      | zero =>
        exact ⟨0, 3, false, by
          simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z1, 0), (.Z, 0)] ((.Z1, 0) :: rest), by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        cases d' with
        | zero =>
          have h1 := hu_prepend_u ([(.Z1, 1)]) (huR_pushWRR 1 rest)
          have hwr : pushZ1R 1 (pushWRR 1 rest) = (.Z1, 0) :: pushWRR 1 rest := by
            cases rest with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl
          simp only [push0R]
          rw [hwr]
          exact ⟨4, 7, false, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.Z1, 0)]) h1,
            by omega, by omega, (fun h => by cases h)⟩
        | succ j =>
          exact ⟨4, 7, _, by
            simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z1 [] [(.Z1, 0), (.WR, 0)] rest j 2,
            by omega, by omega, (fun h => by cases h)⟩
    | O =>
      cases d with
      | zero =>
        have h1 : pushZ1R 1 (pushZ1R 1 rest) = pushZ1R 2 rest := by
          cases rest with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> simp [pushZ1R]
        simp only [push0R]; rw [h1]
        exact ⟨1, 4, false, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 0)]) (huR_pushZ1R 2 rest), by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        exact ⟨1, 4, _, by
          simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.Z1, 1)] rest d' 1,
          by omega, by omega, (fun h => by cases h)⟩

private theorem push010R_two_top (R : List (TokR × ℕ)) :
    ∃ tail, push010R 2 R = (.Z1, 0) :: tail := by
  change ∃ tail, push010R 1 (push010R 1 R) = (.Z1, 0) :: tail
  rw [push010R_one_eq, push010R_one_eq]
  cases h : push0R 1 R with
  | nil => exact ⟨[(.Z, 0), (.Z1, 0)], rfl⟩
  | cons f r =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z1 =>
      cases d with
      | zero => exact ⟨pushWRR 1 r, by
        cases r with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl⟩
      | succ j => exact ⟨pushWRR 1 ((.Z1, j) :: r), rfl⟩
    | Z | O | WR => exact ⟨(.Z, 0) :: (.Z1, 0) :: (_, d) :: r, rfl⟩

private theorem push010R_add2 (q : ℕ) (R : List (TokR × ℕ)) :
    push010R (q + 2) R = altZ1ZR q ++ push010R 2 R := by
  rcases push010R_two_top R with ⟨tail, htail⟩
  induction q with
  | zero => rfl
  | succ q' ih =>
    change push0R 1 (push1R 1 (push0R 1 (push010R (q' + 2) R))) =
      (.Z1, 0) :: (.Z, 0) :: (altZ1ZR q' ++ push010R 2 R)
    rw [ih]
    cases q' with
    | zero => rw [htail]; rfl
    | succ _ => rfl

private theorem huR_push010R_two (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push010R 2 R) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 10 ∧
      (R = [] → p = false) := by
  have heq : push010R 2 R = push010R 1 (push010R 1 R) := rfl
  cases R with
  | nil =>
    exact ⟨0, 5, false, by simpa [push010R, push0R, push1R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z1, 0), (.Z, 0), (.Z1, 0)] [], by omega, by omega, fun _ => rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z =>
      exact ⟨0, 6, false, by
        simpa [push010R, push0R, push1R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.add_assoc] using huR_same_grow .Z [] [(.Z1, 0), (.Z, 0), (.Z1, 0)] rest d 1,
        by omega, by omega, (fun h => by cases h)⟩
    | WR =>
      exact ⟨0, 6, false, by
        simpa [push010R, push0R, push1R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z1, 0), (.Z, 0), (.Z1, 0), (.Z, 0)] ((.WR, d) :: rest),
        by omega, by omega, (fun h => by cases h)⟩
    | Z1 =>
      cases d with
      | zero =>
        exact ⟨0, 6, false, by
          simpa [push010R, push0R, push1R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z1, 0), (.Z, 0), (.Z1, 0), (.Z, 0)] ((.Z1, 0) :: rest),
          by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        cases d' with
        | zero =>
          have hwr : push010R 2 ((.Z1, 1) :: rest) = (.Z1, 0) :: (.Z, 0) :: (.Z1, 0) :: pushWRR 1 rest := by
            simp only [push010R, push0R, push1R, pushZ1R]
            cases rest with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl
          rw [hwr]
          exact ⟨4, 10, false, by
            simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.Z1, 0), (.Z, 0), (.Z1, 0)]) (hu_prepend_u ([(.Z1, 1)]) (huR_pushWRR 1 rest)),
            by omega, by omega, (fun h => by cases h)⟩
        | succ j =>
          exact ⟨4, 10, _, by
            simpa [push010R, push0R, push1R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z1 [] [(.Z1, 0), (.Z, 0), (.Z1, 0), (.WR, 0)] rest j 2,
            by omega, by omega, (fun h => by cases h)⟩
    | O =>
      cases d with
      | zero =>
        cases rest with
        | nil =>
          exact ⟨1, 7, false, by
            simpa [push010R, push0R, push1R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.Z1, 0), (.WR, 0)] [], by omega, by omega, (fun h => by cases h)⟩
        | cons g r2 =>
          rcases g with ⟨gt, gd⟩
          cases gt with
          | Z1 =>
            exact ⟨1, 7, false, by
              simpa [push010R, push0R, push1R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.Z1, 0), (.WR, 0)] ((.Z1, gd) :: r2),
              by omega, by omega, (fun h => by cases h)⟩
          | WR =>
            exact ⟨1, 7, false, by
              simpa [push010R, push0R, push1R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.add_assoc] using huR_same_grow .WR [(.O, 0)] [(.Z1, 0)] r2 gd 1,
              by omega, by omega, (fun h => by cases h)⟩
          | _ =>
            exact ⟨1, 7, false, by
              simpa [push010R, push0R, push1R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.Z1, 0), (.WR, 0)] ((_, gd) :: r2),
              by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        exact ⟨1, 7, _, by
          simpa [push010R, push0R, push1R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.Z1, 0), (.WR, 0)] rest d' 1,
          by omega, by omega, (fun h => by cases h)⟩

private theorem huR_push010R (q : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push010R q R) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 3 * q + 4 ∧ (R = [] → p = false) := by
  cases q with
  | zero => exact ⟨0, 0, false, hu_refl specR R, by omega, by omega, fun _ => rfl⟩
  | succ q' =>
    cases q' with
    | zero => exact huR_push010R_one R
    | succ k =>
      rcases huR_push010R_two R with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
      rw [push010R_add2 k R]
      refine ⟨rd, bitR (altZ1ZR k) + wr, p, hu_prepend_v (altZ1ZR k) hhu, hrd, ?_, hnil⟩
      rw [bitR_altZ1ZR]; omega

/-- Short concrete helpers wrapping `push0R 2 R` and `push0R 1` / `push1R 1` compositions. -/
private theorem pushBitsR_011_eq (R : List (TokR × ℕ)) :
    pushBitsR ([false, true, true]) R = (.Z1, 0) :: push1R 1 R := by
  cases R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

private theorem pushBitsR_100_eq (R : List (TokR × ℕ)) :
    pushBitsR ([true, false, false]) R = (.O, 0) :: push0R 2 R := by
  exact push100R_eq_push0R2 R

private theorem pushBitsR_11100_eq (R : List (TokR × ℕ)) :
    pushBitsR ([true, true, true, false, false]) R = (.O, 2) :: push0R 2 R := by
  have hs := push0R2_topSafe R
  change push1R 1 (push1R 1 (push1R 1 (push0R 1 (push0R 1 R)))) = _
  rw [push0R1_push0R1_eq]
  cases h : push0R 2 R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; rw [h] at hs; cases t <;> first | rfl | cases hs

private theorem pushBitsR_01111_eq (R : List (TokR × ℕ)) :
    pushBitsR ([false, true, true, true, true]) R = (.Z1, 0) :: push1R 3 R := by
  cases R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

private theorem pushBitsR_011101_eq (R : List (TokR × ℕ)) :
    pushBitsR ([false, true, true, true, false, true]) R = (.Z1, 0) :: (.O, 1) :: pushZ1R 1 R := by
  cases R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

private theorem pushBitsR_10001_eq (R : List (TokR × ℕ)) :
    pushBitsR ([true, false, false, false, true]) R = (.O, 0) :: push0R 1 (push001R 1 R) := by
  have he : pushBitsR ([true, false, false, false, true]) R = push1R 1 (push0R 1 (push001R 1 R)) := rfl
  rw [he]
  have hs := (huR_push001R_one R).choose_spec.choose_spec.choose_spec.2.2.2
  cases h : push001R 1 R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, d⟩; rw [h] at hs; cases t <;> first | rfl | cases hs

private theorem pushBitsR_010100_eq (R : List (TokR × ℕ)) :
    pushBitsR ([false, true, false, true, false, false]) R = (.Z1, 1) :: push0R 2 R := by
  have hs := push0R2_topSafe R
  change push0R 1 (push1R 1 (push0R 1 (push1R 1 (push0R 1 (push0R 1 R))))) = _
  rw [push0R1_push0R1_eq]
  cases h : push0R 2 R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; rw [h] at hs; cases t <;> first | rfl | cases hs

private theorem pushBitsR_0010100_eq (R : List (TokR × ℕ)) :
    pushBitsR ([false, false, true, false, true, false, false]) R = pushWRR 1 (push0R 2 R) := by
  change push0R 1 (pushBitsR ([false, true, false, true, false, false]) R) = _
  rw [pushBitsR_010100_eq]; rfl

private def peelOR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d' + 1, rest => (.O, d') :: rest
@[simp] private theorem peelOR_zero (rest : List (TokR × ℕ)) : peelOR 0 rest = rest := rfl
@[simp] private theorem peelOR_succ (d' : ℕ) (rest : List (TokR × ℕ)) :
    peelOR (d' + 1) rest = (.O, d') :: rest := rfl

/-- Specialized `HalfUpdate` for `R = (.O, d) :: rest → push0R 2 ((.O, d - 1) :: rest)`. -/
private theorem huR_peelO_push0R2 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR ((.O, d) :: rest)
      (push0R 2 (peelOR d rest)) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 6 ∧ (d = 0 → rest = [] → p = false) := by
  cases d with
  | zero =>
    rcases huR_push0R2 rest with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
    exact ⟨1 + rd, wr, p, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 0)]) hhu,
      by omega, hwr, fun _ hr => (hnil hr).1⟩
  | succ d' =>
    cases d' with
    | zero =>
      rcases huR_push0R2 ((.O, 0) :: rest) with ⟨rd, wr, p, hhu, hrd, hwr, _⟩
      -- Note `((.O, 1) :: rest)` has head 2 bits `11`; rewrite to avoid shrinking `(.O, 1)` past `0`:
      cases rest with
      | nil =>
        exact ⟨2, 3, false, by simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 1)] [(.Z, 0), (.Z1, 0)] [], by omega, by omega, (fun h => by cases h)⟩
      | cons g r2 =>
        rcases g with ⟨gt, gd⟩
        cases gt with
        | Z1 =>
          cases gd with
          | zero =>
            exact ⟨4, 5, false, by simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 1), (.Z1, 0)]) (huR_pushWRR 1 r2), by omega, by omega, (fun h => by cases h)⟩
          | succ j =>
            exact ⟨4, 5, _, by simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .Z1 [(.O, 1)] [(.WR, 0)] r2 j 1, by omega, by omega, (fun h => by cases h)⟩
        | _ =>
          exact ⟨2, 3, false, by simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 1)] [(.Z, 0), (.Z1, 0)] ((_, gd) :: r2),
            by omega, by omega, (fun h => by cases h)⟩
    | succ j =>
      exact ⟨2, 3, _, by simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.Z, 0), (.Z1, 0)] rest j 2,
        by omega, by omega, (fun h => by cases h)⟩

private theorem huR_peelO_push0010100 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR ((.O, d) :: rest)
      (pushBitsR ([false, false, true, false, true, false, false])
        (peelOR d rest)) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 11 := by
  rw [pushBitsR_0010100_eq]
  cases d with
  | zero =>
    cases rest with
    | nil => exact ⟨1, 5, false, by simpa [push0R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.WR, 0)] [], by omega, by omega⟩
    | cons f r2 =>
      rcases f with ⟨t, d2⟩
      cases t with
      | WR =>
        exact ⟨1, 7, false, by simpa [push0R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.WR, 0), (.Z, 1)] ((.WR, d2) :: r2), by omega, by omega⟩
      | Z =>
        exact ⟨1, 7, false, by simpa [push0R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.add_assoc] using huR_same_grow .Z [(.O, 0)] [(.WR, 0)] r2 d2 2, by omega, by omega⟩
      | Z1 =>
        cases d2 with
        | zero =>
          exact ⟨1, 7, false, by simpa [push0R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.WR, 0), (.Z, 1)] ((.Z1, 0) :: r2), by omega, by omega⟩
        | succ d2' =>
          cases d2' with
          | zero =>
            have hw : push0R 2 ((.Z1, 1) :: r2) = (.Z, 0) :: pushWRR 1 r2 := by
              cases r2 with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl
            simp only [peelOR_zero]; rw [hw]
            have h1 := hu_prepend_u ([(.O, 0), (.Z1, 1)]) (huR_pushWRR 1 r2)
            exact ⟨5, 11, false, by simpa [pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.WR, 0), (.Z, 0)]) h1, by omega, by omega⟩
          | succ j =>
            exact ⟨5, 11, _, by simpa [push0R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .Z1 [(.O, 0)] [(.WR, 0), (.Z, 0), (.WR, 0)] r2 j 2, by omega, by omega⟩
      | O =>
        cases d2 with
        | succ j =>
          exact ⟨2, 8, _, by simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .O [(.O, 0)] [(.WR, 0), (.Z, 0), (.Z1, 0)] r2 j 1, by omega, by omega⟩
        | zero =>
          cases r2 with
          | nil =>
            exact ⟨2, 8, false, by simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0), (.O, 0)] [(.WR, 0), (.Z, 0), (.Z1, 0)] [], by omega, by omega⟩
          | cons g r3 =>
            rcases g with ⟨gt, gd⟩
            cases gt with
            | Z1 =>
              cases gd with
              | zero =>
                have h2 := hu_prepend_u ([(.O, 0), (.O, 0), (.Z1, 0)]) (huR_pushWRR 2 r3)
                have hmerge : pushWRR 1 (pushWRR 1 r3) = pushWRR 2 r3 := by
                  cases r3 with | nil => rfl | cons q _ => rcases q with ⟨qt, qd⟩; cases qt <;> simp [pushWRR]
                exact ⟨4, 10, false, by
                  have : pushWRR 1 (push0R 2 ((.O, 0) :: (.Z1, 0) :: r3)) = pushWRR 2 r3 := by
                    change pushWRR 1 (pushWRR 1 r3) = _; exact hmerge
                  simp only [peelOR_zero]; rw [this]; simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using h2, by omega, by omega⟩
              | succ j =>
                exact ⟨4, 10, _, by
                  simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .Z1 [(.O, 0), (.O, 0)] [(.WR, 1)] r3 j 1, by omega, by omega⟩
            | _ =>
              exact ⟨2, 8, false, by simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0), (.O, 0)] [(.WR, 0), (.Z, 0), (.Z1, 0)] ((_, gd) :: r3),
                by omega, by omega⟩
  | succ d' =>
    cases d' with
    | zero =>
      cases rest with
      | nil =>
        exact ⟨2, 8, false, by simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 1)] [(.WR, 0), (.Z, 0), (.Z1, 0)] [], by omega, by omega⟩
      | cons g r2 =>
        rcases g with ⟨gt, gd⟩
        cases gt with
        | Z1 =>
          cases gd with
          | zero =>
            have hmerge : pushWRR 1 (pushWRR 1 r2) = pushWRR 2 r2 := by
              cases r2 with | nil => rfl | cons q _ => rcases q with ⟨qt, _⟩; cases qt <;> simp [pushWRR]
            exact ⟨4, 10, false, by
              have : pushWRR 1 (push0R 2 ((.O, 0) :: (.Z1, 0) :: r2)) = pushWRR 2 r2 := by
                change pushWRR 1 (pushWRR 1 r2) = _; exact hmerge
              simp only [peelOR_succ]; rw [this]; simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 1), (.Z1, 0)]) (huR_pushWRR 2 r2), by omega, by omega⟩
          | succ j =>
            exact ⟨4, 10, _, by
              simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .Z1 [(.O, 1)] [(.WR, 1)] r2 j 1, by omega, by omega⟩
        | _ =>
          exact ⟨2, 8, false, by simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 1)] [(.WR, 0), (.Z, 0), (.Z1, 0)] ((_, gd) :: r2), by omega, by omega⟩
    | succ j =>
      exact ⟨2, 8, _, by simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.WR, 0), (.Z, 0), (.Z1, 0)] rest j 2, by omega, by omega⟩

/-- Exact `HalfUpdate` for `R → pushBitsR ([false, true, false, true]) R` (`= pushZ1R 2 R`). -/
private theorem pushBitsR_0101_eq (R : List (TokR × ℕ)) :
    pushBitsR ([false, true, false, true]) R = pushZ1R 2 R := by
  cases R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

/-- Exact `HalfUpdate` for `(peelBitR R).2` when `R` is non-`.O` (so `b = false`). -/
private theorem huR_peel0 (R : List (TokR × ℕ)) (hz : isHeadZeroR R) :
    ∃ rd wr p, HalfUpdate specR R (peelBitR R).2 rd wr p ∧ rd ≤ 5 ∧ wr ≤ 4 ∧
      (peelBitR R).1 = false ∧ (R = [] → p = false) := by
  cases R with
  | nil => exact ⟨0, 0, false, hu_refl specR [], by omega, by omega, rfl, fun _ => rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => cases hz
    | Z =>
      cases d with
      | zero => exact ⟨1, 0, false, by simpa [peelBitR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.Z, 0)] [] rest, by omega, by omega, rfl, (fun h => by cases h)⟩
      | succ d' => exact ⟨1, 0, _, by simpa [peelBitR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z [] [] rest d' 1, by omega, by omega, rfl, (fun h => by cases h)⟩
    | Z1 =>
      cases d with
      | zero =>
        exact ⟨2, 1, false, by simpa [peelBitR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z1, 0)]) (huR_push1R 1 rest), by omega, by omega, rfl, (fun h => by cases h)⟩
      | succ d' =>
        exact ⟨2, 1, _, by simpa [peelBitR, push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z1 [] [(.O, 0)] rest d' 1, by omega, by omega, rfl, (fun h => by cases h)⟩
    | WR =>
      cases d with
      | zero =>
        exact ⟨5, 4, false, by simpa [peelBitR, pushBitsR_0101_eq, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.WR, 0)]) (huR_pushZ1R 2 rest), by omega, by omega, rfl, (fun h => by cases h)⟩
      | succ d' =>
        exact ⟨5, 4, _, by simpa [peelBitR, pushBitsR_0101_eq, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .WR [] [(.Z1, 1)] rest d' 1, by omega, by omega, rfl, (fun h => by cases h)⟩

private theorem huR_peel0_push1R (k : ℕ) (R : List (TokR × ℕ)) (hz : isHeadZeroR R) :
    ∃ rd wr p, HalfUpdate specR R (push1R (k + 1) (peelBitR R).2) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ k + 5 := by
  cases R with
  | nil =>
    exact ⟨0, k + 1, false, by simpa [peelBitR, push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.O, k)] [], by omega, by omega⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => cases hz
    | Z =>
      cases d with
      | zero =>
        exact ⟨1, k + 1, false, by simpa [peelBitR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z, 0)]) (huR_push1R (k + 1) rest), by omega, by omega⟩
      | succ d' =>
        exact ⟨1, k + 1, _, by simpa [peelBitR, push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z [] [(.O, k)] rest d' 1, by omega, by omega⟩
    | Z1 =>
      cases d with
      | zero =>
        have hm : push1R (k + 1) (push1R 1 rest) = push1R (k + 2) rest := by
          cases rest with | nil => simp [push1R] | cons g _ => rcases g with ⟨gt, _⟩; cases gt with | O => simp [push1R]; omega | Z => simp [push1R] | Z1 => simp [push1R] | WR => simp [push1R]
        simp only [peelBitR]; rw [hm]
        exact ⟨2, k + 2, false, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z1, 0)]) (huR_push1R (k + 2) rest), by omega, by omega⟩
      | succ d' =>
        exact ⟨2, k + 2, _, by
          simpa [peelBitR, push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.add_assoc] using huR_same_shrink .Z1 [] [(.O, k + 1)] rest d' 1, by omega, by omega⟩
    | WR =>
      cases d with
      | zero =>
        simp only [peelBitR, pushBitsR_0101_eq]
        have hm : push1R (k + 1) (pushZ1R 2 rest) = (.O, k) :: pushZ1R 2 rest := by
          cases rest with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl
        rw [hm]
        exact ⟨5, k + 5, false, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.O, k)]) (hu_prepend_u ([(.WR, 0)]) (huR_pushZ1R 2 rest)), by omega, by omega⟩
      | succ d' =>
        simp only [peelBitR, pushBitsR_0101_eq, pushZ1R, push1R]
        exact ⟨5, k + 5, _, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .WR [] [(.O, k), (.Z1, 1)] rest d' 1, by omega, by omega⟩

private theorem huR_peel0_push01k (k : ℕ) (R : List (TokR × ℕ)) (hz : isHeadZeroR R) :
    ∃ rd wr p, HalfUpdate specR R (push0R 1 (push1R (k + 2) (peelBitR R).2)) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ k + 7 := by
  have heq : ∀ X : List (TokR × ℕ),
      push0R 1 (push1R (k + 2) X) = (.Z1, 0) :: push1R (k + 1) X := by
    intro X; cases X with
    | nil => rfl
    | cons f _ => rcases f with ⟨t, d⟩; (cases t <;> simp [push1R, push0R, pushZ1R]); rfl
  rw [heq]
  rcases huR_peel0_push1R k R hz with ⟨rd, wr, p, hhu, hrd, hwr⟩
  exact ⟨rd, 2 + wr, p, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.Z1, 0)]) hhu,
    hrd, by omega⟩

private def validAfterZHead : List (TokR × ℕ) → Prop
  | (.Z, _) :: _ => False
  | (.O, _) :: _ => False
  | (.Z1, _ + 1) :: _ => False
  | _ => True

private theorem huR_peel2_pushBits (rest : List (TokR × ℕ))
    (hno : validAfterZHead rest) :
    (let (_, r2) := peelBitR rest
     let (b, r3) := peelBitR r2
     if b then ∃ rd wr p, HalfUpdate specR rest (pushBitsR ([true, false, false]) r3) rd wr p ∧ rd ≤ 6 ∧ wr ≤ 7 ∧ (r3 = [] → p = false)
     else ∃ rd wr p, HalfUpdate specR rest (pushBitsR ([false, true, true]) r3) rd wr p ∧ rd ≤ 6 ∧ wr ≤ 7 ∧ (p = true → ∃ j r', rest = (.WR, j + 1) :: r')) := by
  cases rest with
  | nil =>
    exact ⟨0, 3, false, by simpa [peelBitR, pushBitsR_011_eq, push1R, bitR_cons, bitR_nil, bitR_len_Z1, bitR_len_O] using hu_pfx specR [] [(.Z1, 0), (.O, 0)] [], by omega, by omega, fun h => by cases h⟩
  | cons f r =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => cases hno
    | Z => cases hno
    | Z1 =>
      simp only [peelBitR]
      cases d with
      | zero =>
        simp only [push1R]
        cases r with
        | nil =>
          exact ⟨2, 1, false, by simpa [peelBitR, pushBitsR_100_eq, push0R, bitR_cons, bitR_nil, bitR_len_Z1, bitR_len_O] using hu_pfx specR [(.Z1, 0)] [(.O, 0)] [], by omega, by omega, fun _ => rfl⟩
        | cons g r2 =>
          rcases g with ⟨gt, gd⟩
          cases gt with
          | O =>
            simp only [peelBitR, ↓reduceIte, pushBitsR_100_eq]
            rcases huR_push0R2 ((.O, gd) :: r2) with ⟨rd, wr, p, hhu, hrd, hwr, _⟩
            exact ⟨2 + rd, 1 + wr, p, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z1, 0)]) (hu_prepend_v ([(.O, 0)]) hhu), by omega, by omega, fun h => by cases h⟩
          | Z =>
            simp only [peelBitR, ↓reduceIte, pushBitsR_100_eq]
            rcases huR_push0R2 ((.Z, gd) :: r2) with ⟨rd, wr, p, hhu, hrd, hwr, _⟩
            exact ⟨2 + rd, 1 + wr, p, by simpa [bitR_cons, bitR_nil, bitR_len_Z1, bitR_len_O] using hu_prepend_u ([(.Z1, 0)]) (hu_prepend_v ([(.O, 0)]) hhu), by omega, by omega, fun h => by cases h⟩
          | Z1 =>
            simp only [peelBitR, ↓reduceIte, pushBitsR_100_eq]
            rcases huR_push0R2 ((.Z1, gd) :: r2) with ⟨rd, wr, p, hhu, hrd, hwr, _⟩
            exact ⟨2 + rd, 1 + wr, p, by simpa [bitR_cons, bitR_nil, bitR_len_Z1, bitR_len_O] using hu_prepend_u ([(.Z1, 0)]) (hu_prepend_v ([(.O, 0)]) hhu), by omega, by omega, fun h => by cases h⟩
          | WR =>
            simp only [peelBitR, ↓reduceIte, pushBitsR_100_eq]
            rcases huR_push0R2 ((.WR, gd) :: r2) with ⟨rd, wr, p, hhu, hrd, hwr, _⟩
            exact ⟨2 + rd, 1 + wr, p, by simpa [bitR_cons, bitR_nil, bitR_len_Z1, bitR_len_O] using hu_prepend_u ([(.Z1, 0)]) (hu_prepend_v ([(.O, 0)]) hhu), by omega, by omega, fun h => by cases h⟩
      | succ _ => cases hno
    | WR =>
      simp only [peelBitR, pushBitsR_0101_eq]
      cases d with
      | zero =>
        cases r with
        | nil =>
          exact ⟨5, 6, false, by simpa [peelBitR, pushBitsR_0101_eq, pushZ1R, pushBitsR_011_eq, push1R, bitR_cons, bitR_nil, bitR_len_WR, bitR_len_Z1, bitR_len_O] using hu_pfx specR [(.WR, 0)] [(.Z1, 0), (.O, 1), (.Z1, 0)] [], by omega, by omega, fun h => by cases h⟩
        | cons g r2 =>
          rcases g with ⟨gt, gd⟩
          cases gt with
          | Z1 =>
            exact ⟨5, 6, false, by
              simpa [pushZ1R, peelBitR, pushBitsR_011_eq, push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.add_assoc] using huR_same_grow .Z1 [(.WR, 0)] [(.Z1, 0), (.O, 1)] r2 gd 1, by omega, by omega, fun h => by cases h⟩
          | _ =>
            exact ⟨5, 6, false, by
              simpa [pushZ1R, peelBitR, pushBitsR_011_eq, push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.WR, 0)] [(.Z1, 0), (.O, 1), (.Z1, 0)] ((_, gd) :: r2), by omega, by omega, fun h => by cases h⟩
      | succ j =>
        exact ⟨5, 6, _, by
          simpa [pushZ1R, peelBitR, pushBitsR_011_eq, push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .WR [] [(.Z1, 0), (.O, 1), (.Z1, 0)] r j 1, by omega, by omega, fun _ => ⟨j, r, rfl⟩⟩


private theorem push0R1_ne_O (R : List (TokR × ℕ)) :
    match push0R 1 R with | (.O, _) :: _ => False | _ => True := by
  cases R with
  | nil => trivial
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z | WR => trivial
    | O => cases d <;> (cases rest with | nil => trivial | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> trivial)
    | Z1 =>
      cases d with
      | zero => trivial
      | succ d' =>
        cases d' with
        | zero => cases rest with | nil => trivial | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> trivial
        | succ _ => trivial

private theorem push1R1_push0R1_eq (R : List (TokR × ℕ)) :
    push1R 1 (push0R 1 R) = (.O, 0) :: push0R 1 R := by
  have h := push0R1_ne_O R
  cases he : push0R 1 R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; rw [he] at h; cases t <;> first | rfl | cases h

private theorem huR_push0R1_push010R1 (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push0R 1 (push010R 1 R)) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 8 ∧ (R = [] → p = false) := by
  rw [push010R_one_eq]
  cases R with
  | nil =>
    exact ⟨0, 3, false, by simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0), (.Z1, 0)] [], by omega, by omega, fun _ => rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z =>
      exact ⟨0, 4, false, by
        simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil, Nat.add_assoc] using huR_same_grow .Z [] [(.Z, 0), (.Z1, 0)] rest d 1, by omega, by omega, (fun h => by cases h)⟩
    | WR =>
      exact ⟨0, 4, false, by
        simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0), (.Z1, 0), (.Z, 0)] ((.WR, d) :: rest),
        by omega, by omega, (fun h => by cases h)⟩
    | Z1 =>
      cases d with
      | zero =>
        exact ⟨0, 4, false, by
          simpa [push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z, 0), (.Z1, 0), (.Z, 0)] ((.Z1, 0) :: rest),
          by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        cases d' with
        | zero =>
          have hwr : push0R 1 (pushZ1R 1 (pushWRR 1 rest)) = (.Z, 0) :: (.Z1, 0) :: pushWRR 1 rest := by
            cases rest with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl
          simp only [push0R]; rw [hwr]
          exact ⟨4, 8, false, by
            simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.Z, 0), (.Z1, 0)]) (hu_prepend_u ([(.Z1, 1)]) (huR_pushWRR 1 rest)),
            by omega, by omega, (fun h => by cases h)⟩
        | succ j =>
          exact ⟨4, 8, _, by
            simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z1 [] [(.Z, 0), (.Z1, 0), (.WR, 0)] rest j 2,
            by omega, by omega, (fun h => by cases h)⟩
    | O =>
      cases d with
      | zero =>
        cases rest with
        | nil =>
          exact ⟨1, 5, false, by simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.WR, 0)] [], by omega, by omega, (fun h => by cases h)⟩
        | cons g r2 =>
          rcases g with ⟨gt, gd⟩
          cases gt with
          | WR =>
            exact ⟨1, 5, false, by
              simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.add_assoc] using huR_same_grow .WR [(.O, 0)] [] r2 gd 1, by omega, by omega, (fun h => by cases h)⟩
          | Z1 =>
            exact ⟨1, 5, false, by
              simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.WR, 0)] ((.Z1, gd) :: r2), by omega, by omega, (fun h => by cases h)⟩
          | _ =>
            exact ⟨1, 5, false, by
              simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [(.WR, 0)] ((_, gd) :: r2), by omega, by omega, (fun h => by cases h)⟩
      | succ d' =>
        exact ⟨1, 5, _, by
          simpa [push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.WR, 0)] rest d' 1, by omega, by omega, (fun h => by cases h)⟩

private theorem huR_push0R1_push010R (q : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (push0R 1 (push010R q R)) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 3 * q + 5 ∧ (R = [] → p = false) := by
  cases q with
  | zero =>
    rcases huR_push0R1 R with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
    exact ⟨rd, wr, p, hhu, hrd, by omega, fun he => (hnil he).1⟩
  | succ q' =>
    cases q' with
    | zero => exact huR_push0R1_push010R1 R
    | succ k =>
      rcases huR_push010R_two R with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
      rw [push010R_add2 k R]
      have hhd : push0R 1 (altZ1ZR k ++ push010R 2 R) = (.Z, 0) :: (altZ1ZR k ++ push010R 2 R) := by
        cases k with
        | zero => rcases push010R_two_top R with ⟨t, ht⟩; simp [altZ1ZR, ht, push0R]
        | succ _ => rfl
      rw [hhd]
      refine ⟨rd, bitR ((.Z, 0) :: altZ1ZR k) + wr, p,
        by simpa [List.cons_append] using hu_prepend_v ((.Z, 0) :: altZ1ZR k) hhu,
        hrd, ?_, hnil⟩
      simp [bitR_cons, bitR_altZ1ZR, specR]; omega

private theorem push0R1_push100R_succ (q : ℕ) (R : List (TokR × ℕ)) :
    push0R 1 (push100R (q + 1) R) = (.Z1, 0) :: (altZZ1R q ++ push0R 2 R) := by
  rw [push100R_succ_eq q R]
  change pushZ1R 1 (altZZ1R q ++ push0R 2 R) = _
  cases q with
  | zero =>
    have hs := push0R2_topSafe R
    cases h : push0R 2 R with
    | nil => rfl
    | cons f _ => rcases f with ⟨t, _⟩; rw [h] at hs; cases t <;> first | rfl | cases hs
  | succ _ => rfl

private theorem mk_jblu_RR {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {m m' : StackMode} {n rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hm : modeIsRight m = true) (hm' : modeIsRight m' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hgrow : L' = [] ∨ bitL L ≤ bitL L')
    (hpeelL : pL = true → bitL L < bitL L') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', gsEffCushion_zero_L, gsEffCushion_zero_R, gsEffCushion_zero_L, gsEffCushion_zero_R]
  refine ⟨hn, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, ?_, ?_, ?_, (fun h => by cases h)⟩
  · rintro ⟨_, hbad, _⟩; cases hbad
  · intro _; exact ⟨by simpa [bitL] using hgrow, rfl⟩
  · intro hp; left; simpa [bitL] using hpeelL hp

private theorem mk_jblu_LL {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {m m' : StackMode} {n rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm : modeIsRight m = false) (hm' : modeIsRight m' = false)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL false)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hgrow : R' = [] ∨ bitR R ≤ bitR R')
    (hpeelR : pR = true → bitR R < bitR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', gsEffCushion_zero_L, gsEffCushion_zero_R, gsEffCushion_zero_L, gsEffCushion_zero_R]
  refine ⟨hn, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, ?_, ?_, (fun h => by cases h), ?_⟩
  · rintro ⟨⟨hbad, _⟩, _⟩; cases hbad
  · intro _; exact ⟨by simpa [bitR] using hgrow, rfl⟩
  · intro hp; left; simpa [bitR] using hpeelR hp

private theorem mk_jblu_RL {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {m m' : StackMode} {n rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm : modeIsRight m = true) (hm' : modeIsRight m' = false)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hpeelL : pL = true → bitL L < bitL L')
    (htot : pR = true → bitR R < bitR R' ∨ bitL L + bitR R ≤ bitL L' + bitR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', gsEffCushion_zero_L, gsEffCushion_zero_R, gsEffCushion_zero_L, gsEffCushion_zero_R]
  refine ⟨hn, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨hp1, hng⟩, _⟩; exact hng (by simpa [bitL] using hpeelL hp1)
  · intro h; cases h
  · intro hp; left; simpa [bitL] using hpeelL hp
  · intro hp; rcases htot hp with h1 | h2
    · left; simpa [bitR] using h1
    · right; refine ⟨rfl, rfl, ?_⟩; simp only [bitL, bitR, Nat.zero_add] at h2 ⊢; exact h2

private theorem mk_jblu_LR {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {m m' : StackMode} {n rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm : modeIsRight m = false) (hm' : modeIsRight m' = true)
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hpeelR : pR = true → bitR R < bitR R')
    (htot : pL = true → bitL L < bitL L' ∨ bitL L + bitR R ≤ bitL L' + bitR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', gsEffCushion_zero_L, gsEffCushion_zero_R, gsEffCushion_zero_L, gsEffCushion_zero_R]
  refine ⟨hn, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, hp2, hng⟩; exact hng (by simpa [bitR] using hpeelR hp2)
  · intro h; cases h
  · intro hp; rcases htot hp with h1 | h2
    · left; simpa [bitL] using h1
    · right; refine ⟨rfl, rfl, ?_⟩; simp only [bitL, bitR, Nat.zero_add] at h2 ⊢; exact h2
  · intro hp; left; simpa [bitR] using hpeelR hp

@[simp] private theorem specR_word_Z : specR.word .Z = [0] := rfl
@[simp] private theorem specR_word_O : specR.word .O = [1] := rfl
@[simp] private theorem specR_word_Z1 : specR.word .Z1 = [0, 1] := rfl
@[simp] private theorem specR_word_WR : specR.word .WR = [0, 0, 1, 0, 1] := rfl
@[simp] private theorem specL_word_O : specL.word .O = [1] := rfl
@[simp] private theorem specL_word_Z1 : specL.word .Z1 = [0, 1] := rfl
@[simp] private theorem specL_word_WL : specL.word .WL = [1, 0, 1, 0, 1] := rfl
@[simp] private theorem bitL_nil_simp : guardedStackBitLen specL [] = 0 := rfl
@[simp] private theorem bitR_nil_simp : guardedStackBitLen specR [] = 0 := rfl
@[simp] private theorem bitR_singleton_Z (d : ℕ) : guardedStackBitLen specR [(.Z, d)] = d + 1 := by
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
@[simp] private theorem bitR_singleton_O (d : ℕ) : guardedStackBitLen specR [(.O, d)] = d + 1 := by
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
@[simp] private theorem bitR_singleton_Z1 (d : ℕ) : guardedStackBitLen specR [(.Z1, d)] = 2 * (d + 1) := by
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
@[simp] private theorem bitR_singleton_WR (d : ℕ) : guardedStackBitLen specR [(.WR, d)] = 5 * (d + 1) := by
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
@[simp] private theorem bitR_word_len_Z : (specR.word .Z).length = 1 := rfl
@[simp] private theorem bitR_word_len_O : (specR.word .O).length = 1 := rfl
@[simp] private theorem bitR_word_len_Z1 : (specR.word .Z1).length = 2 := rfl
@[simp] private theorem bitR_word_len_WR : (specR.word .WR).length = 5 := rfl
@[simp] private theorem bitL_word_len_O : (specL.word .O).length = 1 := rfl
@[simp] private theorem bitL_word_len_Z1 : (specL.word .Z1).length = 2 := rfl
@[simp] private theorem bitL_word_len_WL : (specL.word .WL).length = 5 := rfl
@[simp] private theorem encR_nil_simp : encGuardedHalf specR [] = default := rfl
@[simp] private theorem encL_nil_simp : encGuardedHalf specL [] = default := rfl
@[simp] private theorem list_pow_0_s (w : List (Fin 2)) : w ^ (0 : ℕ) = [] := rfl
@[simp] private theorem list_pow_1_s (w : List (Fin 2)) : w ^ (1 : ℕ) = w := List.append_nil w
@[simp] private theorem list_pow_2_s (w : List (Fin 2)) : w ^ (2 : ℕ) = w ++ w := by
  rw [list_pow_succ, list_pow_one]
@[simp] private theorem list_pow_3_s (w : List (Fin 2)) : w ^ (3 : ℕ) = w ++ w ++ w := by
  rw [list_pow_succ, list_pow_2_s, List.append_assoc]
@[simp] private theorem list_pow_4_s (w : List (Fin 2)) : w ^ (4 : ℕ) = w ++ w ++ w ++ w := by
  simp [list_pow_succ, List.append_assoc]
@[simp] private theorem list_pow_5_s (w : List (Fin 2)) : w ^ (5 : ℕ) = w ++ w ++ w ++ w ++ w := by
  simp [list_pow_succ, List.append_assoc]
private def noZ1Gt0L : List (TokL × ℕ) → Prop
  | (.Z1, _ + 1) :: _ => False
  | _ => True

/-! #### Complete `finish_enterER` and `finish_enterEL` Helpers -/

private theorem finish_enterER
    {s : GuardedStackState StackMode TokL TokR}
    {L' : List (TokL × ℕ)} {R' : List (TokR × ℕ)} {n0 : ℕ}
    (hm : modeIsRight s.mode = true) (hn0 : 1 ≤ n0)
    (hL' : validL L') (hR' : validR R')
    (hms : (evalStackCfg s) [target_tm]⊢^{n0}
      (encGuardedHalf specL L' {{(0 : Fin 6)}}> encGuardedHalf specR R'))
    {rdL wrL : ℕ} {pL : Bool} (hhuL : HalfUpdate specL s.L L' rdL wrL pL)
    (hblL : bitL s.L < bitL L')
    (uR : List (TokR × ℕ)) (hsR : s.R = uR ++ R')
    (htot : bitL s.L + bitR uR ≤ bitL L')
    (hrd : rdL + bitR uR ≤ n0 + 11) (hwr : wrL ≤ n0 + 11) :
    evalOneSidedValid guardSpec (enterER L' R') = true ∧
    ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight (enterER L' R').mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL (enterER L' R').mode) (enterER L' R').L)
        (gsEffCushionLen specR (modePfxR (enterER L' R').mode) (enterER L' R').R)
        s.L (enterER L' R').L s.R (enterER L' R').R n ∧
      (modeIsRight s.mode = true → modeIsRight (enterER L' R').mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight (enterER L' R').mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg (enterER L' R')) := by
  have hhuR0 : HalfUpdate specR s.R R' (bitR uR) 0 false := by
    rw [hsR]; exact hu_pfx specR uR [] R'
  cases R' with
  | nil =>
    simp only [enterER]
    have hv : evalOneSidedValid guardSpec ⟨.mER, L', []⟩ = true :=
      (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
        (fun _ => trivial), hL', ⟨rfl, rfl⟩⟩
    exact ⟨hv, n0, mk_jblu_RR hm rfl hn0 hhuL hhuR0 (by omega) (by omega)
      (Or.inr (by omega)) (fun _ => hblL),
      (fun _ h => by cases h), (fun h _ => by rw [hm] at h; cases h), hms⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O =>
      cases d with
      | zero =>
        simp only [enterER]
        have hv : evalOneSidedValid guardSpec ⟨.mBL, L', push0R 1 rest⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hL', push0R_valid 1 (validR_tail hR')⟩
        have hstep := rt_E1R (encGuardedHalf specL L') (encGuardedHalf specR rest)
        rw [encR_cons] at hms
        simp only [specR, Nat.one_mul, Nat.zero_add, list_pow_one] at hms
        have hms' : (evalStackCfg s) [target_tm]⊢^{n0 + 1}
            evalStackCfg ⟨.mBL, L', push0R 1 rest⟩ := by
          change (evalStackCfg s) [target_tm]⊢^{n0 + 1}
            (encGuardedHalf specL L' <{{(3 : Fin 6)}} encGuardedHalf specR (push0R 1 rest))
          rw [encR_push0R 1 rest]
          exact ms_add hms hstep.2.1
        have hdir : GSFinalStepDir target_tm (evalStackCfg s) (n0 + 1) Dir.left :=
          gsDir_trans (by decide) hms hstep.2.2
        rcases huR_push0R1 rest with ⟨rd1, wr1, p1, hhu1, hrd1, hwr1, hnil⟩
        have hsR' : s.R = (uR ++ [(.O, 0)]) ++ rest := by rw [hsR, List.append_assoc]; rfl
        have hhuR' : HalfUpdate specR s.R (push0R 1 rest) (bitR uR + 1 + rd1) wr1 p1 := by
          have hb : bitR (uR ++ [(.O, 0)]) = bitR uR + 1 := by
            rw [bitR_append, bitR_cons, bitR_nil, bitR_len_O]
          rw [hsR']
          exact hu_rew (by change bitR (uR ++ [(.O, 0)]) + rd1 = _; rw [hb]) rfl
            (hu_prepend_u (uR ++ [(.O, 0)]) hhu1)
        have hpeelR : p1 = true → bitR s.R < bitR (push0R 1 rest) ∨
            bitL s.L + bitR s.R ≤ bitL L' + bitR (push0R 1 rest) := by
          intro hp
          cases rest with
          | nil => exact absurd (hnil rfl).1 (by rw [hp]; decide)
          | cons g r2 =>
            right
            have hb1 : bitR (push0R 1 (g :: r2)) = bitR (g :: r2) + 1 :=
              bitR_push0R_one (fun h => by cases h)
            have hbs : bitR s.R = bitR uR + 1 + bitR (g :: r2) := by
              rw [hsR, bitR_append, bitR_cons, bitR_len_O]; omega
            omega
        exact ⟨hv, n0 + 1,
          mk_jblu_RL hm rfl (by omega) hhuL hhuR' (by omega) (by omega)
            (fun _ => hblL) hpeelR,
          (fun _ _ => hdir), (fun h _ => by rw [hm] at h; cases h), hms'⟩
      | succ d' =>
        simp only [enterER]
        have hsub : validR ((.O, d') :: rest) := by
          cases rest with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ =>
            rcases validR_cons_head hR' with ⟨hne, _, _, hrt⟩
            exact validR_mk_cons hne (by rintro ⟨h1, _⟩; cases h1)
              (by rintro ⟨h1, _⟩; cases h1) hrt
        have hv : evalOneSidedValid guardSpec ⟨.mBL, L', push0R 1 ((.O, d') :: rest)⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hL', push0R_valid 1 hsub⟩
        have hstep := rt_E1R (encGuardedHalf specL L') (encGuardedHalf specR ((.O, d') :: rest))
        have henc : encGuardedHalf specR ((.O, d' + 1) :: rest) =
            (1 : Fin 2) >> encGuardedHalf specR ((.O, d') :: rest) := by
          rw [encR_cons, encR_cons]; rfl
        rw [henc] at hms
        have hms' : (evalStackCfg s) [target_tm]⊢^{n0 + 1}
            evalStackCfg ⟨.mBL, L', push0R 1 ((.O, d') :: rest)⟩ := by
          change (evalStackCfg s) [target_tm]⊢^{n0 + 1}
            (encGuardedHalf specL L' <{{(3 : Fin 6)}}
              encGuardedHalf specR (push0R 1 ((.O, d') :: rest)))
          rw [encR_push0R 1 ((.O, d') :: rest)]
          exact ms_add hms hstep.2.1
        have hdir : GSFinalStepDir target_tm (evalStackCfg s) (n0 + 1) Dir.left :=
          gsDir_trans (by decide) hms hstep.2.2
        have hbs : bitR s.R = bitR uR + (d' + 2) + bitR rest := by
          rw [hsR, bitR_append, bitR_cons, bitR_len_O]; omega
        have hb1 : bitR (push0R 1 ((.O, d') :: rest)) = (d' + 2) + bitR rest := by
          rw [bitR_push0R_one (fun h => by cases h), bitR_cons, bitR_len_O]; omega
        cases d' with
        | zero =>
          have hhuR' : HalfUpdate specR s.R (pushZ1R 1 rest) (bitR uR + 2) 2 false := by
            have heq : s.R = (uR ++ [(.O, 1)]) ++ rest := by rw [hsR, List.append_assoc]; rfl
            have hb : bitR (uR ++ [(.O, 1)]) = bitR uR + 2 := by
              rw [bitR_append, bitR_cons, bitR_nil, bitR_len_O]
            rw [heq]
            exact hu_rew (by change bitR (uR ++ [(.O, 1)]) + 0 = _; rw [hb]) rfl
              (hu_prepend_u (uR ++ [(.O, 1)]) (huR_pushZ1R 1 rest))
          exact ⟨hv, n0 + 1,
            mk_jblu_RL hm rfl (by omega) hhuL hhuR' (by omega) (by omega)
              (fun _ => hblL) (fun h => by cases h),
            (fun _ _ => hdir), (fun h _ => by rw [hm] at h; cases h), hms'⟩
        | succ j =>
          have hhuR' : HalfUpdate specR s.R (pushZ1R 1 ((.O, j) :: rest))
              (bitR uR + 2) 2 (decide (0 < 2 ∧ 2 ≤ j + 2)) := by
            rw [hsR]
            exact hu_rew (by simp [bitR_len_O]) (by simp [bitR_cons, bitR_nil, bitR_len_Z1])
              (huR_same_shrink .O uR [(.Z1, 0)] rest j 2)
          exact ⟨hv, n0 + 1,
            mk_jblu_RL hm rfl (by omega) hhuL hhuR' (by omega) (by omega)
              (fun _ => hblL) (fun _ => Or.inr (by omega)),
            (fun _ _ => hdir), (fun h _ => by rw [hm] at h; cases h), hms'⟩
    | Z =>
      simp only [enterER]
      have hv : evalOneSidedValid guardSpec ⟨.mER, L', (.Z, d) :: rest⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
          (fun _ => trivial), hL', hR'⟩
      exact ⟨hv, n0, mk_jblu_RR hm rfl hn0 hhuL hhuR0 (by omega) (by omega)
        (Or.inr (by omega)) (fun _ => hblL),
        (fun _ h => by cases h), (fun h _ => by rw [hm] at h; cases h), hms⟩
    | Z1 =>
      simp only [enterER]
      have hv : evalOneSidedValid guardSpec ⟨.mER, L', (.Z1, d) :: rest⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
          (fun _ => trivial), hL', hR'⟩
      exact ⟨hv, n0, mk_jblu_RR hm rfl hn0 hhuL hhuR0 (by omega) (by omega)
        (Or.inr (by omega)) (fun _ => hblL),
        (fun _ h => by cases h), (fun h _ => by rw [hm] at h; cases h), hms⟩
    | WR =>
      simp only [enterER]
      have hv : evalOneSidedValid guardSpec ⟨.mER, L', (.WR, d) :: rest⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
          (fun _ => trivial), hL', hR'⟩
      exact ⟨hv, n0, mk_jblu_RR hm rfl hn0 hhuL hhuR0 (by omega) (by omega)
        (Or.inr (by omega)) (fun _ => hblL),
        (fun _ h => by cases h), (fun h _ => by rw [hm] at h; cases h), hms⟩

private theorem finish_enterEL
    {s : GuardedStackState StackMode TokL TokR}
    {L' : List (TokL × ℕ)} {R' : List (TokR × ℕ)} {n0 : ℕ}
    (hm : modeIsRight s.mode = false) (hn0 : 1 ≤ n0)
    (hL' : validL L') (hR' : validR R')
    (hnoZ1 : noZ1Gt0L L')
    (hms : (evalStackCfg s) [target_tm]⊢^{n0}
      (encGuardedHalf specL L' <{{(0 : Fin 6)}} encGuardedHalf specR R'))
    (uL : List (TokL × ℕ)) (hsL : s.L = uL ++ L')
    {rdR wrR : ℕ} {pR : Bool} (hhuR : HalfUpdate specR s.R R' rdR wrR pR)
    (hgrowR : R' = [] ∨ bitR s.R ≤ bitR R')
    (hpeelR : pR = true → bitR s.R < bitR R')
    (hrd : bitL uL + rdR ≤ n0 + 14) (hwr : wrR ≤ n0 + 14) :
    evalOneSidedValid guardSpec (enterEL L' R') = true ∧
    ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight (enterEL L' R').mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL (enterEL L' R').mode) (enterEL L' R').L)
        (gsEffCushionLen specR (modePfxR (enterEL L' R').mode) (enterEL L' R').R)
        s.L (enterEL L' R').L s.R (enterEL L' R').R n ∧
      (modeIsRight s.mode = true → modeIsRight (enterEL L' R').mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight (enterEL L' R').mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg (enterEL L' R')) := by
  have hhuL0 : HalfUpdate specL s.L L' (bitL uL) 0 false := by
    rw [hsL]; exact hu_pfx specL uL [] L'
  cases L' with
  | nil =>
    simp only [enterEL]
    have hv : evalOneSidedValid guardSpec ⟨.mFR, [(.O, 0)], R'⟩ = true :=
      (evalOneSidedValid_iff _).mpr ⟨fun _ => trivial, (fun h => by cases h),
        (fun h => by cases h), rfl, hR'⟩
    have hstep := rt_E0L default (encGuardedHalf specR R')
    have hms' : (evalStackCfg s) [target_tm]⊢^{n0 + 1} evalStackCfg ⟨.mFR, [(.O, 0)], R'⟩ := by
      change (evalStackCfg s) [target_tm]⊢^{n0} (default <{{(0 : Fin 6)}} encGuardedHalf specR R') at hms
      rw [lb_default_eq] at hms
      change (evalStackCfg s) [target_tm]⊢^{n0 + 1}
        (encGuardedHalf specL [(.O, 0)] {{(1 : Fin 6)}}> encGuardedHalf specR R')
      rw [encL_cons]; simp only [specL, Nat.one_mul, Nat.zero_add, list_pow_one]
      exact ms_add hms hstep.2.1
    have hdir : GSFinalStepDir target_tm (evalStackCfg s) (n0 + 1) Dir.right := by
      change (evalStackCfg s) [target_tm]⊢^{n0} (default <{{(0 : Fin 6)}} encGuardedHalf specR R') at hms
      rw [lb_default_eq] at hms
      exact gsDir_trans (by decide) hms hstep.2.2
    have hhuL' : HalfUpdate specL s.L [(.O, 0)] (bitL uL) 1 false := by
      rw [hsL]
      exact hu_rew rfl (by simp [bitL_cons, bitL_nil, bitL_len_O]) (hu_pfx specL uL [(.O, 0)] [])
    exact ⟨hv, n0 + 1,
      mk_jblu_LR hm rfl (by omega) hhuL' hhuR (by omega) (by omega) hpeelR (fun h => by cases h),
      (fun h _ => by rw [hm] at h; cases h), (fun _ _ => hdir), hms'⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z1 =>
      cases d with
      | succ _ => cases hnoZ1
      | zero =>
        simp only [enterEL]
        have htail : validL rest := validL_tail hL'
        have hv : evalOneSidedValid guardSpec ⟨.mFR, push1L 2 rest, R'⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨fun _ => push1L_headOne 1 rest, (fun h => by cases h),
            (fun h => by cases h), push1L_valid 2 htail, hR'⟩
        have hstep := rt_E0L ((1 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R')
        have henc : encGuardedHalf specL ((.Z1, 0) :: rest) =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest := by
          rw [encL_cons]; simp [specL, list_pow_one]
        rw [henc] at hms
        have hms' : (evalStackCfg s) [target_tm]⊢^{n0 + 1}
            evalStackCfg ⟨.mFR, push1L 2 rest, R'⟩ := by
          change (evalStackCfg s) [target_tm]⊢^{n0 + 1}
            (encGuardedHalf specL (push1L 2 rest) {{(1 : Fin 6)}}> encGuardedHalf specR R')
          have h2 : encGuardedHalf specL (push1L 2 rest) = (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest := by
            rw [encL_push1L 2 rest]; rfl
          rw [h2]; exact ms_add hms hstep.2.1
        have hdir : GSFinalStepDir target_tm (evalStackCfg s) (n0 + 1) Dir.right :=
          gsDir_trans (by decide) hms hstep.2.2
        have hhuL' : HalfUpdate specL s.L (push1L 2 rest) (bitL uL + 2) 2 false := by
          have hsL' : s.L = (uL ++ [(.Z1, 0)]) ++ rest := by rw [hsL, List.append_assoc]; rfl
          have hbu : bitL (uL ++ [(.Z1, 0)]) = bitL uL + 2 := by
            rw [bitL_append, bitL_cons, bitL_nil, bitL_len_Z1]
          rw [hsL']
          cases rest with
          | nil =>
            exact hu_rew hbu (by simp [bitL_cons, bitL_nil, bitL_len_O])
              (hu_pfx specL (uL ++ [(.Z1, 0)]) [(.O, 1)] [])
          | cons g r2 =>
            rcases g with ⟨gt, gd⟩
            have hne := (validL_cons_head hL').1
            cases gt with
            | Z1 => exact absurd rfl hne
            | O =>
              exact hu_rew hbu (by simp [bitL_nil, bitL_len_O])
                (huL_same_grow .O (uL ++ [(.Z1, 0)]) [] r2 gd 2)
            | WL =>
              exact hu_rew hbu (by simp [bitL_cons, bitL_nil, bitL_len_O])
                (hu_pfx specL (uL ++ [(.Z1, 0)]) [(.O, 1)] ((.WL, gd) :: r2))
        exact ⟨hv, n0 + 1,
          mk_jblu_LR hm rfl (by omega) hhuL' hhuR (by omega) (by omega) hpeelR (fun h => by cases h),
          (fun h _ => by rw [hm] at h; cases h), (fun _ _ => hdir), hms'⟩
    | O =>
      simp only [enterEL]
      have hv : evalOneSidedValid guardSpec ⟨.mEL, (.O, d) :: rest, R'⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h),
          (fun _ => trivial), (fun h => by cases h), hL', hR'⟩
      exact ⟨hv, n0, mk_jblu_LL hm rfl hn0 hhuL0 hhuR (by omega) (by omega)
        hgrowR hpeelR,
        (fun h _ => by rw [hm] at h; cases h), (fun _ h => by cases h), hms⟩
    | WL =>
      simp only [enterEL]
      have hv : evalOneSidedValid guardSpec ⟨.mEL, (.WL, d) :: rest, R'⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h),
          (fun _ => trivial), (fun h => by cases h), hL', hR'⟩
      exact ⟨hv, n0, mk_jblu_LL hm rfl hn0 hhuL0 hhuR (by omega) (by omega)
        hgrowR hpeelR,
        (fun h _ => by rw [hm] at h; cases h), (fun _ h => by cases h), hms⟩

private theorem noZ1_gt0_of_validL {t : TokL} {d : ℕ} {rest : List (TokL × ℕ)}
    (ht : t = .O ∨ t = .Z1) (hv : validL ((t, d) :: rest)) :
    noZ1Gt0L rest := by
  cases rest with
  | nil => trivial
  | cons f _ =>
    rcases f with ⟨t2, d2⟩
    rcases validL_cons_head hv with ⟨hne, hno, _⟩
    cases t2 with
    | O | WL => trivial
    | Z1 =>
      cases d2 with
      | zero => trivial
      | succ d2' =>
        rcases ht with rfl | rfl
        · exact hno ⟨rfl, rfl, by omega⟩
        · exact absurd rfl hne

private theorem validR_after_Z {d : ℕ} {rest : List (TokR × ℕ)} (hv : validR ((.Z, d) :: rest)) :
    validAfterZHead rest := by
  cases rest with
  | nil => trivial
  | cons f _ =>
    rcases f with ⟨t2, d2⟩
    rcases validR_cons_head hv with ⟨hne, hno1, hno2, _⟩
    cases t2 with
    | Z => exact absurd rfl hne
    | O => exact absurd ⟨rfl, rfl⟩ hno1
    | WR => trivial
    | Z1 =>
      cases d2 with
      | zero => trivial
      | succ _ => exact absurd ⟨rfl, rfl, by omega⟩ hno2

private theorem validR_after_Z_isZero {d : ℕ} {rest : List (TokR × ℕ)} (hv : validR ((.Z, d) :: rest)) :
    isHeadZeroR rest := by
  have h := validR_after_Z hv
  cases rest with
  | nil => trivial
  | cons f _ => rcases f with ⟨t2, _⟩; cases t2 with | Z | O => cases h | Z1 | WR => trivial

private theorem peel_zero_enc {rest : List (TokR × ℕ)} (hz : isHeadZeroR rest) :
    encGuardedHalf specR rest = (0 : Fin 2) >> encGuardedHalf specR (peelBitR rest).2 ∧
    (peelBitR rest).1 = false := by
  have hb : (peelBitR rest).1 = false := by
    cases rest with | nil => rfl | cons f _ => rcases f with ⟨t, d⟩; cases t <;> first | (cases d <;> rfl) | cases hz
  refine ⟨?_, hb⟩
  have h := encR_peelBitR rest
  simpa [hb] using h

private theorem eval_pushBitsR_eq (bs : List Bool) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushBitsR bs R) =
      (bs.map fun b => if b then (1 : Fin 2) else 0) +> encGuardedHalf specR R := by
  rw [encR_pushBitsR]
  have hmap : boolsToFin2 bs = bs.map fun b => if b then (1 : Fin 2) else 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> (change _ :: boolsToFin2 bs = _; rw [ih]; rfl)
  rw [hmap]

private theorem sound_mAR
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR)
    (hFR : StackMode.mAR = .mFR → isHeadOneL L)
    (hEL : StackMode.mAR = .mEL → isHeadOneL L)
    (hER : StackMode.mAR = .mER → isHeadZeroR R)
    (hL : validL L) (hR : validR R)
    (hst : stepStack ⟨.mAR, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight StackMode.mAR) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL StackMode.mAR) L)
        (gsEffCushionLen specR (modePfxR StackMode.mAR) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight StackMode.mAR = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAR, L, R⟩) n Dir.left) ∧
      (modeIsRight StackMode.mAR = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAR, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mAR, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases R with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
    have hv : evalOneSidedValid guardSpec ⟨.mBL, L, pushBitsR ([false, true, true]) []⟩ = true :=
      (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), hL, pushBitsR_valid _ ⟨rfl, rfl⟩⟩
    have hrt := rt_A_000 (encGuardedHalf specL L) default
    have hd0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
      rw [← lb_default_eq, ← lb_default_eq, ← lb_default_eq]
    have hms : (encGuardedHalf specL L {{(2 : Fin 6)}}> default) [target_tm]⊢^{5}
        (encGuardedHalf specL L <{{(3 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default)) := by
      have h0 := hrt.2.1; rwa [← hd0] at h0
    have hdir : GSFinalStepDir target_tm (encGuardedHalf specL L {{(2 : Fin 6)}}> default) 5 Dir.left := by
      have h0 := hrt.2.2; rwa [← hd0] at h0
    have hhuR : HalfUpdate specR [] (pushBitsR ([false, true, true]) []) 0 3 false := by
      simpa [pushBitsR_011_eq, push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [] [(.Z1, 0), (.O, 0)] []
    exact ⟨hv, 5, mk_jblu_RL rfl rfl (by omega) (hu_refl specL L) hhuR (by omega) (by omega)
      (fun h => by cases h) (fun h => by cases h),
      fun _ _ => hdir, (fun h => by cases h),
      by simpa [evalStackCfg, encR_pushBitsR, boolsToFin2] using hms⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z =>
      cases d with
      | zero =>
        cases rest with
        | nil => exact absurd rfl (validR_singleton_ne_Z hR)
        | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          rcases validR_cons_head hR with ⟨hne, hno1, hno2, hr2⟩
          cases t2 with
          | Z => exact absurd rfl hne
          | O => exact absurd ⟨rfl, rfl⟩ hno1
          | Z1 =>
            cases d2 with
            | succ _ => exact absurd ⟨rfl, rfl, by omega⟩ hno2
            | zero =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hv : evalOneSidedValid guardSpec ⟨.mCL, L, pushBitsR ([true, false, false]) r2⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), hL, pushBitsR_valid _ (validR_tail hr2)⟩
              have hrt := rt_A_001 (encGuardedHalf specL L) (encGuardedHalf specR r2)
              have hsrc : encGuardedHalf specR ((.Z, 0) :: (.Z1, 0) :: r2) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR r2 := by
                rw [encR_cons, encR_cons]; rfl
              rcases huR_push0R2 r2 with ⟨rd2, wr2, p2, hhu2, hrd2, hwr2, hnil2⟩
              have hhuR : HalfUpdate specR ((.Z, 0) :: (.Z1, 0) :: r2)
                  (pushBitsR ([true, false, false]) r2) (3 + rd2) (1 + wr2) p2 := by
                rw [pushBitsR_100_eq]
                simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z, 0), (.Z1, 0)]) (hu_prepend_v ([(.O, 0)]) hhu2)
              refine ⟨hv, 5, mk_jblu_RL rfl rfl (by omega) (hu_refl specL L) hhuR
                (by omega) (by omega) (fun h => by cases h) ?_,
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
              · intro hp; cases r2 with
                | nil => exact absurd (hnil2 rfl).1 (by rw [hp]; decide)
                | cons g r3 =>
                  right
                  have hne_g : g :: r3 ≠ [] := (fun h => by cases h)
                  have hb : bitR (pushBitsR ([true, false, false]) (g :: r3)) = bitR (g :: r3) + 3 := by
                    rw [pushBitsR_100_eq, bitR_cons, bitR_push0R hne_g, specR]; simp; omega
                  simp only [hb, bitR_cons, bitR_word_len_Z, bitR_word_len_Z1]; omega
          | WR =>
            cases d2 with
            | zero =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hv : evalOneSidedValid guardSpec ⟨.mBL, L, pushBitsR ([false, true, true, true, false, true]) r2⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), hL, pushBitsR_valid _ (validR_tail hr2)⟩
              have hrt := rt_A_000 (encGuardedHalf specL L) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR r2)
              have hsrc : encGuardedHalf specR ((.Z, 0) :: (.WR, 0) :: r2) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR r2 := by
                rw [encR_cons, encR_cons]; rfl
              have hhuR : HalfUpdate specR ((.Z, 0) :: (.WR, 0) :: r2)
                  (pushBitsR ([false, true, true, true, false, true]) r2) 6 6 false := by
                rw [pushBitsR_011101_eq]
                simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z, 0), (.WR, 0)]) (hu_prepend_v ([(.Z1, 0), (.O, 1)]) (huR_pushZ1R 1 r2))
              exact ⟨hv, 5, mk_jblu_RL rfl rfl (by omega) (hu_refl specL L) hhuR
                (by omega) (by omega) (fun h => by cases h) (fun h => by cases h),
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
            | succ d2' =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hsub : validR ((.WR, d2') :: r2) := by
                cases r2 with
                | nil => exact ⟨rfl, rfl⟩
                | cons _ _ =>
                  rcases validR_cons_head hr2 with ⟨hn, _, _, hrt2⟩
                  exact validR_mk_cons hn (by rintro ⟨h1, _⟩; cases h1)
                    (by rintro ⟨h1, _⟩; cases h1) hrt2
              have hv : evalOneSidedValid guardSpec
                  ⟨.mBL, L, pushBitsR ([false, true, true, true, false, true]) ((.WR, d2') :: r2)⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), hL, pushBitsR_valid _ hsub⟩
              have hrt := rt_A_000 (encGuardedHalf specL L) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.WR, d2') :: r2))
              have hsrc : encGuardedHalf specR ((.Z, 0) :: (.WR, d2' + 1) :: r2) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.WR, d2') :: r2) := by
                rw [encR_cons, encR_cons, encR_cons]; simp [specR, list_pow_succ]
              have hhuR : HalfUpdate specR ((.Z, 0) :: (.WR, d2' + 1) :: r2)
                  (pushBitsR ([false, true, true, true, false, true]) ((.WR, d2') :: r2))
                  6 6 (decide (0 < 1 ∧ 2 ≤ d2' + 1)) := by
                rw [pushBitsR_011101_eq]
                simpa [pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .WR [(.Z, 0)] [(.Z1, 0), (.O, 1), (.Z1, 0)] r2 d2' 1
              refine ⟨hv, 5, mk_jblu_RL rfl rfl (by omega) (hu_refl specL L) hhuR
                (by omega) (by omega) (fun h => by cases h) ?_,
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
              · intro _; right
                rw [pushBitsR_011101_eq]
                simp only [bitR_cons, bitR_pushZ1R, bitR_word_len_Z, bitR_word_len_O, bitR_word_len_Z1, bitR_word_len_WR]; omega
      | succ d' =>
        cases d' with
        | zero =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hrest := validR_tail hR
          have hz := validR_after_Z_isZero hR
          have hv : evalOneSidedValid guardSpec ⟨.mBL, L, pushBitsR ([false, true, true]) (peelBitR rest).2⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
              (fun h => by cases h), hL, pushBitsR_valid _ (peelBitR_valid hrest)⟩
          have hp0 := (peel_zero_enc hz).1
          have hsrc : encGuardedHalf specR ((.Z, 1) :: rest) =
              (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (peelBitR rest).2 := by
            rw [encR_cons, hp0]; rfl
          have hrt := rt_A_000 (encGuardedHalf specL L) (encGuardedHalf specR (peelBitR rest).2)
          rcases huR_peel0_push1R 0 rest hz with ⟨rd1, wr1, p1, hhu1, hrd1, hwr1⟩
          have hhuR : HalfUpdate specR ((.Z, 1) :: rest)
              (pushBitsR ([false, true, true]) (peelBitR rest).2) (2 + rd1) (2 + wr1) p1 := by
            rw [pushBitsR_011_eq]
            simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z, 1)]) (hu_prepend_v ([(.Z1, 0)]) hhu1)
          refine ⟨hv, 5, mk_jblu_RL rfl rfl (by omega) (hu_refl specL L) hhuR
            (by omega) (by omega) (fun h => by cases h) ?_,
            (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
            (fun h => by cases h),
            by simpa [evalStackCfg, hsrc, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
          · intro _; right
            rw [pushBitsR_011_eq]
            simp only [bitR_cons, bitR_push1R, bitR_word_len_Z, bitR_word_len_O, bitR_word_len_Z1]
            cases rest with
            | nil => simp [peelBitR, bitR_cons, bitR_nil, specR]
            | cons g r2 =>
              have := bitR_peelBitR (R := g :: r2) (fun h => by cases h)
              simp [bitR_cons, specR] at this ⊢; omega
        | succ d'' =>
          cases d'' with
          | zero =>
            simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
            have hv : evalOneSidedValid guardSpec ⟨.mBL, L, pushBitsR ([false, true, true]) rest⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                (fun h => by cases h), hL, pushBitsR_valid _ (validR_tail hR)⟩
            have hrt := rt_A_000 (encGuardedHalf specL L) (encGuardedHalf specR rest)
            have hsrc : encGuardedHalf specR ((.Z, 2) :: rest) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest := by
              rw [encR_cons]; rfl
            have hhuR : HalfUpdate specR ((.Z, 2) :: rest) (pushBitsR ([false, true, true]) rest) 3 3 false := by
              rw [pushBitsR_011_eq]
              simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z, 2)]) (hu_prepend_v ([(.Z1, 0)]) (huR_push1R 1 rest))
            exact ⟨hv, 5, mk_jblu_RL rfl rfl (by omega) (hu_refl specL L) hhuR
              (by omega) (by omega) (fun h => by cases h) (fun h => by cases h),
              (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
              (fun h => by cases h),
              by simpa [evalStackCfg, hsrc, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
          | succ dk =>
            simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
            have hsub : validR ((.Z, dk) :: rest) := by
              cases rest with
              | nil => exact absurd rfl (validR_singleton_ne_Z hR)
              | cons _ _ =>
                rcases validR_cons_head hR with ⟨hn, h1, h2, hrt⟩
                exact validR_mk_cons hn h1 h2 hrt
            have hv : evalOneSidedValid guardSpec ⟨.mBL, L, pushBitsR ([false, true, true]) ((.Z, dk) :: rest)⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                (fun h => by cases h), hL, pushBitsR_valid _ hsub⟩
            have hrt := rt_A_000 (encGuardedHalf specL L) (encGuardedHalf specR ((.Z, dk) :: rest))
            have hsrc : encGuardedHalf specR ((.Z, dk + 3) :: rest) =
                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.Z, dk) :: rest) := by
              rw [encR_cons, encR_cons]; simp [specR, list_pow_succ]
            have hhuR : HalfUpdate specR ((.Z, dk + 3) :: rest)
                (pushBitsR ([false, true, true]) ((.Z, dk) :: rest))
                3 3 (decide (0 < 3 ∧ 2 ≤ dk + 3)) := by
              rw [pushBitsR_011_eq]
              simpa [push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z [] [(.Z1, 0), (.O, 0)] rest dk 3
            exact ⟨hv, 5, mk_jblu_RL rfl rfl (by omega) (hu_refl specL L) hhuR
              (by omega) (by omega) (fun h => by cases h) (fun _ => Or.inr (by
                rw [pushBitsR_011_eq]; simp [push1R, bitR_cons, specR]; omega)),
              (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
              (fun h => by cases h),
              by simpa [evalStackCfg, hsrc, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
    | O =>
      cases d with
      | zero =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec ⟨.mFR, push1L 1 L, rest⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨fun _ => push1L_headOne 0 L, (fun h => by cases h),
            (fun h => by cases h), push1L_valid 1 hL, validR_tail hR⟩
        have hrt := rt_A1R (encGuardedHalf specL L) (encGuardedHalf specR rest)
        rcases huL_push1L 1 L with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
        have hhuR : HalfUpdate specR ((.O, 0) :: rest) rest 1 0 false :=
          by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.O, 0)] [] rest
        exact ⟨hv, 1, mk_jblu_RR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
          (Or.inr (by rw [bitL_push1L]; omega)) (fun _ => by rw [bitL_push1L]; omega),
          (fun _ h => by cases h), (fun h => by cases h),
          by have h1 : encGuardedHalf specR ((.O, 0) :: rest) = (1 : Fin 2) >> encGuardedHalf specR rest := by rw [encR_cons]; rfl
             simpa [evalStackCfg, h1, encL_push1L] using hrt.2.1⟩
      | succ d' =>
        cases d' with
        | zero =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst
          have hms := ((rt_A1R (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rest)).seq
            (rt_F1R _ _)).2.1
          have hsrc : encGuardedHalf specR ((.O, 1) :: rest) = (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest := by
            rw [encR_cons]; rfl
          have h2L : encGuardedHalf specL (push1L 2 L) = (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
            rw [encL_push1L 2 L]; rfl
          rcases huL_push1L 2 L with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
          exact finish_enterER (s := ⟨.mAR, L, (.O, 1) :: rest⟩) (n0 := 2) rfl (by decide)
            (push1L_valid 2 hL) (validR_tail hR)
            (by simpa [evalStackCfg, hsrc, h2L] using hms)
            hhuL (by dsimp only; rw [bitL_push1L]; omega) [(.O, 1)] rfl
            (by simp [bitL_push1L, bitR_cons])
            (by simp [bitR_cons]; omega) (by omega)
        | succ d'' =>
          have hstep12 := ((rt_A1R (encGuardedHalf specL L) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest)).seq (rt_F1R _ _)).seq (rt_E1R _ _)
          cases d'' with
          | zero =>
            simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
            have hv : evalOneSidedValid guardSpec ⟨.mBL, push1L 2 L, push0R 1 rest⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                (fun h => by cases h), push1L_valid 2 hL, push0R_valid 1 (validR_tail hR)⟩
            have hsrc : encGuardedHalf specR ((.O, 2) :: rest) = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest := by
              rw [encR_cons]; rfl
            have h2L : encGuardedHalf specL (push1L 2 L) = (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
              rw [encL_push1L 2 L]; rfl
            rcases huL_push1L 2 L with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
            rcases huR_push0R1 rest with ⟨rdR, wrR, pR, hhuR1, hrdR, hwrR, hnil⟩
            have hhuR : HalfUpdate specR ((.O, 2) :: rest) (push0R 1 rest) (3 + rdR) wrR pR := by
              simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 2)]) hhuR1
            refine ⟨hv, 3, mk_jblu_RL rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
              (fun _ => by rw [bitL_push1L]; omega) ?_,
              (fun _ _ => by simpa [evalStackCfg, hsrc] using hstep12.2.2),
              (fun h => by cases h),
              by simpa [evalStackCfg, hsrc, h2L, encR_push0R] using hstep12.2.1⟩
            · intro hp; cases rest with
              | nil => exact absurd (hnil rfl).1 (by rw [hp]; decide)
              | cons g r2 =>
                right
                have := bitR_push0R_one (R := g :: r2) (fun h => by cases h)
                simp [bitL_push1L, bitR_cons, specR] at this ⊢; omega
          | succ dk =>
            simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
            have hsub : validR ((.O, dk) :: rest) := by
              cases rest with
              | nil => exact ⟨rfl, rfl⟩
              | cons _ _ =>
                rcases validR_cons_head hR with ⟨hn, _, _, hrt⟩
                exact validR_mk_cons hn (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) hrt
            have hv : evalOneSidedValid guardSpec ⟨.mBL, push1L 2 L, push0R 1 ((.O, dk) :: rest)⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                (fun h => by cases h), push1L_valid 2 hL, push0R_valid 1 hsub⟩
            have hsrc : encGuardedHalf specR ((.O, dk + 3) :: rest) =
                (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.O, dk) :: rest) := by
              rw [encR_cons, encR_cons]; simp [specR, list_pow_succ]
            have h2L : encGuardedHalf specL (push1L 2 L) = (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
              rw [encL_push1L 2 L]; rfl
            rcases huL_push1L 2 L with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
            have hms_t := (((rt_A1R (encGuardedHalf specL L)
              ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.O, dk) :: rest))).seq (rt_F1R _ _)).seq (rt_E1R _ _))
            cases dk with
            | zero =>
              have hhuR : HalfUpdate specR ((.O, 3) :: rest) (pushZ1R 1 rest) 4 2 false := by
                simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 3)]) (huR_pushZ1R 1 rest)
              exact ⟨hv, 3, mk_jblu_RL rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun _ => by rw [bitL_push1L]; omega) (fun h => by cases h),
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hms_t.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, h2L, encR_push0R] using hms_t.2.1⟩
            | succ j =>
              have hhuR : HalfUpdate specR ((.O, j + 4) :: rest)
                  (pushZ1R 1 ((.O, j) :: rest)) 4 2 (decide (0 < 4 ∧ 2 ≤ j + 4)) := by
                simpa [pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.Z1, 0)] rest j 4
              exact ⟨hv, 3, mk_jblu_RL rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun _ => by rw [bitL_push1L]; omega) (fun _ => Or.inr (by
                  rw [bitL_push1L, bitR_push0R_one (fun h => by cases h)]
                  simp [bitR_cons, specR]; omega)),
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hms_t.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, h2L, encR_push0R] using hms_t.2.1⟩
    | Z1 =>
      have hencR : encGuardedHalf specR ((.Z1, d) :: rest) =
          (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specR rest) := by
        rw [encR_cons]; simp [specR, list_pow_succ]
      have h3 := rt_A_01 (encGuardedHalf specL L)
        ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specR rest)
      cases L with
      | nil =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec ⟨.mFR, [(.O, 0)], (.Z1, d) :: rest⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨fun _ => trivial, (fun h => by cases h),
            (fun h => by cases h), rfl, hR⟩
        have he0 := rt_E0L default (encGuardedHalf specR ((.Z1, d) :: rest))
        have hseq : (evalStackCfg ⟨.mAR, [], (.Z1, d) :: rest⟩) [target_tm]⊢^{4}
            evalStackCfg ⟨.mFR, [(.O, 0)], (.Z1, d) :: rest⟩ := by
          have h3' : (default {{(2 : Fin 6)}}> encGuardedHalf specR ((.Z1, d) :: rest))
              [target_tm]⊢^{3} (default <{{(0 : Fin 6)}} encGuardedHalf specR ((.Z1, d) :: rest)) := by
            simpa [hencR, show encGuardedHalf specL [] = default from rfl] using h3.2.1
          have he0' : ((default : ListBlank (Fin 2)) <{{(0 : Fin 6)}} encGuardedHalf specR ((.Z1, d) :: rest)) [target_tm]⊢^{1}
              (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{(1 : Fin 6)}}> encGuardedHalf specR ((.Z1, d) :: rest)) := by
            have h0 := he0.2.1; rwa [← lb_default_eq] at h0
          have h10 : encGuardedHalf specL [(.O, 0)] = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := by
            rw [encL_cons]; rfl
          simpa [evalStackCfg, h10] using ms_add h3' he0'
        have hhuL : HalfUpdate specL [] [(.O, 0)] 0 1 false := hu_pfx specL [] [(.O, 0)] []
        exact ⟨hv, 4, mk_jblu_RR rfl rfl (by decide) hhuL (hu_refl specR _)
          (by omega) (by omega) (Or.inr (by simp [bitL_cons, specR, specL])) (fun h => by cases h),
          (fun _ h => by cases h), (fun h => by cases h), hseq⟩
      | cons fl restL =>
        rcases fl with ⟨tl, dL⟩
        cases tl with
        | O =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hv : evalOneSidedValid guardSpec ⟨.mEL, (.O, dL) :: restL, (.Z1, d) :: rest⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h),
              (fun _ => trivial), (fun h => by cases h), hL, hR⟩
          exact ⟨hv, 3, mk_jblu_RL rfl rfl (by decide) (hu_refl specL _) (hu_refl specR _)
            (by omega) (by omega) (fun h => by cases h) (fun h => by cases h),
            (fun _ _ => by simpa [evalStackCfg, hencR] using h3.2.2),
            (fun h => by cases h),
            by simpa [evalStackCfg, hencR] using h3.2.1⟩
        | WL =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hv : evalOneSidedValid guardSpec ⟨.mEL, (.WL, dL) :: restL, (.Z1, d) :: rest⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h),
              (fun _ => trivial), (fun h => by cases h), hL, hR⟩
          exact ⟨hv, 3, mk_jblu_RL rfl rfl (by decide) (hu_refl specL _) (hu_refl specR _)
            (by omega) (by omega) (fun h => by cases h) (fun h => by cases h),
            (fun _ _ => by simpa [evalStackCfg, hencR] using h3.2.2),
            (fun h => by cases h),
            by simpa [evalStackCfg, hencR] using h3.2.1⟩
        | Z1 =>
          have hpowR : encGuardedHalf specR ((.Z1, d) :: rest) =
              (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR rest := by
            rw [encR_cons]; rfl
          cases dL with
          | zero =>
            simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
            have h1 := push1L_headOne 1 restL
            have hval1 := push1L_valid 2 (validL_tail hL)
            have hv : evalOneSidedValid guardSpec ⟨.mFR, push10L (d + 1) (push1L 2 restL), rest⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨fun _ => push10L_headOne d h1, (fun h => by cases h),
                (fun h => by cases h), push10L_valid (d + 1) hval1, validR_tail hR⟩
            have heL : encGuardedHalf specL ((.Z1, 0) :: restL) =
                (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restL := by rw [encL_cons]; rfl
            have h12 : encGuardedHalf specL (push1L 2 restL) = (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restL := by
              rw [encL_push1L 2 restL]; rfl
            have h4 := ((rt_A_01 ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restL) ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specR rest)).seq (rt_E0L ((1 : Fin 2) >> encGuardedHalf specL restL) ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specR rest)))).2.1
            have hsw := (reach_FR_Z1_rt d ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restL) (encGuardedHalf specR rest)).2.1
            have hms : (evalStackCfg ⟨.mAR, (.Z1, 0) :: restL, (.Z1, d) :: rest⟩)
                [target_tm]⊢^{4 + 2 * (d + 1)}
                evalStackCfg ⟨.mFR, push10L (d + 1) (push1L 2 restL), rest⟩ := by
              have h34 : (evalStackCfg ⟨.mAR, (.Z1, 0) :: restL, (.Z1, d) :: rest⟩)
                  [target_tm]⊢^{4}
                  (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restL) {{(1 : Fin 6)}}>
                    encGuardedHalf specR ((.Z1, d) :: rest)) := by
                simpa [evalStackCfg, hencR, heL] using h4
              rw [hpowR] at h34
              have hfin : encGuardedHalf specL (push10L (d + 1) (push1L 2 restL)) =
                  (([1, 0] : List (Fin 2)) ^ (d + 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restL) := by
                rw [encL_push10L (d + 1) h1, h12]
              simpa [evalStackCfg, hfin] using ms_add h34 hsw
            have hresL : ∃ rdL wrL pL, HalfUpdate specL ((.Z1, 0) :: restL)
                (push10L (d + 1) (push1L 2 restL)) rdL wrL pL ∧ rdL ≤ 4 ∧ wrL ≤ 2 * (d + 1) + 4 := by
              cases restL with
              | nil =>
                have he : push1L 2 ([] : List (TokL × ℕ)) = [(.O, 1)] := rfl
                rw [he]
                refine ⟨2, 2 * (d + 1) + 2, false, ?_, by omega, by omega⟩
                have h0 := hu_pfx specL [(.Z1, 0)] (push10L (d + 1) [(.O, 1)]) []
                rw [List.append_nil, List.append_nil] at h0
                exact hu_rew (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                  (by
                    have hb := bitL_push10L (d + 1) (L := [(.O, 1)]) trivial
                    exact hb.trans (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega)) h0
              | cons g r2 =>
                rcases g with ⟨gt, gd⟩
                have hne := (validL_cons_head hL).1
                cases gt with
                | Z1 => exact absurd rfl hne
                | O =>
                  have : push1L 2 ((.O, gd) :: r2) = (.O, gd + 2) :: r2 := rfl
                  rw [this]
                  refine ⟨2, 2 * (d + 1) + 2, false, ?_, by omega, by omega⟩
                  change HalfUpdate specL ((.Z1, 0) :: (.O, gd) :: r2)
                    (push1L 1 (pushZ1L (d + 1) ((.O, gd + 1) :: r2))) _ _ _
                  have heq : push1L 1 (pushZ1L (d + 1) ((.O, gd + 1) :: r2)) =
                      match d with
                      | 0 => [(.O, 0), (.Z1, 0)] ++ (.O, gd + 1) :: r2
                      | 1 => [(.WL, 0)] ++ (.O, gd + 1) :: r2
                      | j + 2 => [(.WL, 0), (.Z1, j)] ++ (.O, gd + 1) :: r2 := by
                    cases d with | zero => rfl | succ d' => cases d' <;> rfl
                  rw [heq]
                  cases d with
                  | zero => simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_grow .O [(.Z1, 0)] [(.O, 0), (.Z1, 0)] r2 gd 1
                  | succ d' => cases d' with
                    | zero => simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_grow .O [(.Z1, 0)] [(.WL, 0)] r2 gd 1
                    | succ j => exact hu_rew (by simp [bitL_cons, bitL_nil, bitL_len_Z1]) (by simp [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL]; omega) (huL_same_grow .O [(.Z1, 0)] [(.WL, 0), (.Z1, j)] r2 gd 1)
                | WL =>
                  have : push1L 2 ((.WL, gd) :: r2) = (.O, 1) :: (.WL, gd) :: r2 := rfl
                  rw [this]
                  exact ⟨2, 2 * (d + 1) + 2, false, by
                    have heq : push10L (d + 1) ((.O, 1) :: (.WL, gd) :: r2) =
                        match d with
                        | 0 => [(.O, 0), (.Z1, 0), (.O, 0)] ++ (.WL, gd) :: r2
                        | 1 => [(.WL, 0), (.O, 0)] ++ (.WL, gd) :: r2
                        | j + 2 => [(.WL, 0), (.Z1, j), (.O, 0)] ++ (.WL, gd) :: r2 := by
                      cases d with | zero => rfl | succ d' => cases d' <;> rfl
                    rw [heq]
                    cases d with
                    | zero => simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.Z1, 0)] [(.O, 0), (.Z1, 0), (.O, 0)] ((.WL, gd) :: r2)
                    | succ d' => cases d' with
                      | zero => simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.Z1, 0)] [(.WL, 0), (.O, 0)] ((.WL, gd) :: r2)
                      | succ j => exact hu_rew (by simp [bitL_cons, bitL_nil, bitL_len_Z1]) (by simp [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL]; omega) (hu_pfx specL [(.Z1, 0)] [(.WL, 0), (.Z1, j), (.O, 0)] ((.WL, gd) :: r2)),
                    by omega, by omega⟩
            rcases hresL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
            have hhuR : HalfUpdate specR ((.Z1, d) :: rest) rest (2 * (d + 1)) 0 false := by
              simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [(.Z1, d)] [] rest
            have hbl : bitL (push10L (d + 1) (push1L 2 restL)) = bitL ((.Z1, 0) :: restL) + 2 * (d + 1) := by
              rw [bitL_push10L (d + 1) h1, bitL_push1L]; simp [bitL_cons, specL]; omega
            exact ⟨hv, 4 + 2 * (d + 1), mk_jblu_RR rfl rfl (by omega) hhuL hhuR
              (by omega) (by omega) (Or.inr (by omega)) (fun _ => by omega),
              (fun _ h => by cases h), (fun h => by cases h), hms⟩
          | succ dL' =>
            simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
            have hsubL : validL ((.Z1, dL') :: restL) := by
              cases restL with
              | nil => rfl
              | cons _ _ => exact validL_mk_cons (validL_cons_head hL).1 (by rintro ⟨h1, _⟩; cases h1) (validL_tail hL)
            have h1 := push1L_headOne 1 ((.Z1, dL') :: restL)
            have hv : evalOneSidedValid guardSpec
                ⟨.mFR, push10L (d + 1) (push1L 2 ((.Z1, dL') :: restL)), rest⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨fun _ => push10L_headOne d h1, (fun h => by cases h),
                (fun h => by cases h), push10L_valid (d + 1) (push1L_valid 2 hsubL), validR_tail hR⟩
            have heL : encGuardedHalf specL ((.Z1, dL' + 1) :: restL) =
                (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.Z1, dL') :: restL) := by
              rw [encL_cons, encL_cons]; simp [specL, list_pow_succ]
            have h12 : encGuardedHalf specL (push1L 2 ((.Z1, dL') :: restL)) =
                (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.Z1, dL') :: restL) := by
              rw [encL_push1L 2 ((.Z1, dL') :: restL)]; rfl
            have h4 := ((rt_A_01 ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.Z1, dL') :: restL)) ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specR rest)).seq (rt_E0L ((1 : Fin 2) >> encGuardedHalf specL ((.Z1, dL') :: restL)) ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specR rest)))).2.1
            have hsw := (reach_FR_Z1_rt d ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.Z1, dL') :: restL))
              (encGuardedHalf specR rest)).2.1
            have hms : (evalStackCfg ⟨.mAR, (.Z1, dL' + 1) :: restL, (.Z1, d) :: rest⟩)
                [target_tm]⊢^{4 + 2 * (d + 1)}
                evalStackCfg ⟨.mFR, push10L (d + 1) (push1L 2 ((.Z1, dL') :: restL)), rest⟩ := by
              have h34 : (evalStackCfg ⟨.mAR, (.Z1, dL' + 1) :: restL, (.Z1, d) :: rest⟩)
                  [target_tm]⊢^{4}
                  (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.Z1, dL') :: restL)) {{(1 : Fin 6)}}>
                    encGuardedHalf specR ((.Z1, d) :: rest)) := by
                simpa [evalStackCfg, hencR, heL] using h4
              rw [hpowR] at h34
              have hfin : encGuardedHalf specL (push10L (d + 1) (push1L 2 ((.Z1, dL') :: restL))) =
                  (([1, 0] : List (Fin 2)) ^ (d + 1)) +>
                    ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.Z1, dL') :: restL)) := by
                rw [encL_push10L (d + 1) h1, h12]
              simpa [evalStackCfg, hfin] using ms_add h34 hsw
            have hresL : ∃ rdL wrL pL, HalfUpdate specL ((.Z1, dL' + 1) :: restL)
                (push10L (d + 1) (push1L 2 ((.Z1, dL') :: restL))) rdL wrL pL ∧
                rdL ≤ 6 ∧ wrL ≤ 2 * (d + 1) + 6 := by
              cases dL' with
              | zero =>
                have he : push1L 2 ((.Z1, 0) :: restL) = (.O, 1) :: (.Z1, 0) :: restL := rfl
                rw [he]
                exact ⟨4, 2 * (d + 1) + 4, false, by
                  cases d with
                  | zero => exact hu_rew (by simp [bitL_cons, bitL_nil, bitL_len_Z1]) (by simp [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1]) (hu_pfx specL [(.Z1, 1)] [(.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0)] restL)
                  | succ d' => cases d' with
                    | zero => exact hu_rew (by simp [bitL_cons, bitL_nil, bitL_len_Z1]) (by simp [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL]) (hu_pfx specL [(.Z1, 1)] [(.WL, 0), (.O, 0), (.Z1, 0)] restL)
                    | succ j => exact hu_rew (by simp [bitL_cons, bitL_nil, bitL_len_Z1]) (by simp [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL]; omega) (hu_pfx specL [(.Z1, 1)] [(.WL, 0), (.Z1, j), (.O, 0), (.Z1, 0)] restL),
                  by omega, by omega⟩
              | succ j =>
                cases j with
                | zero =>
                  have hpw : push1L 2 ((.Z1, 1) :: restL) = (.O, 0) :: pushWLL 1 restL := rfl
                  rw [hpw]
                  change ∃ rdL wrL pL, HalfUpdate specL ((.Z1, 2) :: restL)
                    (push1L 1 (pushZ1L (d + 1) (pushWLL 1 restL))) rdL wrL pL ∧ _
                  have hm : pushZ1L (d + 1) (pushWLL 1 restL) = (.Z1, d) :: pushWLL 1 restL := by
                    cases restL with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl
                  rw [hm]
                  cases d with
                  | zero =>
                    refine ⟨6, 8, false, ?_, by omega, by omega⟩
                    simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_u ([(.Z1, 2)]) (hu_prepend_v ([(.O, 0), (.Z1, 0)]) (huL_pushWLL 1 restL))
                  | succ d' =>
                    cases d' with
                    | zero =>
                      have h2 : pushWLL 1 (pushWLL 1 restL) = pushWLL 2 restL := by
                        cases restL with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> simp [pushWLL]
                      simp only [push1L]; rw [h2]
                      exact ⟨6, 10, false, by simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_u ([(.Z1, 2)]) (huL_pushWLL 2 restL), by omega, by omega⟩
                    | succ m =>
                      refine ⟨6, 2 * (m + 3) + 6, false, ?_, by omega, by omega⟩
                      have h0 := hu_prepend_u ([(TokL.Z1, 2)]) (hu_prepend_v ([(TokL.WL, 0), (TokL.Z1, m)]) (huL_pushWLL 1 restL))
                      change HalfUpdate specL ((TokL.Z1, 2) :: restL) ((TokL.WL, 0) :: (TokL.Z1, m) :: pushWLL 1 restL) 6 (2 * (m + 3) + 6) false
                      exact hu_rew
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega) h0
                | succ k =>
                  have hpw : push1L 2 ((.Z1, k + 2) :: restL) = (.O, 0) :: (.WL, 0) :: (.Z1, k) :: restL := rfl
                  rw [hpw]
                  cases d with
                  | zero =>
                    exact ⟨6, 8, _, by simpa [push10L, pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitR_nil] using huL_same_shrink .Z1 [] [(.O, 0), (.Z1, 0), (.WL, 0)] restL k 3, by omega, by omega⟩
                  | succ d' => cases d' with
                    | zero =>
                      exact ⟨6, 10, _, by simpa [push10L, pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_shrink .Z1 [] [(.WL, 1)] restL k 3, by omega, by omega⟩
                    | succ m =>
                      exact ⟨6, 2 * (m + 3) + 6, _,
                        hu_rew (by simp [bitL_cons, bitL_nil, bitL_len_Z1])
                          (by simp [bitL_cons, bitL_nil, bitL_len_Z1, bitL_len_WL]; omega)
                          (huL_same_shrink .Z1 [] [(.WL, 0), (.Z1, m), (.WL, 0)] restL k 3),
                        by omega, by omega⟩
            rcases hresL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
            have hhuR : HalfUpdate specR ((.Z1, d) :: rest) rest (2 * (d + 1)) 0 false := by
              simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [(.Z1, d)] [] rest
            have hbl : bitL (push10L (d + 1) (push1L 2 ((.Z1, dL') :: restL))) =
                bitL ((.Z1, dL' + 1) :: restL) + 2 * (d + 1) := by
              rw [bitL_push10L (d + 1) h1, bitL_push1L]; simp [bitL_cons, specL]; omega
            exact ⟨hv, 4 + 2 * (d + 1), mk_jblu_RR rfl rfl (by omega) hhuL hhuR
              (by omega) (by omega) (Or.inr (by omega)) (fun _ => by omega),
              (fun _ h => by cases h), (fun h => by cases h), hms⟩
    | WR =>
      cases d with
      | zero =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec ⟨.mCL, L, pushBitsR ([true, false, false, false, true]) rest⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hL, pushBitsR_valid _ (validR_tail hR)⟩
        have hrt := rt_A_001 (encGuardedHalf specL L) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest)
        have hsrc : encGuardedHalf specR ((.WR, 0) :: rest) = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest := by
          rw [encR_cons]; rfl
        rcases huR_push001R_one rest with ⟨rd1, wr1, p1, hhu1, hrd1, hwr1, hs1⟩
        have hhuR : ∃ rd wr p, HalfUpdate specR ((.WR, 0) :: rest)
            (pushBitsR ([true, false, false, false, true]) rest) rd wr p ∧ rd ≤ 7 ∧ wr ≤ 7 := by
          rw [pushBitsR_10001_eq]
          cases rest with
          | nil =>
            exact ⟨5, 5, false, by simpa [push001R, push1R, push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.WR, 0)] [(.O, 0), (.Z, 1), (.Z1, 0)] [], by omega, by omega⟩
          | cons g r2 =>
            rcases g with ⟨gt, gd⟩
            cases gt with
            | Z1 =>
              cases gd with
              | zero =>
                exact ⟨7, 7, false, by
                  have : push0R 1 (push001R 1 ((.Z1, 0) :: r2)) = (.Z, 0) :: pushWRR 1 r2 := by
                    cases r2 with | nil => rfl | cons q _ => rcases q with ⟨qt, _⟩; cases qt <;> rfl
                  rw [this]
                  simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.WR, 0), (.Z1, 0)]) (hu_prepend_v ([(.O, 0), (.Z, 0)]) (huR_pushWRR 1 r2)),
                  by omega, by omega⟩
              | succ j =>
                exact ⟨7, 7, _, by
                  simpa [push001R, push1R, push0R, pushZ1R, pushWRR, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using huR_same_shrink .Z1 [(.WR, 0)] [(.O, 0), (.Z, 0), (.WR, 0)] r2 j 1,
                  by omega, by omega⟩
            | _ =>
              exact ⟨5, 5, false, by
                simpa [push001R, push1R, push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.WR, 0)] [(.O, 0), (.Z, 1), (.Z1, 0)] ((_, gd) :: r2),
                by omega, by omega⟩
        rcases hhuR with ⟨rdR, wrR, pR, hhu, hrd, hwr⟩
        refine ⟨hv, 5, mk_jblu_RL rfl rfl (by decide) (hu_refl specL L) hhu
          (by omega) (by omega) (fun h => by cases h) ?_,
          (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
          (fun h => by cases h),
          by simpa [evalStackCfg, hsrc, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
        · intro _; right
          have h1 := push1R_ne_nil 0 rest
          have h2 := push0R_one_ne_nil h1
          have h3 := push0R_one_ne_nil h2
          have h4 := push0R_one_ne_nil h3
          change bitL L + bitR ((.WR, 0) :: rest) ≤
            bitL L + bitR (push1R 1 (push0R 1 (push0R 1 (push0R 1 (push1R 1 rest)))))
          rw [bitR_push1R, bitR_push0R_one h3, bitR_push0R_one h2, bitR_push0R_one h1, bitR_push1R,
              bitR_cons, specR]; simp; omega
      | succ d' =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
        have hsub : validR ((.WR, d') :: rest) := by
          cases rest with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ =>
            rcases validR_cons_head hR with ⟨hn, _, _, hrt⟩
            exact validR_mk_cons hn (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) hrt
        have hv : evalOneSidedValid guardSpec
            ⟨.mCL, L, pushBitsR ([true, false, false, false, true]) ((.WR, d') :: rest)⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hL, pushBitsR_valid _ hsub⟩
        have hrt := rt_A_001 (encGuardedHalf specL L) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.WR, d') :: rest))
        have hsrc : encGuardedHalf specR ((.WR, d' + 1) :: rest) =
            (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.WR, d') :: rest) := by
          rw [encR_cons, encR_cons]; simp [specR, list_pow_succ]
        have hhuR : HalfUpdate specR ((.WR, d' + 1) :: rest)
            (pushBitsR ([true, false, false, false, true]) ((.WR, d') :: rest))
            5 5 (decide (0 < 1 ∧ 2 ≤ d' + 1)) := by
          simpa [pushBitsR, pushBitR, push1R, push0R, pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .WR [] [(.O, 0), (.Z, 1), (.Z1, 0)] rest d' 1
        exact ⟨hv, 5, mk_jblu_RL rfl rfl (by decide) (hu_refl specL L) hhuR
          (by omega) (by omega) (fun h => by cases h) (fun _ => Or.inr (by
            simp [pushBitsR, pushBitR, push1R, push0R, pushZ1R, bitR_cons, specR]; omega)),
          (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
          (fun h => by cases h),
          by simpa [evalStackCfg, hsrc, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩


private theorem sound_mER
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR)
    (hFR : StackMode.mER = .mFR → isHeadOneL L)
    (hEL : StackMode.mER = .mEL → isHeadOneL L)
    (hER : StackMode.mER = .mER → isHeadZeroR R)
    (hL : validL L) (hR : validR R)
    (hst : stepStack ⟨.mER, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight StackMode.mER) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL StackMode.mER) L)
        (gsEffCushionLen specR (modePfxR StackMode.mER) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight StackMode.mER = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mER, L, R⟩) n Dir.left) ∧
      (modeIsRight StackMode.mER = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mER, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mER, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hzR := hER rfl
  cases R with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
    have hv : evalOneSidedValid guardSpec ⟨.mFR, push1L 1 L, []⟩ = true :=
      (evalOneSidedValid_iff _).mpr ⟨fun _ => push1L_headOne 0 L, (fun h => by cases h),
        (fun h => by cases h), push1L_valid 1 hL, ⟨rfl, rfl⟩⟩
    have hrt := rt_E0R (encGuardedHalf specL L) default
    rcases huL_push1L 1 L with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
    exact ⟨hv, 1, mk_jblu_RR rfl rfl (by decide) hhuL (hu_refl specR []) (by omega) (by omega)
      (Or.inr (by rw [bitL_push1L]; omega)) (fun _ => by rw [bitL_push1L]; omega),
      (fun _ h => by cases h), (fun h => by cases h),
      by have h0 := hrt.2.1; rw [← lb_default_eq] at h0; simpa [evalStackCfg, encL_push1L, show encGuardedHalf specR [] = default from rfl] using h0⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | O => cases hzR
    | Z =>
      have h01_eq : push0L (push1L 1 L) = pushZ1L 1 L := push0L_push1L_eq hL
      have henc01 : encGuardedHalf specL (push0L (push1L 1 L)) = (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
        rw [h01_eq, encL_pushZ1L 1 L]; rfl
      have hhuL01 : HalfUpdate specL L (push0L (push1L 1 L)) 0 2 false := by
        rw [h01_eq]; exact huL_pushZ1L 1 L
      have hval01 : validL (push0L (push1L 1 L)) := by
        rw [h01_eq]; exact pushZ1L_valid 1 hL
      have hbl01 : bitL (push0L (push1L 1 L)) = bitL L + 2 := by
        rw [h01_eq, bitL_pushZ1L]
      cases d with
      | zero =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec ⟨.mFR, push1L 1 L, rest⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨fun _ => push1L_headOne 0 L, (fun h => by cases h),
            (fun h => by cases h), push1L_valid 1 hL, validR_tail hR⟩
        have hrt := rt_E0R (encGuardedHalf specL L) (encGuardedHalf specR rest)
        rcases huL_push1L 1 L with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
        exact ⟨hv, 1, mk_jblu_RR rfl rfl (by decide) hhuL
          (by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.Z, 0)] [] rest)
          (by omega) (by omega) (Or.inr (by rw [bitL_push1L]; omega))
          (fun _ => by rw [bitL_push1L]; omega),
          (fun _ h => by cases h), (fun h => by cases h),
          by have h1 : encGuardedHalf specR ((.Z, 0) :: rest) = (0 : Fin 2) >> encGuardedHalf specR rest := by rw [encR_cons]; rfl
             simpa [evalStackCfg, h1, encL_push1L] using hrt.2.1⟩
      | succ d' =>
        cases d' with
        | zero =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hv : evalOneSidedValid guardSpec ⟨.mAR, push0L (push1L 1 L), rest⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
              (fun h => by cases h), hval01, validR_tail hR⟩
          have hrt := (rt_E0R (encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR rest)).seq (rt_F0R _ _)
          exact ⟨hv, 2, mk_jblu_RR rfl rfl (by decide) hhuL01
            (by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.Z, 1)] [] rest)
            (by omega) (by omega) (Or.inr (by omega)) (fun h => by cases h),
            (fun _ h => by cases h), (fun h => by cases h),
            (by have h1 : encGuardedHalf specR ((.Z, 1) :: rest) = (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest := by rw [encR_cons]; rfl
                simpa [evalStackCfg, h1, henc01] using hrt.2.1)⟩
        | succ d'' =>
          cases d'' with
          | zero =>
            have hno := validR_after_Z hR
            have hrt_0 := validR_tail hR
            have hz_r := validR_after_Z_isZero hR
            have hp1 := peel_zero_enc hz_r
            have hpeel2 := encR_peelBitR (peelBitR rest).2
            have hhu2 := huR_peel2_pushBits rest hno
            simp only [stepStack] at hst
            cases hb : (peelBitR (peelBitR rest).2).1 with
            | true =>
              simp only [hb, ↓reduceIte, Option.some.injEq] at hst; subst hst; dsimp only
              have hv : evalOneSidedValid guardSpec
                  ⟨.mCL, push0L (push1L 1 L), pushBitsR ([true, false, false]) (peelBitR (peelBitR rest).2).2⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), hval01, pushBitsR_valid _ (peelBitR_valid (peelBitR_valid hrt_0))⟩
              have hrt := rt_E_0001 (encGuardedHalf specL L) (encGuardedHalf specR (peelBitR (peelBitR rest).2).2)
              have hsrc : encGuardedHalf specR ((.Z, 2) :: rest) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (peelBitR (peelBitR rest).2).2 := by
                rw [encR_cons, hp1.1, hpeel2]; simp [hb]
              simp only [hb, ↓reduceIte] at hhu2
              rcases hhu2 with ⟨rd2, wr2, p2, hhu_r, hrd2, hwr2, hnil2⟩
              have hhuR := hu_prepend_u ([(.Z, 2)]) hhu_r
              refine ⟨hv, 7, mk_jblu_RL rfl rfl (by decide) hhuL01 hhuR
                (by simp [bitR_cons]; omega) (by omega) (fun h => by cases h) ?_,
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, henc01, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
              · intro hp; right
                have hne_r : rest ≠ [] := by intro he; rw [he] at hb; cases hb
                have hb1 := bitR_peelBitR hne_r
                cases hr2 : (peelBitR rest).2 with
                | nil => rw [hr2] at hb; cases hb
                | cons g r3 =>
                  have hb2 := bitR_peelBitR (R := g :: r3) (fun h => by cases h)
                  cases hrr : (peelBitR (g :: r3)).2 with
                  | nil => exact absurd (hnil2 (by rw [hr2, hrr])) (by rw [hp]; decide)
                  | cons x xs =>
                    have hne_x : x :: xs ≠ [] := (fun h => by cases h)
                    have hpb : bitR (pushBitsR ([true, false, false]) (x :: xs)) = bitR (x :: xs) + 3 := by
                      rw [pushBitsR_100_eq, bitR_cons, bitR_push0R hne_x, specR]; simp; omega
                    simp [hr2, hrr, hpb, bitR_cons] at hb1 hb2 ⊢; omega
            | false =>
              simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst; subst hst; dsimp only
              have hv : evalOneSidedValid guardSpec
                  ⟨.mBL, push0L (push1L 1 L), pushBitsR ([false, true, true]) (peelBitR (peelBitR rest).2).2⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), hval01, pushBitsR_valid _ (peelBitR_valid (peelBitR_valid hrt_0))⟩
              have hrt := rt_E_0000 (encGuardedHalf specL L) (encGuardedHalf specR (peelBitR (peelBitR rest).2).2)
              have hsrc : encGuardedHalf specR ((.Z, 2) :: rest) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (peelBitR (peelBitR rest).2).2 := by
                rw [encR_cons, hp1.1, hpeel2]; simp [hb]
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hhu2
              rcases hhu2 with ⟨rd2, wr2, p2, hhu_r, hrd2, hwr2, hwr_p⟩
              have hhuR := hu_prepend_u ([(.Z, 2)]) hhu_r
              refine ⟨hv, 7, mk_jblu_RL rfl rfl (by decide) hhuL01 hhuR
                (by simp [bitR_cons]; omega) (by omega) (fun h => by cases h) ?_,
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, henc01, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
              · intro hp; right
                rcases hwr_p hp with ⟨j, r', rfl⟩
                simp only [peelBitR, pushBitsR_0101_eq, pushZ1R, pushBitsR_011_eq, push1R, bitR_cons,
                  bitR_word_len_Z, bitR_word_len_Z1, bitR_word_len_O, bitR_word_len_WR]
                omega
          | succ d3 =>
            cases d3 with
            | zero =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hz_r := validR_after_Z_isZero hR
              have hv : evalOneSidedValid guardSpec
                  ⟨.mBL, push0L (push1L 1 L), pushBitsR ([false, true, true]) (peelBitR rest).2⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), hval01, pushBitsR_valid _ (peelBitR_valid (validR_tail hR))⟩
              have hp0 := (peel_zero_enc hz_r).1
              have hsrc : encGuardedHalf specR ((.Z, 3) :: rest) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (peelBitR rest).2 := by
                rw [encR_cons, hp0]; rfl
              have hrt := rt_E_0000 (encGuardedHalf specL L) (encGuardedHalf specR (peelBitR rest).2)
              rcases huR_peel0_push1R 0 rest hz_r with ⟨rd1, wr1, p1, hhu1, hrd1, hwr1⟩
              have hhuR : HalfUpdate specR ((.Z, 3) :: rest) (pushBitsR ([false, true, true]) (peelBitR rest).2) (4 + rd1) (2 + wr1) p1 := by
                rw [pushBitsR_011_eq]
                simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using
                  hu_prepend_u ([(.Z, 3)]) (hu_prepend_v ([(.Z1, 0)]) hhu1)
              refine ⟨hv, 7, mk_jblu_RL rfl rfl (by decide) hhuL01 hhuR
                (by omega) (by omega)
                (fun h => by cases h) ?_,
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, henc01, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
              · intro _; right
                rw [pushBitsR_011_eq]
                simp only [bitR_cons, bitR_push1R, bitR_word_len_Z, bitR_word_len_O, bitR_word_len_Z1]
                cases rest with
                | nil => simp [peelBitR, bitR_cons, bitR_nil, specR]; omega
                | cons g r2 =>
                  have := bitR_peelBitR (R := g :: r2) (fun h => by cases h)
                  simp [bitR_cons, specR] at this ⊢; omega
            | succ d4 =>
              cases d4 with
              | zero =>
                simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                have hv : evalOneSidedValid guardSpec
                    ⟨.mBL, push0L (push1L 1 L), pushBitsR ([false, true, true]) rest⟩ = true :=
                  (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                    (fun h => by cases h), hval01, pushBitsR_valid _ (validR_tail hR)⟩
                have hrt := rt_E_0000 (encGuardedHalf specL L) (encGuardedHalf specR rest)
                have hhuR : HalfUpdate specR ((.Z, 4) :: rest) (pushBitsR ([false, true, true]) rest) 5 3 false := by
                  rw [pushBitsR_011_eq]
                  simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z, 4)]) (hu_prepend_v ([(.Z1, 0)]) (huR_push1R 1 rest))
                exact ⟨hv, 7, mk_jblu_RL rfl rfl (by decide) hhuL01 hhuR
                  (by omega) (by omega) (fun h => by cases h) (fun h => by cases h),
                  (fun _ _ => by simpa [evalStackCfg, encR_cons, list_pow_succ, list_pow_zero] using hrt.2.2),
                  (fun h => by cases h),
                  by simpa [evalStackCfg, encR_cons, list_pow_succ, list_pow_zero, henc01, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
              | succ dk =>
                simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                have hsub : validR ((.Z, dk) :: rest) := by
                  cases rest with
                  | nil => exact absurd rfl (validR_singleton_ne_Z hR)
                  | cons _ _ => rcases validR_cons_head hR with ⟨hn, h1, h2, hrt⟩; exact validR_mk_cons hn h1 h2 hrt
                have hv : evalOneSidedValid guardSpec
                    ⟨.mBL, push0L (push1L 1 L), pushBitsR ([false, true, true]) ((.Z, dk) :: rest)⟩ = true :=
                  (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                    (fun h => by cases h), hval01, pushBitsR_valid _ hsub⟩
                have hsrc : encGuardedHalf specR ((.Z, dk + 5) :: rest) =
                    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.Z, dk) :: rest) := by
                  rw [encR_cons, encR_cons]; simp [specR, list_pow_succ]
                have hrt := rt_E_0000 (encGuardedHalf specL L) (encGuardedHalf specR ((.Z, dk) :: rest))
                have hhuR : HalfUpdate specR ((.Z, dk + 5) :: rest)
                    (pushBitsR ([false, true, true]) ((.Z, dk) :: rest))
                    5 3 (decide (0 < 5 ∧ 2 ≤ dk + 5)) := by
                  rw [pushBitsR_011_eq]
                  simpa [push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z [] [(.Z1, 0), (.O, 0)] rest dk 5
                exact ⟨hv, 7, mk_jblu_RL rfl rfl (by decide) hhuL01 hhuR
                  (by omega) (by omega) (fun h => by cases h) (fun _ => Or.inr (by
                    rw [pushBitsR_011_eq]; simp [push1R, bitR_cons, specR]; omega)),
                  (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
                  (fun h => by cases h),
                  by simpa [evalStackCfg, hsrc, henc01, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
    | Z1 =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst
      have hms := (reach_ER_Z1_rt d (encGuardedHalf specL L) (encGuardedHalf specR rest)).2.1
      rcases huL_push1L (2 * (d + 1)) L with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
      exact finish_enterER (s := ⟨.mER, L, (.Z1, d) :: rest⟩) (n0 := 2 * (d + 1)) rfl (by omega)
        (push1L_valid _ hL) (validR_tail hR)
        (by simpa [evalStackCfg, encR_cons, encL_push1L] using hms)
        hhuL (by dsimp only; rw [bitL_push1L]; omega) [(.Z1, d)] rfl
        (by dsimp only; simp [bitL_push1L, bitR_cons]; omega)
        (by simp [bitR_cons]; omega) (by omega)
    | WR =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      have hv : evalOneSidedValid guardSpec ⟨.mFR, pushWLL (d + 1) L, rest⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨fun _ => pushWLL_headOne d L, (fun h => by cases h),
          (fun h => by cases h), pushWLL_valid (d + 1) hL, validR_tail hR⟩
      have hms := reach_ER_WR d (encGuardedHalf specL L) (encGuardedHalf specR rest)
      have hhuR : HalfUpdate specR ((.WR, d) :: rest) rest (5 * (d + 1)) 0 false := by
        simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [(.WR, d)] [] rest
      exact ⟨hv, 5 + 9 * d, mk_jblu_RR rfl rfl (by omega) (huL_pushWLL (d + 1) L) hhuR
        (by omega) (by omega) (Or.inr (by rw [bitL_pushWLL]; omega)) (fun h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h),
        by simpa [evalStackCfg, encR_cons, encL_pushWLL] using hms⟩


private theorem sound_mFR
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR)
    (hFR : StackMode.mFR = .mFR → isHeadOneL L)
    (hEL : StackMode.mFR = .mEL → isHeadOneL L)
    (hER : StackMode.mFR = .mER → isHeadZeroR R)
    (hL : validL L) (hR : validR R)
    (hst : stepStack ⟨.mFR, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight StackMode.mFR) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL StackMode.mFR) L)
        (gsEffCushionLen specR (modePfxR StackMode.mFR) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight StackMode.mFR = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFR, L, R⟩) n Dir.left) ∧
      (modeIsRight StackMode.mFR = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFR, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mFR, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hL1 := hFR rfl
  have henc0L : encGuardedHalf specL (push0L L) = (0 : Fin 2) >> encGuardedHalf specL L :=
    encL_push0L (Or.inr hL1)
  have hbl0L : bitL (push0L L) = bitL L + 1 := bitL_push0L hL1
  cases R with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
    have hv : evalOneSidedValid guardSpec ⟨.mAR, push0L L, []⟩ = true :=
      (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), push0L_valid hL, ⟨rfl, rfl⟩⟩
    rcases huL_push0L hL1 with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
    have hrt := rt_F0R (encGuardedHalf specL L) default
    exact ⟨hv, 1, mk_jblu_RR rfl rfl (by decide) hhuL (hu_refl specR [])
      (by omega) (by omega) (Or.inr (by omega)) (fun _ => by omega),
      (fun _ h => by cases h), (fun h => by cases h),
      by have h0 := hrt.2.1; rw [← lb_default_eq] at h0; simpa [evalStackCfg, henc0L] using h0⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z =>
      rcases huL_push0L hL1 with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
      cases d with
      | zero =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec ⟨.mAR, push0L L, rest⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), push0L_valid hL, validR_tail hR⟩
        have hrt := rt_F0R (encGuardedHalf specL L) (encGuardedHalf specR rest)
        exact ⟨hv, 1, mk_jblu_RR rfl rfl (by decide) hhuL
          (by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_pfx specR [(.Z, 0)] [] rest)
          (by omega) (by omega) (Or.inr (by omega)) (fun _ => by omega),
          (fun _ h => by cases h), (fun h => by cases h),
          by simpa [evalStackCfg, encR_cons, henc0L] using hrt.2.1⟩
      | succ d' =>
        cases d' with
        | zero =>
          have hno := validR_after_Z hR
          have hrt_0 := validR_tail hR
          have hz_r := validR_after_Z_isZero hR
          have hp1 := peel_zero_enc hz_r
          have hpeel2 := encR_peelBitR (peelBitR rest).2
          have hhu2 := huR_peel2_pushBits rest hno
          simp only [stepStack] at hst
          cases hb : (peelBitR (peelBitR rest).2).1 with
          | true =>
            simp only [hb, ↓reduceIte, Option.some.injEq] at hst; subst hst; dsimp only
            have hv : evalOneSidedValid guardSpec
                ⟨.mCL, push0L L, pushBitsR ([true, false, false]) (peelBitR (peelBitR rest).2).2⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                (fun h => by cases h), push0L_valid hL, pushBitsR_valid _ (peelBitR_valid (peelBitR_valid hrt_0))⟩
            have hrt := rt_F_001 (encGuardedHalf specL L) (encGuardedHalf specR (peelBitR (peelBitR rest).2).2)
            have hsrc : encGuardedHalf specR ((.Z, 1) :: rest) =
                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (peelBitR (peelBitR rest).2).2 := by
              rw [encR_cons, hp1.1, hpeel2]; simp [hb]
            simp only [hb, ↓reduceIte] at hhu2
            rcases hhu2 with ⟨rd2, wr2, p2, hhu_r, hrd2, hwr2, hnil2⟩
            have hhuR := hu_prepend_u ([(.Z, 1)]) hhu_r
            refine ⟨hv, 6, mk_jblu_RL rfl rfl (by decide) hhuL hhuR
              (by simp [bitR_cons]; omega) (by omega) (fun _ => by omega) ?_,
              (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
              (fun h => by cases h),
              by simpa [evalStackCfg, hsrc, henc0L, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
            · intro hp; right
              have hne_r : rest ≠ [] := by intro he; rw [he] at hb; cases hb
              have hb1 := bitR_peelBitR hne_r
              cases hr2 : (peelBitR rest).2 with
              | nil => rw [hr2] at hb; cases hb
              | cons g r3 =>
                have hb2 := bitR_peelBitR (R := g :: r3) (fun h => by cases h)
                cases hrr : (peelBitR (g :: r3)).2 with
                | nil => exact absurd (hnil2 (by rw [hr2, hrr])) (by rw [hp]; decide)
                | cons x xs =>
                  have hne_x : x :: xs ≠ [] := (fun h => by cases h)
                  have hpb : bitR (pushBitsR ([true, false, false]) (x :: xs)) = bitR (x :: xs) + 3 := by
                    rw [pushBitsR_100_eq, bitR_cons, bitR_push0R hne_x, specR]; simp; omega
                  simp [hr2, hrr, hpb, bitR_cons] at hb1 hb2 ⊢; omega
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst; subst hst; dsimp only
            have hv : evalOneSidedValid guardSpec
                ⟨.mBL, push0L L, pushBitsR ([false, true, true]) (peelBitR (peelBitR rest).2).2⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                (fun h => by cases h), push0L_valid hL, pushBitsR_valid _ (peelBitR_valid (peelBitR_valid hrt_0))⟩
            have hrt := rt_F_000 (encGuardedHalf specL L) (encGuardedHalf specR (peelBitR (peelBitR rest).2).2)
            have hsrc : encGuardedHalf specR ((.Z, 1) :: rest) =
                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (peelBitR (peelBitR rest).2).2 := by
              rw [encR_cons, hp1.1, hpeel2]; simp [hb]
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hhu2
            rcases hhu2 with ⟨rd2, wr2, p2, hhu_r, hrd2, hwr2, hwr_p⟩
            have hhuR := hu_prepend_u ([(.Z, 1)]) hhu_r
            refine ⟨hv, 6, mk_jblu_RL rfl rfl (by decide) hhuL hhuR
              (by simp [bitR_cons]; omega) (by omega) (fun _ => by omega) ?_,
              (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
              (fun h => by cases h),
              by simpa [evalStackCfg, hsrc, henc0L, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
            · intro hp; right
              rcases hwr_p hp with ⟨j, r', rfl⟩
              simp only [peelBitR, pushBitsR_0101_eq, pushZ1R, pushBitsR_011_eq, push1R, bitR_cons,
                bitR_word_len_Z, bitR_word_len_Z1, bitR_word_len_O, bitR_word_len_WR]
              omega
        | succ d'' =>
          cases d'' with
          | zero =>
            simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
            have hz_r := validR_after_Z_isZero hR
            have hv : evalOneSidedValid guardSpec
                ⟨.mBL, push0L L, pushBitsR ([false, true, true]) (peelBitR rest).2⟩ = true :=
              (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                (fun h => by cases h), push0L_valid hL, pushBitsR_valid _ (peelBitR_valid (validR_tail hR))⟩
            have hp0 := (peel_zero_enc hz_r).1
            have hsrc : encGuardedHalf specR ((.Z, 2) :: rest) =
                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (peelBitR rest).2 := by
              rw [encR_cons, hp0]; rfl
            have hrt := rt_F_000 (encGuardedHalf specL L) (encGuardedHalf specR (peelBitR rest).2)
            rcases huR_peel0_push1R 0 rest hz_r with ⟨rd1, wr1, p1, hhu1, hrd1, hwr1⟩
            have hhuR : HalfUpdate specR ((.Z, 2) :: rest) (pushBitsR ([false, true, true]) (peelBitR rest).2) (3 + rd1) (2 + wr1) p1 := by
              rw [pushBitsR_011_eq]
              simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using
                hu_prepend_u ([(.Z, 2)]) (hu_prepend_v ([(.Z1, 0)]) hhu1)
            refine ⟨hv, 6, mk_jblu_RL rfl rfl (by decide) hhuL hhuR
              (by omega) (by omega)
              (fun _ => by omega) ?_,
              (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
              (fun h => by cases h),
              by simpa [evalStackCfg, hsrc, henc0L, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
            · intro _; right
              rw [pushBitsR_011_eq]
              simp only [bitR_cons, bitR_push1R, bitR_word_len_Z, bitR_word_len_O, bitR_word_len_Z1]
              cases rest with
              | nil => simp [peelBitR, bitR_cons, bitR_nil, specR]; omega
              | cons g r2 =>
                have := bitR_peelBitR (R := g :: r2) (fun h => by cases h)
                simp [bitR_cons, specR] at this ⊢; omega
          | succ d3 =>
            cases d3 with
            | zero =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hv : evalOneSidedValid guardSpec ⟨.mBL, push0L L, pushBitsR ([false, true, true]) rest⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), push0L_valid hL, pushBitsR_valid _ (validR_tail hR)⟩
              have hrt := rt_F_000 (encGuardedHalf specL L) (encGuardedHalf specR rest)
              have hhuR : HalfUpdate specR ((.Z, 3) :: rest) (pushBitsR ([false, true, true]) rest) 4 3 false := by
                rw [pushBitsR_011_eq]
                simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.Z, 3)]) (hu_prepend_v ([(.Z1, 0)]) (huR_push1R 1 rest))
              exact ⟨hv, 6, mk_jblu_RL rfl rfl (by decide) hhuL hhuR
                (by omega) (by omega) (fun _ => by omega) (fun h => by cases h),
                (fun _ _ => by simpa [evalStackCfg, encR_cons, list_pow_succ, list_pow_zero] using hrt.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, encR_cons, list_pow_succ, list_pow_zero, henc0L, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
            | succ dk =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hsub : validR ((.Z, dk) :: rest) := by
                cases rest with
                | nil => exact absurd rfl (validR_singleton_ne_Z hR)
                | cons _ _ => rcases validR_cons_head hR with ⟨hn, h1, h2, hrt⟩; exact validR_mk_cons hn h1 h2 hrt
              have hv : evalOneSidedValid guardSpec
                  ⟨.mBL, push0L L, pushBitsR ([false, true, true]) ((.Z, dk) :: rest)⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), push0L_valid hL, pushBitsR_valid _ hsub⟩
              have hsrc : encGuardedHalf specR ((.Z, dk + 4) :: rest) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.Z, dk) :: rest) := by
                rw [encR_cons, encR_cons]; simp [specR, list_pow_succ]
              have hrt := rt_F_000 (encGuardedHalf specL L) (encGuardedHalf specR ((.Z, dk) :: rest))
              have hhuR : HalfUpdate specR ((.Z, dk + 4) :: rest)
                  (pushBitsR ([false, true, true]) ((.Z, dk) :: rest))
                  4 3 (decide (0 < 4 ∧ 2 ≤ dk + 4)) := by
                rw [pushBitsR_011_eq]
                simpa [push1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .Z [] [(.Z1, 0), (.O, 0)] rest dk 4
              exact ⟨hv, 6, mk_jblu_RL rfl rfl (by decide) hhuL hhuR
                (by omega) (by omega) (fun _ => by omega) (fun _ => Or.inr (by
                  rw [pushBitsR_011_eq]; simp [push1R, bitR_cons, specR]; omega)),
                (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
                (fun h => by cases h),
                by simpa [evalStackCfg, hsrc, henc0L, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
    | O =>
      rcases huL_push1L 1 L with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
      cases d with
      | zero =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst
        have hrt := rt_F1R (encGuardedHalf specL L) (encGuardedHalf specR rest)
        exact finish_enterER (s := ⟨.mFR, L, (.O, 0) :: rest⟩) (n0 := 1) rfl (by decide)
          (push1L_valid 1 hL) (validR_tail hR)
          (by simpa [evalStackCfg, encR_cons, encL_push1L] using hrt.2.1)
          hhuL (by dsimp only; rw [bitL_push1L]; omega) [(.O, 0)] rfl
          (by simp [bitL_push1L, bitR_cons])
          (by simp [bitR_cons]; omega) (by omega)
      | succ d' =>
        cases d' with
        | zero =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hv : evalOneSidedValid guardSpec ⟨.mBL, push1L 1 L, push0R 1 rest⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
              (fun h => by cases h), push1L_valid 1 hL, push0R_valid 1 (validR_tail hR)⟩
          have hrt := (rt_F1R (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rest)).seq (rt_E1R _ _)
          rcases huR_push0R1 rest with ⟨rdR, wrR, pR, hhu1, hrdR, hwrR, hnil⟩
          have hhuR := hu_prepend_u ([(.O, 1)]) hhu1
          refine ⟨hv, 2, mk_jblu_RL rfl rfl (by decide) hhuL hhuR
            (by simp [bitR_cons]; omega) (by omega)
            (fun _ => by rw [bitL_push1L]; omega) ?_,
            (fun _ _ => by simpa [evalStackCfg, encR_cons, list_pow_succ, list_pow_zero] using hrt.2.2),
            (fun h => by cases h),
            by simpa [evalStackCfg, encR_cons, encL_push1L, encR_push0R] using hrt.2.1⟩
          · intro hp; cases rest with
            | nil => exact absurd (hnil rfl).1 (by rw [hp]; decide)
            | cons g r2 =>
              right
              have := bitR_push0R_one (R := g :: r2) (fun h => by cases h)
              simp [bitL_push1L, bitR_cons, specR] at this ⊢; omega
        | succ dk =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hsub : validR ((.O, dk) :: rest) := by
            cases rest with
            | nil => exact ⟨rfl, rfl⟩
            | cons _ _ => rcases validR_cons_head hR with ⟨hn, _, _, hrt⟩
                          exact validR_mk_cons hn (by rintro ⟨h1, _⟩; cases h1) (by rintro ⟨h1, _⟩; cases h1) hrt
          have hv : evalOneSidedValid guardSpec ⟨.mBL, push1L 1 L, push0R 1 ((.O, dk) :: rest)⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
              (fun h => by cases h), push1L_valid 1 hL, push0R_valid 1 hsub⟩
          have hsrc : encGuardedHalf specR ((.O, dk + 2) :: rest) =
              (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.O, dk) :: rest) := by
            rw [encR_cons, encR_cons]; simp [specR, list_pow_succ]
          have hrt := (rt_F1R (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR ((.O, dk) :: rest))).seq (rt_E1R _ _)
          cases dk with
          | zero =>
            have hhuR : HalfUpdate specR ((.O, 2) :: rest) (pushZ1R 1 rest) 3 2 false := by
              simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_u ([(.O, 2)]) (huR_pushZ1R 1 rest)
            exact ⟨hv, 2, mk_jblu_RL rfl rfl (by decide) hhuL hhuR (by omega) (by omega)
              (fun _ => by rw [bitL_push1L]; omega) (fun h => by cases h),
              (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
              (fun h => by cases h),
              by simpa [evalStackCfg, hsrc, encL_push1L, encR_push0R] using hrt.2.1⟩
          | succ j =>
            have hhuR : HalfUpdate specR ((.O, j + 3) :: rest) (pushZ1R 1 ((.O, j) :: rest))
                3 2 (decide (0 < 3 ∧ 2 ≤ j + 3)) := by
              simpa [pushZ1R, bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, bitR_nil] using huR_same_shrink .O [] [(.Z1, 0)] rest j 3
            exact ⟨hv, 2, mk_jblu_RL rfl rfl (by decide) hhuL hhuR (by omega) (by omega)
              (fun _ => by rw [bitL_push1L]; omega) (fun _ => Or.inr (by
                rw [bitL_push1L, bitR_push0R_one (fun h => by cases h)]
                simp [bitR_cons, specR]; omega)),
              (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
              (fun h => by cases h),
              by simpa [evalStackCfg, hsrc, encL_push1L, encR_push0R] using hrt.2.1⟩
    | Z1 =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      have hv : evalOneSidedValid guardSpec ⟨.mFR, push10L (d + 1) L, rest⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨fun _ => push10L_headOne d hL1, (fun h => by cases h),
          (fun h => by cases h), push10L_valid (d + 1) hL, validR_tail hR⟩
      have hrt := reach_FR_Z1_rt d (encGuardedHalf specL L) (encGuardedHalf specR rest)
      rcases huL_push10L d hL1 with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
      have hhuR : HalfUpdate specR ((.Z1, d) :: rest) rest (2 * (d + 1)) 0 false := by
        simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [(.Z1, d)] [] rest
      exact ⟨hv, 2 * (d + 1), mk_jblu_RR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
        (Or.inr (by rw [bitL_push10L (d + 1) hL1]; omega))
        (fun _ => by rw [bitL_push10L (d + 1) hL1]; omega),
        (fun _ h => by cases h), (fun h => by cases h),
        by simpa [evalStackCfg, encR_cons, encL_push10L (d + 1) hL1] using hrt.2.1⟩
    | WR =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      have hv : evalOneSidedValid guardSpec ⟨.mFR, pushWLL (d + 1) L, rest⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨fun _ => pushWLL_headOne d L, (fun h => by cases h),
          (fun h => by cases h), pushWLL_valid (d + 1) hL, validR_tail hR⟩
      have hms := reach_FR_WR (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR rest)
      have hhuR : HalfUpdate specR ((.WR, d) :: rest) rest (5 * (d + 1)) 0 false := by
        simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using hu_pfx specR [(.WR, d)] [] rest
      exact ⟨hv, 9 * (d + 1), mk_jblu_RR rfl rfl (by omega) (huL_pushWLL (d + 1) L) hhuR
        (by omega) (by omega) (Or.inr (by rw [bitL_pushWLL]; omega)) (fun h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h),
        by simpa [evalStackCfg, encR_cons, encL_pushWLL] using hms⟩


private theorem sound_mBL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR)
    (hFR : StackMode.mBL = .mFR → isHeadOneL L)
    (hEL : StackMode.mBL = .mEL → isHeadOneL L)
    (hER : StackMode.mBL = .mER → isHeadZeroR R)
    (hL : validL L) (hR : validR R)
    (hst : stepStack ⟨.mBL, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight StackMode.mBL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL StackMode.mBL) L)
        (gsEffCushionLen specR (modePfxR StackMode.mBL) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight StackMode.mBL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mBL, L, R⟩) n Dir.left) ∧
      (modeIsRight StackMode.mBL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mBL, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mBL, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases L with
  | nil =>
    simp only [stepStack] at hst
    have hp := encR_peelBitR R
    cases hb : (peelBitR R).1 with
    | true =>
      simp only [hb, ↓reduceIte, Option.some.injEq] at hst; subst hst; dsimp only
      cases R with
      | nil => simp [peelBitR] at hb
      | cons fr r2 =>
        rcases fr with ⟨tr, dr⟩
        cases tr with
        | Z | Z1 | WR => cases dr <;> simp [peelBitR] at hb
        | O =>
          have hrem : (peelBitR ((.O, dr) :: r2)).2 = peelOR dr r2 := by
            cases dr <;> rfl
          have hv : evalOneSidedValid guardSpec ⟨.mBL, [], pushBitsR ([false, false]) (peelBitR ((.O, dr) :: r2)).2⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
              (fun h => by cases h), rfl, pushBitsR_valid _ (peelBitR_valid hR)⟩
          have hrt := rt_B_empty_1 (encGuardedHalf specR (peelBitR ((.O, dr) :: r2)).2)
          rcases huR_peelO_push0R2 dr r2 with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hnil⟩
          have hpush_eq : pushBitsR ([false, false]) (peelBitR ((.O, dr) :: r2)).2 =
              push0R 2 (peelOR dr r2) := by
            rw [hrem]; exact push0R1_push0R1_eq _
          have hgrow : pushBitsR ([false, false]) (peelBitR ((.O, dr) :: r2)).2 = [] ∨
              bitR ((.O, dr) :: r2) ≤ bitR (pushBitsR ([false, false]) (peelBitR ((.O, dr) :: r2)).2) := by
            rw [hpush_eq]; cases dr with
            | zero => cases r2 with
              | nil => exact Or.inl rfl
              | cons g r3 => right; simp only [peelOR_zero, peelOR_succ]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
            | succ dr' => right; simp only [peelOR_zero, peelOR_succ]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
          refine ⟨hv, 3, mk_jblu_LL rfl rfl (by decide) (hu_refl specL []) (by rwa [← hpush_eq] at hhuR)
            (by omega) (by omega) hgrow ?_,
            (fun h => by cases h), (fun _ h => by cases h),
            by simpa [evalStackCfg, hp, hb, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
          · intro hpt; rw [hpush_eq]; cases dr with
            | zero => cases r2 with
              | nil => exact absurd (hnil rfl rfl) (by rw [hpt]; decide)
              | cons g r3 => simp only [peelOR_zero, peelOR_succ]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
            | succ dr' => simp only [peelOR_zero, peelOR_succ]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst; subst hst
      have hz : isHeadZeroR R := by
        cases R with | nil => trivial | cons f _ => rcases f with ⟨t, d⟩; cases t <;> first | trivial | (cases d <;> simp [peelBitR] at hb)
      have hrt := rt_B_empty_0 (encGuardedHalf specR (peelBitR R).2)
      have hpeq : pushBitsR ([true, true]) (peelBitR R).2 = push1R 2 (peelBitR R).2 := by
        change push1R 1 (push1R 1 _) = _
        cases (peelBitR R).2 with | nil => rfl | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl
      rcases huR_peel0_push1R 1 R hz with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩
      have hgrow : bitR R < bitR (pushBitsR ([true, true]) (peelBitR R).2) := by
        rw [hpeq, bitR_push1R]
        cases R with
        | nil => simp [peelBitR, bitR_nil]
        | cons g r2 => have := bitR_peelBitR (R := g :: r2) (fun h => by cases h); omega
      exact finish_enterEL (s := ⟨.mBL, [], R⟩) (n0 := 3) rfl (by decide) rfl (pushBitsR_valid _ (peelBitR_valid hR))
        trivial (by simpa [evalStackCfg, hp, hb, encR_pushBitsR, boolsToFin2] using hrt.2.1)
        [] rfl (by rwa [hpeq]) (Or.inr (by dsimp only; omega)) (fun _ => hgrow) (by simp [bitL_nil]; omega) (by omega)
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | WL =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      have hv : evalOneSidedValid guardSpec ⟨.mBL, rest, pushWRR (d + 1) R⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), validL_tail hL, pushWRR_valid (d + 1) hR⟩
      have hms := reach_BL_WL (d + 1) (encGuardedHalf specL rest) (encGuardedHalf specR R)
      have hhuL : HalfUpdate specL ((.WL, d) :: rest) rest (5 * (d + 1)) 0 false := by
        simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, Nat.mul_comm] using hu_pfx specL [(.WL, d)] [] rest
      exact ⟨hv, 9 * (d + 1), mk_jblu_LL rfl rfl (by omega) hhuL (huR_pushWRR (d + 1) R)
        (by omega) (by omega) (Or.inr (by rw [bitR_pushWRR]; omega)) (fun h => by cases h),
        (fun h => by cases h), (fun _ h => by cases h),
        by simpa [evalStackCfg, encL_cons, encR_pushWRR] using hms⟩
    | O =>
      have hrest := validL_tail hL
      have hdiv : d + 1 = 3 * ((d + 1) / 3) + (d + 1) % 3 := (Nat.div_add_mod (d + 1) 3).symm
      have hmodlt : (d + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hm0 := reach_BL_O3 ((d + 1) / 3)
        ((([1] : List (Fin 2)) ^ ((d + 1) % 3)) +> encGuardedHalf specL rest)
        (encGuardedHalf specR R)
      have hencL : encGuardedHalf specL ((.O, d) :: rest) =
          (([1] : List (Fin 2)) ^ (3 * ((d + 1) / 3))) +>
            ((([1] : List (Fin 2)) ^ ((d + 1) % 3)) +> encGuardedHalf specL rest) := by
        rw [encL_cons, ← lbAppend_append, ← list_pow_add, ← hdiv]; rfl
      have hhuL : HalfUpdate specL ((.O, d) :: rest) rest (d + 1) 0 false := by
        simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, d)] [] rest
      simp only [stepStack] at hst
      match hmod : (d + 1) % 3 with
      | 0 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst; dsimp only
        have hqpos : 1 ≤ (d + 1) / 3 := by omega
        have hv : evalOneSidedValid guardSpec ⟨.mBL, rest, push001R ((d + 1) / 3) R⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hrest, push001R_valid _ hR⟩
        rcases huR_push001R ((d + 1) / 3) R with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩
        exact ⟨hv, d + 1, mk_jblu_LL rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
          (Or.inr (by rw [bitR_push001R]; omega)) (fun _ => by rw [bitR_push001R]; omega),
          (fun h => by cases h), (fun _ h => by cases h),
          by rw [show d + 1 = 3 * ((d + 1) / 3) by omega]
             simpa [evalStackCfg, hencL, hmod, list_pow_zero, encR_push001R] using hm0⟩
      | 1 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec ⟨.mCL, rest, push1R 1 (push001R ((d + 1) / 3) R)⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hrest, push1R_valid 1 (push001R_valid _ hR)⟩
        have hlast := (rt_B1L (encGuardedHalf specL rest)
          (encGuardedHalf specR (push001R ((d + 1) / 3) R))).2.1
        have hms : (evalStackCfg ⟨.mBL, (.O, d) :: rest, R⟩) [target_tm]⊢^{d + 1}
            evalStackCfg ⟨.mCL, rest, push1R 1 (push001R ((d + 1) / 3) R)⟩ := by
          have he : encGuardedHalf specR (push001R ((d + 1) / 3) R) =
              (([0, 0, 1] : List (Fin 2)) ^ ((d + 1) / 3)) +> encGuardedHalf specR R :=
            encR_push001R _ R
          rw [he] at hlast
          rw [hmod] at hm0 hencL
          have htot := ms_add hm0 hlast
          have hstep_eq : 3 * ((d + 1) / 3) + 1 = d + 1 := by omega
          rw [hstep_eq] at htot
          simpa [evalStackCfg, hencL, encR_push1R, he] using htot
        have hhuR' : ∃ rdR wrR pR, HalfUpdate specR R (push1R 1 (push001R ((d + 1) / 3) R)) rdR wrR pR ∧
            rdR ≤ 2 ∧ wrR ≤ d + 3 := by
          cases hq : (d + 1) / 3 with
          | zero => exact ⟨0, 1, false, huR_push1R 1 R, by omega, by omega⟩
          | succ q' =>
            have hne : (∃ tail, push001R (q' + 1) R = (.Z, 0) :: (.Z1, 0) :: tail) ∨ isRTopSafe (push001R (q' + 1) R) := by
              cases q' with
              | zero => exact Or.inr (huR_push001R_one R).choose_spec.choose_spec.choose_spec.2.2.2
              | succ _ => rw [push001R_succ_eq]; exact Or.inl ⟨_, rfl⟩
            rcases huR_push001R (q' + 1) R with ⟨rd, wr, p, hhu, hrd, hwr, _⟩
            have h1 : push1R 1 (push001R (q' + 1) R) = (.O, 0) :: push001R (q' + 1) R := by
              cases hq1 : push001R (q' + 1) R with
              | nil => rfl
              | cons g _ =>
                rcases g with ⟨gt, _⟩
                rcases hne with ⟨_, heq⟩ | hsafe
                · rw [hq1] at heq; cases heq; rfl
                · rw [hq1] at hsafe; cases gt <;> first | rfl | cases hsafe
            rw [h1]
            exact ⟨rd, 1 + wr, p, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.O, 0)]) hhu,
              hrd, by omega⟩
        rcases hhuR' with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩
        exact ⟨hv, d + 1, mk_jblu_LL rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
          (Or.inr (by rw [bitR_push1R, bitR_push001R]; omega))
          (fun _ => by rw [bitR_push1R, bitR_push001R]; omega),
          (fun h => by cases h), (fun _ h => by cases h), hms⟩
      | 2 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst
        have hlast := ((rt_B1L ((1 : Fin 2) >> encGuardedHalf specL rest)
          (encGuardedHalf specR (push001R ((d + 1) / 3) R))).seq (rt_C1L _ _)).2.1
        have hms : (evalStackCfg ⟨.mBL, (.O, d) :: rest, R⟩) [target_tm]⊢^{d + 1}
            (encGuardedHalf specL rest <{{(0 : Fin 6)}}
              encGuardedHalf specR (pushBitsR ([false, true]) (push001R ((d + 1) / 3) R))) := by
          have he := encR_push001R ((d + 1) / 3) R
          rw [he] at hlast
          rw [hmod] at hm0 hencL
          have htot := ms_add hm0 hlast
          have hstep_eq : 3 * ((d + 1) / 3) + 2 = d + 1 := by omega
          rw [hstep_eq] at htot
          simpa [evalStackCfg, hencL, encR_pushBitsR, boolsToFin2, he] using htot
        have hpb_eq : ∀ X : List (TokR × ℕ), pushBitsR ([false, true]) X = pushZ1R 1 X := by
          intro X; cases X with | nil => rfl | cons g _ => rcases g with ⟨gt, _⟩; cases gt <;> rfl
        have hhuR' : ∃ rdR wrR pR, HalfUpdate specR R
            (pushBitsR ([false, true]) (push001R ((d + 1) / 3) R)) rdR wrR pR ∧
            rdR ≤ 2 ∧ wrR ≤ d + 3 := by
          rw [hpb_eq]
          cases hq : (d + 1) / 3 with
          | zero => exact ⟨0, 2, false, huR_pushZ1R 1 R, by omega, by omega⟩
          | succ q' =>
            rcases huR_push001R (q' + 1) R with ⟨rd, wr, p, hhu, hrd, hwr, _⟩
            have hsafe : isRTopSafe (push001R (q' + 1) R) := by
              cases q' with
              | zero => exact (huR_push001R_one R).choose_spec.choose_spec.choose_spec.2.2.2
              | succ _ => rw [push001R_succ_eq]; trivial
            have h1 : pushZ1R 1 (push001R (q' + 1) R) = (.Z1, 0) :: push001R (q' + 1) R := by
              cases hq1 : push001R (q' + 1) R with
              | nil => rfl
              | cons g _ => rcases g with ⟨gt, _⟩; rw [hq1] at hsafe; cases gt <;> first | rfl | cases hsafe
            rw [h1]
            exact ⟨rd, 2 + wr, p, by simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.Z1, 0)]) hhu,
              hrd, by omega⟩
        rcases hhuR' with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩
        exact finish_enterEL (s := ⟨.mBL, (.O, d) :: rest, R⟩) rfl (by omega)
          hrest (pushBitsR_valid _ (push001R_valid _ hR))
          (noZ1_gt0_of_validL (Or.inl rfl) hL) hms [(.O, d)] rfl hhuR
          (Or.inr (by dsimp only; rw [hpb_eq, bitR_pushZ1R, bitR_push001R]; omega))
          (fun _ => by dsimp only; rw [hpb_eq, bitR_pushZ1R, bitR_push001R]; omega)
          (by simp [bitL_cons, specL]; omega) (by omega)
      | k + 3 => omega
    | Z1 =>
      have hrest := validL_tail hL
      have hp := encR_peelBitR R
      have hhuL : HalfUpdate specL ((.Z1, d) :: rest) rest (2 * (d + 1)) 0 false := by
        simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, Nat.mul_comm] using hu_pfx specL [(.Z1, d)] [] rest
      simp only [stepStack] at hst
      cases hb : (peelBitR R).1 with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst; subst hst; dsimp only
        have hz : isHeadZeroR R := by
          cases R with | nil => trivial | cons g _ => rcases g with ⟨gt, gd⟩; cases gt <;> first | trivial | (cases gd <;> simp [peelBitR] at hb)
        have hv : evalOneSidedValid guardSpec
            ⟨.mBL, rest, push0R 1 (push1R (2 * (d + 1)) (peelBitR R).2)⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hrest, push0R_valid 1 (push1R_valid _ (peelBitR_valid hR))⟩
        have hms := reach_BL_Z1_zero (d + 1) (encGuardedHalf specL rest)
          (encGuardedHalf specR (peelBitR R).2)
        have h2 : 2 * (d + 1) = (2 * d) + 2 := by omega
        rcases huR_peel0_push01k (2 * d) R hz with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩
        have hgrow : bitR R < bitR (push0R 1 (push1R (2 * (d + 1)) (peelBitR R).2)) := by
          rw [h2, bitR_push0R_one (push1R_ne_nil (2 * d + 1) _), bitR_push1R]
          cases R with
          | nil => simp [peelBitR, bitR_nil]
          | cons g r2 => have := bitR_peelBitR (R := g :: r2) (fun h => by cases h); omega
        exact ⟨hv, 4 * (d + 1), mk_jblu_LL rfl rfl (by omega) hhuL
          (by simpa [← h2] using hhuR) (by omega) (by omega) (Or.inr (by omega)) (fun _ => hgrow),
          (fun h => by cases h), (fun _ h => by cases h),
          by simpa [evalStackCfg, encL_cons, hp, hb, encR_push0R, encR_push1R] using hms⟩
      | true =>
        simp only [hb, ↓reduceIte] at hst
        cases R with
        | nil => simp [peelBitR] at hb
        | cons fr r2 =>
          rcases fr with ⟨tr, dr⟩
          cases tr with
          | Z | Z1 | WR => cases dr <;> simp [peelBitR] at hb
          | O =>
            have hrem : (peelBitR ((.O, dr) :: r2)).2 =
                peelOR dr r2 := by cases dr <;> rfl
            have hrt_v := peelBitR_valid hR
            cases d with
            | zero =>
              simp only [Option.some.injEq] at hst; subst hst; dsimp only
              have hv : evalOneSidedValid guardSpec
                  ⟨.mCL, rest, pushBitsR ([true, false, false]) (peelBitR ((.O, dr) :: r2)).2⟩ = true :=
                (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                  (fun h => by cases h), hrest, pushBitsR_valid _ hrt_v⟩
              have hrt := rt_B_Z1_1_0 (encGuardedHalf specL rest)
                (encGuardedHalf specR (peelBitR ((.O, dr) :: r2)).2)
              rcases huR_peelO_push0R2 dr r2 with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hnil⟩
              have hhuR' : HalfUpdate specR ((.O, dr) :: r2)
                  (pushBitsR ([true, false, false]) (peelBitR ((.O, dr) :: r2)).2) rdR (1 + wrR) pR := by
                rw [pushBitsR_100_eq, hrem]
                simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.O, 0)]) hhuR
              refine ⟨hv, 4, mk_jblu_LL rfl rfl (by decide) hhuL hhuR'
                (by omega) (by omega) ?_ ?_,
                (fun h => by cases h), (fun _ h => by cases h),
                by simpa [evalStackCfg, encL_cons, hp, hb, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
              · rw [pushBitsR_100_eq, hrem]; cases dr with
                | zero => cases r2 with
                  | nil => right; simp [push0R, bitR_cons, specR]
                  | cons g r3 => right; simp only [peelOR_zero, peelOR_succ, bitR_cons]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]
                | succ dr' => right; simp only [peelOR_zero, peelOR_succ, bitR_cons]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
              · intro hpt; rw [pushBitsR_100_eq, hrem]; cases dr with
                | zero => cases r2 with
                  | nil => exact absurd (hnil rfl rfl) (by rw [hpt]; decide)
                  | cons g r3 => simp only [peelOR_zero, peelOR_succ, bitR_cons]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]
                | succ dr' => simp only [peelOR_zero, peelOR_succ, bitR_cons]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
            | succ d' =>
              cases d' with
              | zero =>
                simp only [Option.some.injEq] at hst; subst hst
                have hrt := rt_B_Z1_1_1 (encGuardedHalf specL rest)
                  (encGuardedHalf specR (peelBitR ((.O, dr) :: r2)).2)
                rcases huR_peelO_push0R2 dr r2 with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩
                have hhuR' : HalfUpdate specR ((.O, dr) :: r2)
                    (pushBitsR ([true, true, true, false, false]) (peelBitR ((.O, dr) :: r2)).2)
                    rdR (3 + wrR) pR := by
                  rw [pushBitsR_11100_eq, hrem]
                  simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.O, 2)]) hhuR
                have hgrow : bitR ((.O, dr) :: r2) <
                    bitR (pushBitsR ([true, true, true, false, false]) (peelBitR ((.O, dr) :: r2)).2) := by
                  rw [pushBitsR_11100_eq, hrem]; cases dr with
                  | zero => cases r2 with
                    | nil => simp [push0R, bitR_cons, specR]
                    | cons g r3 => simp only [peelOR_zero, peelOR_succ, bitR_cons]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
                  | succ dr' => simp only [peelOR_zero, peelOR_succ, bitR_cons]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
                exact finish_enterEL (s := ⟨.mBL, (.Z1, 1) :: rest, (.O, dr) :: r2⟩) (n0 := 6) rfl (by decide)
                  hrest (pushBitsR_valid _ hrt_v) (noZ1_gt0_of_validL (Or.inr rfl) hL)
                  (by simpa [evalStackCfg, encL_cons, hp, hb, encR_pushBitsR, boolsToFin2] using hrt.2.1)
                  [(.Z1, 1)] rfl hhuR' (Or.inr (by dsimp only; omega)) (fun _ => hgrow)
                  (by simp [bitL_cons]; omega) (by omega)
              | succ d'' =>
                cases d'' with
                | zero =>
                  simp only [Option.some.injEq] at hst; subst hst; dsimp only
                  have hv : evalOneSidedValid guardSpec
                      ⟨.mBL, rest, pushBitsR ([false, false, true, false, true, false, false])
                        (peelBitR ((.O, dr) :: r2)).2⟩ = true :=
                    (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                      (fun h => by cases h), hrest, pushBitsR_valid _ hrt_v⟩
                  have hrt := rt_B_Z1_1_2 (encGuardedHalf specL rest)
                    (encGuardedHalf specR (peelBitR ((.O, dr) :: r2)).2)
                  rcases huR_peelO_push0010100 dr r2 with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩
                  have hgrow : bitR ((.O, dr) :: r2) <
                      bitR (pushBitsR ([false, false, true, false, true, false, false])
                        (peelBitR ((.O, dr) :: r2)).2) := by
                    rw [pushBitsR_0010100_eq, hrem, bitR_pushWRR]
                    cases dr with
                    | zero => cases r2 with
                      | nil => simp [push0R, bitR_cons, specR]
                      | cons g r3 => simp only [peelOR_zero, peelOR_succ]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
                    | succ dr' => simp only [peelOR_zero, peelOR_succ]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
                  exact ⟨hv, 12, mk_jblu_LL rfl rfl (by decide) hhuL (by rwa [hrem])
                    (by omega) (by omega) (Or.inr (by omega)) (fun _ => hgrow),
                    (fun h => by cases h), (fun _ h => by cases h),
                    by simpa [evalStackCfg, encL_cons, hp, hb, encR_pushBitsR, boolsToFin2] using hrt.2.1⟩
                | succ dj =>
                  simp only [Option.some.injEq] at hst; subst hst; dsimp only
                  have htail_r := pushBitsR_valid [false, true, false, true, false, false] hrt_v
                  have hv : evalOneSidedValid guardSpec
                      ⟨.mBL, rest, push0R 1 (push1R (2 * (dj + 1))
                        (pushBitsR ([false, true, false, true, false, false])
                          (peelBitR ((.O, dr) :: r2)).2))⟩ = true :=
                    (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
                      (fun h => by cases h), hrest, push0R_valid 1 (push1R_valid _ htail_r)⟩
                  have h12 := (rt_B_Z1_1_2 ((([0, 1] : List (Fin 2)) ^ (dj + 1)) +> encGuardedHalf specL rest)
                    (encGuardedHalf specR (peelBitR ((.O, dr) :: r2)).2)).2.1
                  have hsw := reach_BL_Z1_zero (dj + 1) (encGuardedHalf specL rest)
                    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (peelBitR ((.O, dr) :: r2)).2)
                  have hms : (evalStackCfg ⟨.mBL, (.Z1, dj + 3) :: rest, (.O, dr) :: r2⟩)
                      [target_tm]⊢^{12 + 4 * (dj + 1)}
                      evalStackCfg ⟨.mBL, rest, push0R 1 (push1R (2 * (dj + 1))
                        (pushBitsR ([false, true, false, true, false, false])
                          (peelBitR ((.O, dr) :: r2)).2))⟩ := by
                    have hl : encGuardedHalf specL ((.Z1, dj + 3) :: rest) =
                        (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                          ((([0, 1] : List (Fin 2)) ^ (dj + 1)) +> encGuardedHalf specL rest) := by
                      rw [encL_cons]; rfl
                    simpa [evalStackCfg, hl, hp, hb, encR_push0R, encR_push1R, encR_pushBitsR, boolsToFin2] using ms_add h12 hsw
                  rcases huR_peelO_push0R2 dr r2 with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩
                  have hpush_eq : push0R 1 (push1R (2 * (dj + 1))
                      (pushBitsR ([false, true, false, true, false, false])
                        (peelBitR ((.O, dr) :: r2)).2)) =
                      [(.Z1, 0), (.O, 2 * dj), (.Z1, 1)] ++
                        push0R 2 (peelOR dr r2) := by
                    rw [pushBitsR_010100_eq, hrem]
                    have : 2 * (dj + 1) = (2 * dj + 1) + 1 := by omega
                    rw [this]; rfl
                  have hhuR' : HalfUpdate specR ((.O, dr) :: r2)
                      ([(.Z1, 0), (.O, 2 * dj), (.Z1, 1)] ++
                        push0R 2 (peelOR dr r2))
                      rdR (2 * dj + 7 + wrR) pR := by
                    exact hu_rew rfl (by simp [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR]; omega) (hu_prepend_v ([(.Z1, 0), (.O, 2 * dj), (.Z1, 1)]) hhuR)
                  have hgrow : bitR ((.O, dr) :: r2) <
                      bitR ([(.Z1, 0), (.O, 2 * dj), (.Z1, 1)] ++
                        push0R 2 (peelOR dr r2)) := by
                    cases dr with
                    | zero => cases r2 with
                      | nil => simp [push0R, bitR_cons, specR]; omega
                      | cons g r3 => simp only [bitR_append, bitR_cons, specR]
                                     simp only [peelOR_zero, peelOR_succ]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
                    | succ dr' => simp only [bitR_append, bitR_cons, specR]
                                  simp only [peelOR_zero, peelOR_succ]; rw [bitR_push0R (fun h => by cases h)]; simp [bitR_cons]; omega
                  exact ⟨hv, 12 + 4 * (dj + 1), mk_jblu_LL rfl rfl (by omega) hhuL
                    (by rwa [← hpush_eq] at hhuR') (by omega) (by omega)
                    (Or.inr (by rw [hpush_eq]; exact le_of_lt hgrow))
                    (fun _ => by rw [hpush_eq]; exact hgrow),
                    (fun h => by cases h), (fun _ h => by cases h), hms⟩


private theorem sound_mCL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR)
    (hFR : StackMode.mCL = .mFR → isHeadOneL L)
    (hEL : StackMode.mCL = .mEL → isHeadOneL L)
    (hER : StackMode.mCL = .mER → isHeadZeroR R)
    (hL : validL L) (hR : validR R)
    (hst : stepStack ⟨.mCL, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight StackMode.mCL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL StackMode.mCL) L)
        (gsEffCushionLen specR (modePfxR StackMode.mCL) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight StackMode.mCL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, L, R⟩) n Dir.left) ∧
      (modeIsRight StackMode.mCL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mCL, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases L with
  | nil => simp [stepStack] at hst
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | WL =>
      have heq_w : ∀ X : List (TokL × ℕ),
          encGuardedHalf specL (pushZ1L 1 (push1L 1 (pushZ1L 1 X))) =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL X := by
        intro X; rw [encL_pushZ1L 1 _, encL_push1L 1 _, encL_pushZ1L 1 X]; rfl
      cases d with
      | zero =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec
            ⟨.mAR, pushZ1L 1 (push1L 1 (pushZ1L 1 rest)), R⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), pushZ1L_valid 1 (push1L_valid 1 (pushZ1L_valid 1 (validL_tail hL))), hR⟩
        have hrt := rt_C_WL_one (encGuardedHalf specL rest) (encGuardedHalf specR R)
        have hhuL : ∃ rdL wrL pL, HalfUpdate specL ((.WL, 0) :: rest)
            (pushZ1L 1 (push1L 1 (pushZ1L 1 rest))) rdL wrL pL ∧ rdL ≤ 7 ∧ wrL ≤ 7 := by
          cases rest with
          | nil =>
            exact ⟨5, 5, false, by simpa [pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.WL, 0)] [(.Z1, 0), (.O, 0), (.Z1, 0)] [], by omega, by omega⟩
          | cons g r2 =>
            rcases g with ⟨gt, gd⟩
            cases gt with
            | O =>
              exact ⟨5, 5, false, by simpa [pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.WL, 0)] [(.Z1, 0), (.O, 0), (.Z1, 0)] ((.O, gd) :: r2),
                by omega, by omega⟩
            | WL =>
              exact ⟨5, 5, false, by simpa [pushZ1L, push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.WL, 0)] [(.Z1, 0), (.O, 0), (.Z1, 0)] ((.WL, gd) :: r2),
                by omega, by omega⟩
            | Z1 =>
              cases gd with
              | zero =>
                have hpw : pushZ1L 1 (pushWLL 1 r2) = (.Z1, 0) :: pushWLL 1 r2 := by
                  cases r2 with | nil => rfl | cons q _ => rcases q with ⟨qt, _⟩; cases qt <;> rfl
                change ∃ rdL wrL pL, HalfUpdate specL ((.WL, 0) :: (.Z1, 0) :: r2)
                  (pushZ1L 1 (pushWLL 1 r2)) rdL wrL pL ∧ _
                rw [hpw]
                exact ⟨7, 7, false, by simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_u ([(.WL, 0), (.Z1, 0)]) (hu_prepend_v ([(.Z1, 0)]) (huL_pushWLL 1 r2)),
                  by omega, by omega⟩
              | succ j =>
                exact ⟨7, 7, _, by simpa [pushZ1L, push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using huL_same_shrink .Z1 [(.WL, 0)] [(.Z1, 0), (.WL, 0)] r2 j 1,
                  by omega, by omega⟩
        rcases hhuL with ⟨rdL, wrL, pL, hhl, hrdL, hwrL⟩
        exact ⟨hv, 3, mk_jblu_LR rfl rfl (by decide) hhl (hu_refl specR R)
          (by omega) (by omega) (fun h => by cases h)
          (fun _ => Or.inr (by
            rw [bitL_pushZ1L, bitL_push1L, bitL_pushZ1L]; simp [bitL_cons, specL]; omega)),
          (fun h => by cases h),
          (fun _ _ => by simpa [evalStackCfg, encL_cons, list_pow_succ, list_pow_zero] using hrt.2.2),
          by simpa [evalStackCfg, encL_cons, list_pow_succ, list_pow_zero, heq_w] using hrt.2.1⟩
      | succ d' =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
        have hsub : validL ((.WL, d') :: rest) := by
          cases rest with | nil => rfl | cons _ _ =>
            exact validL_mk_cons (validL_cons_head hL).1 (by rintro ⟨h1, _⟩; cases h1) (validL_tail hL)
        have hv : evalOneSidedValid guardSpec
            ⟨.mAR, pushZ1L 1 (push1L 1 (pushZ1L 1 ((.WL, d') :: rest))), R⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), pushZ1L_valid 1 (push1L_valid 1 (pushZ1L_valid 1 hsub)), hR⟩
        have hrt := rt_C_WL_one (encGuardedHalf specL ((.WL, d') :: rest)) (encGuardedHalf specR R)
        have hsrc : encGuardedHalf specL ((.WL, d' + 1) :: rest) =
            (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.WL, d') :: rest) := by
          rw [encL_cons, encL_cons]; simp [specL, list_pow_succ]
        have hhuL : HalfUpdate specL ((.WL, d' + 1) :: rest)
            ([(.Z1, 0), (.O, 0), (.Z1, 0)] ++ (.WL, d') :: rest)
            5 5 (decide (0 < 1 ∧ 2 ≤ d' + 1)) := by
          simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitL_nil] using huL_same_shrink .WL [] [(.Z1, 0), (.O, 0), (.Z1, 0)] rest d' 1
        exact ⟨hv, 3, mk_jblu_LR rfl rfl (by decide) hhuL (hu_refl specR R)
          (by omega) (by omega) (fun h => by cases h)
          (fun _ => Or.inr (by simp [pushZ1L, push1L, bitL_cons, specL]; omega)),
          (fun h => by cases h),
          (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
          by simpa [evalStackCfg, hsrc, heq_w] using hrt.2.1⟩
    | Z1 =>
      cases d with
      | zero =>
        simp only [stepStack, Option.some.injEq] at hst; subst hst
        have hrt := rt_C_Z1_one (encGuardedHalf specL rest) (encGuardedHalf specR R)
        exact finish_enterEL (s := ⟨.mCL, (.Z1, 0) :: rest, R⟩) (n0 := 2) rfl (by decide)
          (validL_tail hL) (push1R_valid 2 hR) (noZ1_gt0_of_validL (Or.inr rfl) hL)
          (by simpa [evalStackCfg, encL_cons, encR_push1R] using hrt.2.1)
          [(.Z1, 0)] rfl (huR_push1R 2 R)
          (Or.inr (by dsimp only; rw [bitR_push1R]; omega)) (fun h => by cases h)
          (by simp [bitL_cons]) (by omega)
      | succ d' =>
        cases d' with
        | zero =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hrest := validL_tail hL
          have hv : evalOneSidedValid guardSpec ⟨.mFR, push1L 2 rest, push1R 2 R⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨fun _ => push1L_headOne 1 rest, (fun h => by cases h),
              (fun h => by cases h), push1L_valid 2 hrest, push1R_valid 2 hR⟩
          have hrt := (rt_C_Z1_one ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest) (encGuardedHalf specR R)).seq
            (rt_E0L ((1 : Fin 2) >> encGuardedHalf specL rest) _)
          have hhuL : HalfUpdate specL ((.Z1, 1) :: rest) (push1L 2 rest) 4 2 false := by
            cases rest with
            | nil => simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.Z1, 1)] [(.O, 1)] []
            | cons g r2 =>
              rcases g with ⟨gt, gd⟩
              have hne := (validL_cons_head hL).1
              cases gt with
              | Z1 => exact absurd rfl hne
              | O => simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, Nat.add_assoc] using huL_same_grow .O [(.Z1, 1)] [] r2 gd 2
              | WL => simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.Z1, 1)] [(.O, 1)] ((.WL, gd) :: r2)
          exact ⟨hv, 3, mk_jblu_LR rfl rfl (by decide) hhuL (huR_push1R 2 R)
            (by omega) (by omega) (fun h => by cases h) (fun h => by cases h),
            (fun h => by cases h),
            (fun _ _ => by simpa [evalStackCfg, encL_cons, list_pow_succ, list_pow_zero] using hrt.2.2),
            by simpa [evalStackCfg, encL_cons, encL_push1L, encR_push1R] using hrt.2.1⟩
        | succ dk =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hsub : validL ((.Z1, dk) :: rest) := by
            cases rest with | nil => rfl | cons _ _ =>
              exact validL_mk_cons (validL_cons_head hL).1 (by rintro ⟨h1, _⟩; cases h1) (validL_tail hL)
          have hv : evalOneSidedValid guardSpec ⟨.mFR, push1L 2 ((.Z1, dk) :: rest), push1R 2 R⟩ = true :=
            (evalOneSidedValid_iff _).mpr ⟨fun _ => push1L_headOne 1 _, (fun h => by cases h),
              (fun h => by cases h), push1L_valid 2 hsub, push1R_valid 2 hR⟩
          have hsrc : encGuardedHalf specL ((.Z1, dk + 2) :: rest) =
              (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.Z1, dk) :: rest) := by
            rw [encL_cons, encL_cons]; simp [specL, list_pow_succ]
          have hrt := (rt_C_Z1_one ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.Z1, dk) :: rest))
            (encGuardedHalf specR R)).seq (rt_E0L ((1 : Fin 2) >> encGuardedHalf specL ((.Z1, dk) :: rest)) _)
          have hhuL : ∃ rdL wrL pL, HalfUpdate specL ((.Z1, dk + 2) :: rest)
              (push1L 2 ((.Z1, dk) :: rest)) rdL wrL pL ∧ rdL ≤ 8 ∧ wrL ≤ 6 := by
            cases dk with
            | zero => exact ⟨6, 4, false, by simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.Z1, 2)] [(.O, 1), (.Z1, 0)] rest, by omega, by omega⟩
            | succ j => cases j with
              | zero => exact ⟨8, 6, false, by simpa [push1L, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_prepend_u ([(.Z1, 3)]) (hu_prepend_v ([(.O, 0)]) (huL_pushWLL 1 rest)), by omega, by omega⟩
              | succ m => exact ⟨8, 6, _, by
                simpa [push1L, pushWLL, bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, bitL_nil] using huL_same_shrink .Z1 [] [(.O, 0), (.WL, 0)] rest m 4, by omega, by omega⟩
          rcases hhuL with ⟨rdL, wrL, pL, hhl, hrdL, hwrL⟩
          exact ⟨hv, 3, mk_jblu_LR rfl rfl (by decide) hhl (huR_push1R 2 R)
            (by omega) (by omega) (fun h => by cases h)
            (fun _ => Or.inr (by rw [bitL_push1L, bitR_push1R]; simp [bitL_cons, specL]; omega)),
            (fun h => by cases h),
            (fun _ _ => by simpa [evalStackCfg, hsrc] using hrt.2.2),
            by simpa [evalStackCfg, hsrc, encL_push1L, encR_push1R] using hrt.2.1⟩
    | O =>
      have hrest := validL_tail hL
      have hdiv : d + 1 = 3 * ((d + 1) / 3) + (d + 1) % 3 := (Nat.div_add_mod (d + 1) 3).symm
      have hmodlt : (d + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hm0 := reach_CL_O3 ((d + 1) / 3)
        ((([1] : List (Fin 2)) ^ ((d + 1) % 3)) +> encGuardedHalf specL rest)
        (encGuardedHalf specR R)
      have hencL : encGuardedHalf specL ((.O, d) :: rest) =
          (([1] : List (Fin 2)) ^ (3 * ((d + 1) / 3))) +>
            ((([1] : List (Fin 2)) ^ ((d + 1) % 3)) +> encGuardedHalf specL rest) := by
        rw [encL_cons, ← lbAppend_append, ← list_pow_add, ← hdiv]; rfl
      have hhuL : HalfUpdate specL ((.O, d) :: rest) rest (d + 1) 0 false := by
        simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, d)] [] rest
      simp only [stepStack] at hst
      match hmod : (d + 1) % 3 with
      | 0 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst; dsimp only
        have hqpos : 1 ≤ (d + 1) / 3 := by omega
        have hv : evalOneSidedValid guardSpec ⟨.mCL, rest, push100R ((d + 1) / 3) R⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hrest, push100R_valid _ hR⟩
        rcases huR_push100R ((d + 1) / 3) R with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hnil⟩
        exact ⟨hv, d + 1, mk_jblu_LL rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
          (by cases R with
              | nil => right; simp [bitR_nil]
              | cons g r2 => right; exact le_of_lt (by have := (bitR_push100R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)).1; omega))
          (fun hp => by cases R with
              | nil => exact absurd (hnil rfl) (by rw [hp]; decide)
              | cons g r2 => have := (bitR_push100R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)).1; omega),
          (fun h => by cases h), (fun _ h => by cases h),
          by rw [show d + 1 = 3 * ((d + 1) / 3) by omega]
             simpa [evalStackCfg, hencL, hmod, list_pow_zero, encR_push100R] using hm0⟩
      | 1 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst
        have hlast := (rt_C1L (encGuardedHalf specL rest)
          (encGuardedHalf specR (push100R ((d + 1) / 3) R))).2.1
        have hms : (evalStackCfg ⟨.mCL, (.O, d) :: rest, R⟩) [target_tm]⊢^{d + 1}
            (encGuardedHalf specL rest <{{(0 : Fin 6)}}
              encGuardedHalf specR (push0R 1 (push100R ((d + 1) / 3) R))) := by
          have he := encR_push100R ((d + 1) / 3) R
          rw [he] at hlast
          rw [hmod] at hm0 hencL
          have htot := ms_add hm0 hlast
          have hstep_eq : 3 * ((d + 1) / 3) + 1 = d + 1 := by omega
          rw [hstep_eq] at htot
          simpa [evalStackCfg, hencL, encR_push0R, he] using htot
        have hhuR' : ∃ rdR wrR pR, HalfUpdate specR R (push0R 1 (push100R ((d + 1) / 3) R)) rdR wrR pR ∧
            rdR ≤ 4 ∧ wrR ≤ d + 5 ∧ (R = [] → pR = false) := by
          cases hq : (d + 1) / 3 with
          | zero =>
            rcases huR_push0R1 R with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
            exact ⟨rd, wr, p, hhu, hrd, by omega, fun he => (hnil he).1⟩
          | succ q' =>
            rw [push0R1_push100R_succ q' R]
            rcases huR_push0R2 R with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
            refine ⟨rd, bitR ((.Z1, 0) :: altZZ1R q') + wr, p,
              by simpa [List.cons_append] using hu_prepend_v ((.Z1, 0) :: altZZ1R q') hhu,
              hrd, ?_, fun he => (hnil he).1⟩
            simp [bitR_cons, bitR_altZZ1R, specR]; omega
        rcases hhuR' with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hnil⟩
        have hgrow : push0R 1 (push100R ((d + 1) / 3) R) = [] ∨
            bitR R ≤ bitR (push0R 1 (push100R ((d + 1) / 3) R)) := by
          cases R with
          | nil => cases hq : (d + 1) / 3 with
            | zero => left; rfl
            | succ _ => right; simp [bitR_nil]
          | cons g r2 =>
            right; have hne := bitR_push100R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)
            rw [bitR_push0R_one hne.2, hne.1]; omega
        have hstr : pR = true → bitR R < bitR (push0R 1 (push100R ((d + 1) / 3) R)) := by
          intro hp; cases R with
          | nil => exact absurd (hnil rfl) (by rw [hp]; decide)
          | cons g r2 =>
            have hne := bitR_push100R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)
            rw [bitR_push0R_one hne.2, hne.1]; omega
        exact finish_enterEL (s := ⟨.mCL, (.O, d) :: rest, R⟩) rfl (by omega)
          hrest (push0R_valid 1 (push100R_valid _ hR))
          (noZ1_gt0_of_validL (Or.inl rfl) hL) hms [(.O, d)] rfl hhuR hgrow hstr
          (by simp [bitL_cons, specL]; omega) (by omega)
      | 2 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec
            ⟨.mBL, rest, pushBitsR ([false, false]) (push100R ((d + 1) / 3) R)⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hrest, pushBitsR_valid _ (push100R_valid _ hR)⟩
        have hlast := ((rt_C1L ((1 : Fin 2) >> encGuardedHalf specL rest)
          (encGuardedHalf specR (push100R ((d + 1) / 3) R))).seq (rt_E1L _ _)).2.1
        have hms : (evalStackCfg ⟨.mCL, (.O, d) :: rest, R⟩) [target_tm]⊢^{d + 1}
            evalStackCfg ⟨.mBL, rest, pushBitsR ([false, false]) (push100R ((d + 1) / 3) R)⟩ := by
          have he := encR_push100R ((d + 1) / 3) R
          rw [he] at hlast
          rw [hmod] at hm0 hencL
          have htot := ms_add hm0 hlast
          have hstep_eq : 3 * ((d + 1) / 3) + 2 = d + 1 := by omega
          rw [hstep_eq] at htot
          simpa [evalStackCfg, hencL, encR_pushBitsR, boolsToFin2, he] using htot
        have hpb2 : ∀ X, pushBitsR ([false, false]) X = push0R 2 X := fun X => push0R1_push0R1_eq X
        have hhuR' : ∃ rdR wrR pR, HalfUpdate specR R (pushBitsR ([false, false]) (push100R ((d + 1) / 3) R)) rdR wrR pR ∧
            rdR ≤ 4 ∧ wrR ≤ d + 5 ∧ (R = [] → pR = false) := by
          rw [hpb2]
          cases hq : (d + 1) / 3 with
          | zero =>
            rcases huR_push0R2 R with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
            exact ⟨rd, wr, p, hhu, hrd, by omega, fun he => (hnil he).1⟩
          | succ q' =>
            have h1 : push0R 2 (push100R (q' + 1) R) =
                (.Z, 0) :: (.Z1, 0) :: (altZZ1R q' ++ push0R 2 R) := by
              rw [← push0R1_push0R1_eq, push0R1_push100R_succ q' R]; rfl
            rw [h1]
            rcases huR_push0R2 R with ⟨rd, wr, p, hhu, hrd, hwr, hnil⟩
            refine ⟨rd, bitR ((.Z, 0) :: (.Z1, 0) :: altZZ1R q') + wr, p,
              by simpa [List.cons_append] using hu_prepend_v ((.Z, 0) :: (.Z1, 0) :: altZZ1R q') hhu,
              hrd, ?_, fun he => (hnil he).1⟩
            simp [bitR_cons, bitR_altZZ1R, specR]; omega
        rcases hhuR' with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hnil⟩
        refine ⟨hv, d + 1, mk_jblu_LL rfl rfl (by omega) hhuL hhuR (by omega) (by omega) ?_ ?_,
          (fun h => by cases h), (fun _ h => by cases h), hms⟩
        · rw [hpb2]; cases R with
          | nil => cases hq : (d + 1) / 3 with | zero => left; rfl | succ _ => right; simp [bitR_nil]
          | cons g r2 => right; have hne := bitR_push100R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)
                         rw [bitR_push0R hne.2, hne.1]; omega
        · intro hp; rw [hpb2]; cases R with
          | nil => exact absurd (hnil rfl) (by rw [hp]; decide)
          | cons g r2 => have hne := bitR_push100R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)
                         rw [bitR_push0R hne.2, hne.1]; omega
      | k + 3 => omega


private theorem sound_mEL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR)
    (hFR : StackMode.mEL = .mFR → isHeadOneL L)
    (hEL : StackMode.mEL = .mEL → isHeadOneL L)
    (hER : StackMode.mEL = .mER → isHeadZeroR R)
    (hL : validL L) (hR : validR R)
    (hst : stepStack ⟨.mEL, L, R⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight StackMode.mEL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL StackMode.mEL) L)
        (gsEffCushionLen specR (modePfxR StackMode.mEL) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight StackMode.mEL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, L, R⟩) n Dir.left) ∧
      (modeIsRight StackMode.mEL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mEL, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hL1 := hEL rfl
  cases L with
  | nil => cases hL1
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | Z1 => cases hL1
    | WL =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      have hv : evalOneSidedValid guardSpec
          ⟨.mBL, rest, pushWRR d (pushBitsR ([false, true, true, true, true]) R)⟩ = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), validL_tail hL, pushWRR_valid d (pushBitsR_valid _ hR)⟩
      have hms := reach_EL_WL d (encGuardedHalf specL rest) (encGuardedHalf specR R)
      have hhuL : HalfUpdate specL ((.WL, d) :: rest) rest (5 * (d + 1)) 0 false := by
        simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL, Nat.mul_comm] using hu_pfx specL [(.WL, d)] [] rest
      have h5eq : pushBitsR ([false, true, true, true, true]) R = (.Z1, 0) :: push1R 3 R :=
        pushBitsR_01111_eq R
      have hwr_eq : pushWRR d ((.Z1, 0) :: push1R 3 R) =
          (match d with | 0 => [(.Z1, 0)] | d' + 1 => [(.WR, d'), (.Z1, 0)]) ++ push1R 3 R := by
        cases d <;> rfl
      have hhuR : HalfUpdate specR R (pushWRR d (pushBitsR ([false, true, true, true, true]) R))
          0 (5 * d + 5) false := by
        rw [h5eq, hwr_eq]
        cases d with
        | zero => simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.Z1, 0)]) (huR_push1R 3 R)
        | succ d' =>
          have h := hu_prepend_v ([(.WR, d'), (.Z1, 0)]) (huR_push1R 3 R)
          simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR, Nat.mul_comm] using (show HalfUpdate specR R _ 0 (5 * (d' + 1) + 5) false by
              exact hu_rew rfl (by simp [bitR_cons, bitR_nil, bitR_len_WR, bitR_len_Z1]; omega) h)
      exact ⟨hv, 9 + 9 * d, mk_jblu_LL rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
        (Or.inr (by rw [bitR_pushWRR, h5eq, bitR_cons, bitR_push1R]; simp [specR]; omega))
        (fun h => by cases h),
        (fun h => by cases h), (fun _ h => by cases h),
        by simpa [evalStackCfg, encL_cons, encR_pushWRR, encR_pushBitsR, boolsToFin2] using hms⟩
    | O =>
      have hrest := validL_tail hL
      have hdiv : d + 1 = 3 * ((d + 1) / 3) + (d + 1) % 3 := (Nat.div_add_mod (d + 1) 3).symm
      have hmodlt : (d + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hm0 := reach_EL_O3 ((d + 1) / 3)
        ((([1] : List (Fin 2)) ^ ((d + 1) % 3)) +> encGuardedHalf specL rest)
        (encGuardedHalf specR R)
      have hencL : encGuardedHalf specL ((.O, d) :: rest) =
          (([1] : List (Fin 2)) ^ (3 * ((d + 1) / 3))) +>
            ((([1] : List (Fin 2)) ^ ((d + 1) % 3)) +> encGuardedHalf specL rest) := by
        rw [encL_cons, ← lbAppend_append, ← list_pow_add, ← hdiv]; rfl
      have hhuL : HalfUpdate specL ((.O, d) :: rest) rest (d + 1) 0 false := by
        simpa [bitL_cons, bitL_nil, bitL_len_O, bitL_len_Z1, bitL_len_WL] using hu_pfx specL [(.O, d)] [] rest
      simp only [stepStack] at hst
      match hmod : (d + 1) % 3 with
      | 0 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst
        have hqpos : 1 ≤ (d + 1) / 3 := by omega
        rcases huR_push010R ((d + 1) / 3) R with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hnil⟩
        have hms : (evalStackCfg ⟨.mEL, (.O, d) :: rest, R⟩) [target_tm]⊢^{d + 1}
            (encGuardedHalf specL rest <{{(0 : Fin 6)}} encGuardedHalf specR (push010R ((d + 1) / 3) R)) := by
          rw [show d + 1 = 3 * ((d + 1) / 3) by omega]
          simpa [evalStackCfg, hencL, hmod, list_pow_zero, encR_push010R] using hm0
        exact finish_enterEL (s := ⟨.mEL, (.O, d) :: rest, R⟩) rfl (by omega)
          hrest (push010R_valid _ hR) (noZ1_gt0_of_validL (Or.inl rfl) hL) hms [(.O, d)] rfl hhuR
          (by cases R with
              | nil => right; simp [bitR_nil]
              | cons g r2 => right; dsimp only; have := (bitR_push010R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)).1; omega)
          (fun hp => by cases R with
              | nil => exact absurd (hnil rfl) (by rw [hp]; decide)
              | cons g r2 => dsimp only; have := (bitR_push010R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)).1; omega)
          (by simp [bitL_cons, specL]; omega) (by omega)
      | 1 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec ⟨.mBL, rest, push0R 1 (push010R ((d + 1) / 3) R)⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hrest, push0R_valid 1 (push010R_valid _ hR)⟩
        have hlast := (rt_E1L (encGuardedHalf specL rest)
          (encGuardedHalf specR (push010R ((d + 1) / 3) R))).2.1
        have hms : (evalStackCfg ⟨.mEL, (.O, d) :: rest, R⟩) [target_tm]⊢^{d + 1}
            evalStackCfg ⟨.mBL, rest, push0R 1 (push010R ((d + 1) / 3) R)⟩ := by
          have he := encR_push010R ((d + 1) / 3) R
          rw [he] at hlast
          rw [hmod] at hm0 hencL
          have htot := ms_add hm0 hlast
          have hstep_eq : 3 * ((d + 1) / 3) + 1 = d + 1 := by omega
          rw [hstep_eq] at htot
          simpa [evalStackCfg, hencL, encR_push0R, he] using htot
        rcases huR_push0R1_push010R ((d + 1) / 3) R with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hnil⟩
        refine ⟨hv, d + 1, mk_jblu_LL rfl rfl (by omega) hhuL hhuR (by omega) (by omega) ?_ ?_,
          (fun h => by cases h), (fun _ h => by cases h), hms⟩
        · cases R with
          | nil => cases hq : (d + 1) / 3 with | zero => left; rfl | succ _ => right; simp [bitR_nil]
          | cons g r2 => right; have hne := bitR_push010R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)
                         rw [bitR_push0R_one hne.2, hne.1]; omega
        · intro hp; cases R with
          | nil => exact absurd (hnil rfl) (by rw [hp]; decide)
          | cons g r2 => have hne := bitR_push010R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)
                         rw [bitR_push0R_one hne.2, hne.1]; omega
      | 2 =>
        simp only [hmod, Option.some.injEq] at hst; subst hst; dsimp only
        have hv : evalOneSidedValid guardSpec
            ⟨.mCL, rest, pushBitsR ([true, false]) (push010R ((d + 1) / 3) R)⟩ = true :=
          (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), hrest, pushBitsR_valid _ (push010R_valid _ hR)⟩
        have hlast := ((rt_E1L ((1 : Fin 2) >> encGuardedHalf specL rest)
          (encGuardedHalf specR (push010R ((d + 1) / 3) R))).seq (rt_B1L _ _)).2.1
        have hms : (evalStackCfg ⟨.mEL, (.O, d) :: rest, R⟩) [target_tm]⊢^{d + 1}
            evalStackCfg ⟨.mCL, rest, pushBitsR ([true, false]) (push010R ((d + 1) / 3) R)⟩ := by
          have he := encR_push010R ((d + 1) / 3) R
          rw [he] at hlast
          rw [hmod] at hm0 hencL
          have htot := ms_add hm0 hlast
          have hstep_eq : 3 * ((d + 1) / 3) + 2 = d + 1 := by omega
          rw [hstep_eq] at htot
          simpa [evalStackCfg, hencL, encR_pushBitsR, boolsToFin2, he] using htot
        have heq10 : pushBitsR ([true, false]) (push010R ((d + 1) / 3) R) =
            (.O, 0) :: push0R 1 (push010R ((d + 1) / 3) R) :=
          push1R1_push0R1_eq (push010R ((d + 1) / 3) R)
        rcases huR_push0R1_push010R ((d + 1) / 3) R with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hnil⟩
        have hhuR' : HalfUpdate specR R (pushBitsR ([true, false]) (push010R ((d + 1) / 3) R))
            rdR (1 + wrR) pR := by
          rw [heq10]; simpa [bitR_cons, bitR_nil, bitR_len_Z, bitR_len_O, bitR_len_Z1, bitR_len_WR] using hu_prepend_v ([(.O, 0)]) hhuR
        refine ⟨hv, d + 1, mk_jblu_LL rfl rfl (by omega) hhuL hhuR' (by omega) (by omega) ?_ ?_,
          (fun h => by cases h), (fun _ h => by cases h), hms⟩
        · rw [heq10]; cases R with
          | nil => right; simp [bitR_nil]
          | cons g r2 => right; have hne := bitR_push010R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)
                         have hb0 := bitR_push0R_one hne.2; simp only [bitR_cons, bitR_word_len_O, hb0, hne.1]; omega
        · intro hp; rw [heq10]; cases R with
          | nil => exact absurd (hnil rfl) (by rw [hp]; decide)
          | cons g r2 => have hne := bitR_push010R (q := (d + 1) / 3) (R := g :: r2) (fun h => by cases h)
                         have hb0 := bitR_push0R_one hne.2; simp only [bitR_cons, bitR_word_len_O, hb0, hne.1]; omega
      | k + 3 => omega


/-- Step soundness theorem (`stepStack` -> `UnifiedJBLU` + `GSFinalStepDir` + `multiStep`). -/
theorem one_sided_word_stack_step_sound :
    ∀ (s s' : GuardedStackState StackMode TokL TokR),
      evalOneSidedValid guardSpec s = true →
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
  intro s s' hval hst
  rcases (evalOneSidedValid_iff s).mp hval with ⟨hFR, hEL, hER, hL, hR⟩
  rcases s with ⟨m, L, R⟩
  simp only at hFR hEL hER hL hR
  cases m with
  | mAR => exact sound_mAR L R s' hFR hEL hER hL hR hst
  | mER => exact sound_mER L R s' hFR hEL hER hL hR hst
  | mFR => exact sound_mFR L R s' hFR hEL hER hL hR hst
  | mBL => exact sound_mBL L R s' hFR hEL hER hL hR hst
  | mCL => exact sound_mCL L R s' hFR hEL hER hL hR hst
  | mEL => exact sound_mEL L R s' hFR hEL hER hL hR hst

/-! ### 8. Halt Soundness (`step_none_halts_aux`), Depth Family `s_depth`, Sweep Family `s_sweep` -/

private theorem step_none_halts_aux :
    ∀ s : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guardSpec s = true →
      stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  intro s hv hnone
  rcases (evalOneSidedValid_iff s).mp hv with ⟨hFR, hEL, hER, hL, hR⟩
  rcases s with ⟨m, L, R⟩
  simp only at hFR hEL hER hL hR
  cases m with
  | mAR =>
    cases R with
    | nil => simp [stepStack] at hnone
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
        cases d with
        | succ d' => cases d' with | zero => simp [stepStack] at hnone | succ d'' => cases d'' <;> simp [stepStack] at hnone
        | zero =>
          cases rest with
          | nil => exact absurd rfl (validR_singleton_ne_Z hR)
          | cons f2 r2 =>
            rcases f2 with ⟨t2, d2⟩
            rcases validR_cons_head hR with ⟨hne, hno1, hno2, _⟩
            cases t2 with
            | Z => exact absurd rfl hne
            | O => exact absurd ⟨rfl, rfl⟩ hno1
            | Z1 => cases d2 with | zero => simp [stepStack] at hnone | succ _ => exact absurd ⟨rfl, rfl, by omega⟩ hno2
            | WR => cases d2 <;> simp [stepStack] at hnone
      | O => cases d with | zero => simp [stepStack] at hnone | succ d' => cases d' with | zero => simp [stepStack] at hnone | succ d'' => cases d'' <;> simp [stepStack] at hnone
      | Z1 =>
        cases L with
        | nil => simp [stepStack] at hnone
        | cons fl _ =>
          rcases fl with ⟨tl, dL⟩
          cases tl with
          | O => simp [stepStack] at hnone
          | WL => simp [stepStack] at hnone
          | Z1 => cases dL <;> simp [stepStack] at hnone
      | WR => cases d <;> simp [stepStack] at hnone
  | mER =>
    have hz := hER rfl
    cases R with
    | nil => simp [stepStack] at hnone
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O => cases hz
      | Z =>
        cases d with
        | zero => simp [stepStack] at hnone
        | succ d1 =>
          cases d1 with
          | zero => simp [stepStack] at hnone
          | succ d2 =>
            cases d2 with
            | zero =>
              dsimp only [stepStack] at hnone
              split at hnone <;> cases hnone
            | succ d3 =>
              cases d3 with
              | zero => simp [stepStack] at hnone
              | succ d4 => cases d4 <;> simp [stepStack] at hnone
      | Z1 | WR => simp [stepStack] at hnone
  | mFR =>
    cases R with
    | nil => simp [stepStack] at hnone
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
        cases d with
        | zero => simp [stepStack] at hnone
        | succ d1 =>
          cases d1 with
          | zero =>
            dsimp only [stepStack] at hnone
            split at hnone <;> cases hnone
          | succ d2 =>
            cases d2 with
            | zero => simp [stepStack] at hnone
            | succ d3 => cases d3 <;> simp [stepStack] at hnone
      | O => cases d with | zero => simp [stepStack] at hnone | succ d1 => cases d1 <;> simp [stepStack] at hnone
      | Z1 | WR => simp [stepStack] at hnone
  | mBL =>
    cases L with
    | nil =>
      dsimp only [stepStack] at hnone
      split at hnone <;> cases hnone
    | cons f _ =>
      rcases f with ⟨t, d⟩
      cases t with
      | WL => simp [stepStack] at hnone
      | O =>
        simp only [stepStack] at hnone
        split at hnone <;> cases hnone
      | Z1 =>
        simp only [stepStack] at hnone
        cases hpb : (peelBitR R).1 with
        | false => simp [hpb] at hnone
        | true =>
          simp only [hpb] at hnone
          cases d with
          | zero => simp at hnone
          | succ d1 =>
            cases d1 with
            | zero => simp at hnone
            | succ d2 => cases d2 <;> simp at hnone
  | mCL =>
    cases L with
    | nil =>
      -- Sole halting exit: `default <{{qC}} R ⊢¹ default <{{qD}} ((1 : Fin 2) >> R)` (`D(0) = none`)!
      refine ⟨1, default <{{(5 : Fin 6)}} ((1 : Fin 2) >> encGuardedHalf specR R), by decide, ?_, ?_⟩
      · have h0 := rt_C0L default (encGuardedHalf specR R)
        change (default <{{(4 : Fin 6)}} encGuardedHalf specR R) [target_tm]⊢^{1}
          (default <{{(5 : Fin 6)}} ((1 : Fin 2) >> encGuardedHalf specR R))
        simpa [← lb_default_eq] using h0.2.1
      · have hs : step target_tm (((0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{(5 : Fin 6)}}
            ((1 : Fin 2) >> encGuardedHalf specR R)) = none :=
          step_headLeft_none (by rfl) default ((1 : Fin 2) >> encGuardedHalf specR R)
        rw [← lb_default_eq] at hs
        rw [hs]; rfl
    | cons f _ =>
      rcases f with ⟨t, d⟩
      cases t with
      | WL => cases d <;> simp [stepStack] at hnone
      | Z1 => cases d with | zero => simp [stepStack] at hnone | succ d1 => cases d1 <;> simp [stepStack] at hnone
      | O => simp only [stepStack] at hnone; split at hnone <;> cases hnone
  | mEL =>
    have hL1 := hEL rfl
    cases L with
    | nil => cases hL1
    | cons f _ =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z1 => cases hL1
      | WL => simp [stepStack] at hnone
      | O => simp only [stepStack] at hnone; split at hnone <;> cases hnone

private def mkAltL : ℕ → List (TokL × ℕ)
  | 0 => []
  | 1 => [(.O, 0)]
  | k + 2 => (.O, 0) :: (.WL, 0) :: mkAltL k

private theorem mkAltL_len : ∀ D : ℕ, (mkAltL D).length = D
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp [mkAltL, mkAltL_len k]

private theorem mkAltL_valid : ∀ D : ℕ, validL (mkAltL D)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero => rfl
      | succ m =>
        have ih := mkAltL_valid (m + 2)
        have h1 : validL ((.WL, 0) :: mkAltL (m + 2)) :=
          validL_mk_cons (by decide) (by rintro ⟨h, _⟩; cases h) ih
        exact validL_mk_cons (by decide) (by rintro ⟨_, h, _⟩; cases h) h1

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mBL, mkAltL D, []⟩

private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mBL, [(.WL, D)], []⟩

/-! ### 9. Blank-Tape Initial State `s₀` and Chunked Orbit Checkpoints -/

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.O, 0)], []⟩

theorem init_reaches_one_sided_word_stack_system :
    (init ([] : List (Fin 2))) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨1, by decide, ?_⟩
  have h1 := (rt_E0R default default).2.1
  rw [← lb_default_eq] at h1
  have h0 : init ([] : List (Fin 2)) = default {{(0 : Fin 6)}}> default := rfl
  rw [h0]
  simpa [s₀, evalStackCfg, encL_cons, list_pow_one] using h1

private def orb_s0 : GuardedStackState StackMode TokL TokR := s₀
private def orb_s1 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.Z1, 0)], []⟩
private def orb_s2 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.Z1, 0)], [(.Z1, 0), (.O, 0)]⟩
private def orb_s9 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.WL, 0)], [(.O, 0), (.Z1, 0)]⟩
private def orb_s14 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.Z1, 2), (.O, 0), (.Z1, 0)], [(.Z1, 0), (.O, 0)]⟩
private def orb_s30 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.WL, 0), (.O, 0), (.Z1, 0), (.WL, 0)], [(.O, 0)]⟩
private def orb_s31 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.O, 0), (.WL, 0), (.O, 0), (.Z1, 0), (.WL, 0)], []⟩
private def orb_s49 : GuardedStackState StackMode TokL TokR := ⟨.mEL, [(.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.WL, 0)], [(.O, 2), (.Z1, 0), (.O, 6)]⟩
private def orb_s55 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.O, 0)], [(.O, 8), (.Z1, 0), (.O, 3), (.Z1, 0), (.O, 6)]⟩
private def orb_s80 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.Z1, 0)], [(.Z1, 0), (.O, 1), (.WR, 2), (.O, 4)]⟩
private def orb_s93 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.O, 0), (.WL, 2), (.O, 0), (.WL, 0), (.O, 0), (.Z1, 0)], [(.Z1, 0), (.O, 1)]⟩
private def orb_s118 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.O, 0), (.Z1, 0), (.WL, 1), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0)], [(.Z1, 0), (.O, 0), (.Z1, 0), (.O, 4)]⟩
private def orb_s138 : GuardedStackState StackMode TokL TokR := ⟨.mER, [(.O, 0), (.WL, 1)], [(.WR, 3), (.O, 2)]⟩
private def orb_s163 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.Z1, 0), (.O, 0), (.Z1, 0), (.WL, 1), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.WL, 0)], [(.O, 0), (.Z1, 1), (.O, 6)]⟩
private def orb_s188 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.WL, 0), (.O, 0), (.Z1, 0), (.WL, 1), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.WL, 0)], [(.Z1, 0)]⟩
private def orb_s213 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.WL, 0), (.Z1, 0), (.O, 0), (.Z1, 0)], [(.O, 3), (.WR, 0), (.Z1, 0), (.O, 5), (.Z1, 0), (.O, 5), (.Z1, 0), (.O, 3), (.Z1, 0), (.O, 6)]⟩
private def orb_s238 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.WL, 1), (.O, 0), (.Z1, 0), (.WL, 0), (.O, 0), (.WL, 1), (.O, 0), (.Z1, 0)], [(.O, 0), (.Z1, 1), (.O, 3), (.Z1, 0), (.O, 6)]⟩
private def orb_s263 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.Z1, 0), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.WL, 0), (.O, 0), (.Z1, 0)], [(.O, 0), (.Z1, 0), (.O, 2), (.Z1, 0), (.O, 5), (.WR, 2), (.O, 4)]⟩
private def orb_s288 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [(.WL, 0), (.O, 0), (.Z1, 0), (.WL, 2), (.O, 0), (.Z1, 0), (.WL, 0), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0), (.WL, 0), (.O, 0), (.Z1, 0)], [(.O, 0)]⟩
private def orb_s313 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.WL, 0), (.Z1, 0)], [(.O, 5), (.Z1, 0), (.O, 3), (.Z1, 0), (.O, 5), (.WR, 2), (.Z1, 0), (.O, 3), (.Z1, 0), (.O, 4)]⟩
private def orb_s338 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.O, 0)], [(.Z1, 1), (.O, 5), (.WR, 2), (.O, 3), (.WR, 2), (.Z1, 0), (.O, 3), (.Z1, 0), (.O, 4)]⟩
private def orb_s363 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.WL, 3), (.O, 0), (.WL, 0), (.O, 0), (.Z1, 0), (.WL, 2), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0)], [(.O, 0), (.Z1, 0), (.O, 4)]⟩
private def orb_s366 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.WL, 3), (.O, 0), (.WL, 0), (.O, 0), (.Z1, 0), (.WL, 2), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0)], [(.WR, 0), (.O, 2)]⟩
private def orb_s367 : GuardedStackState StackMode TokL TokR := ⟨.mBL, [(.O, 0), (.WL, 0), (.O, 0), (.Z1, 0), (.WL, 2), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0)], [(.WR, 4), (.O, 2)]⟩
private def orb_s139 : GuardedStackState StackMode TokL TokR := ⟨.mFR, [(.WL, 3), (.O, 0), (.WL, 1)], [(.O, 2)]⟩

private theorem orb_eq_0 : iterGuardedStack stepStack 0 s₀ = some orb_s0 := rfl
private theorem orb_eq_1 : iterGuardedStack stepStack 1 s₀ = some orb_s1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_0]
  rfl
private theorem orb_eq_2 : iterGuardedStack stepStack 2 s₀ = some orb_s2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_1]
  rfl
private theorem orb_eq_9 : iterGuardedStack stepStack 9 s₀ = some orb_s9 := by
  rw [show (9 : ℕ) = 2 + 7 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_2]
  rfl
private theorem orb_eq_14 : iterGuardedStack stepStack 14 s₀ = some orb_s14 := by
  rw [show (14 : ℕ) = 9 + 5 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_9]
  rfl
private theorem orb_eq_30 : iterGuardedStack stepStack 30 s₀ = some orb_s30 := by
  rw [show (30 : ℕ) = 14 + 16 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_14]
  rfl
private theorem orb_eq_31 : iterGuardedStack stepStack 31 s₀ = some orb_s31 := by
  rw [show (31 : ℕ) = 30 + 1 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_30]
  rfl
private theorem orb_eq_49 : iterGuardedStack stepStack 49 s₀ = some orb_s49 := by
  rw [show (49 : ℕ) = 31 + 18 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_31]
  rfl
private theorem orb_eq_55 : iterGuardedStack stepStack 55 s₀ = some orb_s55 := by
  rw [show (55 : ℕ) = 49 + 6 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_49]
  rfl
private theorem orb_eq_80 : iterGuardedStack stepStack 80 s₀ = some orb_s80 := by
  rw [show (80 : ℕ) = 55 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_55]
  rfl
private theorem orb_eq_93 : iterGuardedStack stepStack 93 s₀ = some orb_s93 := by
  rw [show (93 : ℕ) = 80 + 13 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_80]
  rfl
private theorem orb_eq_118 : iterGuardedStack stepStack 118 s₀ = some orb_s118 := by
  rw [show (118 : ℕ) = 93 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_93]
  rfl
private theorem orb_eq_138 : iterGuardedStack stepStack 138 s₀ = some orb_s138 := by
  rw [show (138 : ℕ) = 118 + 20 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_118]
  rfl
private theorem orb_eq_163 : iterGuardedStack stepStack 163 s₀ = some orb_s163 := by
  rw [show (163 : ℕ) = 138 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_138]
  rfl
private theorem orb_eq_188 : iterGuardedStack stepStack 188 s₀ = some orb_s188 := by
  rw [show (188 : ℕ) = 163 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_163]
  rfl
private theorem orb_eq_213 : iterGuardedStack stepStack 213 s₀ = some orb_s213 := by
  rw [show (213 : ℕ) = 188 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_188]
  rfl
private theorem orb_eq_238 : iterGuardedStack stepStack 238 s₀ = some orb_s238 := by
  rw [show (238 : ℕ) = 213 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_213]
  rfl
private theorem orb_eq_263 : iterGuardedStack stepStack 263 s₀ = some orb_s263 := by
  rw [show (263 : ℕ) = 238 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_238]
  rfl
private theorem orb_eq_288 : iterGuardedStack stepStack 288 s₀ = some orb_s288 := by
  rw [show (288 : ℕ) = 263 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_263]
  rfl
private theorem orb_eq_313 : iterGuardedStack stepStack 313 s₀ = some orb_s313 := by
  rw [show (313 : ℕ) = 288 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_288]
  rfl
private theorem orb_eq_338 : iterGuardedStack stepStack 338 s₀ = some orb_s338 := by
  rw [show (338 : ℕ) = 313 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_313]
  rfl
private theorem orb_eq_363 : iterGuardedStack stepStack 363 s₀ = some orb_s363 := by
  rw [show (363 : ℕ) = 338 + 25 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_338]
  rfl
private theorem orb_eq_366 : iterGuardedStack stepStack 366 s₀ = some orb_s366 := by
  rw [show (366 : ℕ) = 363 + 3 from rfl, GuardedStack.iterGuardedStack_add, orb_eq_363]
  rfl


-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .WL, .WR,
    by decide,
    by decide, by decide,
    fun {a b} h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide),
    fun {a b} h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide),
    ⟨[.mAR, .mER, .mFR, .mBL, .mCL, .mEL], by decide, by decide, by decide,
      fun m => by cases m <;> simp⟩,
    ⟨[.O, .Z1, .WL], [.Z, .O, .Z1, .WR], by decide, by decide, by decide, by decide,
      by decide, by decide, by decide,
      fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide,
        by decide, (fun h => by cases h), fun _ => by decide,
        fun h => by first | exact absurd h (by decide) | exact ⟨0, by decide, 1, by decide, by decide⟩⟩,
      fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide,
        by decide, (fun h => by cases h), fun _ => by decide,
        fun h => by first | exact absurd h (by decide) | exact ⟨0, by decide, 1, by decide, by decide⟩⟩⟩,
    valid_modes_aux,
    evalStackCfg_inj,
    fun _ => Iff.rfl,
    fun s hs => by
      rw [evalOneSidedValid_iff] at hs
      rcases valid_frames_L hs.2.2.2.1 with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases valid_frames_R hs.2.2.2.2 with ⟨g1, g2, g3, g4, g5, g6⟩
      exact ⟨h1, g1, h2, g2, h3, g3, h4, g4, h5, g5, h6, g6⟩,
    nowhere_dense_L,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hs => coalesced_L ((evalOneSidedValid_iff s).mp hs).2.2.2.1⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      fun s hs => coalesced_R ((evalOneSidedValid_iff s).mp hs).2.2.2.2⟩,
    ⟨5, fun s _ => by cases hm : s.mode <;> simp [evalStackCfg, hm, Cfg.headRight, Cfg.headLeft]⟩,
    one_sided_word_stack_step_sound,
    step_none_halts_aux,
    ⟨s_depth, fun D => ⟨(evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
      (fun h => by cases h), mkAltL_valid D, ⟨rfl, rfl⟩⟩,
      by simp [s_depth, mkAltL_len D]⟩⟩,
    ⟨s_sweep, fun D => by
      have hv : evalOneSidedValid guardSpec (s_sweep D) = true :=
        (evalOneSidedValid_iff _).mpr ⟨(fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), rfl, ⟨rfl, rfl⟩⟩
      refine ⟨hv, ⟨.mBL, [], [(.WR, D)]⟩, 9 * (D + 1), rfl, by omega, ?_,
        (fun h => by cases h), (fun _ h => by cases h), ?_,
        Or.inl ⟨[(.WL, D)], [], [], rfl, rfl, by
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩⟩
      · exact mk_jblu_LL (m := .mBL) (m' := .mBL) rfl rfl (by omega)
          (show HalfUpdate specL [(.WL, D)] [] (5 * (D + 1)) 0 false from
            hu_rew (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, Nat.mul_comm]) rfl
              (hu_pfx specL ([(.WL, D)]) [] []))
          (show HalfUpdate specR [] [(.WR, D)] 0 (5 * (D + 1)) false from
            hu_rew rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, Nat.mul_comm])
              (hu_pfx specR [] ([(.WR, D)]) []))
          (by omega) (by omega) (Or.inr (by dsimp only [s_sweep]; simp)) (fun h => by cases h)
      · have h1 := reach_BL_WL (D + 1) default default
        simpa [s_sweep, evalStackCfg, encL_cons, encR_cons] using h1⟩,
    ⟨s₀, rfl, by decide, init_reaches_one_sided_word_stack_system,
      ⟨14, 55, orb_s14, orb_s55, by decide, by decide, by decide,
        orb_eq_14, orb_eq_55, by decide, by decide, by decide⟩,
      ⟨30, 93, orb_s30, orb_s93, by decide, by decide, by decide,
        orb_eq_30, orb_eq_93, by decide, by decide, by decide⟩,
      ⟨366, orb_s366, orb_s367, by decide, orb_eq_366, rfl,
        3, [(.O, 0), (.WL, 0), (.O, 0), (.Z1, 0), (.WL, 2), (.O, 0), (.Z1, 0), (.O, 0), (.Z1, 0)], rfl, by decide, ⟨(.WL, 3), rfl⟩⟩,
      ⟨138, orb_s138, orb_s139, by decide, orb_eq_138, rfl,
        3, [(.O, 2)], rfl, by decide, ⟨(.WR, 3), rfl⟩⟩,
      fun m => by
        cases m
        · exact ⟨1, orb_s1, by decide, orb_eq_1, rfl⟩
        · exact ⟨31, orb_s31, by decide, orb_eq_31, rfl⟩
        · exact ⟨0, orb_s0, by decide, orb_eq_0, rfl⟩
        · exact ⟨2, orb_s2, by decide, orb_eq_2, rfl⟩
        · exact ⟨9, orb_s9, by decide, orb_eq_9, rfl⟩
        · exact ⟨49, orb_s49, by decide, orb_eq_49, rfl⟩⟩⟩

-- END GOAL STATEMENT

end BusyBeaver.M_1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_HHH1LA
