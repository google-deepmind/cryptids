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
# Busy Beaver Machine `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_HHH1LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-! ### 1. Finite Enums, Structural Guard (`guardSpec`), and Pure Computable `stepStack` -/

/-- Five canonical macro-modes (`1..6`, eliminating TM state `E = 4`). -/
inductive StackMode where
  | mAR
  | mBR
  | mCR
  | mDL
  | mFL
  deriving DecidableEq, Repr

/-- Left half-tape word-run tokens (`L0 = [0]`, `L1 = [1]`, `LW = [0, 1, 1, 1]`). -/
inductive TokL where
  | L0
  | L1
  | LW
  deriving DecidableEq, Repr

/-- Right half-tape word-run tokens (`R0 = [0]`, `R1 = [1]`, `RW = [0, 1]`). -/
inductive TokR where
  | R0
  | R1
  | RW
  deriving DecidableEq, Repr

/-- Pure computable bit-step transition of the 17-state bottom-up regular guard on `L`
    (`ndDfaStates = 16`, state `4` = absorbing sink for `[0, 0, 0, 1, 0]`). -/
def stepBitL (b : Fin 2) (q : Fin 17) : Fin 17 :=
  if b == 1 then
    match q.val with
    | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 6 | 4 => 4 | 5 => 6
    | 6 => 8 | 7 => 10 | 8 => 11 | 9 => 4 | 10 => 3 | 11 => 11
    | 12 => 14 | 13 => 6 | 14 => 15 | 15 => 16 | _ => 11
  else
    match q.val with
    | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5
    | 6 => 7 | 7 => 9 | 8 => 5 | 9 => 4 | 10 => 2 | 11 => 12
    | 12 => 13 | 13 => 5 | 14 => 7 | 15 => 5 | _ => 12

/-- Pure computable 4-class summary of the dense right stack head (`0`: `[]`, `1`: `[(.R1, 0)]`,
    `2`: starts with `R0`/`RW`, `3`: starts with `1, 1...` or `1, 0...`). -/
def rKeyTag : List (TokR × WordStackCountTag) → Fin 4
  | [] => 0
  | [(.R1, (⟨0, _⟩, _))] => 1
  | (.R0, _) :: _ => 2
  | (.RW, _) :: _ => 2
  | _ => 3

/-- Maps `(mode, rKeyTag)` to one of the 10 acceptance bitmask indices in `Fin 17`. -/
def seedTableL (m : StackMode) (rk : Fin 4) : Fin 17 :=
  match m, rk.val with
  | .mAR, 0 => 1 | .mAR, 1 => 1 | .mAR, 2 => 1 | .mAR, _ => 3
  | .mBR, 0 => 5 | .mBR, 1 => 6 | .mBR, 2 => 4 | .mBR, _ => 8
  | .mCR, _ => 7
  | .mDL, 0 => 2 | .mDL, 1 => 0 | .mDL, 2 => 3 | .mDL, _ => 9
  | .mFL, 0 => 0 | .mFL, 1 => 7 | .mFL, 2 => 0 | .mFL, _ => 7

/-- Exact 17-bit acceptance masks for seed indices `0..9` (bit `4` is `0` in every mask). -/
def seedMaskL (qs : Fin 17) : ℕ :=
  match qs.val with
  | 0 => 0
  | 1 => 4224
  | 2 => 12929
  | 3 => 12965
  | 4 => 17408
  | 5 => 17410
  | 6 => 52482
  | 7 => 84032
  | 8 => 118082
  | 9 => 130539
  | _ => 0

/-- Pure computable data-driven guard (`ndDfaStates = 16`, 17-state `.leftSide` bottom-up DFA).
    Strictly isolated from `stepStack` and `target_tm` (`ComparatorMain` Check 8l). -/
def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 16 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL := fun f₁ f₂ _ =>
    f₁.1 != f₂.1 && !(f₁.1 == .L0 && f₂.1 == .L1 &&
      match f₂.2.1.val with | 0 | 1 => false | _ => true)
  winOkR := fun f₁ f₂ _ =>
    f₁.1 != f₂.1 && !(f₁.1 == .R0 && f₂.1 == .R1)
  tailOkL := fun f => f.1 != .L0
  tailOkR := fun f => f.1 != .R0
  dfa := .leftSide {
    topDown := false
    seed := fun m td _ => seedTableL m (rKeyTag td)
    step := fun q f =>
      let w : List (Fin 2) := match f.1 with | .L0 => [0] | .L1 => [1] | .LW => [0, 1, 1, 1]
      (w ^ (f.2.1.val + 1)).foldr stepBitL q
    acc := fun qs qt => ((seedMaskL qs >>> qt.val) &&& 1) == 1
  }

/-! #### Pure Symbolic Half-Tape Smart Constructors (Isolated from `guardSpec` and `target_tm`) -/

def push1L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | k + 1, L => (.L1, k) :: L

def pushLWs : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.LW, d) :: rest => (.LW, d + k + 1) :: rest
  | k + 1, L => (.LW, k) :: L

def push0L : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | _ + 1, [] => []
  | k + 1, (.L0, d) :: rest => (.L0, d + k + 1) :: rest
  | k + 1, (.LW, d) :: rest => (.L0, k) :: (.LW, d) :: rest
  | k + 1, (.L1, 0) :: rest => (.L0, k) :: (.L1, 0) :: rest
  | k + 1, (.L1, 1) :: rest => (.L0, k) :: (.L1, 1) :: rest
  | k + 1, (.L1, d' + 2) :: rest =>
      let tail1 := match d' with | 0 => rest | m + 1 => (.L1, m) :: rest
      let body := pushLWs 1 tail1
      match k with
      | 0 => body
      | k' + 1 => (.L0, k') :: body

def push1R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | k + 1, R => (.R1, k) :: R

def pushRWs : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.RW, d) :: rest => (.RW, d + k + 1) :: rest
  | k + 1, R => (.RW, k) :: R

def push0R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _ + 1, [] => []
  | k + 1, (.R0, d) :: rest => (.R0, d + k + 1) :: rest
  | k + 1, (.RW, d) :: rest => (.R0, k) :: (.RW, d) :: rest
  | k + 1, (.R1, d) :: rest =>
      let tail1 := match d with | 0 => rest | d' + 1 => (.R1, d') :: rest
      let body := pushRWs 1 tail1
      match k with
      | 0 => body
      | k' + 1 => (.R0, k') :: body

def push1101R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, R => push1R 2 (pushRWs 1 (push1101R n R))

/-- Pure computable one-sided word-stack macro-step function (`stepStack`).
    Strictly isolated from `guardSpec` and `target_tm` (`ComparatorMain` Check 8l). -/
def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => some ⟨.mBR, push1L 1 s.L, []⟩
    | (.RW, d) :: Rt =>
      if d % 2 == 1 then
        let k := (d + 1) / 2
        some ⟨.mAR, pushLWs k s.L, Rt⟩
      else
        let k := d / 2
        some ⟨.mBR, push1L 1 (pushLWs k s.L), push1R 1 Rt⟩
    | (.R1, d) :: Rt =>
      let tailR := match d with | 0 => Rt | d' + 1 => (.R1, d') :: Rt
      some ⟨.mDL, s.L, push0R 1 tailR⟩
    | (.R0, 0) :: Rt => some ⟨.mBR, push1L 1 s.L, Rt⟩
    | (.R0, d' + 1) :: Rt =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], push1R 1 ((.R0, d') :: Rt)⟩
      | _ :: _ => some ⟨.mDL, push0L 1 s.L, (.R0, d') :: Rt⟩
  | .mBR =>
    match s.R with
    | [] =>
      match s.L with
      | (.L1, dL) :: Lt =>
        let tailL := match dL with | 0 => Lt | m + 1 => (.L1, m) :: Lt
        some ⟨.mDL, push0L 1 tailL, []⟩
      | _ => none
    | (.R0, d) :: Rt =>
      match s.L with
      | (.L1, dL) :: Lt =>
        let tailL := match dL with | 0 => Lt | m + 1 => (.L1, m) :: Lt
        some ⟨.mDL, push0L 1 tailL, (.R0, d) :: Rt⟩
      | _ => none
    | (.RW, d) :: Rt =>
      match s.L with
      | (.L1, dL) :: Lt =>
        let tailL := match dL with | 0 => Lt | m + 1 => (.L1, m) :: Lt
        some ⟨.mDL, push0L 1 tailL, (.RW, d) :: Rt⟩
      | _ => none
    | (.R1, d) :: Rt =>
      let L_mid := push1L 1 (push0L d (push1L 1 s.L))
      match Rt with
      | [] => some ⟨.mCR, L_mid, []⟩
      | (.R0, 0) :: Rt2 => some ⟨.mCR, L_mid, Rt2⟩
      | (.R0, d2' + 1) :: Rt2 =>
        let tailR2 := match d2' with | 0 => Rt2 | m + 1 => (.R0, m) :: Rt2
        some ⟨.mFL, L_mid, push1R 1 tailR2⟩
      | (.RW, 0) :: Rt2 => some ⟨.mCR, L_mid, push1R 1 Rt2⟩
      | (.RW, dw + 1) :: Rt2 =>
        let L_mid2 := push0L 1 L_mid
        if dw % 2 == 1 then
          let k := (dw + 1) / 2
          some ⟨.mAR, pushLWs k L_mid2, Rt2⟩
        else
          let k := dw / 2
          some ⟨.mBR, push1L 1 (pushLWs k L_mid2), push1R 1 Rt2⟩
      | (.R1, d2) :: Rt2 => some ⟨.mCR, L_mid, (.R1, d2) :: Rt2⟩
  | .mCR =>
    match s.R with
    | [] => some ⟨.mFL, s.L, [(.R1, 0)]⟩
    | (.R0, d) :: Rt =>
      let tailR := match d with | 0 => Rt | d' + 1 => (.R0, d') :: Rt
      some ⟨.mFL, s.L, push1R 1 tailR⟩
    | (.RW, d) :: Rt =>
      let tailR := match d with | 0 => Rt | d' + 1 => (.RW, d') :: Rt
      some ⟨.mFL, s.L, push1R 2 tailR⟩
    | (.R1, 0) :: Rt => some ⟨.mAR, push0L 1 s.L, Rt⟩
    | (.R1, 1) :: Rt =>
      some ⟨.mDL, push0L 1 s.L, push0R 1 Rt⟩
    | (.R1, 2) :: Rt =>
      some ⟨.mDL, push0L 1 s.L, push0R 1 ((.R1, 0) :: Rt)⟩
    | (.R1, d'' + 3) :: Rt =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], push1R 1 (push0R 1 ((.R1, d'' + 1) :: Rt))⟩
      | _ :: _ => some ⟨.mDL, push0L 1 s.L, push0R 1 ((.R1, d'' + 1) :: Rt)⟩
  | .mDL =>
    match s.L with
    | [] =>
      match s.R with
      | (.RW, d'' + 2) :: Rt =>
        if d'' % 2 == 0 then
          some ⟨.mAR, [(.LW, (d'' + 2) / 2)], Rt⟩
        else
          some ⟨.mBR, [(.L1, 0)], push1R 1 ((.RW, d'' + 2) :: Rt)⟩
      | R => some ⟨.mBR, [(.L1, 0)], push1R 1 R⟩
    | (.LW, d) :: Lt => some ⟨.mDL, Lt, push1101R (d + 1) s.R⟩
    | (.L1, d) :: Lt => some ⟨.mDL, Lt, push1R (d + 1) s.R⟩
    | (.L0, 0) :: Lt =>
      match Lt with
      | (.L1, d2) :: Lt2 => some ⟨.mDL, Lt2, push1R d2 (pushRWs 1 s.R)⟩
      | (.LW, d2) :: Lt2 =>
        let tailLW := match d2 with | 0 => Lt2 | m + 1 => (.LW, m) :: Lt2
        some ⟨.mBR, push1L 4 tailLW, push1R 1 s.R⟩
      | _ => some ⟨.mBR, [(.L1, 0)], push1R 1 s.R⟩
    | (.L0, d' + 1) :: Lt =>
      let tailL := match d' with | 0 => Lt | m + 1 => (.L0, m) :: Lt
      match s.R with
      | (.RW, dr'' + 2) :: Rt =>
        if dr'' % 2 == 0 then
          some ⟨.mAR, pushLWs ((dr'' + 2) / 2 + 1) tailL, Rt⟩
        else
          some ⟨.mBR, push1L 1 (push0L d' Lt), push1R 1 ((.RW, dr'' + 2) :: Rt)⟩
      | R => some ⟨.mBR, push1L 1 (push0L d' Lt), push1R 1 R⟩
  | .mFL =>
    match s.L with
    | (.L1, d' + 1) :: Lt =>
      let tailL := match d' with | 0 => Lt | m + 1 => (.L1, m) :: Lt
      some ⟨.mAR, push0L 1 tailL, push1R 1 s.R⟩
    | (.L1, 0) :: (.LW, d2) :: Lt2 =>
      let tailLW := match d2 with | 0 => Lt2 | m + 1 => (.LW, m) :: Lt2
      some ⟨.mAR, push0L 1 (push1L 1 tailLW), push1R 3 s.R⟩
    | (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: Lt3 =>
      some ⟨.mFL, (.L1, 0) :: Lt3, push1R 2 s.R⟩
    | (.L1, 0) :: (.L0, 0) :: (.L1, d3' + 1) :: Lt3 =>
      let tail3 := match d3' with | 0 => Lt3 | m + 1 => (.L1, m) :: Lt3
      some ⟨.mAR, push0L 1 tail3, push1R 3 s.R⟩
    | _ => none

/-! ### 2. Stack Specs, Mode Views, Decoding, and Membership Predicate -/

def specL : GuardedStackSpec (Fin 2) TokL where
  word := fun
    | .L0 => [0]
    | .L1 => [1]
    | .LW => [0, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word := fun
    | .R0 => [0]
    | .R1 => [1]
    | .RW => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAR => true
  | .mBR => true
  | .mCR => true
  | .mDL => false
  | .mFL => false

def modePfxL : StackMode → List (Fin 2) := fun _ => []

def modePfxR : StackMode → List (Fin 2) := fun _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let lbL := encGuardedHalf specL s.L
  let lbR := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => lbL {{0}}> lbR
  | .mBR => lbL {{1}}> lbR
  | .mCR => lbL {{2}}> lbR
  | .mDL => lbL <{{3}} lbR
  | .mFL => lbL <{{5}} lbR

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

/-! ### 3. Guard Decomposition, Exact Bit-Level DFA, Smart Constructors, Nowhere-Density, Injectivity & Hygiene -/

private def wfL (L : List (TokL × ℕ)) : Prop :=
  checkWordStackWindows guardSpec.winOkL L = true ∧
  checkWordStackTail guardSpec.tailOkL L = true

private def wfR (R : List (TokR × ℕ)) : Prop :=
  checkWordStackWindows guardSpec.winOkR R = true ∧
  checkWordStackTail guardSpec.tailOkR R = true

private def rKeyR : List (TokR × ℕ) → Fin 4
  | [] => 0
  | [(.R1, 0)] => 1
  | (.R0, _) :: _ => 2
  | (.RW, _) :: _ => 2
  | _ => 3

private theorem rKeyTag_eq_rKeyR (R : List (TokR × ℕ)) :
    rKeyTag ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)) = rKeyR R := by
  cases R with
  | nil => rfl
  | cons f1 r1 =>
    rcases f1 with ⟨t1, d1⟩
    cases t1 with
    | R0 => rfl
    | RW => rfl
    | R1 =>
      rcases d1 with _ | _ | _ | _ | m4
      · cases r1 <;> rfl
      · cases r1 <;> rfl
      · cases r1 <;> rfl
      · cases r1 <;> rfl
      · have htag : tagWordStackCount (m4 + 4) = ((4 : Fin 5), decide ((m4 + 4) % 2 = 0)) :=
          Prod.ext (Fin.ext (Nat.min_eq_right (by omega))) rfl
        cases r1 with
        | nil => simp only [List.take, List.map, htag]; rfl
        | cons f2 r2 =>
          have hm : ((TokR.R1, m4 + 4) :: f2 :: r2).take 4 =
              (TokR.R1, m4 + 4) :: f2 :: r2.take 2 := rfl
          rw [hm, List.map_cons, List.map_cons, htag]
          rfl

private theorem list_pow_zero {α : Type*} (w : List α) : (w ^ (0 : ℕ)) = [] := rfl
private theorem list_pow_succ {α : Type*} (w : List α) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl
private theorem list_pow_add {α : Type*} (w : List α) : ∀ m n : ℕ, w ^ (m + n) = w ^ m ++ w ^ n
  | 0, _ => by simp [list_pow_zero]
  | m + 1, n => by
    rw [Nat.succ_add, list_pow_succ, list_pow_succ, List.append_assoc, list_pow_add w m n]
private theorem list_pow_one {α : Type*} (w : List α) : w ^ (1 : ℕ) = w := by
  simp [list_pow_succ, list_pow_zero]
private theorem list_pow_succ' {α : Type*} (w : List α) (n : ℕ) : w ^ (n + 1) = w ^ n ++ w := by
  have := list_pow_add w n 1
  rwa [list_pow_one] at this
private theorem list_pow_length {α : Type*} (w : List α) : ∀ n : ℕ, (w ^ n).length = n * w.length
  | 0 => by simp [list_pow_zero]
  | n + 1 => by
    rw [list_pow_succ, List.length_append, list_pow_length w n, Nat.succ_mul, Nat.add_comm]

private theorem lbAppend_append (xs ys : List (Fin 2)) (lb : ListBlank (Fin 2)) :
    (xs ++ ys) +> lb = xs +> (ys +> lb) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (ListBlank.cons b) ih

private theorem lbPre_zeros_default : ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> default = default
  | 0 => rfl
  | n + 1 => by
    change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> default) = default
    rw [lbPre_zeros_default n]; exact ListBlank.cons_zero_default

private theorem encL_nil : encGuardedHalf specL [] = default := rfl
private theorem encL_cons (t : TokL) (d : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL ((t, d) :: L) = (specL.word t ^ (d + 1)) +> encGuardedHalf specL L := by
  simp only [encGuardedHalf, specL, Nat.one_mul]
private theorem encR_nil : encGuardedHalf specR [] = default := rfl
private theorem encR_cons (t : TokR) (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((t, d) :: R) = (specR.word t ^ (d + 1)) +> encGuardedHalf specR R := by
  simp only [encGuardedHalf, specR, Nat.one_mul]

private def flatL : List (TokL × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest => ((specL.word t) ^ (d + 1)) ++ flatL rest

private def flatR : List (TokR × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest => ((specR.word t) ^ (d + 1)) ++ flatR rest

private theorem encL_eq_flatL : ∀ L : List (TokL × ℕ),
    encGuardedHalf specL L = flatL L +> default
  | [] => rfl
  | (t, d) :: rest => by
    rw [encL_cons, flatL, lbAppend_append, encL_eq_flatL rest]

private theorem encR_eq_flatR : ∀ R : List (TokR × ℕ),
    encGuardedHalf specR R = flatR R +> default
  | [] => rfl
  | (t, d) :: rest => by
    rw [encR_cons, flatR, lbAppend_append, encR_eq_flatR rest]

private def listDfa (xs : List (Fin 2)) (q : Fin 17) : Fin 17 :=
  xs.foldr stepBitL q

private theorem listDfa_nil (q : Fin 17) : listDfa [] q = q := rfl
private theorem listDfa_cons (b : Fin 2) (xs : List (Fin 2)) (q : Fin 17) :
    listDfa (b :: xs) q = stepBitL b (listDfa xs q) := rfl
private theorem listDfa_append (xs ys : List (Fin 2)) (q : Fin 17) :
    listDfa (xs ++ ys) q = listDfa xs (listDfa ys q) :=
  List.foldr_append

private theorem word_pow5_idem :
    ∀ (t : TokL) (q : Fin 17),
      listDfa (specL.word t) (listDfa ((specL.word t) ^ 5) q) =
        listDfa ((specL.word t) ^ 5) q := by
  intro t
  cases t <;> decide

private theorem word_pow_add5 (t : TokL) (q : Fin 17) :
    ∀ k : ℕ, listDfa ((specL.word t) ^ (k + 5)) q = listDfa ((specL.word t) ^ 5) q
  | 0 => rfl
  | k + 1 => by
    rw [Nat.succ_add, list_pow_succ, listDfa_append, word_pow_add5 t q k, word_pow5_idem]

private theorem dfaStep_eq_listDfa (t : TokL) (d : ℕ) (q : Fin 17) :
    (((match t with | .L0 => ([0] : List (Fin 2)) | .L1 => [1] | .LW => [0, 1, 1, 1]) ^
      ((tagWordStackCount d).1.val + 1))).foldr stepBitL q =
    listDfa ((specL.word t) ^ (d + 1)) q := by
  have hw : (match t with | .L0 => ([0] : List (Fin 2)) | .L1 => [1] | .LW => [0, 1, 1, 1]) =
      specL.word t := by cases t <;> rfl
  rw [hw]
  change listDfa ((specL.word t) ^ (min d 4 + 1)) q = listDfa ((specL.word t) ^ (d + 1)) q
  by_cases hd : d ≤ 4
  · rw [Nat.min_eq_left hd]
  · have hm : min d 4 + 1 = 5 := by omega
    have hsplit : d + 1 = (d - 4) + 5 := by omega
    rw [hm, hsplit]
    exact (word_pow_add5 t q (d - 4)).symm

private def qTopL (L : List (TokL × ℕ)) : Fin 17 :=
  listDfa (flatL L) 0

private theorem dfaFold_eq_qTopL : ∀ L : List (TokL × ℕ),
    L.foldr (fun (f : TokL × ℕ) (q : Fin 17) =>
      List.foldr stepBitL q
        ((match f.1 with | .L0 => ([0] : List (Fin 2)) | .L1 => [1] | .LW => [0, 1, 1, 1]) ^
          ((tagWordStackCount f.2).1.val + 1))) (0 : Fin 17) = qTopL L
  | [] => rfl
  | (t, d) :: rest => by
    dsimp only [List.foldr]
    rw [dfaFold_eq_qTopL rest, dfaStep_eq_listDfa t d (qTopL rest)]
    unfold qTopL
    rw [flatL, listDfa_append]

private theorem listDfa_zeros_eq_zero : ∀ {xs : List (Fin 2)},
    xs +> (default : ListBlank (Fin 2)) = default → listDfa xs 0 = 0
  | [], _ => rfl
  | b :: xr, h => by
    have hcons : ListBlank.cons b (xr +> (default : ListBlank (Fin 2))) = default := h
    have hb : b = 0 := by
      have hh := congrArg ListBlank.head hcons
      rw [ListBlank.head_cons] at hh
      exact hh.trans (ListBlank.head_mk [])
    have ht : xr +> (default : ListBlank (Fin 2)) = default := by
      have htl := congrArg ListBlank.tail hcons
      rw [ListBlank.tail_cons] at htl
      exact htl.trans (ListBlank.tail_mk [])
    subst hb
    rw [listDfa_cons, listDfa_zeros_eq_zero ht]
    rfl

private theorem listDfa_eq_of_lb_eq : ∀ {xs ys : List (Fin 2)},
    xs +> (default : ListBlank (Fin 2)) = ys +> default → listDfa xs 0 = listDfa ys 0
  | [], ys, h => (listDfa_zeros_eq_zero h.symm).symm
  | a :: xr, [], h => listDfa_zeros_eq_zero h
  | a :: xr, b :: yr, h => by
    have hab : a = b := by
      have := congrArg ListBlank.head h
      simpa using this
    have htail : xr +> (default : ListBlank (Fin 2)) = yr +> default := by
      have := congrArg ListBlank.tail h
      simpa using this
    subst hab
    rw [listDfa_cons, listDfa_cons, listDfa_eq_of_lb_eq htail]

private def accL (m : StackMode) (rk : Fin 4) (q : Fin 17) : Bool :=
  ((seedMaskL (seedTableL m rk) >>> q.val) &&& 1) == 1

private theorem evalDfa_eq_accL (m : StackMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (match guardSpec.dfa with
     | .leftSide dfaL => evalOneSidedDfa dfaL m L R
     | .rightSide dfaR => evalOneSidedDfa dfaR m R L) =
    accL m (rKeyR R) (qTopL L) := by
  change accL m (rKeyTag ((R.take 4).map fun f => (f.1, tagWordStackCount f.2)))
    (L.foldr (fun (f : TokL × ℕ) (q : Fin 17) =>
      List.foldr stepBitL q
        ((match f.1 with | .L0 => ([0] : List (Fin 2)) | .L1 => [1] | .LW => [0, 1, 1, 1]) ^
          ((tagWordStackCount f.2).1.val + 1))) (0 : Fin 17)) =
    accL m (rKeyR R) (qTopL L)
  rw [rKeyTag_eq_rKeyR R, dfaFold_eq_qTopL L]

private theorem evalOneSidedValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      wfL s.L ∧ wfR s.R ∧ accL s.mode (rKeyR s.R) (qTopL s.L) = true := by
  have hb : evalOneSidedValid guardSpec s =
      (checkWordStackWindows guardSpec.winOkL s.L &&
       checkWordStackWindows guardSpec.winOkR s.R &&
       checkWordStackTail guardSpec.tailOkL s.L &&
       checkWordStackTail guardSpec.tailOkR s.R &&
       accL s.mode (rKeyR s.R) (qTopL s.L)) := by
    have hd := evalDfa_eq_accL s.mode s.L s.R
    dsimp only [guardSpec] at hd
    dsimp only [evalOneSidedValid, guardSpec]
    rw [hd]
    simp only [Bool.true_and]
  rw [hb]
  simp only [wfL, wfR, Bool.and_eq_true]
  exact ⟨fun ⟨⟨⟨⟨hwL, hwR⟩, htL⟩, htR⟩, ha⟩ => ⟨⟨hwL, htL⟩, ⟨hwR, htR⟩, ha⟩,
         fun ⟨⟨hwL, htL⟩, ⟨hwR, htR⟩, ha⟩ => ⟨⟨⟨⟨hwL, hwR⟩, htL⟩, htR⟩, ha⟩⟩

/-! #### Stabilization Lemmas for `0^n`, `1^n`, and `[0, 1, 1, 1]^n` -/

private theorem ldfa_zero_idem : ∀ q : Fin 17,
    stepBitL 0 (listDfa [0, 0, 0] q) = listDfa [0, 0, 0] q := by decide

private theorem ldfa_zeros_ge3 (q : Fin 17) : ∀ k : ℕ,
    listDfa (([0] : List (Fin 2)) ^ (k + 3)) q = listDfa [0, 0, 0] q
  | 0 => rfl
  | k + 1 => by
    rw [Nat.succ_add, list_pow_succ, listDfa_append, ldfa_zeros_ge3 q k]; exact ldfa_zero_idem q

private theorem ldfa_one_idem : ∀ q : Fin 17,
    stepBitL 1 (listDfa [1, 1, 1, 1, 1] q) = listDfa [1, 1, 1, 1, 1] q := by decide

private theorem ldfa_ones_ge5 (q : Fin 17) : ∀ k : ℕ,
    listDfa (([1] : List (Fin 2)) ^ (k + 5)) q = listDfa [1, 1, 1, 1, 1] q
  | 0 => rfl
  | k + 1 => by
    rw [Nat.succ_add, list_pow_succ, listDfa_append, ldfa_ones_ge5 q k]; exact ldfa_one_idem q

private theorem ldfa_lw_idem : ∀ q : Fin 17,
    listDfa [0, 1, 1, 1] (listDfa ((([0, 1, 1, 1] : List (Fin 2)) ^ 2)) q) =
      listDfa ((([0, 1, 1, 1] : List (Fin 2)) ^ 2)) q := by decide

private theorem ldfa_lw_ge2 (q : Fin 17) : ∀ k : ℕ,
    listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (k + 2)) q =
      listDfa ((([0, 1, 1, 1] : List (Fin 2)) ^ 2)) q
  | 0 => rfl
  | k + 1 => by
    rw [Nat.succ_add, list_pow_succ, listDfa_append, ldfa_lw_ge2 q k]; exact ldfa_lw_idem q

/-! #### `wfL` / `wfR` Structural Decomposition & Smart Constructor Laws -/

private theorem tag_ge2_iff (d : ℕ) :
    (match (tagWordStackCount d).1.val with | 0 | 1 => false | _ => true) = true ↔ 2 ≤ d := by
  cases d with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ m2 =>
      have hm : min (m2 + 2) 4 = min m2 2 + 2 := by omega
      simp [tagWordStackCount, hm]

private theorem wfL_cons_head {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : wfL ((t₁, d₁) :: (t₂, d₂) :: rest)) :
    t₁ ≠ t₂ ∧ ¬ (t₁ = .L0 ∧ t₂ = .L1 ∧ 2 ≤ d₂) ∧ wfL ((t₂, d₂) :: rest) := by
  rcases h with ⟨hw, ht⟩
  have hwrest := OneSidedWordStack.checkWordStackWindows_tail _ hw
  have hloc : guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
      (match rest with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
    cases rest with
    | nil => exact hw
    | cons _ _ => simp only [checkWordStackWindows, Bool.and_eq_true] at hw; exact hw.1
  dsimp only [guardSpec] at hloc
  simp only [Bool.and_eq_true] at hloc
  rcases hloc with ⟨hne_b, hno_b⟩
  refine ⟨bne_iff_ne.mp hne_b, ?_, hwrest, ht⟩
  rintro ⟨rfl, rfl, hd2⟩
  have htag := (tag_ge2_iff d₂).mpr hd2
  simp [htag] at hno_b

private theorem wfL_mk_cons {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (hne : t₁ ≠ t₂) (hno : ¬ (t₁ = .L0 ∧ t₂ = .L1 ∧ 2 ≤ d₂))
    (h : wfL ((t₂, d₂) :: rest)) :
    wfL ((t₁, d₁) :: (t₂, d₂) :: rest) := by
  have hloc : ∀ opt, guardSpec.winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt = true := by
    intro opt
    dsimp only [guardSpec]
    have hb1 : (t₁ != t₂) = true := bne_iff_ne.mpr hne
    have hb2 : (t₁ == .L0 && t₂ == .L1 &&
        match (tagWordStackCount d₂).1.val with | 0 | 1 => false | _ => true) = false := by
      cases hb : (t₁ == .L0 && t₂ == .L1 &&
          match (tagWordStackCount d₂).1.val with | 0 | 1 => false | _ => true) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true] at hb
        rcases hb with ⟨⟨h1, h2⟩, hm⟩
        exact absurd ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, (tag_ge2_iff d₂).mp hm⟩ hno
    simp [hb1, hb2]
  rcases h with ⟨hw, ht⟩
  refine ⟨?_, ht⟩
  cases rest with
  | nil => exact hloc none
  | cons _ _ => simp only [checkWordStackWindows, hloc _, hw, Bool.and_self]

private theorem wfL_singleton_ne_L0 {t : TokL} {d : ℕ} (h : wfL [(t, d)]) : t ≠ .L0 :=
  bne_iff_ne.mp h.2

private theorem wfL_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)} (h : wfL (f :: rest)) : wfL rest := by
  cases rest with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => exact (wfL_cons_head h).2.2

private theorem wfR_cons_head {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : wfR ((t₁, d₁) :: (t₂, d₂) :: rest)) :
    t₁ ≠ t₂ ∧ ¬ (t₁ = .R0 ∧ t₂ = .R1) ∧ wfR ((t₂, d₂) :: rest) := by
  rcases h with ⟨hw, ht⟩
  have hwrest := OneSidedWordStack.checkWordStackWindows_tail _ hw
  have hloc : guardSpec.winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
      (match rest with | [] => none | f :: _ => some (f.1, tagWordStackCount f.2)) = true := by
    cases rest with
    | nil => exact hw
    | cons _ _ => simp only [checkWordStackWindows, Bool.and_eq_true] at hw; exact hw.1
  dsimp only [guardSpec] at hloc
  simp only [Bool.and_eq_true] at hloc
  rcases hloc with ⟨hne_b, hno_b⟩
  refine ⟨bne_iff_ne.mp hne_b, ?_, hwrest, ht⟩
  rintro ⟨rfl, rfl⟩
  simp at hno_b

private theorem wfR_mk_cons {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (hne : t₁ ≠ t₂) (hno : ¬ (t₁ = .R0 ∧ t₂ = .R1))
    (h : wfR ((t₂, d₂) :: rest)) :
    wfR ((t₁, d₁) :: (t₂, d₂) :: rest) := by
  have hloc : ∀ opt, guardSpec.winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt = true := by
    intro opt
    dsimp only [guardSpec]
    have hb1 : (t₁ != t₂) = true := bne_iff_ne.mpr hne
    have hb2 : (t₁ == .R0 && t₂ == .R1) = false := by
      cases t₁ <;> cases t₂ <;> simp_all
    simp [hb1, hb2]
  rcases h with ⟨hw, ht⟩
  refine ⟨?_, ht⟩
  cases rest with
  | nil => exact hloc none
  | cons _ _ => simp only [checkWordStackWindows, hloc _, hw, Bool.and_self]

private theorem wfR_singleton_ne_R0 {t : TokR} {d : ℕ} (h : wfR [(t, d)]) : t ≠ .R0 :=
  bne_iff_ne.mp h.2

private theorem wfR_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)} (h : wfR (f :: rest)) : wfR rest := by
  cases rest with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => exact (wfR_cons_head h).2.2

private theorem push1L_wf (k : ℕ) {L : List (TokL × ℕ)} (h : wfL L) : wfL (push1L k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => exact wfL_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) h
      | LW => exact wfL_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) h
      | L1 =>
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => exact wfL_mk_cons (wfL_cons_head h).1 (fun ⟨hc, _⟩ => by cases hc) (wfL_cons_head h).2.2

private theorem pushLWs_wf (k : ℕ) {L : List (TokL × ℕ)} (h : wfL L) : wfL (pushLWs k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => exact wfL_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) h
      | L1 => exact wfL_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) h
      | LW =>
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => exact wfL_mk_cons (wfL_cons_head h).1 (fun ⟨hc, _⟩ => by cases hc) (wfL_cons_head h).2.2

private theorem push0L_wf (k : ℕ) {L : List (TokL × ℕ)} (h : wfL L) : wfL (push0L k L) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases L with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
        cases rest with
        | nil => exact absurd rfl (wfL_singleton_ne_L0 h)
        | cons _ _ =>
          rcases wfL_cons_head h with ⟨hne, hno, ht⟩
          exact wfL_mk_cons hne hno ht
      | LW => exact wfL_mk_cons (by decide) (fun ⟨_, hc, _⟩ => by cases hc) h
      | L1 =>
        cases d with
        | zero => exact wfL_mk_cons (by decide) (fun ⟨_, _, hd⟩ => by omega) h
        | succ d1 =>
          cases d1 with
          | zero => exact wfL_mk_cons (by decide) (fun ⟨_, _, hd⟩ => by omega) h
          | succ d' =>
            dsimp only [push0L]
            set tail1 := match d' with | 0 => rest | m + 1 => (.L1, m) :: rest
            have htail1 : wfL tail1 := by
              cases d' with
              | zero => exact wfL_tail h
              | succ m =>
                cases rest with
                | nil => exact ⟨rfl, rfl⟩
                | cons _ _ => exact wfL_mk_cons (wfL_cons_head h).1 (fun ⟨hc, _⟩ => by cases hc) (wfL_cons_head h).2.2
            have hbody : wfL (pushLWs 1 tail1) := pushLWs_wf 1 htail1
            have hhd : ∃ dw r', pushLWs 1 tail1 = (.LW, dw) :: r' := by
              cases tail1 with
              | nil => exact ⟨0, [], rfl⟩
              | cons g rg => rcases g with ⟨tg, dg⟩; cases tg <;> exact ⟨_, _, rfl⟩
            cases k' with
            | zero => exact hbody
            | succ k'' =>
              rcases hhd with ⟨dw, r', heq⟩
              rw [heq] at hbody ⊢
              exact wfL_mk_cons (by decide) (fun ⟨_, hc, _⟩ => by cases hc) hbody

private theorem push1R_wf (k : ℕ) {R : List (TokR × ℕ)} (h : wfR R) : wfR (push1R k R) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => exact wfR_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) h
      | RW => exact wfR_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) h
      | R1 =>
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => exact wfR_mk_cons (wfR_cons_head h).1 (fun ⟨hc, _⟩ => by cases hc) (wfR_cons_head h).2.2

private theorem pushRWs_wf (k : ℕ) {R : List (TokR × ℕ)} (h : wfR R) : wfR (pushRWs k R) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => exact wfR_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) h
      | R1 => exact wfR_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) h
      | RW =>
        cases rest with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => exact wfR_mk_cons (wfR_cons_head h).1 (fun ⟨hc, _⟩ => by cases hc) (wfR_cons_head h).2.2

private theorem push0R_wf (k : ℕ) {R : List (TokR × ℕ)} (h : wfR R) : wfR (push0R k R) := by
  cases k with
  | zero => exact h
  | succ k' =>
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
        cases rest with
        | nil => exact absurd rfl (wfR_singleton_ne_R0 h)
        | cons _ _ =>
          rcases wfR_cons_head h with ⟨hne, hno, ht⟩
          exact wfR_mk_cons hne hno ht
      | RW => exact wfR_mk_cons (by decide) (fun ⟨_, hc⟩ => by cases hc) h
      | R1 =>
        dsimp only [push0R]
        set tail1 := match d with | 0 => rest | d' + 1 => (.R1, d') :: rest
        have htail1 : wfR tail1 := by
          cases d with
          | zero => exact wfR_tail h
          | succ d' =>
            cases rest with
            | nil => exact ⟨rfl, rfl⟩
            | cons _ _ => exact wfR_mk_cons (wfR_cons_head h).1 (fun ⟨hc, _⟩ => by cases hc) (wfR_cons_head h).2.2
        have hbody : wfR (pushRWs 1 tail1) := pushRWs_wf 1 htail1
        have hhd : ∃ dw r', pushRWs 1 tail1 = (.RW, dw) :: r' := by
          cases tail1 with
          | nil => exact ⟨0, [], rfl⟩
          | cons g rg => rcases g with ⟨tg, dg⟩; cases tg <;> exact ⟨_, _, rfl⟩
        cases k' with
        | zero => exact hbody
        | succ k'' =>
          rcases hhd with ⟨dw, r', heq⟩
          rw [heq] at hbody ⊢
          exact wfR_mk_cons (by decide) (fun ⟨_, hc⟩ => by cases hc) hbody

private theorem push1101R_wf : ∀ (n : ℕ) {R : List (TokR × ℕ)}, wfR R → wfR (push1101R n R)
  | 0, _, h => h
  | n + 1, _, h => push1R_wf 2 (pushRWs_wf 1 (push1101R_wf n h))

/-! #### `encGuardedHalf`, `qTopL`, `rKeyR`, and `guardedStackBitLen` Equations -/

private theorem encL_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push1L k L) = (([1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => dsimp only [push1L]; rw [encL_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | LW => dsimp only [push1L]; rw [encL_cons]; rfl
      | L1 =>
        dsimp only [push1L]; rw [encL_cons, encL_cons]; dsimp only [specL]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([1] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest) (by omega)

private theorem encL_pushLWs (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushLWs k L) = (([0, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => dsimp only [pushLWs]; rw [encL_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | L1 => dsimp only [pushLWs]; rw [encL_cons]; rfl
      | LW =>
        dsimp only [pushLWs]; rw [encL_cons, encL_cons]; dsimp only [specL]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([0, 1, 1, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest) (by omega)

private theorem encL_push0L (k : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push0L k L) = (([0] : List (Fin 2)) ^ k) +> encGuardedHalf specL L := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases L with
    | nil => exact (lbPre_zeros_default (k' + 1)).symm
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
        dsimp only [push0L]; rw [encL_cons, encL_cons]; dsimp only [specL]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([0] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest) (by omega)
      | LW => dsimp only [push0L]; rw [encL_cons]; rfl
      | L1 =>
        cases d with
        | zero => dsimp only [push0L]; rw [encL_cons]; rfl
        | succ d1 =>
          cases d1 with
          | zero => dsimp only [push0L]; rw [encL_cons]; rfl
          | succ d' =>
            dsimp only [push0L]
            have htail : [1, 1, 1] +> encGuardedHalf specL (match d' with | 0 => rest | m + 1 => (.L1, m) :: rest) =
                encGuardedHalf specL ((.L1, d' + 2) :: rest) := by
              cases d' with
              | zero => rw [encL_cons]; rfl
              | succ m =>
                rw [encL_cons, encL_cons]; dsimp only [specL]
                have h3 : ([1, 1, 1] : List (Fin 2)) = ([1] : List (Fin 2)) ^ 3 := rfl
                rw [h3, ← lbAppend_append, ← list_pow_add]
                exact congrArg (fun u => (([1] : List (Fin 2)) ^ u) +> encGuardedHalf specL rest) (by omega)
            cases k' with
            | zero =>
              rw [encL_pushLWs, list_pow_one, list_pow_one]
              exact congrArg (ListBlank.cons (0 : Fin 2)) htail
            | succ k'' =>
              rw [encL_cons, encL_pushLWs, list_pow_one]; dsimp only [specL]
              have hsplit : ([0] : List (Fin 2)) ^ (k'' + 2) = (([0] : List (Fin 2)) ^ (k'' + 1)) ++ [0] :=
                list_pow_succ' _ _
              rw [hsplit, lbAppend_append]
              exact congrArg ((([0] : List (Fin 2)) ^ (k'' + 1)) +> ·)
                (congrArg (ListBlank.cons (0 : Fin 2)) htail)

private theorem qTopL_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    qTopL (push1L k L) = listDfa (([1] : List (Fin 2)) ^ k) (qTopL L) := by
  have henc := encL_push1L k L
  rw [encL_eq_flatL, encL_eq_flatL, ← lbAppend_append] at henc
  unfold qTopL
  rw [listDfa_eq_of_lb_eq henc, listDfa_append]

private theorem qTopL_pushLWs (k : ℕ) (L : List (TokL × ℕ)) :
    qTopL (pushLWs k L) = listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ k) (qTopL L) := by
  have henc := encL_pushLWs k L
  rw [encL_eq_flatL, encL_eq_flatL, ← lbAppend_append] at henc
  unfold qTopL
  rw [listDfa_eq_of_lb_eq henc, listDfa_append]

private theorem qTopL_push0L (k : ℕ) (L : List (TokL × ℕ)) :
    qTopL (push0L k L) = listDfa (([0] : List (Fin 2)) ^ k) (qTopL L) := by
  have henc := encL_push0L k L
  rw [encL_eq_flatL, encL_eq_flatL, ← lbAppend_append] at henc
  unfold qTopL
  rw [listDfa_eq_of_lb_eq henc, listDfa_append]

private theorem encR_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push1R k R) = (([1] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil => dsimp only [push1R]; rw [encR_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | RW => dsimp only [push1R]; rw [encR_cons]; rfl
      | R1 =>
        dsimp only [push1R]; rw [encR_cons, encR_cons]; dsimp only [specR]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([1] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest) (by omega)

private theorem encR_pushRWs (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRWs k R) = (([0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil => dsimp only [pushRWs]; rw [encR_cons]; rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | R1 => dsimp only [pushRWs]; rw [encR_cons]; rfl
      | RW =>
        dsimp only [pushRWs]; rw [encR_cons, encR_cons]; dsimp only [specR]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([0, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest) (by omega)

private theorem encR_push0R (k : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push0R k R) = (([0] : List (Fin 2)) ^ k) +> encGuardedHalf specR R := by
  cases k with
  | zero => rfl
  | succ k' =>
    cases R with
    | nil => exact (lbPre_zeros_default (k' + 1)).symm
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
        dsimp only [push0R]; rw [encR_cons, encR_cons]; dsimp only [specR]
        rw [← lbAppend_append, ← list_pow_add]
        exact congrArg (fun u => (([0] : List (Fin 2)) ^ u) +> encGuardedHalf specR rest) (by omega)
      | RW => dsimp only [push0R]; rw [encR_cons]; rfl
      | R1 =>
        dsimp only [push0R]
        have htail : ListBlank.cons (1 : Fin 2)
            (encGuardedHalf specR (match d with | 0 => rest | d' + 1 => (.R1, d') :: rest)) =
            encGuardedHalf specR ((.R1, d) :: rest) := by
          cases d with
          | zero => rw [encR_cons]; rfl
          | succ d' => rw [encR_cons, encR_cons]; rfl
        cases k' with
        | zero =>
          rw [encR_pushRWs, list_pow_one, list_pow_one]
          exact congrArg (ListBlank.cons (0 : Fin 2)) htail
        | succ k'' =>
          rw [encR_cons, encR_pushRWs, list_pow_one]; dsimp only [specR]
          have hsplit : ([0] : List (Fin 2)) ^ (k'' + 2) = (([0] : List (Fin 2)) ^ (k'' + 1)) ++ [0] :=
            list_pow_succ' _ _
          rw [hsplit, lbAppend_append]
          exact congrArg ((([0] : List (Fin 2)) ^ (k'' + 1)) +> ·)
            (congrArg (ListBlank.cons (0 : Fin 2)) htail)

private theorem encR_push1101R : ∀ (n : ℕ) (R : List (TokR × ℕ)),
    encGuardedHalf specR (push1101R n R) = (([1, 1, 0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR R
  | 0, _ => rfl
  | n + 1, R => by
    dsimp only [push1101R]
    rw [encR_push1R, encR_pushRWs, encR_push1101R n R]
    rw [list_pow_succ ([1, 1, 0, 1] : List (Fin 2)) n, lbAppend_append]
    rfl

private theorem bitLen_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push1L k L) = k + guardedStackBitLen specL L := by
  cases k with
  | zero => simp [push1L]
  | succ k' =>
    cases L with
    | nil => simp [push1L, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [push1L, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)

private theorem bitLen_pushLWs (k : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushLWs k L) = 4 * k + guardedStackBitLen specL L := by
  cases k with
  | zero => simp [pushLWs]
  | succ k' =>
    cases L with
    | nil => simp [pushLWs, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushLWs, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)

private theorem bitLen_push0L_ne_nil (k : ℕ) {L : List (TokL × ℕ)} (hne : L ≠ []) :
    guardedStackBitLen specL (push0L k L) = k + guardedStackBitLen specL L := by
  cases k with
  | zero => simp [push0L]
  | succ k' =>
    cases L with
    | nil => exact absurd rfl hne
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => simp [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
      | LW => simp [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
      | L1 =>
        cases d with
        | zero => simp [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
        | succ d1 =>
          cases d1 with
          | zero => simp [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
          | succ d' =>
            dsimp only [push0L]
            set tail1 := match d' with | 0 => rest | m + 1 => (.L1, m) :: rest
            have ht : guardedStackBitLen specL tail1 + 3 =
                d' + 3 + guardedStackBitLen specL rest := by
              cases d' <;> (simp [tail1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
            have hrhs : guardedStackBitLen specL ((.L1, d' + 2) :: rest) =
                d' + 3 + guardedStackBitLen specL rest := by
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
            cases k' with
            | zero =>
              rw [bitLen_pushLWs, hrhs]
              omega
            | succ k'' =>
              have hlhs : guardedStackBitLen specL ((.L0, k'') :: pushLWs 1 tail1) =
                  (k'' + 1) + (4 + guardedStackBitLen specL tail1) := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_pushLWs]
                simp [guardedFrameBitLen, specL]; try omega
              rw [hlhs, hrhs]
              omega

private theorem bitLen_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (push1R k R) = k + guardedStackBitLen specR R := by
  cases k with
  | zero => simp [push1R]
  | succ k' =>
    cases R with
    | nil => simp [push1R, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [push1R, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)

private theorem bitLen_pushRWs (k : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushRWs k R) = 2 * k + guardedStackBitLen specR R := by
  cases k with
  | zero => simp [pushRWs]
  | succ k' =>
    cases R with
    | nil => simp [pushRWs, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushRWs, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)

private theorem bitLen_push0R_ne_nil (k : ℕ) {R : List (TokR × ℕ)} (hne : R ≠ []) :
    guardedStackBitLen specR (push0R k R) = k + guardedStackBitLen specR R := by
  cases k with
  | zero => simp [push0R]
  | succ k' =>
    cases R with
    | nil => exact absurd rfl hne
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
      | RW => simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
      | R1 =>
        dsimp only [push0R]
        set tail1 := match d with | 0 => rest | d' + 1 => (.R1, d') :: rest
        have ht : guardedStackBitLen specR tail1 + 1 =
            d + 1 + guardedStackBitLen specR rest := by
          cases d <;> (simp [tail1, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)
        have hrhs : guardedStackBitLen specR ((.R1, d) :: rest) =
            d + 1 + guardedStackBitLen specR rest := by
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]
        cases k' with
        | zero =>
          rw [bitLen_pushRWs, hrhs]
          omega
        | succ k'' =>
          have hlhs : guardedStackBitLen specR ((.R0, k'') :: pushRWs 1 tail1) =
              (k'' + 1) + (2 + guardedStackBitLen specR tail1) := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; rw [bitLen_pushRWs]
            simp [guardedFrameBitLen, specR]; try omega
          rw [hlhs, hrhs]
          omega

private theorem bitLen_push1101R : ∀ (n : ℕ) (R : List (TokR × ℕ)),
    guardedStackBitLen specR (push1101R n R) = 4 * n + guardedStackBitLen specR R
  | 0, _ => by simp [push1101R]
  | n + 1, R => by
    dsimp only [push1101R]
    rw [bitLen_push1R, bitLen_pushRWs, bitLen_push1101R n R]
    omega

/-! #### One-Sided Topological Nowhere-Density (`NoFactor [0, 0, 0, 1, 0]` on `encGuardedHalf specL`) -/

private theorem lb_nth_cons_zero (a : Fin 2) (t : ListBlank (Fin 2)) : (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]

private theorem lb_nth_cons_succ (a : Fin 2) (t : ListBlank (Fin 2)) (i : ℕ) :
    (a >> t).nth (i + 1) = t.nth i := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem lb_nth_default : ∀ i : ℕ, (default : ListBlank (Fin 2)).nth i = 0
  | 0 => by rw [ListBlank.nth_zero]; exact ListBlank.head_mk []
  | i + 1 => by
    rw [ListBlank.nth_succ]
    have ht : (default : ListBlank (Fin 2)).tail = default := ListBlank.tail_mk []
    rw [ht]; exact lb_nth_default i

private theorem lb_nth_append_lt : ∀ (xs : List (Fin 2)) (i : ℕ) (hi : i < xs.length),
    (xs +> (default : ListBlank (Fin 2))).nth i = xs[i]'hi
  | [], i, hi => by simp at hi
  | a :: xr, 0, _ => lb_nth_cons_zero a _
  | a :: xr, i + 1, hi =>
    (lb_nth_cons_succ a _ i).trans (lb_nth_append_lt xr i (by simpa using hi))

private theorem lb_nth_append_ge : ∀ (xs : List (Fin 2)) (i : ℕ), xs.length ≤ i →
    (xs +> (default : ListBlank (Fin 2))).nth i = 0
  | [], i, _ => lb_nth_default i
  | a :: xr, 0, hge => by simp at hge
  | a :: xr, i + 1, hge =>
    (lb_nth_cons_succ a _ i).trans (lb_nth_append_ge xr i (by simpa using hge))

private theorem dfa_trap_word : ∀ q : Fin 17, listDfa [0, 0, 0, 1, 0] q = 4 := by decide
private theorem dfa_trap_step : ∀ b : Fin 2, stepBitL b 4 = 4 := by decide
private theorem dfa_trap_pfx : ∀ xs : List (Fin 2), listDfa xs 4 = 4
  | [] => rfl
  | b :: xr => by rw [listDfa_cons, dfa_trap_pfx xr, dfa_trap_step b]
private theorem acc_not_trap : ∀ (m : StackMode) (rk : Fin 4), accL m rk 4 = false := by
  intro m
  cases m <;> decide

private theorem nowhere_dense_L :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specL s.L) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 0, 1, 0] (by decide) ?_
  intro s hv pos hmatch
  rcases (evalOneSidedValid_iff s).mp hv with ⟨_, _, hacc⟩
  set xs := flatL s.L
  have henc : encGuardedHalf specL s.L = (xs ++ [0]) +> default := by
    rw [encL_eq_flatL, lbAppend_append]
    exact congrArg (xs +> ·) ListBlank.cons_zero_default.symm
  have hpos3 : pos + 3 < xs.length := by
    by_contra hge
    have h0 := lb_nth_append_ge xs (pos + 3) (by omega)
    have h1 := hmatch 3 (by decide)
    rw [encL_eq_flatL] at h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  set ys := xs ++ [(0 : Fin 2)]
  have hlen : pos + 5 ≤ ys.length := by simp [ys]; omega
  have hys_split : ys = ys.take pos ++ (ys.drop pos).take 5 ++ ys.drop (pos + 5) := by
    rw [← List.take_add, List.take_append_drop]
  have hmid : (ys.drop pos).take 5 = [0, 0, 0, 1, 0] := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_take, List.getElem_drop]
      have hj5 : j < 5 := by simpa using hj2
      have hm := hmatch j hj5
      rw [henc, lb_nth_append_lt ys (pos + j) (by omega)] at hm
      exact hm
  have hq : qTopL s.L = 4 := by
    have heq : qTopL s.L = listDfa ys 0 := by
      unfold qTopL
      apply listDfa_eq_of_lb_eq
      rw [← encL_eq_flatL, henc]
    rw [heq, hys_split, hmid, listDfa_append, listDfa_append, dfa_trap_word, dfa_trap_pfx]
  rw [hq, acc_not_trap] at hacc
  cases hacc

/-! #### Global `encL` / `encR` & `evalStackCfg` Injectivity -/

private theorem lbAppend_default_inj {xs ys : List (Fin 2)}
    (hx : xs.getLast? ≠ some 0) (hy : ys.getLast? ≠ some 0)
    (heq : xs +> (default : ListBlank (Fin 2)) = ys +> default) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b yr =>
      exfalso
      have hi : ((b :: yr) +> (default : ListBlank (Fin 2))).nth yr.length = 0 := by
        rw [← heq]; exact lb_nth_default yr.length
      rw [lb_nth_append_lt (b :: yr) yr.length (by simp)] at hi
      have hlast : (b :: yr).getLast (by simp) = 0 := by
        rw [List.getLast_eq_getElem]; simpa using hi
      exact hy (by simp [List.getLast?_eq_some_getLast, hlast])
  | cons a xr ih =>
    cases ys with
    | nil =>
      exfalso
      have hi : ((a :: xr) +> (default : ListBlank (Fin 2))).nth xr.length = 0 := by
        rw [heq]; exact lb_nth_default xr.length
      rw [lb_nth_append_lt (a :: xr) xr.length (by simp)] at hi
      have hlast : (a :: xr).getLast (by simp) = 0 := by
        rw [List.getLast_eq_getElem]; simpa using hi
      exact hx (by simp [List.getLast?_eq_some_getLast, hlast])
    | cons b yr =>
      have hab : a = b := by have := congrArg ListBlank.head heq; simpa using this
      subst hab
      have htail : xr +> (default : ListBlank (Fin 2)) = yr +> default := by
        have := congrArg ListBlank.tail heq; simpa using this
      have hx' : xr.getLast? ≠ some 0 := by cases xr with | nil => simp | cons _ _ => simpa using hx
      have hy' : yr.getLast? ≠ some 0 := by cases yr with | nil => simp | cons _ _ => simpa using hy
      exact congrArg (List.cons a) (ih hx' hy' htail)

private theorem flatL_getLast_ne_zero : ∀ {L : List (TokL × ℕ)}, wfL L → (flatL L).getLast? ≠ some 0
  | [], _ => by simp [flatL]
  | [(t, d)], h => by
    cases t with
    | L0 => exact absurd rfl (wfL_singleton_ne_L0 h)
    | L1 =>
      have : ∀ n : ℕ, (([1] : List (Fin 2)) ^ (n + 1)).getLast? = some 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n _ => rw [list_pow_succ', List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      simp [flatL, specL, this d]
    | LW =>
      have : ∀ n : ℕ, (([0, 1, 1, 1] : List (Fin 2)) ^ (n + 1)).getLast? = some 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n _ => rw [list_pow_succ', List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      simp [flatL, specL, this d]
  | f :: f2 :: rest, h => by
    have hne : flatL (f2 :: rest) ≠ [] := by
      rcases f2 with ⟨t2, d2⟩; cases t2 <;> simp [flatL, specL, list_pow_succ]
    rw [flatL, List.getLast?_append_of_ne_nil _ hne]
    exact flatL_getLast_ne_zero (wfL_cons_head h).2.2

private theorem flatR_getLast_ne_zero : ∀ {R : List (TokR × ℕ)}, wfR R → (flatR R).getLast? ≠ some 0
  | [], _ => by simp [flatR]
  | [(t, d)], h => by
    cases t with
    | R0 => exact absurd rfl (wfR_singleton_ne_R0 h)
    | R1 =>
      have : ∀ n : ℕ, (([1] : List (Fin 2)) ^ (n + 1)).getLast? = some 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n _ => rw [list_pow_succ', List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      simp [flatR, specR, this d]
    | RW =>
      have : ∀ n : ℕ, (([0, 1] : List (Fin 2)) ^ (n + 1)).getLast? = some 1 := by
        intro n; induction n with
        | zero => rfl
        | succ n _ => rw [list_pow_succ', List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      simp [flatR, specR, this d]
  | f :: f2 :: rest, h => by
    have hne : flatR (f2 :: rest) ≠ [] := by
      rcases f2 with ⟨t2, d2⟩; cases t2 <;> simp [flatR, specR, list_pow_succ]
    rw [flatR, List.getLast?_append_of_ne_nil _ hne]
    exact flatR_getLast_ne_zero (wfR_cons_head h).2.2

private def decL : List (Fin 2) → List (TokL × ℕ)
  | [] => []
  | 1 :: xs => push1L 1 (decL xs)
  | 0 :: xs => push0L 1 (decL xs)

private def decR : List (Fin 2) → List (TokR × ℕ)
  | [] => []
  | 1 :: xs => push1R 1 (decR xs)
  | 0 :: xs => push0R 1 (decR xs)

private theorem push1L_add (a b : ℕ) (L : List (TokL × ℕ)) :
    push1L a (push1L b L) = push1L (a + b) L := by
  cases a with
  | zero => simp [push1L]
  | succ a' =>
    cases b with
    | zero => simp [push1L]
    | succ b' =>
      cases L with
      | nil => simp [push1L]; omega
      | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp [push1L] <;> omega

private theorem decL_ones (k : ℕ) (xs : List (Fin 2)) :
    decL ((([1] : List (Fin 2)) ^ k) ++ xs) = push1L k (decL xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change push1L 1 (decL ((([1] : List (Fin 2)) ^ k) ++ xs)) = _
    rw [ih, push1L_add, Nat.add_comm]

private theorem push1R_add (a b : ℕ) (R : List (TokR × ℕ)) :
    push1R a (push1R b R) = push1R (a + b) R := by
  cases a with
  | zero => simp [push1R]
  | succ a' =>
    cases b with
    | zero => simp [push1R]
    | succ b' =>
      cases R with
      | nil => simp [push1R]; omega
      | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp [push1R] <;> omega

private theorem decR_ones (k : ℕ) (xs : List (Fin 2)) :
    decR ((([1] : List (Fin 2)) ^ k) ++ xs) = push1R k (decR xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change push1R 1 (decR ((([1] : List (Fin 2)) ^ k) ++ xs)) = _
    rw [ih, push1R_add, Nat.add_comm]

private theorem decL_zeros_safe (k : ℕ) (xs : List (Fin 2)) {f : TokL × ℕ} {r : List (TokL × ℕ)}
    (hdec : decL xs = f :: r)
    (hsafe : f.1 = .LW ∨ (f.1 = .L1 ∧ f.2 ≤ 1)) :
    decL ((([0] : List (Fin 2)) ^ (k + 1)) ++ xs) = (.L0, k) :: f :: r := by
  induction k with
  | zero =>
    change push0L 1 (decL xs) = (.L0, 0) :: f :: r
    rw [hdec]
    rcases f with ⟨t, d⟩
    rcases hsafe with rfl | ⟨rfl, hd⟩
    · rfl
    · rcases d with _ | _ | _
      · rfl
      · rfl
      · omega
  | succ k ih =>
    change push0L 1 (decL ((([0] : List (Fin 2)) ^ (k + 1)) ++ xs)) = (.L0, k + 1) :: f :: r
    rw [ih]; rfl

private theorem decL_flatL : ∀ {L : List (TokL × ℕ)}, wfL L → decL (flatL L) = L
  | [], _ => rfl
  | (.L1, d) :: rest, h => by
    have hrest : wfL rest := wfL_tail h
    rw [flatL, specL, decL_ones, decL_flatL hrest]
    cases rest with
    | nil => rfl
    | cons f r =>
      rcases f with ⟨t2, d2⟩
      have hne := (wfL_cons_head h).1
      cases t2
      · rfl
      · exact absurd rfl hne
      · rfl
  | (.L0, d) :: rest, h => by
    cases rest with
    | nil => exact absurd rfl (wfL_singleton_ne_L0 h)
    | cons f r =>
      rcases wfL_cons_head h with ⟨hne, hno, hrest⟩
      have hih := decL_flatL hrest
      rcases f with ⟨t2, d2⟩
      have hsafe : t2 = .LW ∨ (t2 = .L1 ∧ d2 ≤ 1) := by
        cases t2 with
        | L0 => exact absurd rfl hne
        | LW => exact Or.inl rfl
        | L1 => exact Or.inr ⟨rfl, by by_contra hc; exact hno ⟨rfl, rfl, by omega⟩⟩
      exact decL_zeros_safe d (flatL ((t2, d2) :: r)) hih hsafe
  | (.LW, d) :: rest, h => by
    have hrest : wfL rest := wfL_tail h
    have hih := decL_flatL hrest
    have hne_or : rest = [] ∨ (∃ f r, rest = f :: r ∧ f.1 ≠ TokL.LW) := by
      cases rest with
      | nil => exact Or.inl rfl
      | cons f r => exact Or.inr ⟨f, r, rfl, fun heq => (wfL_cons_head h).1 heq.symm⟩
    clear h
    induction d with
    | zero =>
      change push0L 1 (push1L 1 (push1L 1 (push1L 1 (decL (flatL rest))))) = (.LW, 0) :: rest
      rw [hih, push1L_add, push1L_add]
      rcases hne_or with rfl | ⟨⟨t2, d2⟩, r, rfl, hne⟩
      · rfl
      · cases t2
        · rfl
        · rfl
        · exact absurd rfl hne
    | succ d' ih =>
      change push0L 1 (push1L 1 (push1L 1 (push1L 1 (decL (flatL ((.LW, d') :: rest)))))) =
        (.LW, d' + 1) :: rest
      rw [ih]; rfl
termination_by L => L.length

private theorem decR_zeros_RW (k : ℕ) (xs : List (Fin 2)) (dw : ℕ) (r : List (TokR × ℕ))
    (hdec : decR xs = (.RW, dw) :: r) :
    decR ((([0] : List (Fin 2)) ^ (k + 1)) ++ xs) = (.R0, k) :: (.RW, dw) :: r := by
  induction k with
  | zero => change push0R 1 (decR xs) = _; rw [hdec]; rfl
  | succ k ih => change push0R 1 (decR ((([0] : List (Fin 2)) ^ (k + 1)) ++ xs)) = _; rw [ih]; rfl

private theorem decR_flatR : ∀ {R : List (TokR × ℕ)}, wfR R → decR (flatR R) = R
  | [], _ => rfl
  | (.R1, d) :: rest, h => by
    have hrest : wfR rest := wfR_tail h
    rw [flatR, specR, decR_ones, decR_flatR hrest]
    cases rest with
    | nil => rfl
    | cons f r =>
      rcases f with ⟨t2, d2⟩
      have hne := (wfR_cons_head h).1
      cases t2
      · rfl
      · exact absurd rfl hne
      · rfl
  | (.R0, d) :: rest, h => by
    cases rest with
    | nil => exact absurd rfl (wfR_singleton_ne_R0 h)
    | cons f r =>
      rcases wfR_cons_head h with ⟨hne, hno, hrest⟩
      rcases f with ⟨t2, d2⟩
      cases t2 with
      | R0 => exact absurd rfl hne
      | R1 => exact absurd ⟨rfl, rfl⟩ hno
      | RW => exact decR_zeros_RW d (flatR ((.RW, d2) :: r)) d2 r (decR_flatR hrest)
  | (.RW, d) :: rest, h => by
    have hrest : wfR rest := wfR_tail h
    have hih := decR_flatR hrest
    have hne_or : rest = [] ∨ (∃ f r, rest = f :: r ∧ f.1 ≠ TokR.RW) := by
      cases rest with
      | nil => exact Or.inl rfl
      | cons f r => exact Or.inr ⟨f, r, rfl, fun heq => (wfR_cons_head h).1 heq.symm⟩
    clear h
    induction d with
    | zero =>
      change push0R 1 (push1R 1 (decR (flatR rest))) = (.RW, 0) :: rest
      rw [hih]
      rcases hne_or with rfl | ⟨⟨t2, d2⟩, r, rfl, hne⟩
      · rfl
      · cases t2
        · rfl
        · rfl
        · exact absurd rfl hne
    | succ d' ih =>
      change push0R 1 (push1R 1 (decR (flatR ((.RW, d') :: rest)))) = (.RW, d' + 1) :: rest
      rw [ih]; rfl
termination_by R => R.length

private theorem encL_inj {L₁ L₂ : List (TokL × ℕ)} (h1 : wfL L₁) (h2 : wfL L₂)
    (heq : encGuardedHalf specL L₁ = encGuardedHalf specL L₂) : L₁ = L₂ := by
  rw [encL_eq_flatL, encL_eq_flatL] at heq
  have hf := lbAppend_default_inj (flatL_getLast_ne_zero h1) (flatL_getLast_ne_zero h2) heq
  rw [← decL_flatL h1, ← decL_flatL h2, hf]

private theorem encR_inj {R₁ R₂ : List (TokR × ℕ)} (h1 : wfR R₁) (h2 : wfR R₂)
    (heq : encGuardedHalf specR R₁ = encGuardedHalf specR R₂) : R₁ = R₂ := by
  rw [encR_eq_flatR, encR_eq_flatR] at heq
  have hf := lbAppend_default_inj (flatR_getLast_ne_zero h1) (flatR_getLast_ne_zero h2) heq
  rw [← decR_flatR h1, ← decR_flatR h2, hf]

private theorem evalStackCfg_inj : ∀ s₁ s₂ : GuardedStackState StackMode TokL TokR,
    evalOneSidedValid guardSpec s₁ = true →
    evalOneSidedValid guardSpec s₂ = true →
    evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  rintro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv1 hv2 heq
  rcases (evalOneSidedValid_iff _).mp hv1 with ⟨hL1, hR1, _⟩
  rcases (evalOneSidedValid_iff _).mp hv2 with ⟨hL2, hR2, _⟩
  have hrecR {X Y : ListBlank (Fin 2)} (hh : X.head = Y.head) (ht : X.tail = Y.tail) : X = Y := by
    rw [← ListBlank.cons_head_tail X, ← ListBlank.cons_head_tail Y, hh, ht]
  cases m₁ <;> cases m₂ <;> simp [evalStackCfg] at heq
  · exact congrArg₂ (GuardedStackState.mk StackMode.mAR) (encL_inj hL1 hL2 heq.2.1) (encR_inj hR1 hR2 (hrecR heq.1 heq.2.2))
  · exact congrArg₂ (GuardedStackState.mk StackMode.mBR) (encL_inj hL1 hL2 heq.2.1) (encR_inj hR1 hR2 (hrecR heq.1 heq.2.2))
  · exact congrArg₂ (GuardedStackState.mk StackMode.mCR) (encL_inj hL1 hL2 heq.2.1) (encR_inj hR1 hR2 (hrecR heq.1 heq.2.2))
  · exact congrArg₂ (GuardedStackState.mk StackMode.mDL) (encL_inj hL1 hL2 (hrecR heq.1 heq.2.1)) (encR_inj hR1 hR2 heq.2.2)
  · exact congrArg₂ (GuardedStackState.mk StackMode.mFL) (encL_inj hL1 hL2 (hrecR heq.1 heq.2.1)) (encR_inj hR1 hR2 heq.2.2)

/-! #### Frame Hygiene (`GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`, `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedAnchoredFrames`) -/

private theorem gsIsProperPower_elim {w : List (Fin 2)} (h : gsIsProperPower w = true) :
    ∃ p : ℕ, 1 ≤ p ∧ p < w.length ∧ w.length % p = 0 ∧ w.drop p ++ w.take p = w := by
  unfold gsIsProperPower at h
  dsimp only at h
  by_cases hlt : w.length < 2
  · rw [if_pos hlt] at h; contradiction
  · simp only [hlt, ↓reduceIte] at h
    rw [List.any_eq_true] at h
    rcases h with ⟨i, hi, hcond⟩
    simp only [List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi hcond
    exact ⟨i + 1, by omega, by omega, hcond.1, hcond.2⟩

private theorem cyclic_shift_eq_get {w : List (Fin 2)} {p j : ℕ}
    (hp : p < w.length) (hrot : w.drop p ++ w.take p = w) (hj : j < w.length) :
    w[(j + p) % w.length]'(Nat.mod_lt _ (by omega)) = w[j]'hj := by
  have h1 : (w.drop p ++ w.take p)[j]'(by simp; omega) = w[j]'hj := by simp only [hrot]
  by_cases hc : j < w.length - p
  · rw [List.getElem_append_left (by simp; omega)] at h1
    simp only [List.getElem_drop] at h1
    have hmod : (j + p) % w.length = p + j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [hmod] using h1
  · rw [List.getElem_append_right (by simp; omega)] at h1
    simp only [List.getElem_take, List.length_drop] at h1
    have hmod : (j + p) % w.length = j - (w.length - p) := by
      have : j + p = w.length + (j - (w.length - p)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simpa [hmod] using h1

private theorem get_pow_const (b : Fin 2) : ∀ (n i : ℕ) (hi : i < (([b] : List (Fin 2)) ^ n).length),
    (([b] : List (Fin 2)) ^ n)[i]'hi = b
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, i + 1, hi => get_pow_const b n i (by simpa [list_pow_succ] using hi)

private theorem get_pow_rw : ∀ (n i : ℕ) (hi : i < (([0, 1] : List (Fin 2)) ^ n).length),
    (([0, 1] : List (Fin 2)) ^ n)[i]'hi = if i % 2 = 0 then 0 else 1
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, 1, _ => rfl
  | n + 1, i + 2, hi => by
    have ih := get_pow_rw n i (by simpa [list_pow_succ] using hi)
    have hm : ((i + 2) % 2 = 0) ↔ (i % 2 = 0) := by omega
    simpa [list_pow_succ, hm] using ih

private theorem get_pow_lw : ∀ (n i : ℕ) (hi : i < (([0, 1, 1, 1] : List (Fin 2)) ^ n).length),
    (([0, 1, 1, 1] : List (Fin 2)) ^ n)[i]'hi = if i % 4 = 0 then 0 else 1
  | 0, i, hi => by simp [list_pow_zero] at hi
  | n + 1, 0, _ => rfl
  | n + 1, 1, _ => rfl
  | n + 1, 2, _ => rfl
  | n + 1, 3, _ => rfl
  | n + 1, i + 4, hi => by
    have ih := get_pow_lw n i (by simpa [list_pow_succ] using hi)
    have hm : ((i + 4) % 4 = 0) ↔ (i % 4 = 0) := by omega
    simpa [list_pow_succ, hm] using ih

private theorem dvd_two_le_half {n p : ℕ} (_hp1 : 1 ≤ p) (hplt : p < n) (hdvd : n % p = 0) :
    2 * p ≤ n := by
  rcases Nat.dvd_of_mod_eq_zero hdvd with ⟨q, hq⟩
  rcases q with _ | _ | q'
  · simp at hq; omega
  · simp at hq; omega
  · nlinarith

private theorem not_proper_const_const {x y : Fin 2} (hxy : x ≠ y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, _, hrot⟩
  set w := (([x] : List (Fin 2)) ^ a) ++ (([y] : List (Fin 2)) ^ b)
  have hlen : w.length = a + b := by simp [w, list_pow_length]
  by_cases hpa : p < a
  · have hlast := cyclic_shift_eq_get hplt hrot (j := a + b - 1) (by omega)
    have hidx : (a + b - 1 + p) % w.length = p - 1 := by
      rw [show a + b - 1 + p = w.length + (p - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hl : w[a + b - 1]'(by omega) = y := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const y b _ _
    have hr : w[p - 1]'(by omega) = x := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const x a _ _
    simp only [hidx] at hlast; exact hxy (hr.symm.trans (hlast.trans hl))
  · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have hidx : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hl : w[0]'(by omega) = x := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const x a _ _
    have hr : w[p]'(by omega) = y := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const y b _ _
    simp only [hidx] at h0; exact hxy (hl.symm.trans (h0.symm.trans hr))

private theorem not_proper_L0_LW (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 4 * b := by simp [w, list_pow_length]; omega
  have h2p : 2 * p ≤ a + 4 * b := dvd_two_le_half hp1 (by omega) (by simpa [hlen] using hmod)
  by_cases hpa : p ≤ a
  · have hlast := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - 1) (by omega)
    have hm : (a + 4 * b - 1 + p) % w.length = p - 1 := by
      rw [show a + 4 * b - 1 + p = w.length + (p - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hl : w[a + 4 * b - 1]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]
      rw [get_pow_lw b]; simp [show (a + 4 * b - 1 - a) % 4 ≠ 0 by omega]
    have hr : w[p - 1]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 0 a _ _
    simp only [hm] at hlast; rw [hr, hl] at hlast; exact absurd hlast (by decide)
  · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have h1 := cyclic_shift_eq_get hplt hrot (j := 1) (by omega)
    have hw0 : w[0]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 0 a _ _
    have hw1 : w[1]'(by omega) = 0 := by
      by_cases ha2 : 1 < a
      · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 0 a _ _
      · rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]
        rw [get_pow_lw b]; simp [show (1 - a) % 4 = 0 by omega]
    have h0m : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have h1m : (1 + p) % w.length = p + 1 := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [h0m] at h0; simp only [h1m] at h1; rw [hw0] at h0; rw [hw1] at h1
    have hp0 : w[p]'(by omega) = if (p - a) % 4 = 0 then 0 else 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_lw b _ _
    have hp1' : w[p + 1]'(by omega) = if (p + 1 - a) % 4 = 0 then 0 else 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_lw b _ _
    rw [hp0] at h0; rw [hp1'] at h1
    by_cases hm4 : (p - a) % 4 = 0
    · have : (p + 1 - a) % 4 ≠ 0 := by omega
      simp [this] at h1
    · simp [hm4] at h0

private theorem not_proper_LW_L0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, list_pow_length]; omega
  have h2p : 2 * p ≤ 4 * a + b := dvd_two_le_half hp1 (by omega) (by simpa [hlen] using hmod)
  by_cases hpa : p < 4 * a
  · have hlast := cyclic_shift_eq_get hplt hrot (j := 4 * a + b - 1) (by omega)
    have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have hwl : w[4 * a + b - 1]'(by omega) = 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 0 b _ _
    have hw0 : w[0]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_lw a]; simp
    have hm1 : (4 * a + b - 1 + p) % w.length = p - 1 := by
      rw [show 4 * a + b - 1 + p = w.length + (p - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm1] at hlast; simp only [hm0] at h0; rw [hwl] at hlast; rw [hw0] at h0
    have hp_prev : w[p - 1]'(by omega) = if (p - 1) % 4 = 0 then 0 else 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_lw a _ _
    have hp_cur : w[p]'(by omega) = if p % 4 = 0 then 0 else 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_lw a _ _
    rw [hp_prev] at hlast; rw [hp_cur] at h0
    by_cases hm4 : p % 4 = 0
    · have : (p - 1) % 4 ≠ 0 := by omega
      simp [this] at hlast
    · simp [hm4] at h0
  · have h1 := cyclic_shift_eq_get hplt hrot (j := 1) (by omega)
    have hm1 : (1 + p) % w.length = p + 1 := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm1] at h1
    have hl : w[1]'(by omega) = 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_lw a]; simp
    have hr : w[p + 1]'(by omega) = 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 0 b _ _
    rw [hl, hr] at h1; exact absurd h1 (by decide)

private theorem not_proper_L1_LW (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 4 * b := by simp [w, list_pow_length]; omega
  have hwa : w[a]'(by omega) = 0 := by
    rw [List.getElem_append_right (by simp [list_pow_length])]
    simp only [list_pow_length, List.length_singleton, Nat.mul_one, Nat.sub_self]; rw [get_pow_lw b]; rfl
  by_cases hpa : p < a
  · have hm4 := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - 4) (by omega)
    have hwm4 : w[a + 4 * b - 4]'(by omega) = 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]
      rw [get_pow_lw b]; simp [show (a + 4 * b - 4 - a) % 4 = 0 by omega]
    by_cases hp4 : 4 ≤ p
    · have hidx : (a + 4 * b - 4 + p) % w.length = p - 4 := by
        rw [show a + 4 * b - 4 + p = w.length + (p - 4) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hr : w[p - 4]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
      simp only [hidx] at hm4; rw [hr, hwm4] at hm4; exact absurd hm4 (by decide)
    · have hidx : (a + 4 * b - 4 + p) % w.length = a + 4 * b - 4 + p := Nat.mod_eq_of_lt (by omega)
      have hr : w[a + 4 * b - 4 + p]'(by omega) = 1 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]
        rw [get_pow_lw b]; simp [show (a + 4 * b - 4 + p - a) % 4 ≠ 0 by omega]
      simp only [hidx] at hm4; rw [hr, hwm4] at hm4; exact absurd hm4 (by decide)
  · by_cases hpeq : p = a
    · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
      have hm0 : (0 + p) % w.length = a := by rw [Nat.zero_add, hpeq]; exact Nat.mod_eq_of_lt (by omega)
      have hw0 : w[0]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
      simp only [hm0] at h0; rw [hwa, hw0] at h0; exact absurd h0 (by decide)
    · by_cases hp3 : p < a + 3
      · by_cases hp1a : p = a + 1
        · have hl := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - 1) (by omega)
          have hidx : (a + 4 * b - 1 + p) % w.length = a := by
            rw [show a + 4 * b - 1 + p = w.length + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hw : w[a + 4 * b - 1]'(by omega) = 1 := by
            rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
            simp only [list_pow_length, List.length_singleton, Nat.mul_one]
            rw [get_pow_lw b]; simp [show (a + 4 * b - 1 - a) % 4 ≠ 0 by omega]
          simp only [hidx] at hl; rw [hwa, hw] at hl; exact absurd hl (by decide)
        · have hp2a : p = a + 2 := by omega
          have hl := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - 2) (by omega)
          have hidx : (a + 4 * b - 2 + p) % w.length = a := by
            rw [show a + 4 * b - 2 + p = w.length + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hw : w[a + 4 * b - 2]'(by omega) = 1 := by
            rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
            simp only [list_pow_length, List.length_singleton, Nat.mul_one]
            rw [get_pow_lw b]; simp [show (a + 4 * b - 2 - a) % 4 ≠ 0 by omega]
          simp only [hidx] at hl; rw [hwa, hw] at hl; exact absurd hl (by decide)
      · set r := (p - a) % 4
        by_cases hr0 : r = 0
        · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
          have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hw0 : w[0]'(by omega) = 1 := by
            rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
          have hwp : w[p]'(by omega) = 0 := by
            rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
            simp only [list_pow_length, List.length_singleton, Nat.mul_one]
            rw [get_pow_lw b]; simp [show (p - a) % 4 = 0 from hr0]
          simp only [hm0] at h0; rw [hwp, hw0] at h0; exact absurd h0 (by decide)
        · have hr3 : 1 ≤ r ∧ r ≤ 3 := by omega
          have hl := cyclic_shift_eq_get hplt hrot (j := a + 4 * b - r) (by omega)
          have hidx : (a + 4 * b - r + p) % w.length = p - r := by
            rw [show a + 4 * b - r + p = w.length + (p - r) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hwr : w[a + 4 * b - r]'(by omega) = 1 := by
            rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
            simp only [list_pow_length, List.length_singleton, Nat.mul_one]
            rw [get_pow_lw b]; simp [show (a + 4 * b - r - a) % 4 ≠ 0 by omega]
          have hwpr : w[p - r]'(by omega) = 0 := by
            rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
            simp only [list_pow_length, List.length_singleton, Nat.mul_one]
            rw [get_pow_lw b]; simp [show (p - r - a) % 4 = 0 by omega]
          simp only [hidx] at hl; rw [hwpr, hwr] at hl; exact absurd hl (by decide)

private theorem not_proper_LW_L1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, list_pow_length]; omega
  by_cases hpa : p < 4 * a
  · by_cases hp4 : p % 4 = 0
    · have hl := cyclic_shift_eq_get hplt hrot (j := 4 * a + b - 4) (by omega)
      have hidx : (4 * a + b - 4 + p) % w.length = p - 4 := by
        rw [show 4 * a + b - 4 + p = w.length + (p - 4) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hwl : w[4 * a + b - 4]'(by omega) = 1 := by
        by_cases hb4 : 4 ≤ b
        · rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
        · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
          rw [get_pow_lw a]; simp [show (4 * a + b - 4) % 4 ≠ 0 by omega]
      have hwp : w[p - 4]'(by omega) = 0 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        rw [get_pow_lw a]; simp [show (p - 4) % 4 = 0 by omega]
      simp only [hidx] at hl; rw [hwp, hwl] at hl; exact absurd hl (by decide)
    · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
      have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hw0 : w[0]'(by omega) = 0 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_lw a]; simp
      have hwp : w[p]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        rw [get_pow_lw a]; simp [hp4]
      simp only [hm0] at h0; rw [hwp, hw0] at h0; exact absurd h0 (by decide)
  · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hw0 : w[0]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_lw a]; simp
    have hwp : w[p]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
    simp only [hm0] at h0; rw [hwp, hw0] at h0; exact absurd h0 (by decide)

private theorem not_proper_R0_RW (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by simp [w, list_pow_length]; omega
  have h2p : 2 * p ≤ a + 2 * b := dvd_two_le_half hp1 (by omega) (by simpa [hlen] using hmod)
  by_cases hpa : p ≤ a
  · have hlast := cyclic_shift_eq_get hplt hrot (j := a + 2 * b - 1) (by omega)
    have hm : (a + 2 * b - 1 + p) % w.length = p - 1 := by
      rw [show a + 2 * b - 1 + p = w.length + (p - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hl : w[a + 2 * b - 1]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]
      rw [get_pow_rw b]; simp [show (a + 2 * b - 1 - a) % 2 ≠ 0 by omega]
    have hr : w[p - 1]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 0 a _ _
    simp only [hm] at hlast; rw [hr, hl] at hlast; exact absurd hlast (by decide)
  · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have h1 := cyclic_shift_eq_get hplt hrot (j := 1) (by omega)
    have hw0 : w[0]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 0 a _ _
    have hw1 : w[1]'(by omega) = 0 := by
      by_cases ha2 : 1 < a
      · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 0 a _ _
      · rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]
        rw [get_pow_rw b]; simp [show (1 - a) % 2 = 0 by omega]
    have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hm1 : (1 + p) % w.length = p + 1 := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm0] at h0; simp only [hm1] at h1; rw [hw0] at h0; rw [hw1] at h1
    have hp0 : w[p]'(by omega) = if (p - a) % 2 = 0 then 0 else 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_rw b _ _
    have hp1' : w[p + 1]'(by omega) = if (p + 1 - a) % 2 = 0 then 0 else 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_rw b _ _
    rw [hp0] at h0; rw [hp1'] at h1
    by_cases hm2 : (p - a) % 2 = 0
    · have : (p + 1 - a) % 2 ≠ 0 := by omega
      simp [this] at h1
    · simp [hm2] at h0

private theorem not_proper_RW_R0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by simp [w, list_pow_length]; omega
  have h2p : 2 * p ≤ 2 * a + b := dvd_two_le_half hp1 (by omega) (by simpa [hlen] using hmod)
  by_cases hpa : p < 2 * a
  · have hlast := cyclic_shift_eq_get hplt hrot (j := 2 * a + b - 1) (by omega)
    have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have hwl : w[2 * a + b - 1]'(by omega) = 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 0 b _ _
    have hw0 : w[0]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_rw a]; simp
    have hm1 : (2 * a + b - 1 + p) % w.length = p - 1 := by
      rw [show 2 * a + b - 1 + p = w.length + (p - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm1] at hlast; simp only [hm0] at h0; rw [hwl] at hlast; rw [hw0] at h0
    have hp_prev : w[p - 1]'(by omega) = if (p - 1) % 2 = 0 then 0 else 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_rw a _ _
    have hp_cur : w[p]'(by omega) = if p % 2 = 0 then 0 else 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_rw a _ _
    rw [hp_prev] at hlast; rw [hp_cur] at h0
    by_cases hm2 : p % 2 = 0
    · have : (p - 1) % 2 ≠ 0 := by omega
      simp [this] at hlast
    · simp [hm2] at h0
  · have h1 := cyclic_shift_eq_get hplt hrot (j := 1) (by omega)
    have hm1 : (1 + p) % w.length = p + 1 := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hm1] at h1
    have hl : w[1]'(by omega) = 1 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_rw a]; simp
    have hr : w[p + 1]'(by omega) = 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 0 b _ _
    rw [hl, hr] at h1; exact absurd h1 (by decide)

private theorem not_proper_R1_RW (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, hmod, hrot⟩
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by simp [w, list_pow_length]; omega
  have hwa : w[a]'(by omega) = 0 := by
    rw [List.getElem_append_right (by simp [list_pow_length])]
    simp only [list_pow_length, List.length_singleton, Nat.mul_one, Nat.sub_self]; rw [get_pow_rw b]; rfl
  by_cases hpa : p < a
  · have hm2 := cyclic_shift_eq_get hplt hrot (j := a + 2 * b - 2) (by omega)
    have hwm2 : w[a + 2 * b - 2]'(by omega) = 0 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
      simp only [list_pow_length, List.length_singleton, Nat.mul_one]
      rw [get_pow_rw b]; simp [show (a + 2 * b - 2 - a) % 2 = 0 by omega]
    by_cases hp2 : 2 ≤ p
    · have hidx : (a + 2 * b - 2 + p) % w.length = p - 2 := by
        rw [show a + 2 * b - 2 + p = w.length + (p - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hr : w[p - 2]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
      simp only [hidx] at hm2; rw [hr, hwm2] at hm2; exact absurd hm2 (by decide)
    · have hp_eq : p = 1 := by omega
      subst hp_eq
      have hidx : (a + 2 * b - 2 + 1) % w.length = a + 2 * b - 1 := by
        rw [show a + 2 * b - 2 + 1 = a + 2 * b - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      have hr : w[a + 2 * b - 1]'(by omega) = 1 := by
        rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
        simp only [list_pow_length, List.length_singleton, Nat.mul_one]
        rw [get_pow_rw b]; simp [show (a + 2 * b - 1 - a) % 2 ≠ 0 by omega]
      simp only [hidx] at hm2; rw [hr, hwm2] at hm2; exact absurd hm2 (by decide)
  · by_cases hpeq : p = a
    · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
      have hm0 : (0 + p) % w.length = a := by rw [Nat.zero_add, hpeq]; exact Nat.mod_eq_of_lt (by omega)
      have hw0 : w[0]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
      simp only [hm0] at h0; rw [hwa, hw0] at h0; exact absurd h0 (by decide)
    · by_cases hp1a : p = a + 1
      · have hl := cyclic_shift_eq_get hplt hrot (j := a + 2 * b - 1) (by omega)
        have hidx : (a + 2 * b - 1 + p) % w.length = a := by
          rw [show a + 2 * b - 1 + p = w.length + a by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hw : w[a + 2 * b - 1]'(by omega) = 1 := by
          rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
          simp only [list_pow_length, List.length_singleton, Nat.mul_one]
          rw [get_pow_rw b]; simp [show (a + 2 * b - 1 - a) % 2 ≠ 0 by omega]
        simp only [hidx] at hl; rw [hwa, hw] at hl; exact absurd hl (by decide)
      · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
        have hl := cyclic_shift_eq_get hplt hrot (j := a + 2 * b - 1) (by omega)
        have hw0 : w[0]'(by omega) = 1 := by
          rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; exact get_pow_const 1 a _ _
        have hwl : w[a + 2 * b - 1]'(by omega) = 1 := by
          rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
          simp only [list_pow_length, List.length_singleton, Nat.mul_one]
          rw [get_pow_rw b]; simp [show (a + 2 * b - 1 - a) % 2 ≠ 0 by omega]
        have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hm1 : (a + 2 * b - 1 + p) % w.length = p - 1 := by
          rw [show a + 2 * b - 1 + p = w.length + (p - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hm0] at h0; simp only [hm1] at hl; rw [hw0] at h0; rw [hwl] at hl
        have hwp : w[p]'(by omega) = if (p - a) % 2 = 0 then 0 else 1 := by
          rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
          simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_rw b _ _
        have hwp1 : w[p - 1]'(by omega) = if (p - 1 - a) % 2 = 0 then 0 else 1 := by
          rw [List.getElem_append_right (by simp [list_pow_length]; omega)]
          simp only [list_pow_length, List.length_singleton, Nat.mul_one]; exact get_pow_rw b _ _
        rw [hwp] at h0; rw [hwp1] at hl
        by_cases he : (p - a) % 2 = 0
        · simp [he] at h0
        · have : (p - 1 - a) % 2 = 0 := by omega
          simp [this] at hl

private theorem not_proper_RW_R1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) ≠ true := by
  intro h
  rcases gsIsProperPower_elim h with ⟨p, hp1, hplt, _, hrot⟩
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by simp [w, list_pow_length]; omega
  by_cases hpa : p < 2 * a
  · by_cases hp2 : p % 2 = 0
    · have hl := cyclic_shift_eq_get hplt hrot (j := 2 * a + b - 2) (by omega)
      have hidx : (2 * a + b - 2 + p) % w.length = p - 2 := by
        rw [show 2 * a + b - 2 + p = w.length + (p - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hwl : w[2 * a + b - 2]'(by omega) = 1 := by
        by_cases hb2 : 2 ≤ b
        · rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
        · rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
          rw [get_pow_rw a]; simp [show (2 * a + b - 2) % 2 ≠ 0 by omega]
      have hwp : w[p - 2]'(by omega) = 0 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        rw [get_pow_rw a]; simp [show (p - 2) % 2 = 0 by omega]
      simp only [hidx] at hl; rw [hwp, hwl] at hl; exact absurd hl (by decide)
    · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
      have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hw0 : w[0]'(by omega) = 0 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_rw a]; simp
      have hwp : w[p]'(by omega) = 1 := by
        rw [List.getElem_append_left (by simp [list_pow_length]; omega)]
        rw [get_pow_rw a]; simp [hp2]
      simp only [hm0] at h0; rw [hwp, hw0] at h0; exact absurd h0 (by decide)
  · have h0 := cyclic_shift_eq_get hplt hrot (j := 0) (by omega)
    have hm0 : (0 + p) % w.length = p := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hw0 : w[0]'(by omega) = 0 := by
      rw [List.getElem_append_left (by simp [list_pow_length]; omega)]; rw [get_pow_rw a]; simp
    have hwp : w[p]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [list_pow_length]; omega)]; exact get_pow_const 1 b _ _
    simp only [hm0] at h0; rw [hwp, hw0] at h0; exact absurd h0 (by decide)

private theorem valid_frames_L : ∀ {L : List (TokL × ℕ)}, wfL L →
    GuardedMergedFrames specL L ∧ NoAdjStride0 specL L ∧ NoTripleCommute specL L ∧
    NoAdjNonPrimRawNonComm specL L ∧ No3DistinctNonPrimGe2 specL L ∧ GuardedAnchoredFrames specL L
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, d)], h => by
    refine ⟨fun hs => by simp [specL] at hs, trivial, trivial, trivial, trivial, ?_⟩
    cases t
    · exact absurd rfl (wfL_singleton_ne_L0 h)
    · exact Or.inl ⟨1, by simp [specL], by decide⟩
    · exact Or.inl ⟨1, by simp [specL], by decide⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
    rcases wfL_cons_head h with ⟨hne, _, htail⟩
    rcases valid_frames_L htail with ⟨hm, hns, hnt, hnp, hn3, ha⟩
    refine ⟨⟨fun hs => by simp [specL] at hs, fun _ => hne, hm⟩,
            ⟨fun hs => by simp [specL] at hs, hns⟩, ?_, ?_, ?_, ha⟩
    · cases rest with
      | nil => trivial
      | cons _ _ =>
        refine ⟨?_, hnt⟩
        rintro ⟨hc, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | exact absurd hc (by simp [specL, specR])
    · refine ⟨?_, hnp⟩
      rintro ⟨_, hpp⟩
      simp only [specL, one_mul] at hpp
      cases t₁ <;> cases t₂
      · exact absurd rfl hne
      · exact not_proper_const_const (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_L0_LW (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_const_const (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact absurd rfl hne
      · exact not_proper_L1_LW (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_LW_L0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_LW_L1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact absurd rfl hne
    · cases rest with
      | nil => trivial
      | cons _ _ =>
        refine ⟨?_, hn3⟩
        rintro ⟨h1, h2, _, _, _, _, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | simp [specL] at h1 h2

private theorem valid_frames_R : ∀ {R : List (TokR × ℕ)}, wfR R →
    GuardedMergedFrames specR R ∧ NoAdjStride0 specR R ∧ NoTripleCommute specR R ∧
    NoAdjNonPrimRawNonComm specR R ∧ No3DistinctNonPrimGe2 specR R ∧ GuardedAnchoredFrames specR R
  | [], _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [(t, d)], h => by
    refine ⟨fun hs => by simp [specR] at hs, trivial, trivial, trivial, trivial, ?_⟩
    cases t
    · exact absurd rfl (wfR_singleton_ne_R0 h)
    · exact Or.inl ⟨1, by simp [specR], by decide⟩
    · exact Or.inl ⟨1, by simp [specR], by decide⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
    rcases wfR_cons_head h with ⟨hne, hno, htail⟩
    rcases valid_frames_R htail with ⟨hm, hns, hnt, hnp, hn3, ha⟩
    refine ⟨⟨fun hs => by simp [specR] at hs, fun _ => hne, hm⟩,
            ⟨fun hs => by simp [specR] at hs, hns⟩, ?_, ?_, ?_, ha⟩
    · cases rest with
      | nil => trivial
      | cons _ _ =>
        refine ⟨?_, hnt⟩
        rintro ⟨hc, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | exact absurd hc (by simp [specL, specR])
    · refine ⟨?_, hnp⟩
      rintro ⟨_, hpp⟩
      simp only [specR, one_mul] at hpp
      cases t₁ <;> cases t₂
      · exact absurd rfl hne
      · exact absurd ⟨rfl, rfl⟩ hno
      · exact not_proper_R0_RW (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_const_const (by decide) (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact absurd rfl hne
      · exact not_proper_R1_RW (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_RW_R0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_proper_RW_R1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact absurd rfl hne
    · cases rest with
      | nil => trivial
      | cons _ _ =>
        refine ⟨?_, hn3⟩
        rintro ⟨h1, h2, _, _, _, _, _⟩
        cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | simp [specR] at h1 h2

/-! #### Bilateral `GuardedCoalescedWord` (`tL := .LW`, `tR := .RW`) -/

private theorem no_01_in_takeNonRW : ∀ (R : List (TokR × ℕ)) (fuel : ℕ), wfR R →
    ¬ (([0, 1] : List (Fin 2)) <:+: takeNonTwPrefix specR .RW R fuel)
  | _, 0, _, ⟨p, s, hp⟩ => by have := congrArg List.length hp; simp [takeNonTwPrefix] at this
  | [], _ + 1, _, ⟨p, s, hp⟩ => by have := congrArg List.length hp; simp [takeNonTwPrefix] at this
  | (.RW, _) :: _, _ + 1, _, ⟨p, s, hp⟩ => by
    have := congrArg List.length hp; simp [takeNonTwPrefix, specR] at this
  | (.R1, d) :: rest, fuel + 1, hv, ⟨p, s, hp⟩ => by
    have hsub := wfR_tail hv
    set chunk := ((([1] : List (Fin 2)) ^ (d + 1))).take (fuel + 1)
    have hchunk1 : ∀ x ∈ chunk, x = 1 := by
      intro x hx
      have hmem := List.mem_of_mem_take hx
      have hall1 : ∀ n : ℕ, x ∈ ([1] : List (Fin 2)) ^ n → x = 1 := by
        intro n; induction n with
        | zero => intro hm; simp [list_pow_zero] at hm
        | succ n ih => intro hm; rcases List.mem_cons.mp hm with rfl | hr; rfl; exact ih hr
      exact hall1 (d + 1) hmem
    have heq : p ++ [0, 1] ++ s = chunk ++ takeNonTwPrefix specR .RW rest (fuel + 1 - chunk.length) := by
      simpa [takeNonTwPrefix, specR, chunk, List.append_assoc] using hp
    have hplen : chunk.length ≤ p.length := by
      by_contra hlt
      have hlt' : p.length < chunk.length := by omega
      have hget := congrArg (fun xs : List (Fin 2) => xs[p.length]?) heq
      have h1 : (p ++ [0, 1] ++ s)[p.length]? = some 0 := by simp [List.append_assoc]
      have h2 : (chunk ++ takeNonTwPrefix specR .RW rest (fuel + 1 - chunk.length))[p.length]? =
          some (chunk[p.length]'hlt') := by simp [List.getElem?_append_left hlt']
      rw [h1, h2] at hget
      have := hchunk1 (chunk[p.length]'hlt') (List.getElem_mem hlt')
      simp_all
    have hdrop := congrArg (List.drop chunk.length) heq
    rw [List.drop_left] at hdrop
    exact no_01_in_takeNonRW rest (fuel + 1 - chunk.length) hsub
      ⟨p.drop chunk.length, s, by simpa [List.append_assoc, List.drop_append_of_le_length hplen] using hdrop⟩
  | (.R0, d) :: rest, fuel + 1, hv, ⟨p, s, hp⟩ => by
    cases rest with
    | nil => exact absurd rfl (wfR_singleton_ne_R0 hv)
    | cons f2 r2 =>
      rcases wfR_cons_head hv with ⟨hne, hno, _⟩
      rcases f2 with ⟨t2, d2⟩
      cases t2 with
      | R0 => exact absurd rfl hne
      | R1 => exact absurd ⟨rfl, rfl⟩ hno
      | RW =>
        have hmem1 : (1 : Fin 2) ∈ takeNonTwPrefix specR .RW ((.R0, d) :: (.RW, d2) :: r2) (fuel + 1) := by
          rw [← hp]; simp
        have htake : takeNonTwPrefix specR .RW ((.R0, d) :: (.RW, d2) :: r2) (fuel + 1) =
            (([0] : List (Fin 2)) ^ (d + 1)).take (fuel + 1) := by
          have hstep : takeNonTwPrefix specR .RW ((.R0, d) :: (.RW, d2) :: r2) (fuel + 1) =
              ((specR.word TokR.R0 ^ (d + 1)).take (fuel + 1)) ++
                takeNonTwPrefix specR .RW ((.RW, d2) :: r2)
                  (fuel + 1 - ((specR.word TokR.R0 ^ (d + 1)).take (fuel + 1)).length) := by
            simp [takeNonTwPrefix, specR]
          rw [hstep, show takeNonTwPrefix specR .RW ((.RW, d2) :: r2) _ = [] from by
            cases (fuel + 1 - ((specR.word TokR.R0 ^ (d + 1)).take (fuel + 1)).length) <;>
              simp [takeNonTwPrefix, specR]]
          simp [specR]
        rw [htake] at hmem1
        have := List.mem_of_mem_take hmem1
        have hall0 : ∀ n : ℕ, (1 : Fin 2) ∉ ([0] : List (Fin 2)) ^ n := by
          intro n; induction n with
          | zero => simp [list_pow_zero]
          | succ n ih => intro hm; rcases List.mem_cons.mp hm with hc | hr; exact absurd hc (by simp [specL, specR]); exact ih hr
        exact hall0 (d + 1) this
termination_by R _ => R.length

private theorem coalesced_R : ∀ {R : List (TokR × ℕ)}, wfR R → GuardedCoalescedWord specR .RW R
  | [], _ => trivial
  | f :: rest, hv => by
    refine ⟨?_, coalesced_R (wfR_tail hv)⟩
    intro hinf
    have h2 : ([0, 1] : List (Fin 2)) <:+: (specR.word .RW) ^ 2 := ⟨[], [0, 1], rfl⟩
    exact no_01_in_takeNonRW (f :: rest) (3 * (specR.word .RW).length) hv (h2.trans hinf)

private theorem no_0111_in_takeNonLW : ∀ (L : List (TokL × ℕ)) (fuel : ℕ), wfL L →
    ¬ (([0, 1, 1, 1] : List (Fin 2)) <:+: takeNonTwPrefix specL .LW L fuel)
  | _, 0, _, ⟨p, s, hp⟩ => by have := congrArg List.length hp; simp [takeNonTwPrefix] at this
  | [], _ + 1, _, ⟨p, s, hp⟩ => by have := congrArg List.length hp; simp [takeNonTwPrefix] at this
  | (.LW, _) :: _, _ + 1, _, ⟨p, s, hp⟩ => by
    have := congrArg List.length hp; simp [takeNonTwPrefix, specL] at this
  | (.L1, d) :: rest, fuel + 1, hv, ⟨p, s, hp⟩ => by
    have hsub := wfL_tail hv
    set chunk := ((([1] : List (Fin 2)) ^ (d + 1))).take (fuel + 1)
    have hchunk1 : ∀ x ∈ chunk, x = 1 := by
      intro x hx
      have hmem := List.mem_of_mem_take hx
      have hall1 : ∀ n : ℕ, x ∈ ([1] : List (Fin 2)) ^ n → x = 1 := by
        intro n; induction n with
        | zero => intro hm; simp [list_pow_zero] at hm
        | succ n ih => intro hm; rcases List.mem_cons.mp hm with rfl | hr; rfl; exact ih hr
      exact hall1 (d + 1) hmem
    have heq : p ++ [0, 1, 1, 1] ++ s = chunk ++ takeNonTwPrefix specL .LW rest (fuel + 1 - chunk.length) := by
      simpa [takeNonTwPrefix, specL, chunk, List.append_assoc] using hp
    have hplen : chunk.length ≤ p.length := by
      by_contra hlt
      have hlt' : p.length < chunk.length := by omega
      have hget := congrArg (fun xs : List (Fin 2) => xs[p.length]?) heq
      have h1 : (p ++ [0, 1, 1, 1] ++ s)[p.length]? = some 0 := by simp [List.append_assoc]
      have h2 : (chunk ++ takeNonTwPrefix specL .LW rest (fuel + 1 - chunk.length))[p.length]? =
          some (chunk[p.length]'hlt') := by simp [List.getElem?_append_left hlt']
      rw [h1, h2] at hget
      have := hchunk1 (chunk[p.length]'hlt') (List.getElem_mem hlt')
      simp_all
    have hdrop := congrArg (List.drop chunk.length) heq
    rw [List.drop_left] at hdrop
    exact no_0111_in_takeNonLW rest (fuel + 1 - chunk.length) hsub
      ⟨p.drop chunk.length, s, by simpa [List.append_assoc, List.drop_append_of_le_length hplen] using hdrop⟩
  | (.L0, d) :: rest, fuel + 1, hv, ⟨p, s, hp⟩ => by
    cases rest with
    | nil => exact absurd rfl (wfL_singleton_ne_L0 hv)
    | cons f2 r2 =>
      rcases wfL_cons_head hv with ⟨hne, hno, hrest⟩
      rcases f2 with ⟨t2, d2⟩
      cases t2 with
      | L0 => exact absurd rfl hne
      | LW =>
        have hmem1 : (1 : Fin 2) ∈ takeNonTwPrefix specL .LW ((.L0, d) :: (.LW, d2) :: r2) (fuel + 1) := by
          rw [← hp]; simp
        have htake : takeNonTwPrefix specL .LW ((.L0, d) :: (.LW, d2) :: r2) (fuel + 1) =
            (([0] : List (Fin 2)) ^ (d + 1)).take (fuel + 1) := by
          have hstep : takeNonTwPrefix specL .LW ((.L0, d) :: (.LW, d2) :: r2) (fuel + 1) =
              ((specL.word TokL.L0 ^ (d + 1)).take (fuel + 1)) ++
                takeNonTwPrefix specL .LW ((.LW, d2) :: r2)
                  (fuel + 1 - ((specL.word TokL.L0 ^ (d + 1)).take (fuel + 1)).length) := by
            simp [takeNonTwPrefix, specL]
          rw [hstep, show takeNonTwPrefix specL .LW ((.LW, d2) :: r2) _ = [] from by
            cases (fuel + 1 - ((specL.word TokL.L0 ^ (d + 1)).take (fuel + 1)).length) <;>
              simp [takeNonTwPrefix, specL]]
          simp [specL]
        rw [htake] at hmem1
        have := List.mem_of_mem_take hmem1
        have hall0 : ∀ n : ℕ, (1 : Fin 2) ∉ ([0] : List (Fin 2)) ^ n := by
          intro n; induction n with
          | zero => simp [list_pow_zero]
          | succ n ih => intro hm; rcases List.mem_cons.mp hm with hc | hr; exact absurd hc (by simp [specL, specR]); exact ih hr
        exact hall0 (d + 1) this
      | L1 =>
        have hd2 : d2 ≤ 1 := by by_contra hc; exact hno ⟨rfl, rfl, by omega⟩
        set zc := ((([0] : List (Fin 2)) ^ (d + 1))).take (fuel + 1)
        have hzc0 : ∀ x ∈ zc, x = 0 := by
          intro x hx
          have hmem := List.mem_of_mem_take hx
          have hall0 : ∀ n : ℕ, x ∈ ([0] : List (Fin 2)) ^ n → x = 0 := by
            intro n; induction n with
            | zero => intro hm; simp [list_pow_zero] at hm
            | succ n ih => intro hm; rcases List.mem_cons.mp hm with rfl | hr; rfl; exact ih hr
          exact hall0 (d + 1) hmem
        set tl := takeNonTwPrefix specL .LW ((.L1, d2) :: r2) (fuel + 1 - zc.length)
        have heq : p ++ [0, 1, 1, 1] ++ s = zc ++ tl := by
          simpa [takeNonTwPrefix, specL, zc, tl, List.append_assoc] using hp
        by_cases hpge : zc.length ≤ p.length
        · have hdrop := congrArg (List.drop zc.length) heq
          rw [List.drop_left] at hdrop
          exact no_0111_in_takeNonLW ((.L1, d2) :: r2) (fuel + 1 - zc.length) hrest
            ⟨p.drop zc.length, s, by simpa [List.append_assoc, List.drop_append_of_le_length hpge] using hdrop⟩
        · -- `p.length < zc.length`, so `(p ++ [0, 1, 1, 1] ++ s)[p.length + 1] = 1` forces `zc.length = p.length + 1`!
          have hp1_ge : zc.length ≤ p.length + 1 := by
            by_contra hlt2
            have hlt2' : p.length + 1 < zc.length := by omega
            have hget := congrArg (fun xs : List (Fin 2) => xs[p.length + 1]?) heq
            have h1 : (p ++ [0, 1, 1, 1] ++ s)[p.length + 1]? = some 1 := by
              rw [List.append_assoc, List.getElem?_append_right (by omega),
                  show p.length + 1 - p.length = 1 by omega]; rfl
            have h2 : (zc ++ tl)[p.length + 1]? = some (zc[p.length + 1]'hlt2') := by
              simp [List.getElem?_append_left hlt2']
            rw [h1, h2] at hget
            have := hzc0 (zc[p.length + 1]'hlt2') (List.getElem_mem hlt2')
            simp_all
          have hzeq : zc.length = p.length + 1 := by omega
          -- Thus `tl` starts with `[1, 1, 1]`, impossible since `d2 ≤ 1` and `r2` is `[]`, `(.LW, _)::_`, or `(.L0, _)::_`!
          have hdrop := congrArg (List.drop zc.length) heq
          rw [List.drop_left, hzeq, List.append_assoc, List.drop_append,
              List.drop_eq_nil_of_le (by omega : p.length ≤ p.length + 1),
              List.nil_append, show p.length + 1 - p.length = 1 by omega] at hdrop
          change [1, 1, 1] ++ s = takeNonTwPrefix specL .LW ((.L1, d2) :: r2) (fuel + 1 - zc.length) at hdrop
          have hne3 : ∀ f3 r3, r2 = f3 :: r3 → f3.1 ≠ .L1 := by
            intro f3 r3 hr2
            subst hr2
            exact fun hc => (wfL_cons_head hrest).1 hc.symm
          generalize fuel + 1 - zc.length = rem at hdrop
          have hlen3 : 3 ≤ (takeNonTwPrefix specL .LW ((.L1, d2) :: r2) rem).length := by
            rw [← hdrop]; simp
          rcases rem with _ | _ | _ | m
          · simp [takeNonTwPrefix] at hlen3
          · rcases d2 with _ | _ | _
            · cases r2 <;> simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
            · simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
            · omega
          · rcases d2 with _ | _ | _
            · cases r2 with
              | nil => simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
              | cons f3 r3 =>
                rcases f3 with ⟨t3, d3⟩
                cases t3 <;> simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
            · simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
            · omega
          · rcases d2 with _ | _ | _
            · cases r2 with
              | nil => simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
              | cons f3 r3 =>
                have hnot1 := hne3 f3 r3 rfl
                rcases f3 with ⟨t3, d3⟩
                cases t3 with
                | L1 => exact hnot1 rfl
                | LW => simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
                | L0 =>
                  have hget1 := congrArg (fun xs : List (Fin 2) => xs[1]?) hdrop
                  simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hget1
            · cases r2 with
              | nil => simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
              | cons f3 r3 =>
                have hnot1 := hne3 f3 r3 rfl
                rcases f3 with ⟨t3, d3⟩
                cases t3 with
                | L1 => exact hnot1 rfl
                | LW => simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hlen3
                | L0 =>
                  have hget2 := congrArg (fun xs : List (Fin 2) => xs[2]?) hdrop
                  simp [takeNonTwPrefix, specL, list_pow_succ, list_pow_zero] at hget2
            · omega
termination_by L _ => L.length

private theorem coalesced_L : ∀ {L : List (TokL × ℕ)}, wfL L → GuardedCoalescedWord specL .LW L
  | [], _ => trivial
  | f :: rest, hv => by
    refine ⟨?_, coalesced_L (wfL_tail hv)⟩
    intro hinf
    have h4 : ([0, 1, 1, 1] : List (Fin 2)) <:+: (specL.word .LW) ^ 2 := ⟨[], [0, 1, 1, 1], rfl⟩
    exact no_0111_in_takeNonLW (f :: rest) (3 * (specL.word .LW).length) hv (h4.trans hinf)

/-! ### 4. Raw TM Multi-Step Primitives, Inductive Sweeps, & `GSFinalStepDir` Lemmas -/

private abbrev mkCfgLB (q : Fin 6) (h : Fin 2) (L R : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, L, R⟩⟩

private theorem headRight_cons (q : Fin 6) (b : Fin 2) (L R : ListBlank (Fin 2)) :
    (L {{q}}> (b >> R)) = mkCfgLB q b L R := by
  simp [mkCfgLB]

private theorem headLeft_cons (q : Fin 6) (b : Fin 2) (L R : ListBlank (Fin 2)) :
    ((b >> L) <{{q}} R) = mkCfgLB q b L R := by
  simp [mkCfgLB]

private theorem ms_zero (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢^{0} c := rfl

private theorem ms_trans {m n : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : c₁ [target_tm]⊢^{m} c₂) (h2 : c₂ [target_tm]⊢^{n} c₃) :
    c₁ [target_tm]⊢^{m + n} c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  rw [h1]; exact h2

private theorem ms_congr {m n : ℕ} {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : c₁ [target_tm]⊢^{m} c₂) (heq : m = n) : c₁ [target_tm]⊢^{n} c₂ :=
  heq ▸ h

private theorem step_R {q q' : Fin 6} {h b r0 : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right))
    (L R : ListBlank (Fin 2)) :
    step target_tm (mkCfgLB q h L (r0 >> R)) = some (mkCfgLB q' r0 (b >> L) R) := by
  simp [mkCfgLB, step, hM, Tape.write, Tape.move]

private theorem step_L {q q' : Fin 6} {h b l0 : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left))
    (L R : ListBlank (Fin 2)) :
    step target_tm (mkCfgLB q h (l0 >> L) R) = some (mkCfgLB q' l0 L (b >> R)) := by
  simp [mkCfgLB, step, hM, Tape.write, Tape.move]

private theorem step_to_HR {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right))
    (L R : ListBlank (Fin 2)) :
    step target_tm (mkCfgLB q h L R) = some ((b >> L) {{q'}}> R) := by
  simp [step, hM, Tape.write, Tape.move]

private theorem step_to_HL {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left))
    (L R : ListBlank (Fin 2)) :
    step target_tm (mkCfgLB q h L R) = some (L <{{q'}} (b >> R)) := by
  simp [step, hM, Tape.write, Tape.move]

private theorem ms_step_left {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (hs : step target_tm c₁ = some c₂) (h : c₂ [target_tm]⊢^{n} c₃) :
    c₁ [target_tm]⊢^{n + 1} c₃ :=
  ms_congr (ms_trans (m := 1) hs h) (by omega)

private theorem gsDir_mk_R {q q' : Fin 6} {h b : Fin 2} {L R : ListBlank (Fin 2)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) :
    GSFinalStepDir target_tm (mkCfgLB q h L R) 1 Dir.right :=
  ⟨mkCfgLB q h L R, rfl, by simp [gsStepMoveDir, hM]⟩

private theorem gsDir_mk_L {q q' : Fin 6} {h b : Fin 2} {L R : ListBlank (Fin 2)}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left)) :
    GSFinalStepDir target_tm (mkCfgLB q h L R) 1 Dir.left :=
  ⟨mkCfgLB q h L R, rfl, by simp [gsStepMoveDir, hM]⟩

private theorem gsDir_trans {m n : ℕ} (hn : 1 ≤ n) {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (h1 : c₁ [target_tm]⊢^{m} c₂) (h2 : GSFinalStepDir target_tm c₂ n d) :
    GSFinalStepDir target_tm c₁ (m + n) d := by
  rcases h2 with ⟨cp, hcp, hd⟩
  exact ⟨cp, show multiStep target_tm c₁ (m + n - 1) = some cp by
    rw [show m + n - 1 = m + (n - 1) by omega]; exact ms_trans h1 hcp, hd⟩

private theorem gsDir_congr {m n : ℕ} {c : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (h : GSFinalStepDir target_tm c m d) (heq : m = n) :
    GSFinalStepDir target_tm c n d := heq ▸ h

/-! #### `mAR` Raw Transitions & `RW`-Pair Sweep -/

theorem reach_AR_RW_one (L R : ListBlank (Fin 2)) :
    ((L {{0}}> (([0, 1, 0, 1] : List (Fin 2)) +> R)) [target_tm]⊢^{4}
      ((([0, 1, 1, 1] : List (Fin 2)) +> L) {{0}}> R)) ∧
    GSFinalStepDir target_tm (L {{0}}> (([0, 1, 0, 1] : List (Fin 2)) +> R)) 4 Dir.right := by
  have hs : (L {{0}}> (([0, 1, 0, 1] : List (Fin 2)) +> R)) =
      mkCfgLB 0 0 L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R))) :=
    headRight_cons 0 0 L _
  rw [hs]
  have h3 : (mkCfgLB 0 0 L ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R)))) [target_tm]⊢^{3}
      mkCfgLB 2 1 ([1, 1, 1] +> L) R := by
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_R rfl _ _) ?_
    exact ms_step_left (step_R rfl _ _) (ms_zero _)
  have h4 : (mkCfgLB 2 1 ([1, 1, 1] +> L) R) [target_tm]⊢^{1}
      ((([0, 1, 1, 1] : List (Fin 2)) +> L) {{0}}> R) :=
    ms_step_left (step_to_HR rfl _ _) (ms_zero _)
  exact ⟨ms_congr (ms_trans h3 h4) (by omega),
         gsDir_congr (gsDir_trans (by omega) h3 (gsDir_mk_R rfl)) (by omega)⟩

theorem reach_AR_RW_pairs : ∀ (k : ℕ) (L R : ListBlank (Fin 2)),
    (L {{0}}> ((([0, 1] : List (Fin 2)) ^ (2 * k)) +> R)) [target_tm]⊢^{4 * k}
      ((((([0, 1, 1, 1] : List (Fin 2)) ^ k) +> L)) {{0}}> R)
  | 0, L, R => ms_zero _
  | k + 1, L, R => by
    have hsplit : (([0, 1] : List (Fin 2)) ^ (2 * (k + 1))) +> R =
        ([0, 1, 0, 1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ (2 * k)) +> R) := by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, list_pow_add, lbAppend_append]; rfl
    rw [hsplit]
    have h1 := (reach_AR_RW_one L ((([0, 1] : List (Fin 2)) ^ (2 * k)) +> R)).1
    have h2 := reach_AR_RW_pairs k ([0, 1, 1, 1] +> L) R
    have hL : (([0, 1, 1, 1] : List (Fin 2)) ^ k) +> ([0, 1, 1, 1] +> L) =
        (([0, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> L := by
      rw [← lbAppend_append, ← list_pow_succ']
    rw [hL] at h2
    exact ms_congr (ms_trans h1 h2) (by omega)

theorem reach_AR_RW_pairs_dir (k : ℕ) (L R : ListBlank (Fin 2)) :
    GSFinalStepDir target_tm
      (L {{0}}> ((([0, 1] : List (Fin 2)) ^ (2 * (k + 1))) +> R)) (4 * (k + 1)) Dir.right := by
  have hsplit : (([0, 1] : List (Fin 2)) ^ (2 * (k + 1))) +> R =
      (([0, 1] : List (Fin 2)) ^ (2 * k)) +> (([0, 1, 0, 1] : List (Fin 2)) +> R) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, list_pow_add, lbAppend_append]; rfl
  rw [hsplit]
  have hpre := reach_AR_RW_pairs k L (([0, 1, 0, 1] : List (Fin 2)) +> R)
  exact gsDir_congr (gsDir_trans (by omega) hpre (reach_AR_RW_one _ R).2) (by omega)

private theorem reach_AR_0 (L R : ListBlank (Fin 2)) :
    (L {{0}}> ((0 : Fin 2) >> R)) [target_tm]⊢^{1} (((1 : Fin 2) >> L) {{1}}> R) := by
  rw [headRight_cons]
  exact ms_step_left (step_to_HR rfl L R) (ms_zero _)

private theorem reach_AR_1 (L R : ListBlank (Fin 2)) :
    ((L {{0}}> ((1 : Fin 2) >> R)) [target_tm]⊢^{1} (L <{{3}} ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{0}}> ((1 : Fin 2) >> R)) 1 Dir.left := by
  rw [headRight_cons]
  exact ⟨ms_step_left (step_to_HL rfl L R) (ms_zero _), gsDir_mk_L rfl⟩

private theorem reach_AR_00 (L R : ListBlank (Fin 2)) :
    ((L {{0}}> (([0, 0] : List (Fin 2)) +> R)) [target_tm]⊢^{4}
      (((0 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{0}}> (([0, 0] : List (Fin 2)) +> R)) 4 Dir.left := by
  have hs : (L {{0}}> (([0, 0] : List (Fin 2)) +> R)) = mkCfgLB 0 0 L ((0 : Fin 2) >> R) :=
    headRight_cons 0 0 L _
  rw [hs]
  have h3 : (mkCfgLB 0 0 L ((0 : Fin 2) >> R)) [target_tm]⊢^{3}
      mkCfgLB 0 1 ((0 : Fin 2) >> L) R := by
    refine ms_step_left (step_R rfl _ _) ?_
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_R rfl _ _) (ms_zero _)
  have h4 : (mkCfgLB 0 1 ((0 : Fin 2) >> L) R) [target_tm]⊢^{1}
      (((0 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) :=
    ms_step_left (step_to_HL rfl _ _) (ms_zero _)
  exact ⟨ms_congr (ms_trans h3 h4) (by omega),
         gsDir_congr (gsDir_trans (by omega) h3 (gsDir_mk_L rfl)) (by omega)⟩

/-! #### `mBR` Raw Transitions & Eliminated-State `E` (`4`) Sweep -/

private theorem reach_BR_0 (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) [target_tm]⊢^{3}
      (((0 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) 3 Dir.left := by
  rw [headRight_cons]
  have h2 : (mkCfgLB 1 0 ((1 : Fin 2) >> L) R) [target_tm]⊢^{2}
      mkCfgLB 0 1 ((0 : Fin 2) >> L) R := by
    refine ms_step_left (step_L rfl _ _) ?_
    exact ms_step_left (step_R rfl _ _) (ms_zero _)
  have h3 : (mkCfgLB 0 1 ((0 : Fin 2) >> L) R) [target_tm]⊢^{1}
      (((0 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) :=
    ms_step_left (step_to_HL rfl _ _) (ms_zero _)
  exact ⟨ms_congr (ms_trans h2 h3) (by omega),
         gsDir_congr (gsDir_trans (by omega) h2 (gsDir_mk_L rfl)) (by omega)⟩

theorem reach_E_ones : ∀ (d : ℕ) (L R : ListBlank (Fin 2)),
    (L {{4}}> ((([1] : List (Fin 2)) ^ d) +> R)) [target_tm]⊢^{d}
      ((((([0] : List (Fin 2)) ^ d) +> L)) {{4}}> R)
  | 0, L, R => ms_zero _
  | d + 1, L, R => by
    have hs : (L {{4}}> ((([1] : List (Fin 2)) ^ (d + 1)) +> R)) =
        mkCfgLB 4 1 L ((([1] : List (Fin 2)) ^ d) +> R) :=
      headRight_cons 4 1 L _
    rw [hs]
    have h1 : (mkCfgLB 4 1 L ((([1] : List (Fin 2)) ^ d) +> R)) [target_tm]⊢^{1}
        (((0 : Fin 2) >> L) {{4}}> ((([1] : List (Fin 2)) ^ d) +> R)) :=
      ms_step_left (step_to_HR rfl _ _) (ms_zero _)
    have h2 := reach_E_ones d ((0 : Fin 2) >> L) R
    have hL : (([0] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> L) =
        (([0] : List (Fin 2)) ^ (d + 1)) +> L := by
      change (([0] : List (Fin 2)) ^ d) +> ([0] +> L) = _
      rw [← lbAppend_append, ← list_pow_succ']
    rw [hL] at h2
    exact ms_congr (ms_trans h1 h2) (by omega)

theorem reach_BR_R1_to_CR (d : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> R))) [target_tm]⊢^{d + 2}
      (((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> L))) {{2}}> R) := by
  have hs : (L {{1}}> ((([1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> R))) =
      mkCfgLB 1 1 L ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> R)) :=
    headRight_cons 1 1 L _
  rw [hs]
  have h1 : (mkCfgLB 1 1 L ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> R))) [target_tm]⊢^{1}
      (((1 : Fin 2) >> L) {{4}}> ((([1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> R))) :=
    ms_step_left (step_to_HR rfl _ _) (ms_zero _)
  have h2 := reach_E_ones d ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)
  have h3 : (((([0] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> L)) {{4}}> ((0 : Fin 2) >> R)) [target_tm]⊢^{1}
      (((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> L))) {{2}}> R) := by
    rw [headRight_cons]
    exact ms_step_left (step_to_HR rfl _ _) (ms_zero _)
  exact ms_congr (ms_trans (ms_trans h1 h2) h3) (by omega)

/-! #### `mCR` Raw Transitions -/

private theorem reach_CR_0 (L R : ListBlank (Fin 2)) :
    ((L {{2}}> ((0 : Fin 2) >> R)) [target_tm]⊢^{1} (L <{{5}} ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{2}}> ((0 : Fin 2) >> R)) 1 Dir.left := by
  rw [headRight_cons]
  exact ⟨ms_step_left (step_to_HL rfl L R) (ms_zero _), gsDir_mk_L rfl⟩

private theorem reach_CR_1 (L R : ListBlank (Fin 2)) :
    (L {{2}}> ((1 : Fin 2) >> R)) [target_tm]⊢^{1} (((0 : Fin 2) >> L) {{0}}> R) := by
  rw [headRight_cons]
  exact ms_step_left (step_to_HR rfl L R) (ms_zero _)

private theorem reach_CR_11 (L R : ListBlank (Fin 2)) :
    ((L {{2}}> (([1, 1] : List (Fin 2)) +> R)) [target_tm]⊢^{2}
      (((0 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{2}}> (([1, 1] : List (Fin 2)) +> R)) 2 Dir.left := by
  have h1 := reach_CR_1 L ((1 : Fin 2) >> R)
  have h2 := reach_AR_1 ((0 : Fin 2) >> L) R
  exact ⟨ms_congr (ms_trans h1 h2.1) (by omega),
         gsDir_congr (gsDir_trans (by omega) h1 h2.2) (by omega)⟩

/-! #### `mDL` Raw Transitions & `L1` / `LW` Sweeps -/

private theorem reach_DL_00_to_AR (L R : ListBlank (Fin 2)) :
    ((([0, 0] : List (Fin 2)) +> L) <{{3}} R) [target_tm]⊢^{1}
      (L {{0}}> (([0, 1] : List (Fin 2)) +> R)) := by
  have hs : ((([0, 0] : List (Fin 2)) +> L) <{{3}} R) = mkCfgLB 3 0 ((0 : Fin 2) >> L) R :=
    headLeft_cons 3 0 _ R
  rw [hs]
  have h1 : step target_tm (mkCfgLB 3 0 ((0 : Fin 2) >> L) R) =
      some (L {{0}}> (([0, 1] : List (Fin 2)) +> R)) := by
    simp [step, target_tm, Tape.write, Tape.move]
  exact ms_step_left h1 (ms_zero _)

private theorem reach_DL_00 (L R : ListBlank (Fin 2)) :
    ((((([0, 0] : List (Fin 2)) +> L)) <{{3}} R) [target_tm]⊢^{2}
      (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm ((([0, 0] : List (Fin 2)) +> L) <{{3}} R) 2 Dir.right := by
  have h1 := reach_DL_00_to_AR L R
  have h2 : ((L {{0}}> (([0, 1] : List (Fin 2)) +> R)) [target_tm]⊢^{1}
      (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R))) ∧
      GSFinalStepDir target_tm (L {{0}}> (([0, 1] : List (Fin 2)) +> R)) 1 Dir.right := by
    have hs : (L {{0}}> (([0, 1] : List (Fin 2)) +> R)) = mkCfgLB 0 0 L ((1 : Fin 2) >> R) :=
      headRight_cons 0 0 L _
    rw [hs]
    exact ⟨ms_step_left (step_to_HR rfl _ _) (ms_zero _), gsDir_mk_R rfl⟩
  exact ⟨ms_congr (ms_trans h1 h2.1) (by omega),
         gsDir_congr (gsDir_trans (by omega) h1 h2.2) (by omega)⟩

theorem reach_DL_L1 : ∀ (d : ℕ) (L R : ListBlank (Fin 2)),
    ((((([1] : List (Fin 2)) ^ (d + 1)) +> L)) <{{3}} R) [target_tm]⊢^{d + 1}
      (L <{{3}} ((([1] : List (Fin 2)) ^ (d + 1)) +> R))
  | 0, L, R => by
    have hs : (((([1] : List (Fin 2)) ^ 1) +> L) <{{3}} R) = mkCfgLB 3 1 L R :=
      headLeft_cons 3 1 L R
    rw [hs]
    exact ms_step_left (step_to_HL rfl L R) (ms_zero _)
  | d + 1, L, R => by
    have hs : (((([1] : List (Fin 2)) ^ (d + 2)) +> L) <{{3}} R) =
        mkCfgLB 3 1 ((([1] : List (Fin 2)) ^ (d + 1)) +> L) R :=
      headLeft_cons 3 1 _ R
    rw [hs]
    have h1 : (mkCfgLB 3 1 ((([1] : List (Fin 2)) ^ (d + 1)) +> L) R) [target_tm]⊢^{1}
        ((((([1] : List (Fin 2)) ^ (d + 1)) +> L)) <{{3}} ((1 : Fin 2) >> R)) :=
      ms_step_left (step_to_HL rfl _ _) (ms_zero _)
    have h2 := reach_DL_L1 d L ((1 : Fin 2) >> R)
    have hR : (([1] : List (Fin 2)) ^ (d + 1)) +> ((1 : Fin 2) >> R) =
        (([1] : List (Fin 2)) ^ (d + 2)) +> R := by
      change (([1] : List (Fin 2)) ^ (d + 1)) +> ([1] +> R) = _
      rw [← lbAppend_append, ← list_pow_succ']
    rw [hR] at h2
    exact ms_congr (ms_trans h1 h2) (by omega)

theorem reach_DL_LW_one (L R : ListBlank (Fin 2)) :
    ((([0, 1, 1, 1] : List (Fin 2)) +> L) <{{3}} R) [target_tm]⊢^{4}
      (L <{{3}} (([1, 1, 0, 1] : List (Fin 2)) +> R)) := by
  have hs : ((([0, 1, 1, 1] : List (Fin 2)) +> L) <{{3}} R) =
      mkCfgLB 3 0 ([1, 1, 1] +> L) R :=
    headLeft_cons 3 0 _ R
  rw [hs]
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_to_HL rfl _ _) (ms_zero _)

theorem reach_DL_LW : ∀ (d : ℕ) (L R : ListBlank (Fin 2)),
    ((((([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> L)) <{{3}} R) [target_tm]⊢^{4 * (d + 1)}
      (L <{{3}} ((([1, 1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> R))
  | 0, L, R => reach_DL_LW_one L R
  | d + 1, L, R => by
    have hsplit : (([0, 1, 1, 1] : List (Fin 2)) ^ (d + 2)) +> L =
        ([0, 1, 1, 1] : List (Fin 2)) +> ((([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> L) := by
      rw [list_pow_succ, lbAppend_append]
    rw [hsplit]
    have h1 := reach_DL_LW_one ((([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> L) R
    have h2 := reach_DL_LW d L (([1, 1, 0, 1] : List (Fin 2)) +> R)
    have hR : (([1, 1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> (([1, 1, 0, 1] : List (Fin 2)) +> R) =
        (([1, 1, 0, 1] : List (Fin 2)) ^ (d + 2)) +> R := by
      rw [← lbAppend_append, ← list_pow_succ']
    rw [hR] at h2
    exact ms_congr (ms_trans h1 h2) (by omega)

private theorem reach_DL_01 (L R : ListBlank (Fin 2)) :
    ((([0, 1] : List (Fin 2)) +> L) <{{3}} R) [target_tm]⊢^{2}
      (L <{{3}} (([0, 1] : List (Fin 2)) +> R)) := by
  have hs : ((([0, 1] : List (Fin 2)) +> L) <{{3}} R) = mkCfgLB 3 0 ((1 : Fin 2) >> L) R :=
    headLeft_cons 3 0 _ R
  rw [hs]
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_to_HL rfl _ _) (ms_zero _)

private theorem reach_DL_011 (L R : ListBlank (Fin 2)) :
    ((([0, 1, 1] : List (Fin 2)) +> L) <{{3}} R) [target_tm]⊢^{3}
      (L <{{3}} (([1, 0, 1] : List (Fin 2)) +> R)) := by
  have h2 := reach_DL_01 ((1 : Fin 2) >> L) R
  have h3 : (((1 : Fin 2) >> L) <{{3}} (([0, 1] : List (Fin 2)) +> R)) [target_tm]⊢^{1}
      (L <{{3}} (([1, 0, 1] : List (Fin 2)) +> R)) := by
    rw [headLeft_cons]
    exact ms_step_left (step_to_HL rfl _ _) (ms_zero _)
  exact ms_congr (ms_trans h2 h3) (by omega)

/-! #### `mFL` Raw Transitions & Halt Step -/

private theorem reach_FL_11 (L R : ListBlank (Fin 2)) :
    ((((([1, 1] : List (Fin 2)) +> L)) <{{5}} R) [target_tm]⊢^{2}
      (((0 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm ((([1, 1] : List (Fin 2)) +> L) <{{5}} R) 2 Dir.right := by
  have hs : ((([1, 1] : List (Fin 2)) +> L) <{{5}} R) = mkCfgLB 5 1 ((1 : Fin 2) >> L) R :=
    headLeft_cons 5 1 _ R
  rw [hs]
  have h1 : (mkCfgLB 5 1 ((1 : Fin 2) >> L) R) [target_tm]⊢^{1}
      mkCfgLB 2 1 L ((1 : Fin 2) >> R) :=
    ms_step_left (step_L rfl _ _) (ms_zero _)
  have h2 : (mkCfgLB 2 1 L ((1 : Fin 2) >> R)) [target_tm]⊢^{1}
      (((0 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> R)) :=
    ms_step_left (step_to_HR rfl _ _) (ms_zero _)
  exact ⟨ms_congr (ms_trans h1 h2) (by omega),
         gsDir_congr (gsDir_trans (by omega) h1 (gsDir_mk_R rfl)) (by omega)⟩

private theorem reach_FL_101 (L R : ListBlank (Fin 2)) :
    ((([1, 0, 1] : List (Fin 2)) +> L) <{{5}} R) [target_tm]⊢^{2}
      (((1 : Fin 2) >> L) <{{5}} (([1, 1] : List (Fin 2)) +> R)) := by
  have hs : ((([1, 0, 1] : List (Fin 2)) +> L) <{{5}} R) =
      mkCfgLB 5 1 ((0 : Fin 2) >> ((1 : Fin 2) >> L)) R :=
    headLeft_cons 5 1 _ R
  rw [hs]
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_to_HL rfl _ _) (ms_zero _)

private theorem reach_FL_1011 (L R : ListBlank (Fin 2)) :
    ((((([1, 0, 1, 1] : List (Fin 2)) +> L)) <{{5}} R) [target_tm]⊢^{4}
      (((0 : Fin 2) >> L) {{0}}> (([1, 1, 1] : List (Fin 2)) +> R))) ∧
    GSFinalStepDir target_tm ((([1, 0, 1, 1] : List (Fin 2)) +> L) <{{5}} R) 4 Dir.right := by
  have h2 := reach_FL_101 ((1 : Fin 2) >> L) R
  have h4 := reach_FL_11 L (([1, 1] : List (Fin 2)) +> R)
  exact ⟨ms_congr (ms_trans h2 h4.1) (by omega),
         gsDir_congr (gsDir_trans (by omega) h2 h4.2) (by omega)⟩

private theorem reach_FL_halt (L R : ListBlank (Fin 2)) :
    ((([1, 0, 0] : List (Fin 2)) +> L) <{{5}} R) [target_tm]⊢^{2}
      mkCfgLB 5 0 L (([1, 1] : List (Fin 2)) +> R) := by
  have hs : ((([1, 0, 0] : List (Fin 2)) +> L) <{{5}} R) =
      mkCfgLB 5 1 ((0 : Fin 2) >> ((0 : Fin 2) >> L)) R :=
    headLeft_cons 5 1 _ R
  rw [hs]
  refine ms_step_left (step_L rfl _ _) ?_
  exact ms_step_left (step_L rfl _ _) (ms_zero _)


/-! ### 5. `HalfUpdate`, `UnifiedJBLU`, Finite Regular-Guard Kernels, and Step Soundness -/

private theorem bitLen_append {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) :
    ∀ (u v : List (Tok × ℕ)),
      guardedStackBitLen spec (u ++ v) = guardedStackBitLen spec u + guardedStackBitLen spec v
  | [], _ => by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | f :: ur, v => by
    simp only [List.cons_append, guardedStackBitLen_nil, guardedStackBitLen_cons, bitLen_append spec ur v]
    omega

private theorem cushionL_eq_zero (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = 0 := rfl

private theorem cushionR_eq_zero (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := rfl

private theorem wL0 : specL.word .L0 = [0] := rfl
private theorem wL1 : specL.word .L1 = [1] := rfl
private theorem wLW : specL.word .LW = [0, 1, 1, 1] := rfl
private theorem wR0 : specR.word .R0 = [0] := rfl
private theorem wR1 : specR.word .R1 = [1] := rfl
private theorem wRW : specR.word .RW = [0, 1] := rfl

/-! #### `HalfUpdate` Structural Combinators -/

private theorem hu_refl {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseA {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (u v rest : List (Tok × ℕ)) {rd wr : ℕ}
    (hrd : rd = guardedStackBitLen spec u) (hwr : wr = guardedStackBitLen spec v) :
    HalfUpdate spec (u ++ rest) (v ++ rest) rd wr false :=
  Or.inl ⟨u, v, rest, rfl, rfl, hrd, hwr, rfl⟩

private theorem hu_prepend {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (u0 rest xs' : List (Tok × ℕ)) {rd wr : ℕ} {peel : Bool}
    (h : HalfUpdate spec rest xs' rd wr peel) :
    HalfUpdate spec (u0 ++ rest) xs' (guardedStackBitLen spec u0 + rd) wr peel := by
  rcases h with ⟨u, v, r, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', r, h1, h2, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨u0 ++ u, v, r, by rw [List.append_assoc, h1], h2,
      by rw [bitLen_append, hrd], hwr, hp⟩
  · exact Or.inr ⟨u0 ++ u, v, t, d, d', r, by rw [List.append_assoc, h1], h2, hst,
      by rw [bitLen_append]; omega, hwr, hp⟩

private theorem hu_postpend {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (v0 xs xs' : List (Tok × ℕ)) {rd wr : ℕ} {peel : Bool}
    (h : HalfUpdate spec xs xs' rd wr peel) :
    HalfUpdate spec xs (v0 ++ xs') rd (guardedStackBitLen spec v0 + wr) peel := by
  rcases h with ⟨u, v, r, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', r, h1, h2, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨u, v0 ++ v, r, h1, by rw [List.append_assoc, h2],
      hrd, by rw [bitLen_append, hwr], hp⟩
  · exact Or.inr ⟨u, v0 ++ v, t, d, d', r, h1, by rw [List.append_assoc, h2], hst,
      hrd, by rw [bitLen_append]; omega, hp⟩

private theorem hu_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push1L k L) 0 k false := by
  cases k with
  | zero => exact hu_refl specL L
  | succ k' =>
    cases L with
    | nil =>
      exact Or.inl ⟨[], [(.L1, k')], [], rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | LW =>
        exact Or.inl ⟨[], [(.L1, k')], (_, d) :: rest, rfl, rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
      | L1 =>
        exact Or.inr ⟨[], [], .L1, d, d + k' + 1, rest, rfl, rfl, by decide,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
          by simp [show ¬ (d + k' + 1 < d) by omega]⟩

private theorem hu_pushLWs (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushLWs k L) 0 (4 * k) false := by
  cases k with
  | zero => exact hu_refl specL L
  | succ k' =>
    cases L with
    | nil =>
      exact Or.inl ⟨[], [(.LW, k')], [], rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | L1 =>
        exact Or.inl ⟨[], [(.LW, k')], (_, d) :: rest, rfl, rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
      | LW =>
        exact Or.inr ⟨[], [], .LW, d, d + k' + 1, rest, rfl, rfl, by decide,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
          by simp [show ¬ (d + k' + 1 < d) by omega]⟩

private theorem pushLWs_succ_not_L1 (k : ℕ) (L : List (TokL × ℕ)) :
    push1L 1 (pushLWs (k + 1) L) = [(.L1, 0)] ++ pushLWs (k + 1) L := by
  cases L with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem hu_push1L_pushLWs (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (push1L 1 (pushLWs k L)) 0 (4 * k + 1) false := by
  cases k with
  | zero => exact hu_push1L 1 L
  | succ k' =>
    rw [pushLWs_succ_not_L1 k' L]
    have h := hu_postpend specL [(.L1, 0)] L (pushLWs (k' + 1) L) (hu_pushLWs (k' + 1) L)
    have hlen : guardedStackBitLen specL [(.L1, 0)] + 4 * (k' + 1) = 4 * (k' + 1) + 1 := by
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
    rwa [hlen] at h

private theorem hu_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (push1R k R) 0 k false := by
  cases k with
  | zero => exact hu_refl specR R
  | succ k' =>
    cases R with
    | nil =>
      exact Or.inl ⟨[], [(.R1, k')], [], rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | RW =>
        exact Or.inl ⟨[], [(.R1, k')], (_, d) :: rest, rfl, rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩
      | R1 =>
        exact Or.inr ⟨[], [], .R1, d, d + k' + 1, rest, rfl, rfl, by decide,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
          by simp [show ¬ (d + k' + 1 < d) by omega]⟩

private theorem hu_pushRWs (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushRWs k R) 0 (2 * k) false := by
  cases k with
  | zero => exact hu_refl specR R
  | succ k' =>
    cases R with
    | nil =>
      exact Or.inl ⟨[], [(.RW, k')], [], rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | R1 =>
        exact Or.inl ⟨[], [(.RW, k')], (_, d) :: rest, rfl, rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
      | RW =>
        exact Or.inr ⟨[], [], .RW, d, d + k' + 1, rest, rfl, rfl, by decide,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
          by simp [show ¬ (d + k' + 1 < d) by omega]⟩

private theorem hu_push1R_pushRWs (j : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (push1R j (pushRWs 1 R)) 0 (j + 2) false := by
  cases j with
  | zero => exact hu_pushRWs 1 R
  | succ j' =>
    have heq : push1R (j' + 1) (pushRWs 1 R) = [(.R1, j')] ++ pushRWs 1 R := by
      cases R with
      | nil => rfl
      | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl
    rw [heq]
    have h := hu_postpend specR [(.R1, j')] R (pushRWs 1 R) (hu_pushRWs 1 R)
    have hlen : guardedStackBitLen specR [(.R1, j')] + 2 * 1 = j' + 1 + 2 := by
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
    rwa [hlen] at h

private theorem hu_push1101R : ∀ (n : ℕ) (R : List (TokR × ℕ)),
    HalfUpdate specR R (push1101R n R) 0 (4 * n) false
  | 0, R => hu_refl specR R
  | 1, R => hu_push1R_pushRWs 2 R
  | n + 2, R => by
    have heq : push1101R (n + 2) R = [(.R1, 1), (.RW, 0)] ++ push1101R (n + 1) R := by
      dsimp only [push1101R]
      cases hsub : push1101R n R with
      | nil => rfl
      | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl
    rw [heq]
    have h := hu_postpend specR [(.R1, 1), (.RW, 0)] R (push1101R (n + 1) R)
      (hu_push1101R (n + 1) R)
    have hlen : guardedStackBitLen specR [(.R1, 1), (.RW, 0)] + 4 * (n + 1) = 4 * (n + 2) := by
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
    rwa [hlen] at h

private theorem hu_push0L_one (L : List (TokL × ℕ)) :
    ∃ rd wr peel, rd ≤ 3 ∧ wr ≤ 4 ∧ HalfUpdate specL L (push0L 1 L) rd wr peel := by
  cases L with
  | nil => exact ⟨0, 0, false, by omega, by omega, hu_refl specL []⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | L0 =>
      refine ⟨0, 1, false, by omega, by omega, ?_⟩
      exact Or.inr ⟨[], [], .L0, d, d + 1, rest, rfl, rfl, by decide,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
        by simp [show ¬ (d + 1 < d) by omega]⟩
    | LW =>
      refine ⟨0, 1, false, by omega, by omega, ?_⟩
      exact Or.inl ⟨[], [(.L0, 0)], (.LW, d) :: rest, rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
    | L1 =>
      cases d with
      | zero =>
        refine ⟨0, 1, false, by omega, by omega, ?_⟩
        exact Or.inl ⟨[], [(.L0, 0)], (.L1, 0) :: rest, rfl, rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
      | succ d1 =>
        cases d1 with
        | zero =>
          refine ⟨0, 1, false, by omega, by omega, ?_⟩
          exact Or.inl ⟨[], [(.L0, 0)], (.L1, 1) :: rest, rfl, rfl, rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
        | succ d' =>
          cases d' with
          | zero =>
            refine ⟨3, 4, false, by omega, by omega, ?_⟩
            have h := hu_prepend specL [(.L1, 2)] rest (pushLWs 1 rest) (hu_pushLWs 1 rest)
            simpa [push0L, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
          | succ m =>
            refine ⟨3, 4, true, by omega, by omega, ?_⟩
            dsimp only [push0L, pushLWs]
            exact Or.inr ⟨[], [(.LW, 0)], .L1, m + 3, m, rest, rfl, rfl, by decide,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
              by simp [show m < m + 3 ∧ 2 ≤ m + 3 by omega]⟩

private theorem hu_pfx_push0L_not_L1 (u L : List (TokL × ℕ))
    (hnot : ∀ d r, L ≠ (.L1, d) :: r) :
    ∃ wr, wr ≤ 1 ∧ HalfUpdate specL (u ++ L) (push0L 1 L) (guardedStackBitLen specL u) wr false := by
  cases L with
  | nil =>
    exact ⟨0, by omega, Or.inl ⟨u, [], [], rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | L1 => exact absurd rfl (hnot d rest)
    | L0 =>
      refine ⟨1, by omega, ?_⟩
      dsimp only [push0L]
      exact Or.inr ⟨u, [], .L0, d, d + 1, rest, rfl, rfl, by decide,
        by simp [specL]; try omega,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
        by simp [show ¬ (d + 1 < d) by omega]⟩
    | LW =>
      refine ⟨1, by omega, ?_⟩
      dsimp only [push0L]
      exact Or.inl ⟨u, [(.L0, 0)], (.LW, d) :: rest, rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩

private theorem hu_pfx_push0R_not_R1 (u R : List (TokR × ℕ))
    (hnot : ∀ d r, R ≠ (.R1, d) :: r) :
    ∃ wr, wr ≤ 1 ∧ HalfUpdate specR (u ++ R) (push0R 1 R) (guardedStackBitLen specR u) wr false := by
  cases R with
  | nil =>
    exact ⟨0, by omega, Or.inl ⟨u, [], [], rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | R1 => exact absurd rfl (hnot d rest)
    | R0 =>
      refine ⟨1, by omega, ?_⟩
      dsimp only [push0R]
      exact Or.inr ⟨u, [], .R0, d, d + 1, rest, rfl, rfl, by decide,
        by simp [specR]; try omega,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
        by simp [show ¬ (d + 1 < d) by omega]⟩
    | RW =>
      refine ⟨1, by omega, ?_⟩
      dsimp only [push0R]
      exact Or.inl ⟨u, [(.R0, 0)], (.RW, d) :: rest, rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR], rfl⟩

private theorem bitLen_L_mid (d : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push1L 1 (push0L d (push1L 1 L))) =
      d + 2 + guardedStackBitLen specL L := by
  have hne : push1L 1 L ≠ [] := by
    cases L with
    | nil => intro hc; cases hc
    | cons f rest => rcases f with ⟨t, _⟩; cases t <;> (intro hc; cases hc)
  rw [bitLen_push1L, bitLen_push0L_ne_nil d hne, bitLen_push1L]
  omega

private theorem L_mid_ne_nil (d : ℕ) (L : List (TokL × ℕ)) :
    push1L 1 (push0L d (push1L 1 L)) ≠ [] := by
  cases h : push0L d (push1L 1 L) with
  | nil => intro hc; cases hc
  | cons f rest => rcases f with ⟨t, _⟩; cases t <;> (intro hc; cases hc)

private theorem L_mid_succ_head (d' : ℕ) (L : List (TokL × ℕ)) :
    ∃ r, push1L 1 (push0L (d' + 1) (push1L 1 L)) = (.L1, 0) :: r := by
  cases L with
  | nil => exact ⟨_, rfl⟩
  | cons f rest =>
    rcases f with ⟨t, dL⟩
    cases t with
    | L0 | LW => exact ⟨_, rfl⟩
    | L1 =>
      cases dL with
      | zero => exact ⟨_, rfl⟩
      | succ dL1 =>
        cases dL1 with
        | zero =>
          cases d' with
          | zero =>
            dsimp only [push1L, push0L]
            cases rest with
            | nil => exact ⟨_, rfl⟩
            | cons g rg => rcases g with ⟨tg, _⟩; cases tg <;> exact ⟨_, rfl⟩
          | succ _ => exact ⟨_, rfl⟩
        | succ _ =>
          cases d' <;> exact ⟨_, rfl⟩

private theorem hu_L_mid (d : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr peel, rd ≤ 2 ∧ wr ≤ d + 4 ∧
      HalfUpdate specL L (push1L 1 (push0L d (push1L 1 L))) rd wr peel := by
  cases d with
  | zero =>
    have heq : push1L 1 (push0L 0 (push1L 1 L)) = push1L 2 L := by
      dsimp only [push0L]; exact push1L_add 1 1 L
    rw [heq]
    exact ⟨0, 2, false, by omega, by omega, hu_push1L 2 L⟩
  | succ d' =>
    cases L with
    | nil =>
      refine ⟨0, d' + 3, false, by omega, by omega, ?_⟩
      exact Or.inl ⟨[], [(.L1, 0), (.L0, d'), (.L1, 0)], [], rfl, rfl, rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
    | cons f rest =>
      rcases f with ⟨t, dL⟩
      cases t with
      | L0 | LW =>
        refine ⟨0, d' + 3, false, by omega, by omega, ?_⟩
        exact Or.inl ⟨[], [(.L1, 0), (.L0, d'), (.L1, 0)], (_, dL) :: rest, rfl, rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
      | L1 =>
        cases dL with
        | zero =>
          refine ⟨1, d' + 4, false, by omega, by omega, ?_⟩
          exact Or.inl ⟨[(.L1, 0)], [(.L1, 0), (.L0, d'), (.L1, 1)], rest, rfl, rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
        | succ dL1 =>
          cases dL1 with
          | zero =>
            cases d' with
            | zero =>
              refine ⟨2, 5, false, by omega, by omega, ?_⟩
              have heq : push1L 1 (push0L 1 (push1L 1 ((.L1, 1) :: rest))) =
                  [(.L1, 0)] ++ pushLWs 1 rest := by
                dsimp only [push1L, push0L]
                cases rest with
                | nil => rfl
                | cons g rg => rcases g with ⟨tg, _⟩; cases tg <;> rfl
              rw [heq]
              have h := hu_prepend specL [(.L1, 1)] rest ([(.L1, 0)] ++ pushLWs 1 rest)
                (hu_postpend specL [(.L1, 0)] rest (pushLWs 1 rest) (hu_pushLWs 1 rest))
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
            | succ k' =>
              refine ⟨2, k' + 6, false, by omega, by omega, ?_⟩
              have heq : push1L 1 (push0L (k' + 2) (push1L 1 ((.L1, 1) :: rest))) =
                  [(.L1, 0), (.L0, k')] ++ pushLWs 1 rest := rfl
              rw [heq]
              have h := hu_prepend specL [(.L1, 1)] rest
                ([(.L1, 0), (.L0, k')] ++ pushLWs 1 rest)
                (hu_postpend specL [(.L1, 0), (.L0, k')] rest (pushLWs 1 rest) (hu_pushLWs 1 rest))
              have hlen : guardedStackBitLen specL [(.L1, 0), (.L0, k')] + 4 * 1 = k' + 6 := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
              have hrd : guardedStackBitLen specL [(.L1, 1)] + 0 = 2 := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
              rwa [hlen, hrd] at h
          | succ m =>
            cases d' with
            | zero =>
              refine ⟨2, 5, true, by omega, by omega, ?_⟩
              dsimp only [push1L, push0L, pushLWs]
              exact Or.inr ⟨[], [(.L1, 0), (.LW, 0)], .L1, m + 2, m, rest, rfl, rfl, by decide,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                by simp [show m < m + 2 ∧ 2 ≤ m + 2 by omega]⟩
            | succ k' =>
              refine ⟨2, k' + 6, true, by omega, by omega, ?_⟩
              dsimp only [push1L, push0L, pushLWs]
              exact Or.inr ⟨[], [(.L1, 0), (.L0, k'), (.LW, 0)], .L1, m + 2, m, rest, rfl, rfl,
                by decide,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                by simp [show m < m + 2 ∧ 2 ≤ m + 2 by omega]⟩

private theorem hu_L_mid2_odd (d k : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr peel, rd ≤ 2 ∧ wr ≤ 4 * k + d + 6 ∧
      HalfUpdate specL L (pushLWs k (push0L 1 (push1L 1 (push0L d (push1L 1 L))))) rd wr peel := by
  cases d with
  | zero =>
    have hmid : push1L 1 (push0L 0 (push1L 1 L)) = push1L 2 L := push1L_add 1 1 L
    rw [hmid]
    cases L with
    | nil =>
      set v0 := (match k with | 0 => ([] : List (TokL × ℕ)) | k' + 1 => [(.LW, k')]) ++
        [(.L0, 0), (.L1, 1)]
      have heq : pushLWs k (push0L 1 (push1L 2 [])) = v0 := by cases k <;> rfl
      rw [heq]
      refine ⟨0, guardedStackBitLen specL v0, false, by omega, ?_,
        Or.inl ⟨[], v0, [], rfl, (List.append_nil v0).symm, rfl, rfl, rfl⟩⟩
      cases k <;> (simp [v0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
    | cons f rest =>
      rcases f with ⟨t, dL⟩
      cases t with
      | L0 =>
        set v0 := (match k with | 0 => ([] : List (TokL × ℕ)) | k' + 1 => [(.LW, k')]) ++
          [(.L0, 0), (.L1, 1)]
        have heq : pushLWs k (push0L 1 (push1L 2 ((.L0, dL) :: rest))) =
            v0 ++ ((.L0, dL) :: rest) := by
          cases k <;> rfl
        rw [heq]
        refine ⟨0, guardedStackBitLen specL v0, false, by omega, ?_,
          Or.inl ⟨[], v0, (.L0, dL) :: rest, rfl, rfl, rfl, rfl, rfl⟩⟩
        cases k <;> (simp [v0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
      | LW =>
        set v0 := (match k with | 0 => ([] : List (TokL × ℕ)) | k' + 1 => [(.LW, k')]) ++
          [(.L0, 0), (.L1, 1)]
        have heq : pushLWs k (push0L 1 (push1L 2 ((.LW, dL) :: rest))) =
            v0 ++ ((.LW, dL) :: rest) := by
          cases k <;> rfl
        rw [heq]
        refine ⟨0, guardedStackBitLen specL v0, false, by omega, ?_,
          Or.inl ⟨[], v0, (.LW, dL) :: rest, rfl, rfl, rfl, rfl, rfl⟩⟩
        cases k <;> (simp [v0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
      | L1 =>
        cases dL with
        | zero =>
          have heq : pushLWs k (push0L 1 (push1L 2 ((.L1, 0) :: rest))) =
              pushLWs (k + 1) rest := by
            dsimp only [push1L, push0L]
            cases k with
            | zero => rfl
            | succ k' =>
              cases rest with
              | nil => dsimp only [pushLWs]; congr 2; omega
              | cons g rg =>
                rcases g with ⟨tg, dg⟩
                cases tg <;> (dsimp only [pushLWs]; try (congr 2; omega))
          rw [heq]
          refine ⟨1, 4 * (k + 1), false, by omega, by omega, ?_⟩
          have h := hu_prepend specL [(.L1, 0)] rest (pushLWs (k + 1) rest) (hu_pushLWs (k + 1) rest)
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
        | succ m =>
          have heq : pushLWs k (push0L 1 (push1L 2 ((.L1, m + 1) :: rest))) =
              [(.LW, k)] ++ (.L1, m) :: rest := by
            cases k with
            | zero => rfl
            | succ k' => dsimp only [push1L, push0L, pushLWs]; congr 2; omega
          rw [heq]
          refine ⟨1, 4 * k + 4, decide (m < m + 1 ∧ 2 ≤ m + 1), by omega, by omega, ?_⟩
          exact Or.inr ⟨[], [(.LW, k)], .L1, m + 1, m, rest, rfl, rfl, by decide,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
  | succ d' =>
    rcases L_mid_succ_head d' L with ⟨r, hr⟩
    rcases hu_L_mid (d' + 1) L with ⟨rd, wr, peel, hrd, hwr, hmid⟩
    have heq : pushLWs k (push0L 1 (push1L 1 (push0L (d' + 1) (push1L 1 L)))) =
        ((match k with | 0 => [] | k' + 1 => [(.LW, k')]) ++ [(.L0, 0)]) ++
          push1L 1 (push0L (d' + 1) (push1L 1 L)) := by
      rw [hr]
      cases k <;> rfl
    rw [heq]
    set v0 := (match k with | 0 => ([] : List (TokL × ℕ)) | k' + 1 => [(.LW, k')]) ++ [(.L0, 0)]
    have hv0 : guardedStackBitLen specL v0 = 4 * k + 1 := by
      cases k <;> (simp [v0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
    refine ⟨rd, guardedStackBitLen specL v0 + wr, peel, hrd, by omega, ?_⟩
    exact hu_postpend specL v0 L _ hmid

private theorem hu_L_mid2_even (d k : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr peel, rd ≤ 2 ∧ wr ≤ 4 * k + d + 7 ∧
      HalfUpdate specL L
        (push1L 1 (pushLWs k (push0L 1 (push1L 1 (push0L d (push1L 1 L)))))) rd wr peel := by
  rcases hu_L_mid2_odd d k L with ⟨rd, wr, peel, hrd, hwr, hodd⟩
  have hnot1 : ∀ dr rr,
      pushLWs k (push0L 1 (push1L 1 (push0L d (push1L 1 L)))) ≠ (.L1, dr) :: rr := by
    cases k with
    | zero =>
      cases hd : push1L 1 (push0L d (push1L 1 L)) with
      | nil => intro _ _ hc; cases hc
      | cons f rest =>
        rcases f with ⟨t, df⟩
        cases t with
        | L0 | LW => intro _ _ hc; cases hc
        | L1 =>
          cases df with
          | zero => intro _ _ hc; cases hc
          | succ df1 =>
            cases df1 with
            | zero => intro _ _ hc; cases hc
            | succ df2 =>
              dsimp only [push0L]
              cases htl : (match df2 with | 0 => rest | m + 1 => (.L1, m) :: rest) with
              | nil => intro _ _ hc; cases hc
              | cons g rg => rcases g with ⟨tg, _⟩; cases tg <;> (intro _ _ hc; cases hc)
    | succ k' =>
      cases hp : push0L 1 (push1L 1 (push0L d (push1L 1 L))) with
      | nil => intro _ _ hc; cases hc
      | cons f rest => rcases f with ⟨t, _⟩; cases t <;> (intro _ _ hc; cases hc)
  have heq : push1L 1 (pushLWs k (push0L 1 (push1L 1 (push0L d (push1L 1 L))))) =
      [(.L1, 0)] ++ pushLWs k (push0L 1 (push1L 1 (push0L d (push1L 1 L)))) := by
    cases hx : pushLWs k (push0L 1 (push1L 1 (push0L d (push1L 1 L)))) with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, df⟩
      cases t with
      | L0 | LW => rfl
      | L1 => exact absurd hx (hnot1 df rest)
  rw [heq]
  refine ⟨rd, guardedStackBitLen specL [(.L1, 0)] + wr, peel, hrd, ?_,
    hu_postpend specL [(.L1, 0)] L _ hodd⟩
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega

/-! #### Four `UnifiedJBLU` & Step-Soundness Bundle Combinators -/

private theorem jblu_same_R {m m' : StackMode} (hm : modeIsRight m = true)
    (hm' : modeIsRight m' = true) {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {peelL : Bool}
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL peelL)
    (hR : HalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16)
    (hwr : wrL + wrR ≤ n + 16)
    (hgrowL : (peelL = false ∧ guardedStackBitLen specL L ≤ guardedStackBitLen specL L') ∨
              guardedStackBitLen specL L < guardedStackBitLen specL L') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', cushionL_eq_zero, cushionR_eq_zero, cushionL_eq_zero, cushionR_eq_zero]
  refine ⟨hn, rdL, wrL, rdR, wrR, peelL, false, hL, hR, hrd, hwr, by simp, ?_, ?_,
    (fun h => by cases h)⟩
  · intro _
    simp only [↓reduceIte, Nat.zero_add]
    exact ⟨Or.inr (by rcases hgrowL with ⟨_, hle⟩ | hlt <;> omega), trivial⟩
  · intro hp
    simp only [Nat.zero_add]
    rcases hgrowL with ⟨hp0, _⟩ | hlt
    · rw [hp0] at hp; cases hp
    · exact Or.inl hlt

private theorem jblu_same_L {m m' : StackMode} (hm : modeIsRight m = false)
    (hm' : modeIsRight m' = false) {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ}
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL false)
    (hR : HalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16)
    (hwr : wrL + wrR ≤ n + 16)
    (hgrowR : guardedStackBitLen specR R ≤ guardedStackBitLen specR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', cushionL_eq_zero, cushionR_eq_zero, cushionL_eq_zero, cushionR_eq_zero]
  refine ⟨hn, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, by simp, ?_,
    (fun h => by cases h), (fun h => by cases h)⟩
  intro _
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  exact ⟨Or.inr hgrowR, trivial⟩

private theorem jblu_flip_RL {m m' : StackMode} (hm : modeIsRight m = true)
    (hm' : modeIsRight m' = false) {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {peelL peelR : Bool}
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL peelL)
    (hR : HalfUpdate specR R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ n + 16)
    (hwr : wrL + wrR ≤ n + 16)
    (hcondL : peelL = false ∨ guardedStackBitLen specL L < guardedStackBitLen specL L')
    (hcondR : peelR = false ∨
      guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', cushionL_eq_zero, cushionR_eq_zero, cushionL_eq_zero, cushionR_eq_zero]
  refine ⟨hn, rdL, wrL, rdR, wrR, peelL, peelR, hL, hR, hrd, hwr, ?_,
    (fun h => by cases h), ?_, ?_⟩
  · simp only [Nat.zero_add]
    rintro ⟨⟨hpL, hnlt⟩, _⟩
    rcases hcondL with hp0 | hlt
    · rw [hp0] at hpL; cases hpL
    · exact hnlt hlt
  · intro hpL
    simp only [Nat.zero_add]
    rcases hcondL with hp0 | hlt
    · rw [hp0] at hpL; cases hpL
    · exact Or.inl hlt
  · intro hpR
    simp only [Nat.zero_add]
    rcases hcondR with hp0 | hle
    · rw [hp0] at hpR; cases hpR
    · exact Or.inr ⟨trivial, trivial, hle⟩

private theorem jblu_flip_LR {m m' : StackMode} (hm : modeIsRight m = false)
    (hm' : modeIsRight m' = true) {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {peelL : Bool}
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL peelL)
    (hR : HalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16)
    (hwr : wrL + wrR ≤ n + 16)
    (hcondL : peelL = false ∨
      guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L) (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L') (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', cushionL_eq_zero, cushionR_eq_zero, cushionL_eq_zero, cushionR_eq_zero]
  refine ⟨hn, rdL, wrL, rdR, wrR, peelL, false, hL, hR, hrd, hwr, by simp,
    (fun h => by cases h), ?_, (fun h => by cases h)⟩
  intro hpL
  simp only [Nat.zero_add]
  rcases hcondL with hp0 | hle
  · rw [hp0] at hpL; cases hpL
  · exact Or.inr ⟨trivial, trivial, hle⟩

private theorem pack_RR {s s' : GuardedStackState StackMode TokL TokR}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = true)
    (hval : evalOneSidedValid guardSpec s' = true) (n : ℕ)
    (hjblu : UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
      (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
      (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
      s.L s'.L s.R s'.R n)
    (hms : (evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :=
  ⟨hval, n, hjblu, (fun _ h => by rw [hm'] at h; cases h), (fun h => by rw [hm] at h; cases h), hms⟩

private theorem pack_LL {s s' : GuardedStackState StackMode TokL TokR}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = false)
    (hval : evalOneSidedValid guardSpec s' = true) (n : ℕ)
    (hjblu : UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
      (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
      (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
      s.L s'.L s.R s'.R n)
    (hms : (evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :=
  ⟨hval, n, hjblu, (fun h => by rw [hm] at h; cases h), (fun _ h => by rw [hm'] at h; cases h), hms⟩

private theorem pack_RL {s s' : GuardedStackState StackMode TokL TokR}
    (hm : modeIsRight s.mode = true)
    (hval : evalOneSidedValid guardSpec s' = true) (n : ℕ)
    (hjblu : UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
      (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
      (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
      s.L s'.L s.R s'.R n)
    (hdir : GSFinalStepDir target_tm (evalStackCfg s) n Dir.left)
    (hms : (evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :=
  ⟨hval, n, hjblu, (fun _ _ => hdir), (fun h => by rw [hm] at h; cases h), hms⟩

private theorem pack_LR {s s' : GuardedStackState StackMode TokL TokR}
    (hm : modeIsRight s.mode = false)
    (hval : evalOneSidedValid guardSpec s' = true) (n : ℕ)
    (hjblu : UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
      (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
      (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
      s.L s'.L s.R s'.R n)
    (hdir : GSFinalStepDir target_tm (evalStackCfg s) n Dir.right)
    (hms : (evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
      ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :=
  ⟨hval, n, hjblu, (fun h => by rw [hm] at h; cases h), (fun _ _ => hdir), hms⟩

/-! #### `rKeyR` Algebraic Identities, `listDfa` Capping, and Finite `decide` Kernels -/

private theorem rKeyR_eq_zero_iff (R : List (TokR × ℕ)) : rKeyR R = 0 ↔ R = [] := by
  cases R with
  | nil => simp [rKeyR]
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | R0 | RW => simp [rKeyR]
    | R1 => cases d <;> cases rest <;> simp [rKeyR]

private theorem rKeyR_push1R_one (R : List (TokR × ℕ)) :
    rKeyR (push1R 1 R) = if rKeyR R = 0 then 1 else 3 := by
  cases R with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    have hne : rKeyR ((t, d) :: rest) ≠ 0 := by
      intro h0; exact List.cons_ne_nil _ _ ((rKeyR_eq_zero_iff _).mp h0)
    simp only [hne, ↓reduceIte]
    cases t <;> rfl

private theorem rKeyR_push1R_ge2 (k : ℕ) (R : List (TokR × ℕ)) :
    rKeyR (push1R (k + 2) R) = 3 := by
  cases R with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | R0 | RW => rfl
    | R1 => dsimp only [push1R]; rw [show d + (k + 1) + 1 = (d + k + 1) + 1 by omega]; rfl

private theorem rKeyR_pushRWs_pos (k : ℕ) (R : List (TokR × ℕ)) :
    rKeyR (pushRWs (k + 1) R) = 2 := by
  cases R with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, _⟩; cases t <;> rfl

private theorem rKeyR_push1101R_pos (n : ℕ) (R : List (TokR × ℕ)) :
    rKeyR (push1101R (n + 1) R) = 3 :=
  rKeyR_push1R_ge2 0 (pushRWs 1 (push1101R n R))

private theorem rKeyR_push0R_one (R : List (TokR × ℕ)) :
    rKeyR (push0R 1 R) = if rKeyR R = 0 then 0 else 2 := by
  cases R with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    have hne : rKeyR ((t, d) :: rest) ≠ 0 := by
      intro h0; exact List.cons_ne_nil _ _ ((rKeyR_eq_zero_iff _).mp h0)
    simp only [hne, ↓reduceIte]
    cases t with
    | R0 | RW => rfl
    | R1 => exact rKeyR_pushRWs_pos 0 _

private theorem qTopL_cons (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) :
    qTopL ((t, d) :: rest) = listDfa ((specL.word t) ^ (d + 1)) (qTopL rest) := by
  unfold qTopL
  rw [flatL, listDfa_append]

private theorem qTopL_not_head_L1 {L : List (TokL × ℕ)} (h : ∀ d r, L ≠ (.L1, d) :: r) :
    ∃ q0 : Fin 17, qTopL L = stepBitL 0 q0 := by
  cases L with
  | nil => exact ⟨0, rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | L1 => exact absurd rfl (h d rest)
    | L0 => rw [qTopL_cons, specL, list_pow_succ, listDfa_append]; exact ⟨_, rfl⟩
    | LW => rw [qTopL_cons, specL, list_pow_succ, listDfa_append]; exact ⟨_, rfl⟩

private theorem listDfa_zeros_cap (d : ℕ) (q : Fin 17) :
    ∃ c : Fin 4,
      listDfa (([0] : List (Fin 2)) ^ d) q = listDfa (([0] : List (Fin 2)) ^ c.val) q := by
  by_cases h : d ≤ 3
  · exact ⟨⟨d, by omega⟩, rfl⟩
  · refine ⟨⟨3, by omega⟩, ?_⟩
    rw [show d = (d - 3) + 3 by omega, ldfa_zeros_ge3 q (d - 3)]
    rfl

private theorem listDfa_ones_cap (d : ℕ) (q : Fin 17) :
    ∃ c : Fin 6,
      listDfa (([1] : List (Fin 2)) ^ d) q = listDfa (([1] : List (Fin 2)) ^ c.val) q := by
  by_cases h : d ≤ 5
  · exact ⟨⟨d, by omega⟩, rfl⟩
  · refine ⟨⟨5, by omega⟩, ?_⟩
    rw [show d = (d - 5) + 5 by omega, ldfa_ones_ge5 q (d - 5)]
    rfl

private theorem listDfa_lw_cap (d : ℕ) (q : Fin 17) :
    ∃ c : Fin 3,
      listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ d) q =
        listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ c.val) q := by
  by_cases h : d ≤ 2
  · exact ⟨⟨d, by omega⟩, rfl⟩
  · refine ⟨⟨2, by omega⟩, ?_⟩
    rw [show d = (d - 2) + 2 by omega, ldfa_lw_ge2 q (d - 2)]

private theorem listDfa_lw_pos_cap (d : ℕ) (q : Fin 17) :
    ∃ c : Fin 2,
      listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) q =
        listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (c.val + 1)) q := by
  cases d with
  | zero => exact ⟨⟨0, by omega⟩, rfl⟩
  | succ d' =>
    refine ⟨⟨1, by omega⟩, ?_⟩
    rw [ldfa_lw_ge2 q d']

-- Finite `decide` guard-preservation & reachability kernels (`0` unbounded quantifiers)
private theorem dfa_mAR_nil : ∀ q : Fin 17,
    accL .mAR 0 q = true → accL .mBR 0 (stepBitL 1 q) = true := by decide

private theorem dfa_mAR_RW_odd : ∀ (q : Fin 17) (c : Fin 2) (rk2 : Fin 4),
    accL .mAR 2 q = true →
    accL .mAR rk2 (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (c.val + 1)) q) = true := by decide

private theorem dfa_mAR_RW_even : ∀ (q : Fin 17) (c : Fin 3) (rk2 : Fin 4),
    accL .mAR 2 q = true →
    accL .mBR (if rk2 = 0 then 1 else 3)
      (stepBitL 1 (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ c.val) q)) = true := by decide

private theorem dfa_mAR_R1_rk1 : ∀ q : Fin 17,
    accL .mAR 1 q = true → accL .mDL 0 q = true := by decide

private theorem dfa_mAR_R1_rk3 : ∀ q : Fin 17,
    accL .mAR 3 q = true → accL .mDL 2 q = true := by decide

private theorem dfa_mAR_R0_0 : ∀ (q : Fin 17) (rk2 : Fin 4),
    accL .mAR 2 q = true → accL .mBR rk2 (stepBitL 1 q) = true := by decide

private theorem dfa_mAR_R0_not_nil : accL .mAR 2 0 = false := by decide

private theorem dfa_mAR_R0_succ : ∀ q : Fin 17,
    accL .mAR 2 q = true → accL .mDL 2 (stepBitL 0 q) = true := by decide

private theorem dfa_mBR_rk02_head_L1 : ∀ q0 : Fin 17,
    accL .mBR 0 (stepBitL 0 q0) = false ∧ accL .mBR 2 (stepBitL 0 q0) = false := by decide

private theorem dfa_mBR_rk02_dL0 : ∀ (c : Fin 6) (q0 : Fin 17),
    accL .mBR 0 (listDfa (([1] : List (Fin 2)) ^ (c.val + 2)) (stepBitL 0 q0)) = false ∧
    accL .mBR 2 (listDfa (([1] : List (Fin 2)) ^ (c.val + 2)) (stepBitL 0 q0)) = false := by decide

private theorem dfa_mBR_rk0_step : ∀ q0 : Fin 17,
    accL .mBR 0 (stepBitL 1 (stepBitL 0 q0)) = true →
    accL .mDL 0 (stepBitL 0 (stepBitL 0 q0)) = true := by decide

private theorem dfa_mBR_rk2_step : ∀ q0 : Fin 17,
    accL .mBR 2 (stepBitL 1 (stepBitL 0 q0)) = true →
    accL .mDL 2 (stepBitL 0 (stepBitL 0 q0)) = true := by decide

private theorem dfa_mBR_R1_nil : ∀ (rk : Fin 4) (c : Fin 4) (q : Fin 17),
    (rk = 1 ∨ rk = 3) →
    accL .mBR rk q = true →
    accL .mCR 0 (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ c.val) (stepBitL 1 q))) = true := by
  decide

private theorem dfa_mBR_R1_to_CR : ∀ (c : Fin 4) (rk2 : Fin 4) (q : Fin 17),
    accL .mBR 3 q = true →
    accL .mCR rk2 (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ c.val) (stepBitL 1 q))) = true := by
  decide

private theorem dfa_mBR_R1_R0_succ : ∀ (c : Fin 4) (rk2 : Fin 4) (q : Fin 17),
    accL .mBR 3 q = true →
    accL .mFL (if rk2 = 0 then 1 else 3)
      (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ c.val) (stepBitL 1 q))) = true := by decide

private theorem dfa_mBR_R1_RW_odd : ∀ (cd : Fin 4) (cw : Fin 2) (rk2 : Fin 4) (q : Fin 17),
    accL .mBR 3 q = true →
    accL .mAR rk2
      (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1))
        (stepBitL 0 (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ cd.val) (stepBitL 1 q))))) = true := by
  decide

private theorem dfa_mBR_R1_RW_even : ∀ (cd : Fin 4) (cw : Fin 3) (rk2 : Fin 4) (q : Fin 17),
    accL .mBR 3 q = true →
    accL .mBR (if rk2 = 0 then 1 else 3)
      (stepBitL 1 (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ cw.val)
        (stepBitL 0 (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ cd.val) (stepBitL 1 q)))))) = true := by
  decide

private theorem dfa_mCR_not_nil : ∀ rk : Fin 4, accL .mCR rk 0 = false := by decide

private theorem dfa_mCR_nil : ∀ q : Fin 17,
    accL .mCR 0 q = true → accL .mFL 1 q = true := by decide

private theorem dfa_mCR_R0 : ∀ (rk2 : Fin 4) (q : Fin 17),
    accL .mCR 2 q = true → accL .mFL (if rk2 = 0 then 1 else 3) q = true := by decide

private theorem dfa_mCR_RW : ∀ q : Fin 17,
    accL .mCR 2 q = true → accL .mFL 3 q = true := by decide

private theorem dfa_mCR_R1_0 : ∀ (rk rk2 : Fin 4) (q : Fin 17),
    accL .mCR rk q = true → accL .mAR rk2 (stepBitL 0 q) = true := by decide

private theorem dfa_mCR_R1_1 : ∀ (rk2 : Fin 4) (q : Fin 17),
    accL .mCR 3 q = true →
    accL .mDL (if rk2 = 0 then 0 else 2) (stepBitL 0 q) = true := by decide

private theorem dfa_mCR_R1_ge2 : ∀ q : Fin 17,
    accL .mCR 3 q = true → accL .mDL 2 (stepBitL 0 q) = true := by decide

private theorem dfa_mDL_nil_RW_even : ∀ (cw : Fin 2) (rk2 : Fin 4),
    accL .mDL 2 0 = true →
    accL .mAR rk2 (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1)) 0) = true := by decide

private theorem dfa_mDL_nil_other : ∀ rk : Fin 4,
    accL .mDL rk 0 = true → accL .mBR (if rk = 0 then 1 else 3) 1 = true := by decide

private theorem dfa_mDL_LW : ∀ (rk : Fin 4) (cw : Fin 2) (q : Fin 17),
    accL .mDL rk (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1)) q) = true →
    accL .mDL 3 q = true := by decide

private theorem dfa_mDL_L1_0 : ∀ (rk : Fin 4) (q0 : Fin 17),
    accL .mDL rk (stepBitL 1 (stepBitL 0 q0)) = true →
    accL .mDL (if rk = 0 then 1 else 3) (stepBitL 0 q0) = true := by decide

private theorem dfa_mDL_L1_succ : ∀ (rk : Fin 4) (c : Fin 6) (q0 : Fin 17),
    accL .mDL rk (listDfa (([1] : List (Fin 2)) ^ (c.val + 2)) (stepBitL 0 q0)) = true →
    accL .mDL 3 (stepBitL 0 q0) = true := by decide

private theorem dfa_mDL_L0_0_L1_0 : ∀ (rk : Fin 4) (q0 : Fin 17),
    accL .mDL rk (listDfa [0, 1] (stepBitL 0 q0)) = true →
    accL .mDL 2 (stepBitL 0 q0) = true := by decide

private theorem dfa_mDL_L0_0_L1_1 : ∀ (rk : Fin 4) (q0 : Fin 17),
    accL .mDL rk (listDfa [0, 1, 1] (stepBitL 0 q0)) = true →
    accL .mDL 3 (stepBitL 0 q0) = true := by decide

private theorem dfa_mDL_L0_0_LW : ∀ (rk : Fin 4) (cw : Fin 3) (q : Fin 17),
    accL .mDL rk (stepBitL 0 (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1)) q)) = true →
    accL .mBR (if rk = 0 then 1 else 3)
      (listDfa [1, 1, 1, 1] (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ cw.val) q)) = true := by
  decide

private theorem dfa_mDL_L0_succ_RW_even : ∀ (c0 : Fin 4) (cw : Fin 2) (rk2 : Fin 4) (q : Fin 17),
    accL .mDL 2 (stepBitL 0 (stepBitL 0 (listDfa (([0] : List (Fin 2)) ^ c0.val) q))) = true →
    accL .mAR rk2
      (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1))
        (listDfa (([0] : List (Fin 2)) ^ c0.val) q)) = true := by decide

private theorem dfa_mDL_L0_succ_other : ∀ (rk : Fin 4) (c0 : Fin 4) (q : Fin 17),
    accL .mDL rk (stepBitL 0 (stepBitL 0 (listDfa (([0] : List (Fin 2)) ^ c0.val) q))) = true →
    accL .mBR (if rk = 0 then 1 else 3)
      (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ c0.val) q)) = true := by decide

private theorem dfa_mFL_rk13_only : ∀ (rk : Fin 4) (q : Fin 17),
    accL .mFL rk q = true → rk = 1 ∨ rk = 3 := by decide

private theorem dfa_mFL_head_L1 : ∀ (rk : Fin 4) (q0 : Fin 17),
    accL .mFL rk (stepBitL 0 q0) = false := by decide

private theorem dfa_mFL_not_single_L1_0 : ∀ rk : Fin 4,
    accL .mFL rk 1 = false := by decide

private theorem dfa_mFL_L1_succ : ∀ (rk : Fin 4) (c : Fin 6) (q : Fin 17),
    accL .mFL rk (listDfa (([1] : List (Fin 2)) ^ (c.val + 2)) q) = true →
    accL .mAR 3 (stepBitL 0 (listDfa (([1] : List (Fin 2)) ^ c.val) q)) = true := by decide

private theorem dfa_mFL_L1_0_LW : ∀ (rk : Fin 4) (cw : Fin 3) (q : Fin 17),
    accL .mFL rk (stepBitL 1 (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1)) q)) = true →
    accL .mAR 3
      (stepBitL 0 (stepBitL 1 (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ cw.val) q))) = true := by
  decide

private theorem dfa_mFL_101_0 : ∀ (rk : Fin 4) (q0 : Fin 17),
    accL .mFL rk (listDfa [1, 0, 1] (stepBitL 0 q0)) = true →
    accL .mFL 3 (stepBitL 1 (stepBitL 0 q0)) = true := by decide

private theorem dfa_mFL_101_1 : ∀ (rk : Fin 4) (q : Fin 17),
    accL .mFL rk (listDfa [1, 0, 1, 1] q) = true →
    accL .mAR 3 (stepBitL 0 q) = true := by decide

/-! #### Structural Shape Consequences of `evalOneSidedValid` -/

private theorem mBR_rk02_L_shape {L : List (TokL × ℕ)} {rk : Fin 4}
    (hL : wfL L) (hrk : rk = 0 ∨ rk = 2) (hacc : accL .mBR rk (qTopL L) = true) :
    ∃ Lt, L = (.L1, 0) :: Lt ∧ (∀ d r, Lt ≠ (.L1, d) :: r) := by
  cases L with
  | nil =>
    have h0 := dfa_mBR_rk02_head_L1 0
    have hq : qTopL [] = stepBitL 0 0 := rfl
    rw [hq] at hacc
    rcases hrk with rfl | rfl
    · exact absurd hacc (by simp [h0.1])
    · exact absurd hacc (by simp [h0.2])
  | cons f Lt =>
    rcases f with ⟨t, dL⟩
    cases t with
    | L0 =>
      rcases qTopL_not_head_L1 (L := (.L0, dL) :: Lt) (fun _ _ hc => by cases hc) with ⟨q0, hq0⟩
      rw [hq0] at hacc
      rcases hrk with rfl | rfl
      · exact absurd hacc (by simp [(dfa_mBR_rk02_head_L1 q0).1])
      · exact absurd hacc (by simp [(dfa_mBR_rk02_head_L1 q0).2])
    | LW =>
      rcases qTopL_not_head_L1 (L := (.LW, dL) :: Lt) (fun _ _ hc => by cases hc) with ⟨q0, hq0⟩
      rw [hq0] at hacc
      rcases hrk with rfl | rfl
      · exact absurd hacc (by simp [(dfa_mBR_rk02_head_L1 q0).1])
      · exact absurd hacc (by simp [(dfa_mBR_rk02_head_L1 q0).2])
    | L1 =>
      have hnot1 : ∀ d r, Lt ≠ (.L1, d) :: r := by
        intro d r heq
        subst heq
        exact (wfL_cons_head hL).1 rfl
      rcases qTopL_not_head_L1 hnot1 with ⟨q0, hq0⟩
      cases dL with
      | zero => exact ⟨Lt, rfl, hnot1⟩
      | succ m =>
        rw [qTopL_cons, specL, hq0] at hacc
        rcases listDfa_ones_cap m (stepBitL 0 q0) with ⟨c, hc⟩
        have hpow : listDfa (([1] : List (Fin 2)) ^ (m + 2)) (stepBitL 0 q0) =
            listDfa (([1] : List (Fin 2)) ^ (c.val + 2)) (stepBitL 0 q0) := by
          rw [show m + 2 = 2 + m by omega, list_pow_add, listDfa_append, hc,
              ← listDfa_append, ← list_pow_add, show 2 + c.val = c.val + 2 by omega]
        rw [hpow] at hacc
        rcases hrk with rfl | rfl
        · exact absurd hacc (by simp [(dfa_mBR_rk02_dL0 c q0).1])
        · exact absurd hacc (by simp [(dfa_mBR_rk02_dL0 c q0).2])

private def pop0L (d' : ℕ) (Lt : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d' with
  | 0 => Lt
  | m + 1 => (.L0, m) :: Lt

private theorem push0L_eq_tailL_of_wfL_L0 {d' : ℕ} {Lt : List (TokL × ℕ)}
    (hL : wfL ((.L0, d' + 1) :: Lt)) :
    push0L d' Lt = pop0L d' Lt := by
  cases Lt with
  | nil => exact absurd rfl (wfL_singleton_ne_L0 hL)
  | cons f2 r2 =>
    rcases wfL_cons_head hL with ⟨hne, hno, _⟩
    rcases f2 with ⟨t2, d2⟩
    cases t2 with
    | L0 => exact absurd rfl hne
    | LW => cases d' <;> rfl
    | L1 =>
      have hd2 : d2 ≤ 1 := by by_contra hc; exact hno ⟨rfl, rfl, by omega⟩
      rcases d2 with _ | _ | _
      · cases d' <;> rfl
      · cases d' <;> rfl
      · omega

/-! #### Exit-Gate Halting Theorem (`stepStack s = none → halts in ≤ 64 steps`) -/

private theorem step_none_halts_aux (s : GuardedStackState StackMode TokL TokR)
    (hv : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  rcases (evalOneSidedValid_iff ⟨m, L, R⟩).mp hv with ⟨hL, hR, hacc⟩
  dsimp only at hL hR hacc
  cases m with
  | mAR =>
    cases R with
    | nil => cases hnone
    | cons f Rt =>
      rcases f with ⟨t, d⟩
      cases t with
      | RW => dsimp only [stepStack] at hnone; split at hnone <;> cases hnone
      | R1 => cases hnone
      | R0 => cases d with | zero => cases hnone | succ _ => cases L <;> cases hnone
  | mBR =>
    cases R with
    | nil =>
      rcases mBR_rk02_L_shape hL (Or.inl rfl) hacc with ⟨Lt, rfl, _⟩
      cases hnone
    | cons f Rt =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
        rcases mBR_rk02_L_shape hL (Or.inr rfl) hacc with ⟨Lt, rfl, _⟩
        cases hnone
      | RW =>
        rcases mBR_rk02_L_shape hL (Or.inr rfl) hacc with ⟨Lt, rfl, _⟩
        cases hnone
      | R1 =>
        dsimp only [stepStack] at hnone
        cases Rt with
        | nil => cases hnone
        | cons f2 Rt2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | R0 => cases d2 <;> cases hnone
          | RW =>
            cases d2 with
            | zero => cases hnone
            | succ dw => dsimp only at hnone; split at hnone <;> cases hnone
          | R1 => cases hnone
  | mCR =>
    cases R with
    | nil => cases hnone
    | cons f Rt =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | RW => cases hnone
      | R1 =>
        rcases d with _ | _ | _ | d''
        · cases hnone
        · cases hnone
        · cases hnone
        · cases L <;> cases hnone
  | mDL =>
    cases L with
    | nil =>
      cases R with
      | nil => cases hnone
      | cons f Rt =>
        rcases f with ⟨t, d⟩
        cases t with
        | R0 | R1 => cases hnone
        | RW =>
          rcases d with _ | _ | d''
          · cases hnone
          · cases hnone
          · dsimp only [stepStack] at hnone; split at hnone <;> cases hnone
    | cons f Lt =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW | L1 => cases hnone
      | L0 =>
        cases d with
        | zero =>
          cases Lt with
          | nil => cases hnone
          | cons f2 Lt2 => rcases f2 with ⟨t2, _⟩; cases t2 <;> cases hnone
        | succ d' =>
          cases R with
          | nil => cases hnone
          | cons fR Rt =>
            rcases fR with ⟨tR, dR⟩
            cases tR with
            | R0 | R1 => cases hnone
            | RW =>
              rcases dR with _ | _ | dr''
              · cases hnone
              · cases hnone
              · dsimp only [stepStack] at hnone; split at hnone <;> cases hnone
  | mFL =>
    cases L with
    | nil =>
      have hq : qTopL [] = stepBitL 0 0 := rfl
      rw [hq] at hacc
      exact absurd hacc (by simp [dfa_mFL_head_L1 (rKeyR R) 0])
    | cons f Lt =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
        rcases qTopL_not_head_L1 (L := (.L0, d) :: Lt) (fun _ _ hc => by cases hc) with ⟨q0, hq0⟩
        rw [hq0] at hacc
        exact absurd hacc (by simp [dfa_mFL_head_L1 (rKeyR R) q0])
      | LW =>
        rcases qTopL_not_head_L1 (L := (.LW, d) :: Lt) (fun _ _ hc => by cases hc) with ⟨q0, hq0⟩
        rw [hq0] at hacc
        exact absurd hacc (by simp [dfa_mFL_head_L1 (rKeyR R) q0])
      | L1 =>
        cases d with
        | succ _ => cases hnone
        | zero =>
          cases Lt with
          | nil =>
            have hq : qTopL [(.L1, 0)] = 1 := rfl
            rw [hq] at hacc
            exact absurd hacc (by simp [dfa_mFL_not_single_L1_0 (rKeyR R)])
          | cons f2 Lt2 =>
            rcases f2 with ⟨t2, d2⟩
            cases t2 with
            | L1 => exact absurd rfl (wfL_cons_head hL).1
            | LW => cases hnone
            | L0 =>
              cases d2 with
              | succ d2' =>
                -- `[1, 0, 0]` prefix -> halts in 2 raw steps via `reach_FL_halt`!
                set L_sub := (([0] : List (Fin 2)) ^ d2') +> encGuardedHalf specL Lt2
                have henc : encGuardedHalf specL ((.L1, 0) :: (.L0, d2' + 1) :: Lt2) =
                    ([1, 0, 0] : List (Fin 2)) +> L_sub := by
                  rw [encL_cons, encL_cons]; dsimp only [specL]
                  rw [list_pow_one, list_pow_succ, list_pow_succ, lbAppend_append, lbAppend_append]
                  rfl
                refine ⟨2, mkCfgLB 5 0 L_sub (([1, 1] : List (Fin 2)) +> encGuardedHalf specR R),
                  by omega, ?_, rfl⟩
                dsimp only [evalStackCfg]
                rw [henc]
                exact reach_FL_halt L_sub (encGuardedHalf specR R)
              | zero =>
                cases Lt2 with
                | nil => exact absurd rfl (wfL_singleton_ne_L0 (wfL_tail hL))
                | cons f3 Lt3 =>
                  rcases f3 with ⟨t3, d3⟩
                  cases t3 with
                  | L0 => exact absurd rfl (wfL_cons_head (wfL_tail hL)).1
                  | L1 => cases d3 <;> cases hnone
                  | LW =>
                    -- `(.L1, 0) :: (.L0, 0) :: (.LW, d3) :: Lt3` starts with `[1, 0, 0]` -> halts in 2 steps!
                    set L_sub := ([1, 1, 1] : List (Fin 2)) +>
                      ((([0, 1, 1, 1] : List (Fin 2)) ^ d3) +> encGuardedHalf specL Lt3)
                    have henc : encGuardedHalf specL ((.L1, 0) :: (.L0, 0) :: (.LW, d3) :: Lt3) =
                        ([1, 0, 0] : List (Fin 2)) +> L_sub := by
                      rw [encL_cons, encL_cons, encL_cons]; dsimp only [specL]
                      rw [list_pow_one, list_pow_one, list_pow_succ, lbAppend_append]
                      rfl
                    refine ⟨2, mkCfgLB 5 0 L_sub (([1, 1] : List (Fin 2)) +> encGuardedHalf specR R),
                      by omega, ?_, rfl⟩
                    dsimp only [evalStackCfg]
                    rw [henc]
                    exact reach_FL_halt L_sub (encGuardedHalf specR R)

/-! #### Per-Mode Step-Soundness Lemmas & `one_sided_word_stack_step_sound` -/

private abbrev StepSoundPost (s s' : GuardedStackState StackMode TokL TokR) : Prop :=
  evalOneSidedValid guardSpec s' = true ∧ ∃ n,
    UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
      (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
      (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
      s.L s'.L s.R s'.R n ∧
    (modeIsRight s.mode = true → modeIsRight s'.mode = false →
      GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
    (modeIsRight s.mode = false → modeIsRight s'.mode = true →
      GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
    ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')

private theorem step_sound_mAR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    {s' : GuardedStackState StackMode TokL TokR}
    (hL : wfL L) (hR : wfR R) (hacc : accL .mAR (rKeyR R) (qTopL L) = true)
    (hst : stepStack ⟨.mAR, L, R⟩ = some s') :
    StepSoundPost ⟨.mAR, L, R⟩ s' := by
  cases R with
  | nil =>
    dsimp only [stepStack] at hst
    injection hst with hs'; subst hs'
    have hval : evalOneSidedValid guardSpec ⟨.mBR, push1L 1 L, []⟩ = true := by
      rw [evalOneSidedValid_iff]
      refine ⟨push1L_wf 1 hL, hR, ?_⟩
      dsimp only [rKeyR] at hacc ⊢
      rw [qTopL_push1L, list_pow_one]
      exact dfa_mAR_nil (qTopL L) hacc
    have hjblu := jblu_same_R (m := .mAR) (m' := .mBR) rfl rfl (n := 1) (by omega)
      (hu_push1L 1 L) (hu_refl specR []) (by omega) (by omega)
      (Or.inl ⟨rfl, by rw [bitLen_push1L]; omega⟩)
    have hms : (evalStackCfg ⟨.mAR, L, []⟩) [target_tm]⊢^{1} evalStackCfg ⟨.mBR, push1L 1 L, []⟩ := by
      dsimp only [evalStackCfg]
      rw [encR_nil, encL_push1L, list_pow_one]
      have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default :=
        ListBlank.cons_zero_default.symm
      conv_lhs => rw [h0]
      exact reach_AR_0 (encGuardedHalf specL L) default
    exact pack_RR rfl rfl hval 1 hjblu hms
  | cons f Rt =>
    rcases f with ⟨t, d⟩
    cases t with
    | RW =>
      have hRt : wfR Rt := wfR_tail hR
      dsimp only [rKeyR] at hacc
      dsimp only [stepStack] at hst
      by_cases hod : (d % 2 == 1) = true
      · rw [hod] at hst
        simp only [↓reduceIte] at hst
        injection hst with hs'; subst hs'
        have hd_mod : d % 2 = 1 := beq_iff_eq.mp hod
        set k := (d + 1) / 2
        have hk1 : 1 ≤ k := by omega
        have hdk : d + 1 = 2 * k := by omega
        have hval : evalOneSidedValid guardSpec ⟨.mAR, pushLWs k L, Rt⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨pushLWs_wf k hL, hRt, ?_⟩
          dsimp only
          rw [qTopL_pushLWs, show k = (k - 1) + 1 by omega]
          rcases listDfa_lw_pos_cap (k - 1) (qTopL L) with ⟨cw, hcw⟩
          rw [hcw]
          exact dfa_mAR_RW_odd (qTopL L) cw (rKeyR Rt) hacc
        have hR_hu : HalfUpdate specR ([(.RW, d)] ++ Rt) ([] ++ Rt) (4 * k) 0 false :=
          hu_caseA specR [(.RW, d)] [] Rt
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega) rfl
        have hjblu := jblu_same_R (m := .mAR) (m' := .mAR) rfl rfl (n := 4 * k) (by omega)
          (hu_pushLWs k L) hR_hu (by omega) (by omega)
          (Or.inl ⟨rfl, by rw [bitLen_pushLWs]; omega⟩)
        have hms : (evalStackCfg ⟨.mAR, L, (.RW, d) :: Rt⟩) [target_tm]⊢^{4 * k}
            evalStackCfg ⟨.mAR, pushLWs k L, Rt⟩ := by
          dsimp only [evalStackCfg]
          rw [encR_cons, wRW, hdk, encL_pushLWs]
          exact reach_AR_RW_pairs k (encGuardedHalf specL L) (encGuardedHalf specR Rt)
        exact pack_RR rfl rfl hval (4 * k) hjblu hms
      · have hod_f : (d % 2 == 1) = false := Bool.eq_false_iff.mpr hod
        rw [hod_f] at hst
        simp only [Bool.false_eq_true, ↓reduceIte] at hst
        injection hst with hs'; subst hs'
        have hd_mod : d % 2 = 0 := by
          have : d % 2 ≠ 1 := fun hc => hod (beq_iff_eq.mpr hc)
          omega
        set k := d / 2
        have hdk : d + 1 = 2 * k + 1 := by omega
        have hval : evalOneSidedValid guardSpec
            ⟨.mBR, push1L 1 (pushLWs k L), push1R 1 Rt⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨push1L_wf 1 (pushLWs_wf k hL), push1R_wf 1 hRt, ?_⟩
          dsimp only
          rw [rKeyR_push1R_one, qTopL_push1L, list_pow_one, qTopL_pushLWs]
          rcases listDfa_lw_cap k (qTopL L) with ⟨cw, hcw⟩
          rw [hcw]
          exact dfa_mAR_RW_even (qTopL L) cw (rKeyR Rt) hacc
        have hR_hu : HalfUpdate specR ([(.RW, d)] ++ Rt) (push1R 1 Rt) (4 * k + 2) 1 false := by
          have h := hu_prepend specR [(.RW, d)] Rt (push1R 1 Rt) (hu_push1R 1 Rt)
          have hlen : guardedStackBitLen specR [(.RW, d)] + 0 = 4 * k + 2 := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
          rwa [hlen] at h
        have hjblu := jblu_same_R (m := .mAR) (m' := .mBR) rfl rfl (n := 4 * k + 1) (by omega)
          (hu_push1L_pushLWs k L) hR_hu (by omega) (by omega)
          (Or.inr (by rw [bitLen_push1L, bitLen_pushLWs]; omega))
        have hms : (evalStackCfg ⟨.mAR, L, (.RW, d) :: Rt⟩) [target_tm]⊢^{4 * k + 1}
            evalStackCfg ⟨.mBR, push1L 1 (pushLWs k L), push1R 1 Rt⟩ := by
          dsimp only [evalStackCfg]
          rw [encR_cons, wRW, hdk, list_pow_succ', lbAppend_append,
              encL_push1L, list_pow_one, encL_pushLWs, encR_push1R, list_pow_one]
          have h1 := reach_AR_RW_pairs k (encGuardedHalf specL L)
            (([0, 1] : List (Fin 2)) +> encGuardedHalf specR Rt)
          have h2 := reach_AR_0 ((([0, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL L)
            ((1 : Fin 2) >> encGuardedHalf specR Rt)
          exact ms_trans h1 h2
        exact pack_RR rfl rfl hval (4 * k + 1) hjblu hms
    | R1 =>
      dsimp only [stepStack] at hst
      injection hst with hs'; subst hs'
      set tailR := match d with | 0 => Rt | d' + 1 => (.R1, d') :: Rt
      have htailR_wf : wfR tailR := by
        cases d with
        | zero => exact wfR_tail hR
        | succ d' =>
          cases Rt with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ =>
            exact wfR_mk_cons (wfR_cons_head hR).1 (fun ⟨hc, _⟩ => by cases hc)
              (wfR_cons_head hR).2.2
      have hval : evalOneSidedValid guardSpec ⟨.mDL, L, push0R 1 tailR⟩ = true := by
        rw [evalOneSidedValid_iff]
        refine ⟨hL, push0R_wf 1 htailR_wf, ?_⟩
        dsimp only
        rw [rKeyR_push0R_one]
        cases d with
        | zero =>
          cases Rt with
          | nil =>
            dsimp only [rKeyR] at hacc
            dsimp only [tailR, rKeyR, ↓reduceIte]
            exact dfa_mAR_R1_rk1 (qTopL L) hacc
          | cons f2 r2 =>
            dsimp only [rKeyR] at hacc
            have hne : rKeyR (f2 :: r2) ≠ 0 := by
              intro h0; exact List.cons_ne_nil _ _ ((rKeyR_eq_zero_iff _).mp h0)
            dsimp only [tailR]
            simp only [hne, ↓reduceIte]
            exact dfa_mAR_R1_rk3 (qTopL L) hacc
        | succ d' =>
          dsimp only [rKeyR] at hacc
          have hne : rKeyR ((.R1, d') :: Rt) ≠ 0 := by
            intro h0; exact List.cons_ne_nil _ _ ((rKeyR_eq_zero_iff _).mp h0)
          dsimp only [tailR]
          simp only [hne, ↓reduceIte]
          exact dfa_mAR_R1_rk3 (qTopL L) hacc
      have hencR : encGuardedHalf specR ((.R1, d) :: Rt) =
          (1 : Fin 2) >> encGuardedHalf specR tailR := by
        cases d with
        | zero => rw [encR_cons, specR, list_pow_one]; rfl
        | succ d' =>
          rw [encR_cons, encR_cons]; dsimp only [specR]
          rw [list_pow_succ]; rfl
      have hraw := reach_AR_1 (encGuardedHalf specL L) (encGuardedHalf specR tailR)
      have hms : (evalStackCfg ⟨.mAR, L, (.R1, d) :: Rt⟩) [target_tm]⊢^{1}
          evalStackCfg ⟨.mDL, L, push0R 1 tailR⟩ := by
        dsimp only [evalStackCfg]
        rw [hencR, encR_push0R, list_pow_one]
        exact hraw.1
      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mAR, L, (.R1, d) :: Rt⟩) 1 Dir.left := by
        dsimp only [evalStackCfg]
        rw [hencR]
        exact hraw.2
      have hjblu : UnifiedJBLU specL specR (modeIsRight .mAR) (modeIsRight .mDL)
          (gsEffCushionLen specL (modePfxL .mAR) L)
          (gsEffCushionLen specR (modePfxR .mAR) ((.R1, d) :: Rt))
          (gsEffCushionLen specL (modePfxL .mDL) L)
          (gsEffCushionLen specR (modePfxR .mDL) (push0R 1 tailR))
          L L ((.R1, d) :: Rt) (push0R 1 tailR) 1 := by
        cases d with
        | zero =>
          have hnot1 : ∀ d2 r2, Rt ≠ (.R1, d2) :: r2 := by
            intro d2 r2 hr; subst hr; exact (wfR_cons_head hR).1 rfl
          rcases hu_pfx_push0R_not_R1 [(.R1, 0)] Rt hnot1 with ⟨wrR, hwrR, hR_hu⟩
          exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) hR_hu
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)
            (by omega) (Or.inl rfl) (Or.inl rfl)
        | succ d' =>
          cases d' with
          | zero =>
            have hR_hu : HalfUpdate specR ([(.R1, 1)] ++ Rt) (pushRWs 1 Rt) 2 2 false := by
              have h := hu_prepend specR [(.R1, 1)] Rt (pushRWs 1 Rt) (hu_pushRWs 1 Rt)
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] using h
            exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) hR_hu
              (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
          | succ m =>
            have hR_hu : HalfUpdate specR ((.R1, m + 2) :: Rt)
                ([(.RW, 0)] ++ (.R1, m) :: Rt) 2 2 true :=
              Or.inr ⟨[], [(.RW, 0)], .R1, m + 2, m, Rt, rfl, rfl, by decide,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
                by simp [show m < m + 2 ∧ 2 ≤ m + 2 by omega]⟩
            have hcons : guardedStackBitLen specL L + guardedStackBitLen specR ((.R1, m + 2) :: Rt) ≤
                guardedStackBitLen specL L +
                  guardedStackBitLen specR (push0R 1 ((.R1, m + 1) :: Rt)) := by
              rw [bitLen_push0R_ne_nil 1 (List.cons_ne_nil _ _)]
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
            exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) hR_hu
              (by omega) (by omega) (Or.inl rfl) (Or.inr hcons)
      exact pack_RL rfl hval 1 hjblu hdir hms
    | R0 =>
      cases d with
      | zero =>
        dsimp only [stepStack] at hst
        injection hst with hs'; subst hs'
        have hval : evalOneSidedValid guardSpec ⟨.mBR, push1L 1 L, Rt⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨push1L_wf 1 hL, wfR_tail hR, ?_⟩
          dsimp only [rKeyR] at hacc
          dsimp only
          rw [qTopL_push1L, list_pow_one]
          exact dfa_mAR_R0_0 (qTopL L) (rKeyR Rt) hacc
        have hR_hu : HalfUpdate specR ([(.R0, 0)] ++ Rt) ([] ++ Rt) 1 0 false :=
          hu_caseA specR [(.R0, 0)] [] Rt
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
        have hjblu := jblu_same_R (m := .mAR) (m' := .mBR) rfl rfl (n := 1) (by omega)
          (hu_push1L 1 L) hR_hu (by omega) (by omega)
          (Or.inl ⟨rfl, by rw [bitLen_push1L]; omega⟩)
        have hms : (evalStackCfg ⟨.mAR, L, (.R0, 0) :: Rt⟩) [target_tm]⊢^{1}
            evalStackCfg ⟨.mBR, push1L 1 L, Rt⟩ := by
          dsimp only [evalStackCfg]
          rw [encR_cons, specR, list_pow_one, encL_push1L, list_pow_one]
          exact reach_AR_0 (encGuardedHalf specL L) (encGuardedHalf specR Rt)
        exact pack_RR rfl rfl hval 1 hjblu hms
      | succ d' =>
        cases L with
        | nil =>
          dsimp only [rKeyR] at hacc
          have hq : qTopL [] = 0 := rfl
          rw [hq] at hacc
          exact absurd hacc (by simp [dfa_mAR_R0_not_nil])
        | cons fL Lr =>
          dsimp only [stepStack] at hst
          injection hst with hs'; subst hs'
          have hR'_wf : wfR ((.R0, d') :: Rt) := by
            cases Rt with
            | nil => exact absurd rfl (wfR_singleton_ne_R0 hR)
            | cons _ _ =>
              rcases wfR_cons_head hR with ⟨hne, hno, hsub⟩
              exact wfR_mk_cons hne hno hsub
          have hval : evalOneSidedValid guardSpec
              ⟨.mDL, push0L 1 (fL :: Lr), (.R0, d') :: Rt⟩ = true := by
            rw [evalOneSidedValid_iff]
            refine ⟨push0L_wf 1 hL, hR'_wf, ?_⟩
            dsimp only [rKeyR] at hacc ⊢
            rw [qTopL_push0L, list_pow_one]
            exact dfa_mAR_R0_succ (qTopL (fL :: Lr)) hacc
          rcases hu_push0L_one (fL :: Lr) with ⟨rdL, wrL, peelL, hrdL, hwrL, hL_hu⟩
          have hR_hu : HalfUpdate specR ((.R0, d' + 1) :: Rt) ((.R0, d') :: Rt) 1 0
              (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
            Or.inr ⟨[], [], .R0, d' + 1, d', Rt, rfl, rfl, by decide,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega, rfl⟩
          have hbitL : guardedStackBitLen specL (push0L 1 (fL :: Lr)) =
              1 + guardedStackBitLen specL (fL :: Lr) :=
            bitLen_push0L_ne_nil 1 (List.cons_ne_nil _ _)
          have hjblu := jblu_flip_RL (m := .mAR) (m' := .mDL) rfl rfl (n := 4) (by omega)
            hL_hu hR_hu (by omega) (by omega) (Or.inr (by omega))
            (Or.inr (by rw [hbitL]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega))
          set R_sub := (([0] : List (Fin 2)) ^ d') +> encGuardedHalf specR Rt
          have hencR_in : encGuardedHalf specR ((.R0, d' + 1) :: Rt) =
              ([0, 0] : List (Fin 2)) +> R_sub := by
            rw [encR_cons, specR, list_pow_succ, list_pow_succ, lbAppend_append]; rfl
          have hencR_out : encGuardedHalf specR ((.R0, d') :: Rt) = (0 : Fin 2) >> R_sub := by
            rw [encR_cons, specR, list_pow_succ]; rfl
          have hraw := reach_AR_00 (encGuardedHalf specL (fL :: Lr)) R_sub
          have hms : (evalStackCfg ⟨.mAR, fL :: Lr, (.R0, d' + 1) :: Rt⟩) [target_tm]⊢^{4}
              evalStackCfg ⟨.mDL, push0L 1 (fL :: Lr), (.R0, d') :: Rt⟩ := by
            dsimp only [evalStackCfg]
            rw [hencR_in, encL_push0L, list_pow_one, hencR_out]
            exact hraw.1
          have hdir : GSFinalStepDir target_tm
              (evalStackCfg ⟨.mAR, fL :: Lr, (.R0, d' + 1) :: Rt⟩) 4 Dir.left := by
            dsimp only [evalStackCfg]
            rw [hencR_in]
            exact hraw.2
          exact pack_RL rfl hval 4 hjblu hdir hms

private theorem step_sound_mBR_zero_head (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (R_sub : ListBlank (Fin 2))
    (hL : wfL L) (hR : wfR R) (hrk : rKeyR R = 0 ∨ rKeyR R = 2)
    (hacc : accL .mBR (rKeyR R) (qTopL L) = true)
    (hencR : encGuardedHalf specR R = (0 : Fin 2) >> R_sub) :
    ∀ Lt, L = (.L1, 0) :: Lt → (∀ d r, Lt ≠ (.L1, d) :: r) →
      StepSoundPost ⟨.mBR, L, R⟩ ⟨.mDL, push0L 1 Lt, R⟩ := by
  rintro Lt rfl hnot1
  rcases qTopL_not_head_L1 hnot1 with ⟨q0, hq0⟩
  have hval : evalOneSidedValid guardSpec ⟨.mDL, push0L 1 Lt, R⟩ = true := by
    rw [evalOneSidedValid_iff]
    refine ⟨push0L_wf 1 (wfL_tail hL), hR, ?_⟩
    dsimp only
    rw [qTopL_cons, specL, list_pow_one, listDfa_cons, listDfa_nil, hq0] at hacc
    rw [qTopL_push0L, list_pow_one, listDfa_cons, listDfa_nil, hq0]
    rcases hrk with hrk0 | hrk2
    · rw [hrk0] at hacc ⊢; exact dfa_mBR_rk0_step q0 hacc
    · rw [hrk2] at hacc ⊢; exact dfa_mBR_rk2_step q0 hacc
  rcases hu_pfx_push0L_not_L1 [(.L1, 0)] Lt hnot1 with ⟨wrL, hwrL, hL_hu⟩
  have hjblu := jblu_flip_RL (m := .mBR) (m' := .mDL) rfl rfl (n := 3) (by omega)
    hL_hu (hu_refl specR R)
    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
    (by omega) (Or.inl rfl) (Or.inl rfl)
  have hraw := reach_BR_0 (encGuardedHalf specL Lt) R_sub
  have hms : (evalStackCfg ⟨.mBR, (.L1, 0) :: Lt, R⟩) [target_tm]⊢^{3}
      evalStackCfg ⟨.mDL, push0L 1 Lt, R⟩ := by
    dsimp only [evalStackCfg]
    rw [encL_cons, wL1, list_pow_one, encL_push0L, list_pow_one, hencR]
    exact hraw.1
  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR, (.L1, 0) :: Lt, R⟩) 3 Dir.left := by
    dsimp only [evalStackCfg]
    rw [encL_cons, wL1, list_pow_one, hencR]
    exact hraw.2
  exact pack_RL rfl hval 3 hjblu hdir hms

private theorem step_sound_mBR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    {s' : GuardedStackState StackMode TokL TokR}
    (hL : wfL L) (hR : wfR R) (hacc : accL .mBR (rKeyR R) (qTopL L) = true)
    (hst : stepStack ⟨.mBR, L, R⟩ = some s') :
    StepSoundPost ⟨.mBR, L, R⟩ s' := by
  cases R with
  | nil =>
    rcases mBR_rk02_L_shape hL (Or.inl rfl) hacc with ⟨Lt, rfl, hnot1⟩
    dsimp only [stepStack] at hst
    injection hst with hs'; subst hs'
    exact step_sound_mBR_zero_head _ [] default hL hR (Or.inl rfl) hacc
      ListBlank.cons_zero_default.symm Lt rfl hnot1
  | cons f Rt =>
    rcases f with ⟨t, d⟩
    cases t with
    | R0 =>
      rcases mBR_rk02_L_shape hL (Or.inr rfl) hacc with ⟨Lt, rfl, hnot1⟩
      dsimp only [stepStack] at hst
      injection hst with hs'; subst hs'
      have hencR : encGuardedHalf specR ((.R0, d) :: Rt) =
          (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> encGuardedHalf specR Rt) := by
        rw [encR_cons, specR, list_pow_succ]; rfl
      exact step_sound_mBR_zero_head _ _ _ hL hR (Or.inr rfl) hacc hencR Lt rfl hnot1
    | RW =>
      rcases mBR_rk02_L_shape hL (Or.inr rfl) hacc with ⟨Lt, rfl, hnot1⟩
      dsimp only [stepStack] at hst
      injection hst with hs'; subst hs'
      have hencR : encGuardedHalf specR ((.RW, d) :: Rt) =
          (0 : Fin 2) >> ((1 : Fin 2) >>
            ((([0, 1] : List (Fin 2)) ^ d) +> encGuardedHalf specR Rt)) := by
        rw [encR_cons, specR, list_pow_succ]; rfl
      exact step_sound_mBR_zero_head _ _ _ hL hR (Or.inr rfl) hacc hencR Lt rfl hnot1
    | R1 =>
      set L_mid := push1L 1 (push0L d (push1L 1 L))
      have hL_mid_wf : wfL L_mid := push1L_wf 1 (push0L_wf d (push1L_wf 1 hL))
      have hq_mid : qTopL L_mid =
          stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ d) (stepBitL 1 (qTopL L))) := by
        dsimp only [L_mid]
        rw [qTopL_push1L, qTopL_push0L, qTopL_push1L, list_pow_one]
        rfl
      have henc_mid : encGuardedHalf specL L_mid =
          (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> ((1 : Fin 2) >> encGuardedHalf specL L)) := by
        dsimp only [L_mid]
        rw [encL_push1L, encL_push0L, encL_push1L, list_pow_one]
        rfl
      rcases listDfa_zeros_cap d (stepBitL 1 (qTopL L)) with ⟨cd, hcd⟩
      rcases hu_L_mid d L with ⟨rdL, wrL, peelL, hrdL, hwrL, hL_hu⟩
      change HalfUpdate specL L L_mid rdL wrL peelL at hL_hu
      have hbit_mid : guardedStackBitLen specL L_mid = d + 2 + guardedStackBitLen specL L :=
        bitLen_L_mid d L
      cases Rt with
      | nil =>
        dsimp only [stepStack] at hst
        injection hst with hs'; subst hs'
        have hrk : rKeyR [(.R1, d)] = 1 ∨ rKeyR [(.R1, d)] = 3 := by cases d <;> simp [rKeyR]
        have hval : evalOneSidedValid guardSpec ⟨.mCR, L_mid, []⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨hL_mid_wf, ⟨rfl, rfl⟩, ?_⟩
          dsimp only [rKeyR]
          rw [hq_mid, hcd]
          exact dfa_mBR_R1_nil (rKeyR [(.R1, d)]) cd (qTopL L) hrk hacc
        have hR_hu : HalfUpdate specR ([(.R1, d)] ++ []) ([] ++ []) (d + 1) 0 false :=
          hu_caseA specR [(.R1, d)] [] []
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
        have hjblu := jblu_same_R (m := .mBR) (m' := .mCR) rfl rfl (n := d + 2) (by omega)
          hL_hu hR_hu (by omega) (by omega) (Or.inr (by rw [hbit_mid]; omega))
        have hms : (evalStackCfg ⟨.mBR, L, [(.R1, d)]⟩) [target_tm]⊢^{d + 2}
            evalStackCfg ⟨.mCR, L_mid, []⟩ := by
          dsimp only [evalStackCfg]
          rw [encR_cons, wR1, encR_nil, henc_mid]
          have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default :=
            ListBlank.cons_zero_default.symm
          conv_lhs => rw [h0]
          exact reach_BR_R1_to_CR d (encGuardedHalf specL L) default
        exact pack_RR rfl rfl hval (d + 2) hjblu hms
      | cons f2 Rt2 =>
        have hrk3 : rKeyR ((.R1, d) :: f2 :: Rt2) = 3 := by cases d <;> rfl
        rw [hrk3] at hacc
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | R1 => exact absurd rfl (wfR_cons_head hR).1
        | R0 =>
          cases d2 with
          | zero =>
            dsimp only [stepStack] at hst
            injection hst with hs'; subst hs'
            have hRt2 : wfR Rt2 := wfR_tail (wfR_tail hR)
            have hval : evalOneSidedValid guardSpec ⟨.mCR, L_mid, Rt2⟩ = true := by
              rw [evalOneSidedValid_iff]
              refine ⟨hL_mid_wf, hRt2, ?_⟩
              dsimp only
              rw [hq_mid, hcd]
              exact dfa_mBR_R1_to_CR cd (rKeyR Rt2) (qTopL L) hacc
            have hR_hu : HalfUpdate specR ([(.R1, d), (.R0, 0)] ++ Rt2) ([] ++ Rt2)
                (d + 2) 0 false :=
              hu_caseA specR [(.R1, d), (.R0, 0)] [] Rt2
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega) rfl
            have hjblu := jblu_same_R (m := .mBR) (m' := .mCR) rfl rfl (n := d + 2) (by omega)
              hL_hu hR_hu (by omega) (by omega) (Or.inr (by rw [hbit_mid]; omega))
            have hms : (evalStackCfg ⟨.mBR, L, (.R1, d) :: (.R0, 0) :: Rt2⟩) [target_tm]⊢^{d + 2}
                evalStackCfg ⟨.mCR, L_mid, Rt2⟩ := by
              dsimp only [evalStackCfg]
              rw [encR_cons, encR_cons, wR1, wR0, list_pow_one, henc_mid]
              exact reach_BR_R1_to_CR d (encGuardedHalf specL L) (encGuardedHalf specR Rt2)
            exact pack_RR rfl rfl hval (d + 2) hjblu hms
          | succ d2' =>
            dsimp only [stepStack] at hst
            injection hst with hs'; subst hs'
            set tailR2 := match d2' with | 0 => Rt2 | m + 1 => (.R0, m) :: Rt2
            have htailR2_wf : wfR tailR2 := by
              cases d2' with
              | zero => exact wfR_tail (wfR_tail hR)
              | succ m =>
                have h0sub : wfR ((.R0, m + 2) :: Rt2) := wfR_tail hR
                cases Rt2 with
                | nil => exact absurd rfl (wfR_singleton_ne_R0 h0sub)
                | cons _ _ =>
                  rcases wfR_cons_head h0sub with ⟨hne, hno, hsub⟩
                  exact wfR_mk_cons hne hno hsub
            have hval : evalOneSidedValid guardSpec ⟨.mFL, L_mid, push1R 1 tailR2⟩ = true := by
              rw [evalOneSidedValid_iff]
              refine ⟨hL_mid_wf, push1R_wf 1 htailR2_wf, ?_⟩
              dsimp only
              rw [rKeyR_push1R_one, hq_mid, hcd]
              exact dfa_mBR_R1_R0_succ cd (rKeyR tailR2) (qTopL L) hacc
            have hencR2 : encGuardedHalf specR ((.R0, d2' + 1) :: Rt2) =
                (0 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR tailR2) := by
              cases d2' with
              | zero => rw [encR_cons, specR]; rfl
              | succ m =>
                rw [encR_cons, encR_cons]; dsimp only [specR, tailR2]
                rw [list_pow_succ, list_pow_succ]; rfl
            have h1 := reach_BR_R1_to_CR d (encGuardedHalf specL L)
              ((0 : Fin 2) >> encGuardedHalf specR tailR2)
            have h2 := reach_CR_0 (encGuardedHalf specL L_mid) (encGuardedHalf specR tailR2)
            rw [← henc_mid] at h1
            have hms : (evalStackCfg ⟨.mBR, L, (.R1, d) :: (.R0, d2' + 1) :: Rt2⟩)
                [target_tm]⊢^{d + 3} evalStackCfg ⟨.mFL, L_mid, push1R 1 tailR2⟩ := by
              dsimp only [evalStackCfg]
              rw [encR_cons, wR1, hencR2, encR_push1R, list_pow_one]
              exact ms_congr (ms_trans h1 h2.1) (by omega)
            have hdir : GSFinalStepDir target_tm
                (evalStackCfg ⟨.mBR, L, (.R1, d) :: (.R0, d2' + 1) :: Rt2⟩) (d + 3) Dir.left := by
              dsimp only [evalStackCfg]
              rw [encR_cons, wR1, hencR2]
              exact gsDir_congr (gsDir_trans (by omega) h1 h2.2) (by omega)
            have hjblu : UnifiedJBLU specL specR (modeIsRight .mBR) (modeIsRight .mFL)
                (gsEffCushionLen specL (modePfxL .mBR) L)
                (gsEffCushionLen specR (modePfxR .mBR) ((.R1, d) :: (.R0, d2' + 1) :: Rt2))
                (gsEffCushionLen specL (modePfxL .mFL) L_mid)
                (gsEffCushionLen specR (modePfxR .mFL) (push1R 1 tailR2))
                L L_mid ((.R1, d) :: (.R0, d2' + 1) :: Rt2) (push1R 1 tailR2) (d + 3) := by
              cases d2' with
              | zero =>
                have hR_hu : HalfUpdate specR ([(.R1, d), (.R0, 1)] ++ Rt2) (push1R 1 Rt2)
                    (d + 3) 1 false := by
                  have h := hu_prepend specR [(.R1, d), (.R0, 1)] Rt2 (push1R 1 Rt2)
                    (hu_push1R 1 Rt2)
                  have hlen : guardedStackBitLen specR [(.R1, d), (.R0, 1)] + 0 = d + 3 := by
                    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
                  rwa [hlen] at h
                exact jblu_flip_RL rfl rfl (by omega) hL_hu hR_hu (by omega) (by omega)
                  (Or.inr (by omega)) (Or.inl rfl)
              | succ m =>
                have hR_hu : HalfUpdate specR ([(.R1, d)] ++ (.R0, m + 2) :: Rt2)
                    ([(.R1, 0)] ++ (.R0, m) :: Rt2) (d + 3) 1 true :=
                  Or.inr ⟨[(.R1, d)], [(.R1, 0)], .R0, m + 2, m, Rt2, rfl, rfl, by decide,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
                    by simp [show m < m + 2 ∧ 2 ≤ m + 2 by omega]⟩
                have hcons : guardedStackBitLen specL L +
                    guardedStackBitLen specR ((.R1, d) :: (.R0, m + 2) :: Rt2) ≤
                    guardedStackBitLen specL L_mid +
                      guardedStackBitLen specR (push1R 1 ((.R0, m) :: Rt2)) := by
                  rw [hbit_mid, bitLen_push1R]
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
                exact jblu_flip_RL rfl rfl (by omega) hL_hu hR_hu (by omega) (by omega)
                  (Or.inr (by omega)) (Or.inr hcons)
            exact pack_RL rfl hval (d + 3) hjblu hdir hms
        | RW =>
          have hRt2 : wfR Rt2 := wfR_tail (wfR_tail hR)
          cases d2 with
          | zero =>
            dsimp only [stepStack] at hst
            injection hst with hs'; subst hs'
            have hval : evalOneSidedValid guardSpec ⟨.mCR, L_mid, push1R 1 Rt2⟩ = true := by
              rw [evalOneSidedValid_iff]
              refine ⟨hL_mid_wf, push1R_wf 1 hRt2, ?_⟩
              dsimp only
              rw [hq_mid, hcd]
              exact dfa_mBR_R1_to_CR cd (rKeyR (push1R 1 Rt2)) (qTopL L) hacc
            have hR_hu : HalfUpdate specR ([(.R1, d), (.RW, 0)] ++ Rt2) (push1R 1 Rt2)
                (d + 3) 1 false := by
              have h := hu_prepend specR [(.R1, d), (.RW, 0)] Rt2 (push1R 1 Rt2) (hu_push1R 1 Rt2)
              have hlen : guardedStackBitLen specR [(.R1, d), (.RW, 0)] + 0 = d + 3 := by
                simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
              rwa [hlen] at h
            have hjblu := jblu_same_R (m := .mBR) (m' := .mCR) rfl rfl (n := d + 2) (by omega)
              hL_hu hR_hu (by omega) (by omega) (Or.inr (by rw [hbit_mid]; omega))
            have hms : (evalStackCfg ⟨.mBR, L, (.R1, d) :: (.RW, 0) :: Rt2⟩) [target_tm]⊢^{d + 2}
                evalStackCfg ⟨.mCR, L_mid, push1R 1 Rt2⟩ := by
              dsimp only [evalStackCfg]
              rw [encR_cons, encR_cons, wR1, wRW, list_pow_one, encR_push1R, list_pow_one, henc_mid]
              exact reach_BR_R1_to_CR d (encGuardedHalf specL L)
                ((1 : Fin 2) >> encGuardedHalf specR Rt2)
            exact pack_RR rfl rfl hval (d + 2) hjblu hms
          | succ dw =>
            set L_mid2 := push0L 1 L_mid
            have hL_mid2_wf : wfL L_mid2 := push0L_wf 1 hL_mid_wf
            have hbit_mid2 : guardedStackBitLen specL L_mid2 =
                d + 3 + guardedStackBitLen specL L := by
              dsimp only [L_mid2]
              rw [bitLen_push0L_ne_nil 1 (L_mid_ne_nil d L), hbit_mid]
              omega
            have hq_mid2 : qTopL L_mid2 =
                stepBitL 0 (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ d)
                  (stepBitL 1 (qTopL L)))) := by
              dsimp only [L_mid2]
              rw [qTopL_push0L, list_pow_one, listDfa_cons, listDfa_nil, hq_mid]
            dsimp only [stepStack] at hst
            by_cases hod : (dw % 2 == 1) = true
            · rw [hod] at hst
              simp only [↓reduceIte] at hst
              injection hst with hs'; subst hs'
              have hdw_mod : dw % 2 = 1 := beq_iff_eq.mp hod
              set k := (dw + 1) / 2
              have hk1 : 1 ≤ k := by omega
              have hdwk : dw + 1 = 2 * k := by omega
              have hval : evalOneSidedValid guardSpec ⟨.mAR, pushLWs k L_mid2, Rt2⟩ = true := by
                rw [evalOneSidedValid_iff]
                refine ⟨pushLWs_wf k hL_mid2_wf, hRt2, ?_⟩
                dsimp only
                rw [qTopL_pushLWs, hq_mid2, hcd, show k = (k - 1) + 1 by omega]
                rcases listDfa_lw_pos_cap (k - 1)
                  (stepBitL 0 (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ cd.val)
                    (stepBitL 1 (qTopL L))))) with ⟨cw, hcw⟩
                rw [hcw]
                exact dfa_mBR_R1_RW_odd cd cw (rKeyR Rt2) (qTopL L) hacc
              rcases hu_L_mid2_odd d k L with ⟨rdL2, wrL2, peelL2, hrdL2, hwrL2, hL2_hu⟩
              change HalfUpdate specL L (pushLWs k L_mid2) rdL2 wrL2 peelL2 at hL2_hu
              have hR_hu : HalfUpdate specR ([(.R1, d), (.RW, dw + 1)] ++ Rt2) ([] ++ Rt2)
                  (d + 3 + 4 * k) 0 false :=
                hu_caseA specR [(.R1, d), (.RW, dw + 1)] [] Rt2
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega) rfl
              have hjblu := jblu_same_R (m := .mBR) (m' := .mAR) rfl rfl
                (n := d + 3 + 4 * k) (by omega) hL2_hu hR_hu (by omega) (by omega)
                (Or.inr (by rw [bitLen_pushLWs, hbit_mid2]; omega))
              have hms : (evalStackCfg ⟨.mBR, L, (.R1, d) :: (.RW, dw + 1) :: Rt2⟩)
                  [target_tm]⊢^{d + 3 + 4 * k} evalStackCfg ⟨.mAR, pushLWs k L_mid2, Rt2⟩ := by
                dsimp only [evalStackCfg]
                rw [encR_cons, encR_cons, wR1, wRW]
                have hrw : (([0, 1] : List (Fin 2)) ^ (dw + 2)) +> encGuardedHalf specR Rt2 =
                    (0 : Fin 2) >> ((1 : Fin 2) >>
                      ((([0, 1] : List (Fin 2)) ^ (2 * k)) +> encGuardedHalf specR Rt2)) := by
                  rw [list_pow_succ, hdwk, lbAppend_append]; rfl
                rw [hrw]
                have h1 := reach_BR_R1_to_CR d (encGuardedHalf specL L)
                  ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (2 * k)) +> encGuardedHalf specR Rt2))
                rw [← henc_mid] at h1
                have h2 := reach_CR_1 (encGuardedHalf specL L_mid)
                  ((([0, 1] : List (Fin 2)) ^ (2 * k)) +> encGuardedHalf specR Rt2)
                have hm2 : ((0 : Fin 2) >> encGuardedHalf specL L_mid) =
                    encGuardedHalf specL L_mid2 := (encL_push0L 1 L_mid).symm
                rw [hm2] at h2
                have h3 := reach_AR_RW_pairs k (encGuardedHalf specL L_mid2)
                  (encGuardedHalf specR Rt2)
                rw [encL_pushLWs]
                exact ms_congr (ms_trans (ms_trans h1 h2) h3) (by omega)
              exact pack_RR rfl rfl hval (d + 3 + 4 * k) hjblu hms
            · have hod_f : (dw % 2 == 1) = false := Bool.eq_false_iff.mpr hod
              rw [hod_f] at hst
              simp only [Bool.false_eq_true, ↓reduceIte] at hst
              injection hst with hs'; subst hs'
              have hdw_mod : dw % 2 = 0 := by
                have : dw % 2 ≠ 1 := fun hc => hod (beq_iff_eq.mpr hc)
                omega
              set k := dw / 2
              have hdwk : dw + 1 = 2 * k + 1 := by omega
              have hval : evalOneSidedValid guardSpec
                  ⟨.mBR, push1L 1 (pushLWs k L_mid2), push1R 1 Rt2⟩ = true := by
                rw [evalOneSidedValid_iff]
                refine ⟨push1L_wf 1 (pushLWs_wf k hL_mid2_wf), push1R_wf 1 hRt2, ?_⟩
                dsimp only
                rw [rKeyR_push1R_one, qTopL_push1L, list_pow_one, qTopL_pushLWs, hq_mid2, hcd]
                rcases listDfa_lw_cap k
                  (stepBitL 0 (stepBitL 1 (listDfa (([0] : List (Fin 2)) ^ cd.val)
                    (stepBitL 1 (qTopL L))))) with ⟨cw, hcw⟩
                rw [hcw]
                exact dfa_mBR_R1_RW_even cd cw (rKeyR Rt2) (qTopL L) hacc
              rcases hu_L_mid2_even d k L with ⟨rdL2, wrL2, peelL2, hrdL2, hwrL2, hL2_hu⟩
              change HalfUpdate specL L (push1L 1 (pushLWs k L_mid2)) rdL2 wrL2 peelL2 at hL2_hu
              have hR_hu : HalfUpdate specR ([(.R1, d), (.RW, dw + 1)] ++ Rt2) (push1R 1 Rt2)
                  (d + 5 + 4 * k) 1 false := by
                have h := hu_prepend specR [(.R1, d), (.RW, dw + 1)] Rt2 (push1R 1 Rt2)
                  (hu_push1R 1 Rt2)
                have hlen : guardedStackBitLen specR [(.R1, d), (.RW, dw + 1)] + 0 =
                    d + 5 + 4 * k := by
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
                rwa [hlen] at h
              have hjblu := jblu_same_R (m := .mBR) (m' := .mBR) rfl rfl
                (n := d + 4 + 4 * k) (by omega) hL2_hu hR_hu (by omega) (by omega)
                (Or.inr (by rw [bitLen_push1L, bitLen_pushLWs, hbit_mid2]; omega))
              have hms : (evalStackCfg ⟨.mBR, L, (.R1, d) :: (.RW, dw + 1) :: Rt2⟩)
                  [target_tm]⊢^{d + 4 + 4 * k}
                  evalStackCfg ⟨.mBR, push1L 1 (pushLWs k L_mid2), push1R 1 Rt2⟩ := by
                dsimp only [evalStackCfg]
                rw [encR_cons, encR_cons, wR1, wRW]
                have hrw : (([0, 1] : List (Fin 2)) ^ (dw + 2)) +> encGuardedHalf specR Rt2 =
                    (0 : Fin 2) >> ((1 : Fin 2) >>
                      ((([0, 1] : List (Fin 2)) ^ (2 * k)) +>
                        (([0, 1] : List (Fin 2)) +> encGuardedHalf specR Rt2))) := by
                  rw [list_pow_succ, hdwk, list_pow_succ', lbAppend_append, lbAppend_append]; rfl
                rw [hrw]
                have h1 := reach_BR_R1_to_CR d (encGuardedHalf specL L)
                  ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (2 * k)) +>
                    (([0, 1] : List (Fin 2)) +> encGuardedHalf specR Rt2)))
                rw [← henc_mid] at h1
                have h2 := reach_CR_1 (encGuardedHalf specL L_mid)
                  ((([0, 1] : List (Fin 2)) ^ (2 * k)) +>
                    (([0, 1] : List (Fin 2)) +> encGuardedHalf specR Rt2))
                have hm2 : ((0 : Fin 2) >> encGuardedHalf specL L_mid) =
                    encGuardedHalf specL L_mid2 := (encL_push0L 1 L_mid).symm
                rw [hm2] at h2
                have h3 := reach_AR_RW_pairs k (encGuardedHalf specL L_mid2)
                  (([0, 1] : List (Fin 2)) +> encGuardedHalf specR Rt2)
                have h4 := reach_AR_0 ((([0, 1, 1, 1] : List (Fin 2)) ^ k) +>
                    encGuardedHalf specL L_mid2) ((1 : Fin 2) >> encGuardedHalf specR Rt2)
                rw [encL_push1L, list_pow_one, encL_pushLWs, encR_push1R, list_pow_one]
                exact ms_congr (ms_trans (ms_trans (ms_trans h1 h2) h3) h4) (by omega)
              exact pack_RR rfl rfl hval (d + 4 + 4 * k) hjblu hms

private theorem step_sound_mCR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    {s' : GuardedStackState StackMode TokL TokR}
    (hL : wfL L) (hR : wfR R) (hacc : accL .mCR (rKeyR R) (qTopL L) = true)
    (hst : stepStack ⟨.mCR, L, R⟩ = some s') :
    StepSoundPost ⟨.mCR, L, R⟩ s' := by
  have hL_ne : L ≠ [] := by
    rintro rfl
    have hq : qTopL [] = 0 := rfl
    rw [hq] at hacc
    exact absurd hacc (by simp [dfa_mCR_not_nil (rKeyR R)])
  cases R with
  | nil =>
    dsimp only [stepStack] at hst
    injection hst with hs'; subst hs'
    have hval : evalOneSidedValid guardSpec ⟨.mFL, L, [(.R1, 0)]⟩ = true := by
      rw [evalOneSidedValid_iff]
      exact ⟨hL, ⟨rfl, rfl⟩, dfa_mCR_nil (qTopL L) hacc⟩
    have hR_hu : HalfUpdate specR ([] ++ []) ([(.R1, 0)] ++ []) 0 1 false :=
      hu_caseA specR [] [(.R1, 0)] [] rfl
        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR])
    have hjblu := jblu_flip_RL (m := .mCR) (m' := .mFL) rfl rfl (n := 1) (by omega)
      (hu_refl specL L) hR_hu (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
    have hraw := reach_CR_0 (encGuardedHalf specL L) default
    have h0 : (default : ListBlank (Fin 2)) = ListBlank.cons (0 : Fin 2) default :=
      ListBlank.cons_zero_default.symm
    have hms : (evalStackCfg ⟨.mCR, L, []⟩) [target_tm]⊢^{1}
        evalStackCfg ⟨.mFL, L, [(.R1, 0)]⟩ := by
      dsimp only [evalStackCfg]
      rw [encR_nil, encR_cons, wR1, list_pow_one, encR_nil]
      conv_lhs => rw [h0]
      exact hraw.1
    have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, []⟩) 1 Dir.left := by
      dsimp only [evalStackCfg]
      rw [encR_nil, h0]
      exact hraw.2
    exact pack_RL rfl hval 1 hjblu hdir hms
  | cons f Rt =>
    rcases f with ⟨t, d⟩
    cases t with
    | R0 =>
      dsimp only [stepStack] at hst
      injection hst with hs'; subst hs'
      set tailR := match d with | 0 => Rt | d' + 1 => (.R0, d') :: Rt
      have htailR_wf : wfR tailR := by
        cases d with
        | zero => exact wfR_tail hR
        | succ d' =>
          cases Rt with
          | nil => exact absurd rfl (wfR_singleton_ne_R0 hR)
          | cons _ _ =>
            rcases wfR_cons_head hR with ⟨hne, hno, hsub⟩
            exact wfR_mk_cons hne hno hsub
      have hval : evalOneSidedValid guardSpec ⟨.mFL, L, push1R 1 tailR⟩ = true := by
        rw [evalOneSidedValid_iff]
        refine ⟨hL, push1R_wf 1 htailR_wf, ?_⟩
        dsimp only [rKeyR] at hacc
        dsimp only
        rw [rKeyR_push1R_one]
        exact dfa_mCR_R0 (rKeyR tailR) (qTopL L) hacc
      have hencR : encGuardedHalf specR ((.R0, d) :: Rt) =
          (0 : Fin 2) >> encGuardedHalf specR tailR := by
        cases d with
        | zero => rw [encR_cons, specR, list_pow_one]; rfl
        | succ d' => rw [encR_cons, encR_cons]; dsimp only [specR]; rw [list_pow_succ]; rfl
      have hraw := reach_CR_0 (encGuardedHalf specL L) (encGuardedHalf specR tailR)
      have hms : (evalStackCfg ⟨.mCR, L, (.R0, d) :: Rt⟩) [target_tm]⊢^{1}
          evalStackCfg ⟨.mFL, L, push1R 1 tailR⟩ := by
        dsimp only [evalStackCfg]
        rw [hencR, encR_push1R, list_pow_one]
        exact hraw.1
      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, (.R0, d) :: Rt⟩) 1 Dir.left := by
        dsimp only [evalStackCfg]
        rw [hencR]
        exact hraw.2
      have hjblu : UnifiedJBLU specL specR (modeIsRight .mCR) (modeIsRight .mFL)
          (gsEffCushionLen specL (modePfxL .mCR) L)
          (gsEffCushionLen specR (modePfxR .mCR) ((.R0, d) :: Rt))
          (gsEffCushionLen specL (modePfxL .mFL) L)
          (gsEffCushionLen specR (modePfxR .mFL) (push1R 1 tailR))
          L L ((.R0, d) :: Rt) (push1R 1 tailR) 1 := by
        cases d with
        | zero =>
          have hR_hu : HalfUpdate specR ([(.R0, 0)] ++ Rt) (push1R 1 Rt) 1 1 false := by
            have h := hu_prepend specR [(.R0, 0)] Rt (push1R 1 Rt) (hu_push1R 1 Rt)
            simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] using h
          exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) hR_hu
            (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
        | succ d' =>
          have hR_hu : HalfUpdate specR ((.R0, d' + 1) :: Rt) ([(.R1, 0)] ++ (.R0, d') :: Rt) 1 1
              (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
            Or.inr ⟨[], [(.R1, 0)], .R0, d' + 1, d', Rt, rfl, rfl, by decide,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
          have hcons : guardedStackBitLen specL L + guardedStackBitLen specR ((.R0, d' + 1) :: Rt) ≤
              guardedStackBitLen specL L + guardedStackBitLen specR ([(.R1, 0)] ++ (.R0, d') :: Rt) := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
          exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) hR_hu
            (by omega) (by omega) (Or.inl rfl) (Or.inr hcons)
      exact pack_RL rfl hval 1 hjblu hdir hms
    | RW =>
      dsimp only [stepStack] at hst
      injection hst with hs'; subst hs'
      set tailR := match d with | 0 => Rt | d' + 1 => (.RW, d') :: Rt
      have htailR_wf : wfR tailR := by
        cases d with
        | zero => exact wfR_tail hR
        | succ d' =>
          cases Rt with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ =>
            rcases wfR_cons_head hR with ⟨hne, _, hsub⟩
            exact wfR_mk_cons hne (fun ⟨hc, _⟩ => by cases hc) hsub
      have hval : evalOneSidedValid guardSpec ⟨.mFL, L, push1R 2 tailR⟩ = true := by
        rw [evalOneSidedValid_iff]
        refine ⟨hL, push1R_wf 2 htailR_wf, ?_⟩
        dsimp only [rKeyR] at hacc
        dsimp only
        rw [rKeyR_push1R_ge2 0 tailR]
        exact dfa_mCR_RW (qTopL L) hacc
      have hencR : encGuardedHalf specR ((.RW, d) :: Rt) =
          (0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR tailR) := by
        cases d with
        | zero => rw [encR_cons, specR, list_pow_one]; rfl
        | succ d' => rw [encR_cons, encR_cons]; dsimp only [specR]; rw [list_pow_succ]; rfl
      have hraw := reach_CR_0 (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR tailR)
      have hms : (evalStackCfg ⟨.mCR, L, (.RW, d) :: Rt⟩) [target_tm]⊢^{1}
          evalStackCfg ⟨.mFL, L, push1R 2 tailR⟩ := by
        dsimp only [evalStackCfg]
        rw [hencR, encR_push1R]
        exact hraw.1
      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, (.RW, d) :: Rt⟩) 1 Dir.left := by
        dsimp only [evalStackCfg]
        rw [hencR]
        exact hraw.2
      have hjblu : UnifiedJBLU specL specR (modeIsRight .mCR) (modeIsRight .mFL)
          (gsEffCushionLen specL (modePfxL .mCR) L)
          (gsEffCushionLen specR (modePfxR .mCR) ((.RW, d) :: Rt))
          (gsEffCushionLen specL (modePfxL .mFL) L)
          (gsEffCushionLen specR (modePfxR .mFL) (push1R 2 tailR))
          L L ((.RW, d) :: Rt) (push1R 2 tailR) 1 := by
        cases d with
        | zero =>
          have hR_hu : HalfUpdate specR ([(.RW, 0)] ++ Rt) (push1R 2 Rt) 2 2 false := by
            have h := hu_prepend specR [(.RW, 0)] Rt (push1R 2 Rt) (hu_push1R 2 Rt)
            simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] using h
          exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) hR_hu
            (by omega) (by omega) (Or.inl rfl) (Or.inl rfl)
        | succ d' =>
          have hR_hu : HalfUpdate specR ((.RW, d' + 1) :: Rt) ([(.R1, 1)] ++ (.RW, d') :: Rt) 2 2
              (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
            Or.inr ⟨[], [(.R1, 1)], .RW, d' + 1, d', Rt, rfl, rfl, by decide,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega, rfl⟩
          have hcons : guardedStackBitLen specL L + guardedStackBitLen specR ((.RW, d' + 1) :: Rt) ≤
              guardedStackBitLen specL L + guardedStackBitLen specR ([(.R1, 1)] ++ (.RW, d') :: Rt) := by
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
          exact jblu_flip_RL rfl rfl (by omega) (hu_refl specL L) hR_hu
            (by omega) (by omega) (Or.inl rfl) (Or.inr hcons)
      exact pack_RL rfl hval 1 hjblu hdir hms
    | R1 =>
      rcases hu_push0L_one L with ⟨rdL, wrL, peelL, hrdL, hwrL, hL_hu⟩
      have hbitL : guardedStackBitLen specL (push0L 1 L) = 1 + guardedStackBitLen specL L :=
        bitLen_push0L_ne_nil 1 hL_ne
      rcases d with _ | _ | _ | d''
      · dsimp only [stepStack] at hst
        injection hst with hs'; subst hs'
        have hval : evalOneSidedValid guardSpec ⟨.mAR, push0L 1 L, Rt⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨push0L_wf 1 hL, wfR_tail hR, ?_⟩
          dsimp only
          rw [qTopL_push0L, list_pow_one]
          exact dfa_mCR_R1_0 (rKeyR ((.R1, 0) :: Rt)) (rKeyR Rt) (qTopL L) hacc
        have hR_hu : HalfUpdate specR ([(.R1, 0)] ++ Rt) ([] ++ Rt) 1 0 false :=
          hu_caseA specR [(.R1, 0)] [] Rt
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]) rfl
        have hjblu := jblu_same_R (m := .mCR) (m' := .mAR) rfl rfl (n := 1) (by omega)
          hL_hu hR_hu (by omega) (by omega) (Or.inr (by omega))
        have hms : (evalStackCfg ⟨.mCR, L, (.R1, 0) :: Rt⟩) [target_tm]⊢^{1}
            evalStackCfg ⟨.mAR, push0L 1 L, Rt⟩ := by
          dsimp only [evalStackCfg]
          rw [encR_cons, specR, list_pow_one, encL_push0L, list_pow_one]
          exact reach_CR_1 (encGuardedHalf specL L) (encGuardedHalf specR Rt)
        exact pack_RR rfl rfl hval 1 hjblu hms
      · dsimp only [stepStack] at hst
        injection hst with hs'; subst hs'
        have hRt : wfR Rt := wfR_tail hR
        have hval : evalOneSidedValid guardSpec ⟨.mDL, push0L 1 L, push0R 1 Rt⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨push0L_wf 1 hL, push0R_wf 1 hRt, ?_⟩
          dsimp only [rKeyR] at hacc
          dsimp only
          rw [rKeyR_push0R_one, qTopL_push0L, list_pow_one]
          exact dfa_mCR_R1_1 (rKeyR Rt) (qTopL L) hacc
        have hnot1 : ∀ d2 r2, Rt ≠ (.R1, d2) :: r2 := by
          intro d2 r2 hr; subst hr; exact (wfR_cons_head hR).1 rfl
        rcases hu_pfx_push0R_not_R1 [(.R1, 1)] Rt hnot1 with ⟨wrR, hwrR, hR_hu⟩
        have hjblu := jblu_flip_RL (m := .mCR) (m' := .mDL) rfl rfl (n := 2) (by omega)
          hL_hu hR_hu (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega)
          (by omega) (Or.inr (by omega)) (Or.inl rfl)
        have hraw := reach_CR_11 (encGuardedHalf specL L) (encGuardedHalf specR Rt)
        have hms : (evalStackCfg ⟨.mCR, L, (.R1, 1) :: Rt⟩) [target_tm]⊢^{2}
            evalStackCfg ⟨.mDL, push0L 1 L, push0R 1 Rt⟩ := by
          dsimp only [evalStackCfg]
          rw [encR_cons, wR1, encL_push0L, list_pow_one, encR_push0R, list_pow_one]
          exact hraw.1
        have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, (.R1, 1) :: Rt⟩) 2 Dir.left := by
          dsimp only [evalStackCfg]
          rw [encR_cons, wR1]
          exact hraw.2
        exact pack_RL rfl hval 2 hjblu hdir hms
      · dsimp only [stepStack] at hst
        injection hst with hs'; subst hs'
        have hR0_wf : wfR ((.R1, 0) :: Rt) := by
          cases Rt with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ =>
            exact wfR_mk_cons (wfR_cons_head hR).1 (fun ⟨hc, _⟩ => by cases hc)
              (wfR_cons_head hR).2.2
        have hval : evalOneSidedValid guardSpec
            ⟨.mDL, push0L 1 L, push0R 1 ((.R1, 0) :: Rt)⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨push0L_wf 1 hL, push0R_wf 1 hR0_wf, ?_⟩
          dsimp only [rKeyR] at hacc
          dsimp only
          have hne : rKeyR ((.R1, 0) :: Rt) ≠ 0 := by
            intro h0; exact List.cons_ne_nil _ _ ((rKeyR_eq_zero_iff _).mp h0)
          rw [rKeyR_push0R_one]
          simp only [hne, ↓reduceIte]
          rw [qTopL_push0L, list_pow_one]
          exact dfa_mCR_R1_ge2 (qTopL L) hacc
        have hR_hu : HalfUpdate specR ([(.R1, 2)] ++ Rt) (push0R 1 ((.R1, 0) :: Rt)) 3 2 false := by
          dsimp only [push0R]
          have h := hu_prepend specR [(.R1, 2)] Rt (pushRWs 1 Rt) (hu_pushRWs 1 Rt)
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] using h
        have hjblu := jblu_flip_RL (m := .mCR) (m' := .mDL) rfl rfl (n := 2) (by omega)
          hL_hu hR_hu (by omega) (by omega) (Or.inr (by omega)) (Or.inl rfl)
        have hraw := reach_CR_11 (encGuardedHalf specL L)
          ((1 : Fin 2) >> encGuardedHalf specR Rt)
        have henc_in : encGuardedHalf specR ((.R1, 2) :: Rt) =
            ([1, 1] : List (Fin 2)) +> ((1 : Fin 2) >> encGuardedHalf specR Rt) := by
          rw [encR_cons, specR]; rfl
        have hms : (evalStackCfg ⟨.mCR, L, (.R1, 2) :: Rt⟩) [target_tm]⊢^{2}
            evalStackCfg ⟨.mDL, push0L 1 L, push0R 1 ((.R1, 0) :: Rt)⟩ := by
          dsimp only [evalStackCfg]
          rw [henc_in, encL_push0L, list_pow_one, encR_push0R, list_pow_one,
              encR_cons, specR, list_pow_one]
          exact hraw.1
        have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, (.R1, 2) :: Rt⟩) 2 Dir.left := by
          dsimp only [evalStackCfg]
          rw [henc_in]
          exact hraw.2
        exact pack_RL rfl hval 2 hjblu hdir hms
      · cases L with
        | nil => exact absurd rfl hL_ne
        | cons fL Lr =>
          dsimp only [stepStack] at hst
          injection hst with hs'; subst hs'
          have hR1_wf : wfR ((.R1, d'' + 1) :: Rt) := by
            cases Rt with
            | nil => exact ⟨rfl, rfl⟩
            | cons _ _ =>
              exact wfR_mk_cons (wfR_cons_head hR).1 (fun ⟨hc, _⟩ => by cases hc)
                (wfR_cons_head hR).2.2
          have hval : evalOneSidedValid guardSpec
              ⟨.mDL, push0L 1 (fL :: Lr), push0R 1 ((.R1, d'' + 1) :: Rt)⟩ = true := by
            rw [evalOneSidedValid_iff]
            refine ⟨push0L_wf 1 hL, push0R_wf 1 hR1_wf, ?_⟩
            dsimp only [rKeyR] at hacc
            dsimp only
            have hne : rKeyR ((.R1, d'' + 1) :: Rt) ≠ 0 := by
              intro h0; exact List.cons_ne_nil _ _ ((rKeyR_eq_zero_iff _).mp h0)
            rw [rKeyR_push0R_one]
            simp only [hne, ↓reduceIte]
            rw [qTopL_push0L, list_pow_one]
            exact dfa_mCR_R1_ge2 (qTopL (fL :: Lr)) hacc
          have hR_hu : HalfUpdate specR ((.R1, d'' + 3) :: Rt)
              (push0R 1 ((.R1, d'' + 1) :: Rt)) 3 2 true := by
            dsimp only [push0R, pushRWs]
            exact Or.inr ⟨[], [(.RW, 0)], .R1, d'' + 3, d'', Rt, rfl, rfl, by decide,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; try omega,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega,
              by simp [show d'' < d'' + 3 ∧ 2 ≤ d'' + 3 by omega]⟩
          have hcons : guardedStackBitLen specL (fL :: Lr) +
              guardedStackBitLen specR ((.R1, d'' + 3) :: Rt) ≤
              guardedStackBitLen specL (push0L 1 (fL :: Lr)) +
                guardedStackBitLen specR (push0R 1 ((.R1, d'' + 1) :: Rt)) := by
            rw [hbitL, bitLen_push0R_ne_nil 1 (List.cons_ne_nil _ _)]
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega
          have hjblu := jblu_flip_RL (m := .mCR) (m' := .mDL) rfl rfl (n := 2) (by omega)
            hL_hu hR_hu (by omega) (by omega) (Or.inr (by omega)) (Or.inr hcons)
          set R_sub := (([1] : List (Fin 2)) ^ (d'' + 2)) +> encGuardedHalf specR Rt
          have henc_in : encGuardedHalf specR ((.R1, d'' + 3) :: Rt) =
              ([1, 1] : List (Fin 2)) +> R_sub := by
            rw [encR_cons, wR1, list_pow_succ, list_pow_succ]; rfl
          have henc_sub : encGuardedHalf specR ((.R1, d'' + 1) :: Rt) = R_sub := by
            rw [encR_cons, wR1]
          have hraw := reach_CR_11 (encGuardedHalf specL (fL :: Lr)) R_sub
          have hms : (evalStackCfg ⟨.mCR, fL :: Lr, (.R1, d'' + 3) :: Rt⟩) [target_tm]⊢^{2}
              evalStackCfg ⟨.mDL, push0L 1 (fL :: Lr), push0R 1 ((.R1, d'' + 1) :: Rt)⟩ := by
            dsimp only [evalStackCfg]
            rw [henc_in, encL_push0L, list_pow_one, encR_push0R, list_pow_one, henc_sub]
            exact hraw.1
          have hdir : GSFinalStepDir target_tm
              (evalStackCfg ⟨.mCR, fL :: Lr, (.R1, d'' + 3) :: Rt⟩) 2 Dir.left := by
            dsimp only [evalStackCfg]
            rw [henc_in]
            exact hraw.2
          exact pack_RL rfl hval 2 hjblu hdir hms

private theorem step_sound_mDL_nil_default (R : List (TokR × ℕ))
    (hR : wfR R) (hacc : accL .mDL (rKeyR R) 0 = true) :
    StepSoundPost ⟨.mDL, [], R⟩ ⟨.mBR, [(.L1, 0)], push1R 1 R⟩ := by
  have hval : evalOneSidedValid guardSpec ⟨.mBR, [(.L1, 0)], push1R 1 R⟩ = true := by
    rw [evalOneSidedValid_iff]
    refine ⟨⟨rfl, rfl⟩, push1R_wf 1 hR, ?_⟩
    dsimp only
    rw [rKeyR_push1R_one]
    exact dfa_mDL_nil_other (rKeyR R) hacc
  have hL_hu : HalfUpdate specL ([] ++ []) ([(.L1, 0)] ++ []) 0 1 false :=
    hu_caseA specL [] [(.L1, 0)] [] rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
  have hjblu := jblu_flip_LR (m := .mDL) (m' := .mBR) rfl rfl (n := 2) (by omega)
    hL_hu (hu_push1R 1 R) (by omega) (by omega) (Or.inl rfl)
  have hraw := reach_DL_00 default (encGuardedHalf specR R)
  have h00 : (default : ListBlank (Fin 2)) = ([0, 0] : List (Fin 2)) +> default :=
    (lbPre_zeros_default 2).symm
  have hms : (evalStackCfg ⟨.mDL, [], R⟩) [target_tm]⊢^{2}
      evalStackCfg ⟨.mBR, [(.L1, 0)], push1R 1 R⟩ := by
    dsimp only [evalStackCfg]
    rw [encL_nil, encL_cons, wL1, list_pow_one, encL_nil, encR_push1R, list_pow_one]
    conv_lhs => rw [h00]
    exact hraw.1
  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDL, [], R⟩) 2 Dir.right := by
    dsimp only [evalStackCfg]
    rw [encL_nil, h00]
    exact hraw.2
  exact pack_LR rfl hval 2 hjblu hdir hms

private theorem step_sound_mDL_L0_succ_default (d' : ℕ) (Lt : List (TokL × ℕ))
    (R : List (TokR × ℕ)) (hL : wfL ((.L0, d' + 1) :: Lt)) (hR : wfR R)
    (hacc : accL .mDL (rKeyR R) (qTopL ((.L0, d' + 1) :: Lt)) = true) :
    StepSoundPost ⟨.mDL, (.L0, d' + 1) :: Lt, R⟩
      ⟨.mBR, push1L 1 (push0L d' Lt), push1R 1 R⟩ := by
  set tailL := match d' with | 0 => Lt | m + 1 => (.L0, m) :: Lt
  have htail_eq : push0L d' Lt = tailL := push0L_eq_tailL_of_wfL_L0 hL
  have htail_wf : wfL tailL := by rw [← htail_eq]; exact push0L_wf d' (wfL_tail hL)
  have hval : evalOneSidedValid guardSpec
      ⟨.mBR, push1L 1 (push0L d' Lt), push1R 1 R⟩ = true := by
    rw [evalOneSidedValid_iff]
    refine ⟨push1L_wf 1 (push0L_wf d' (wfL_tail hL)), push1R_wf 1 hR, ?_⟩
    dsimp only
    rw [rKeyR_push1R_one, qTopL_push1L, list_pow_one, qTopL_push0L]
    rw [qTopL_cons, wL0, list_pow_succ, list_pow_succ, listDfa_append, listDfa_append] at hacc
    rcases listDfa_zeros_cap d' (qTopL Lt) with ⟨c0, hc0⟩
    rw [hc0] at hacc ⊢
    exact dfa_mDL_L0_succ_other (rKeyR R) c0 (qTopL Lt) hacc
  have henc_in : encGuardedHalf specL ((.L0, d' + 1) :: Lt) =
      ([0, 0] : List (Fin 2)) +> encGuardedHalf specL tailL := by
    rw [← htail_eq, encL_cons, wL0, encL_push0L, list_pow_succ, list_pow_succ,
        lbAppend_append]; rfl
  have hraw := reach_DL_00 (encGuardedHalf specL tailL) (encGuardedHalf specR R)
  have hms : (evalStackCfg ⟨.mDL, (.L0, d' + 1) :: Lt, R⟩) [target_tm]⊢^{2}
      evalStackCfg ⟨.mBR, push1L 1 (push0L d' Lt), push1R 1 R⟩ := by
    dsimp only [evalStackCfg]
    rw [henc_in, htail_eq, encL_push1L, list_pow_one, encR_push1R, list_pow_one]
    exact hraw.1
  have hdir : GSFinalStepDir target_tm
      (evalStackCfg ⟨.mDL, (.L0, d' + 1) :: Lt, R⟩) 2 Dir.right := by
    dsimp only [evalStackCfg]
    rw [henc_in]
    exact hraw.2
  have hjblu : UnifiedJBLU specL specR (modeIsRight .mDL) (modeIsRight .mBR)
      (gsEffCushionLen specL (modePfxL .mDL) ((.L0, d' + 1) :: Lt))
      (gsEffCushionLen specR (modePfxR .mDL) R)
      (gsEffCushionLen specL (modePfxL .mBR) (push1L 1 (push0L d' Lt)))
      (gsEffCushionLen specR (modePfxR .mBR) (push1R 1 R))
      ((.L0, d' + 1) :: Lt) (push1L 1 (push0L d' Lt)) R (push1R 1 R) 2 := by
    rw [htail_eq]
    cases d' with
    | zero =>
      have hL_hu : HalfUpdate specL ([(.L0, 1)] ++ Lt) (push1L 1 Lt) 2 1 false := by
        have h := hu_prepend specL [(.L0, 1)] Lt (push1L 1 Lt) (hu_push1L 1 Lt)
        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
      exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
        (by omega) (by omega) (Or.inl rfl)
    | succ m =>
      have hL_hu : HalfUpdate specL ((.L0, m + 2) :: Lt)
          ([(.L1, 0)] ++ (.L0, m) :: Lt) 2 1 true :=
        Or.inr ⟨[], [(.L1, 0)], .L0, m + 2, m, Lt, rfl, rfl, by decide,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
          by simp [show m < m + 2 ∧ 2 ≤ m + 2 by omega]⟩
      have hcons : guardedStackBitLen specL ((.L0, m + 2) :: Lt) + guardedStackBitLen specR R ≤
          guardedStackBitLen specL ([(.L1, 0)] ++ (.L0, m) :: Lt) +
            guardedStackBitLen specR (push1R 1 R) := by
        rw [bitLen_push1R]
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
      exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
        (by omega) (by omega) (Or.inr hcons)
  exact pack_LR rfl hval 2 hjblu hdir hms

private theorem step_sound_mDL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    {s' : GuardedStackState StackMode TokL TokR}
    (hL : wfL L) (hR : wfR R) (hacc : accL .mDL (rKeyR R) (qTopL L) = true)
    (hst : stepStack ⟨.mDL, L, R⟩ = some s') :
    StepSoundPost ⟨.mDL, L, R⟩ s' := by
  cases L with
  | nil =>
    dsimp only [qTopL, flatL, listDfa] at hacc
    cases R with
    | nil =>
      dsimp only [stepStack] at hst
      injection hst with hs'; subst hs'
      exact step_sound_mDL_nil_default [] hR hacc
    | cons fR Rt =>
      rcases fR with ⟨tR, dR⟩
      cases tR with
      | R0 | R1 =>
        dsimp only [stepStack] at hst
        injection hst with hs'; subst hs'
        exact step_sound_mDL_nil_default _ hR hacc
      | RW =>
        rcases dR with _ | _ | d''
        · dsimp only [stepStack] at hst
          injection hst with hs'; subst hs'
          exact step_sound_mDL_nil_default _ hR hacc
        · dsimp only [stepStack] at hst
          injection hst with hs'; subst hs'
          exact step_sound_mDL_nil_default _ hR hacc
        · dsimp only [stepStack] at hst
          by_cases hev : (d'' % 2 == 0) = true
          · rw [hev] at hst
            simp only [↓reduceIte] at hst
            injection hst with hs'; subst hs'
            have hd_mod : d'' % 2 = 0 := beq_iff_eq.mp hev
            set k := (d'' + 2) / 2
            have hk1 : 1 ≤ k := by omega
            have hdk : d'' + 3 = 2 * k + 1 := by omega
            have hval : evalOneSidedValid guardSpec ⟨.mAR, [(.LW, k)], Rt⟩ = true := by
              rw [evalOneSidedValid_iff]
              refine ⟨⟨rfl, rfl⟩, wfR_tail hR, ?_⟩
              dsimp only [rKeyR] at hacc
              dsimp only
              have hq0 : qTopL [] = 0 := rfl
              rw [qTopL_cons, wLW, hq0]
              rcases listDfa_lw_pos_cap k 0 with ⟨cw, hcw⟩
              rw [hcw]
              exact dfa_mDL_nil_RW_even cw (rKeyR Rt) hacc
            have hL_hu : HalfUpdate specL ([] ++ []) ([(.LW, k)] ++ []) 0 (4 * k + 4) false :=
              hu_caseA specL [] [(.LW, k)] [] rfl
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
            have hR_hu : HalfUpdate specR ([(.RW, d'' + 2)] ++ Rt) ([] ++ Rt)
                (4 * k + 2) 0 false :=
              hu_caseA specR [(.RW, d'' + 2)] [] Rt
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega) rfl
            have hjblu := jblu_flip_LR (m := .mDL) (m' := .mAR) rfl rfl (n := 4 * k + 5)
              (by omega) hL_hu hR_hu (by omega) (by omega) (Or.inl rfl)
            have h00 : (default : ListBlank (Fin 2)) = ([0, 0] : List (Fin 2)) +> default :=
              (lbPre_zeros_default 2).symm
            have h1 := reach_DL_00_to_AR default (encGuardedHalf specR ((.RW, d'' + 2) :: Rt))
            have hrw_merge : ([0, 1] : List (Fin 2)) +>
                encGuardedHalf specR ((.RW, d'' + 2) :: Rt) =
                (([0, 1] : List (Fin 2)) ^ (2 * (k + 1))) +> encGuardedHalf specR Rt := by
              rw [encR_cons, wRW, hdk, ← lbAppend_append, ← list_pow_succ]
              exact congrArg (fun u => (([0, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specR Rt)
                (by omega)
            rw [hrw_merge] at h1
            have h2 := reach_AR_RW_pairs (k + 1) default (encGuardedHalf specR Rt)
            have h2d := reach_AR_RW_pairs_dir k default (encGuardedHalf specR Rt)
            have hms : (evalStackCfg ⟨.mDL, [], (.RW, d'' + 2) :: Rt⟩) [target_tm]⊢^{4 * k + 5}
                evalStackCfg ⟨.mAR, [(.LW, k)], Rt⟩ := by
              dsimp only [evalStackCfg]
              rw [encL_nil, encL_cons, wLW, encL_nil]
              conv_lhs => rw [h00]
              exact ms_congr (ms_trans h1 h2) (by omega)
            have hdir : GSFinalStepDir target_tm
                (evalStackCfg ⟨.mDL, [], (.RW, d'' + 2) :: Rt⟩) (4 * k + 5) Dir.right := by
              dsimp only [evalStackCfg]
              rw [encL_nil, h00]
              exact gsDir_congr (gsDir_trans (by omega) h1 h2d) (by omega)
            exact pack_LR rfl hval (4 * k + 5) hjblu hdir hms
          · have hev_f : (d'' % 2 == 0) = false := Bool.eq_false_iff.mpr hev
            rw [hev_f] at hst
            simp only [Bool.false_eq_true, ↓reduceIte] at hst
            injection hst with hs'; subst hs'
            exact step_sound_mDL_nil_default _ hR hacc
  | cons f Lt =>
    rcases f with ⟨t, d⟩
    cases t with
    | LW =>
      dsimp only [stepStack] at hst
      injection hst with hs'; subst hs'
      have hval : evalOneSidedValid guardSpec ⟨.mDL, Lt, push1101R (d + 1) R⟩ = true := by
        rw [evalOneSidedValid_iff]
        refine ⟨wfL_tail hL, push1101R_wf (d + 1) hR, ?_⟩
        dsimp only
        rw [rKeyR_push1101R_pos]
        rw [qTopL_cons, specL] at hacc
        rcases listDfa_lw_pos_cap d (qTopL Lt) with ⟨cw, hcw⟩
        rw [hcw] at hacc
        exact dfa_mDL_LW (rKeyR R) cw (qTopL Lt) hacc
      have hL_hu : HalfUpdate specL ([(.LW, d)] ++ Lt) ([] ++ Lt) (4 * (d + 1)) 0 false :=
        hu_caseA specL [(.LW, d)] [] Lt
          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega) rfl
      have hjblu := jblu_same_L (m := .mDL) (m' := .mDL) rfl rfl (n := 4 * (d + 1)) (by omega)
        hL_hu (hu_push1101R (d + 1) R) (by omega) (by omega)
        (by rw [bitLen_push1101R]; omega)
      have hms : (evalStackCfg ⟨.mDL, (.LW, d) :: Lt, R⟩) [target_tm]⊢^{4 * (d + 1)}
          evalStackCfg ⟨.mDL, Lt, push1101R (d + 1) R⟩ := by
        dsimp only [evalStackCfg]
        rw [encL_cons, specL, encR_push1101R]
        exact reach_DL_LW d (encGuardedHalf specL Lt) (encGuardedHalf specR R)
      exact pack_LL rfl rfl hval (4 * (d + 1)) hjblu hms
    | L1 =>
      dsimp only [stepStack] at hst
      injection hst with hs'; subst hs'
      have hnot1 : ∀ d2 r2, Lt ≠ (.L1, d2) :: r2 := by
        intro d2 r2 heq; subst heq; exact (wfL_cons_head hL).1 rfl
      rcases qTopL_not_head_L1 hnot1 with ⟨q0, hq0⟩
      have hval : evalOneSidedValid guardSpec ⟨.mDL, Lt, push1R (d + 1) R⟩ = true := by
        rw [evalOneSidedValid_iff]
        refine ⟨wfL_tail hL, push1R_wf (d + 1) hR, ?_⟩
        dsimp only
        rw [qTopL_cons, specL, hq0] at hacc
        rw [hq0]
        cases d with
        | zero =>
          rw [rKeyR_push1R_one]
          rw [list_pow_one, listDfa_cons, listDfa_nil] at hacc
          exact dfa_mDL_L1_0 (rKeyR R) q0 hacc
        | succ m =>
          rw [rKeyR_push1R_ge2 m R]
          rcases listDfa_ones_cap m (stepBitL 0 q0) with ⟨c, hc⟩
          have hpow : listDfa (([1] : List (Fin 2)) ^ (m + 2)) (stepBitL 0 q0) =
              listDfa (([1] : List (Fin 2)) ^ (c.val + 2)) (stepBitL 0 q0) := by
            rw [show m + 2 = 2 + m by omega, list_pow_add, listDfa_append, hc,
                ← listDfa_append, ← list_pow_add, show 2 + c.val = c.val + 2 by omega]
          rw [hpow] at hacc
          exact dfa_mDL_L1_succ (rKeyR R) c q0 hacc
      have hL_hu : HalfUpdate specL ([(.L1, d)] ++ Lt) ([] ++ Lt) (d + 1) 0 false :=
        hu_caseA specL [(.L1, d)] [] Lt
          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]) rfl
      have hjblu := jblu_same_L (m := .mDL) (m' := .mDL) rfl rfl (n := d + 1) (by omega)
        hL_hu (hu_push1R (d + 1) R) (by omega) (by omega)
        (by rw [bitLen_push1R]; omega)
      have hms : (evalStackCfg ⟨.mDL, (.L1, d) :: Lt, R⟩) [target_tm]⊢^{d + 1}
          evalStackCfg ⟨.mDL, Lt, push1R (d + 1) R⟩ := by
        dsimp only [evalStackCfg]
        rw [encL_cons, specL, encR_push1R]
        exact reach_DL_L1 d (encGuardedHalf specL Lt) (encGuardedHalf specR R)
      exact pack_LL rfl rfl hval (d + 1) hjblu hms
    | L0 =>
      cases d with
      | zero =>
        cases Lt with
        | nil => exact absurd rfl (wfL_singleton_ne_L0 hL)
        | cons f2 Lt2 =>
          rcases wfL_cons_head hL with ⟨hne, hno, hLt⟩
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | L0 => exact absurd rfl hne
          | L1 =>
            dsimp only [stepStack] at hst
            injection hst with hs'; subst hs'
            have hd2 : d2 ≤ 1 := by by_contra hc; exact hno ⟨rfl, rfl, by omega⟩
            have hnot1 : ∀ d3 r3, Lt2 ≠ (.L1, d3) :: r3 := by
              intro d3 r3 heq; subst heq; exact (wfL_cons_head hLt).1 rfl
            rcases qTopL_not_head_L1 hnot1 with ⟨q0, hq0⟩
            have hL_hu : HalfUpdate specL ([(.L0, 0), (.L1, d2)] ++ Lt2) ([] ++ Lt2)
                (d2 + 2) 0 false :=
              hu_caseA specL [(.L0, 0), (.L1, d2)] [] Lt2
                (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega) rfl
            have hjblu := jblu_same_L (m := .mDL) (m' := .mDL) rfl rfl (n := d2 + 2) (by omega)
              hL_hu (hu_push1R_pushRWs d2 R) (by omega) (by omega)
              (by rw [bitLen_push1R, bitLen_pushRWs]; omega)
            rcases d2 with _ | _ | _
            · have hval : evalOneSidedValid guardSpec
                  ⟨.mDL, Lt2, push1R 0 (pushRWs 1 R)⟩ = true := by
                rw [evalOneSidedValid_iff]
                refine ⟨wfL_tail hLt, push1R_wf 0 (pushRWs_wf 1 hR), ?_⟩
                dsimp only [push1R]
                rw [rKeyR_pushRWs_pos 0 R, hq0]
                rw [qTopL_cons, qTopL_cons, specL, list_pow_one, list_pow_one,
                    ← listDfa_append, hq0] at hacc
                exact dfa_mDL_L0_0_L1_0 (rKeyR R) q0 hacc
              have hms : (evalStackCfg ⟨.mDL, (.L0, 0) :: (.L1, 0) :: Lt2, R⟩) [target_tm]⊢^{2}
                  evalStackCfg ⟨.mDL, Lt2, push1R 0 (pushRWs 1 R)⟩ := by
                dsimp only [evalStackCfg, push1R]
                rw [encL_cons, encL_cons, specL, list_pow_one, list_pow_one,
                    ← lbAppend_append, encR_pushRWs, list_pow_one]
                exact reach_DL_01 (encGuardedHalf specL Lt2) (encGuardedHalf specR R)
              exact pack_LL rfl rfl hval 2 hjblu hms
            · have hval : evalOneSidedValid guardSpec
                  ⟨.mDL, Lt2, push1R 1 (pushRWs 1 R)⟩ = true := by
                rw [evalOneSidedValid_iff]
                refine ⟨wfL_tail hLt, push1R_wf 1 (pushRWs_wf 1 hR), ?_⟩
                dsimp only
                rw [rKeyR_push1R_one, rKeyR_pushRWs_pos 0 R]
                simp only [show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte]
                rw [hq0]
                rw [qTopL_cons, qTopL_cons, specL, list_pow_one,
                    ← listDfa_append, hq0] at hacc
                exact dfa_mDL_L0_0_L1_1 (rKeyR R) q0 hacc
              have hms : (evalStackCfg ⟨.mDL, (.L0, 0) :: (.L1, 1) :: Lt2, R⟩) [target_tm]⊢^{3}
                  evalStackCfg ⟨.mDL, Lt2, push1R 1 (pushRWs 1 R)⟩ := by
                dsimp only [evalStackCfg]
                rw [encL_cons, encL_cons, specL, list_pow_one, ← lbAppend_append,
                    encR_push1R, list_pow_one, encR_pushRWs, list_pow_one, ← lbAppend_append]
                exact reach_DL_011 (encGuardedHalf specL Lt2) (encGuardedHalf specR R)
              exact pack_LL rfl rfl hval 3 hjblu hms
            · omega
          | LW =>
            dsimp only [stepStack] at hst
            injection hst with hs'; subst hs'
            set tailLW := match d2 with | 0 => Lt2 | m + 1 => (.LW, m) :: Lt2
            have htailLW_wf : wfL tailLW := by
              cases d2 with
              | zero => exact wfL_tail hLt
              | succ m =>
                cases Lt2 with
                | nil => exact ⟨rfl, rfl⟩
                | cons _ _ =>
                  exact wfL_mk_cons (wfL_cons_head hLt).1 (fun ⟨hc, _⟩ => by cases hc)
                    (wfL_cons_head hLt).2.2
            have hq_tail : qTopL tailLW =
                listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ d2) (qTopL Lt2) := by
              cases d2 with
              | zero => rfl
              | succ m => rw [qTopL_cons, specL]
            have hval : evalOneSidedValid guardSpec
                ⟨.mBR, push1L 4 tailLW, push1R 1 R⟩ = true := by
              rw [evalOneSidedValid_iff]
              refine ⟨push1L_wf 4 htailLW_wf, push1R_wf 1 hR, ?_⟩
              dsimp only
              rw [rKeyR_push1R_one, qTopL_push1L, hq_tail]
              rw [qTopL_cons, qTopL_cons, specL, list_pow_one, listDfa_cons, listDfa_nil] at hacc
              rcases listDfa_lw_cap d2 (qTopL Lt2) with ⟨cw, hcw⟩
              have hpow : listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (d2 + 1)) (qTopL Lt2) =
                  listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1)) (qTopL Lt2) := by
                rw [list_pow_succ, listDfa_append, hcw, ← listDfa_append, ← list_pow_succ]
              rw [hpow] at hacc
              rw [hcw]
              exact dfa_mDL_L0_0_LW (rKeyR R) cw (qTopL Lt2) hacc
            have hencL_in : encGuardedHalf specL ((.L0, 0) :: (.LW, d2) :: Lt2) =
                ([0, 0] : List (Fin 2)) +>
                  (([1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL tailLW) := by
              cases d2 with
              | zero =>
                rw [encL_cons, encL_cons]; dsimp only [specL, tailLW]
                rw [list_pow_one, list_pow_one]; rfl
              | succ m =>
                rw [encL_cons, encL_cons, encL_cons]; dsimp only [specL, tailLW]
                rw [list_pow_one, list_pow_succ, lbAppend_append]; rfl
            have hraw := reach_DL_00 (([1, 1, 1] : List (Fin 2)) +> encGuardedHalf specL tailLW)
              (encGuardedHalf specR R)
            have hms : (evalStackCfg ⟨.mDL, (.L0, 0) :: (.LW, d2) :: Lt2, R⟩) [target_tm]⊢^{2}
                evalStackCfg ⟨.mBR, push1L 4 tailLW, push1R 1 R⟩ := by
              dsimp only [evalStackCfg]
              rw [hencL_in, encL_push1L, encR_push1R, list_pow_one]
              exact hraw.1
            have hdir : GSFinalStepDir target_tm
                (evalStackCfg ⟨.mDL, (.L0, 0) :: (.LW, d2) :: Lt2, R⟩) 2 Dir.right := by
              dsimp only [evalStackCfg]
              rw [hencL_in]
              exact hraw.2
            have hjblu : UnifiedJBLU specL specR (modeIsRight .mDL) (modeIsRight .mBR)
                (gsEffCushionLen specL (modePfxL .mDL) ((.L0, 0) :: (.LW, d2) :: Lt2))
                (gsEffCushionLen specR (modePfxR .mDL) R)
                (gsEffCushionLen specL (modePfxL .mBR) (push1L 4 tailLW))
                (gsEffCushionLen specR (modePfxR .mBR) (push1R 1 R))
                ((.L0, 0) :: (.LW, d2) :: Lt2) (push1L 4 tailLW) R (push1R 1 R) 2 := by
              cases d2 with
              | zero =>
                have hL_hu : HalfUpdate specL ([(.L0, 0), (.LW, 0)] ++ Lt2)
                    (push1L 4 Lt2) 5 4 false := by
                  have h := hu_prepend specL [(.L0, 0), (.LW, 0)] Lt2 (push1L 4 Lt2)
                    (hu_push1L 4 Lt2)
                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
                exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
                  (by omega) (by omega) (Or.inl rfl)
              | succ m =>
                have hL_hu : HalfUpdate specL ([(.L0, 0)] ++ (.LW, m + 1) :: Lt2)
                    ([(.L1, 3)] ++ (.LW, m) :: Lt2) 5 4
                    (decide (m < m + 1 ∧ 2 ≤ m + 1)) :=
                  Or.inr ⟨[(.L0, 0)], [(.L1, 3)], .LW, m + 1, m, Lt2, rfl, rfl, by decide,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
                have hcons : guardedStackBitLen specL ((.L0, 0) :: (.LW, m + 1) :: Lt2) +
                    guardedStackBitLen specR R ≤
                    guardedStackBitLen specL (push1L 4 ((.LW, m) :: Lt2)) +
                      guardedStackBitLen specR (push1R 1 R) := by
                  rw [bitLen_push1L, bitLen_push1R]
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
                exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
                  (by omega) (by omega) (Or.inr hcons)
            exact pack_LR rfl hval 2 hjblu hdir hms
      | succ d' =>
        cases R with
        | nil =>
          dsimp only [stepStack] at hst
          injection hst with hs'; subst hs'
          exact step_sound_mDL_L0_succ_default d' Lt [] hL hR hacc
        | cons fR Rt =>
          rcases fR with ⟨tR, dR⟩
          cases tR with
          | R0 | R1 =>
            dsimp only [stepStack] at hst
            injection hst with hs'; subst hs'
            exact step_sound_mDL_L0_succ_default d' Lt _ hL hR hacc
          | RW =>
            rcases dR with _ | _ | dr''
            · dsimp only [stepStack] at hst
              injection hst with hs'; subst hs'
              exact step_sound_mDL_L0_succ_default d' Lt _ hL hR hacc
            · dsimp only [stepStack] at hst
              injection hst with hs'; subst hs'
              exact step_sound_mDL_L0_succ_default d' Lt _ hL hR hacc
            · dsimp only [stepStack] at hst
              by_cases hev : (dr'' % 2 == 0) = true
              · rw [hev] at hst
                simp only [↓reduceIte] at hst
                injection hst with hs'; subst hs'
                have hdr_mod : dr'' % 2 = 0 := beq_iff_eq.mp hev
                set k := (dr'' + 2) / 2
                have hk1 : 1 ≤ k := by omega
                have hdrk : dr'' + 3 = 2 * k + 1 := by omega
                set tailL := match d' with | 0 => Lt | m + 1 => (.L0, m) :: Lt
                have htail_eq : push0L d' Lt = tailL := push0L_eq_tailL_of_wfL_L0 hL
                have htail_wf : wfL tailL := by rw [← htail_eq]; exact push0L_wf d' (wfL_tail hL)
                have hval : evalOneSidedValid guardSpec
                    ⟨.mAR, pushLWs (k + 1) tailL, Rt⟩ = true := by
                  rw [evalOneSidedValid_iff]
                  refine ⟨pushLWs_wf (k + 1) htail_wf, wfR_tail hR, ?_⟩
                  dsimp only [rKeyR] at hacc
                  dsimp only
                  rw [qTopL_pushLWs, ← htail_eq, qTopL_push0L]
                  rw [qTopL_cons, wL0, list_pow_succ, list_pow_succ,
                      listDfa_append, listDfa_append] at hacc
                  rcases listDfa_zeros_cap d' (qTopL Lt) with ⟨c0, hc0⟩
                  rw [hc0] at hacc ⊢
                  rcases listDfa_lw_pos_cap k
                    (listDfa (([0] : List (Fin 2)) ^ c0.val) (qTopL Lt)) with ⟨cw, hcw⟩
                  rw [hcw]
                  exact dfa_mDL_L0_succ_RW_even c0 cw (rKeyR Rt) (qTopL Lt) hacc
                have henc_in : encGuardedHalf specL ((.L0, d' + 1) :: Lt) =
                    ([0, 0] : List (Fin 2)) +> encGuardedHalf specL tailL := by
                  rw [← htail_eq, encL_cons, wL0, encL_push0L,
                      list_pow_succ, list_pow_succ, lbAppend_append]; rfl
                have h1 := reach_DL_00_to_AR (encGuardedHalf specL tailL)
                  (encGuardedHalf specR ((.RW, dr'' + 2) :: Rt))
                have hrw_merge : ([0, 1] : List (Fin 2)) +>
                    encGuardedHalf specR ((.RW, dr'' + 2) :: Rt) =
                    (([0, 1] : List (Fin 2)) ^ (2 * (k + 1))) +> encGuardedHalf specR Rt := by
                  rw [encR_cons, wRW, hdrk, ← lbAppend_append, ← list_pow_succ]
                  exact congrArg
                    (fun u => (([0, 1] : List (Fin 2)) ^ u) +> encGuardedHalf specR Rt) (by omega)
                rw [hrw_merge] at h1
                have h2 := reach_AR_RW_pairs (k + 1) (encGuardedHalf specL tailL)
                  (encGuardedHalf specR Rt)
                have h2d := reach_AR_RW_pairs_dir k (encGuardedHalf specL tailL)
                  (encGuardedHalf specR Rt)
                have hms : (evalStackCfg ⟨.mDL, (.L0, d' + 1) :: Lt, (.RW, dr'' + 2) :: Rt⟩)
                    [target_tm]⊢^{4 * k + 5}
                    evalStackCfg ⟨.mAR, pushLWs (k + 1) tailL, Rt⟩ := by
                  dsimp only [evalStackCfg]
                  rw [henc_in, encL_pushLWs]
                  exact ms_congr (ms_trans h1 h2) (by omega)
                have hdir : GSFinalStepDir target_tm
                    (evalStackCfg ⟨.mDL, (.L0, d' + 1) :: Lt, (.RW, dr'' + 2) :: Rt⟩)
                    (4 * k + 5) Dir.right := by
                  dsimp only [evalStackCfg]
                  rw [henc_in]
                  exact gsDir_congr (gsDir_trans (by omega) h1 h2d) (by omega)
                have hR_hu : HalfUpdate specR ([(.RW, dr'' + 2)] ++ Rt) ([] ++ Rt)
                    (4 * k + 2) 0 false :=
                  hu_caseA specR [(.RW, dr'' + 2)] [] Rt
                    (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; try omega) rfl
                have hjblu : UnifiedJBLU specL specR (modeIsRight .mDL) (modeIsRight .mAR)
                    (gsEffCushionLen specL (modePfxL .mDL) ((.L0, d' + 1) :: Lt))
                    (gsEffCushionLen specR (modePfxR .mDL) ((.RW, dr'' + 2) :: Rt))
                    (gsEffCushionLen specL (modePfxL .mAR) (pushLWs (k + 1) tailL))
                    (gsEffCushionLen specR (modePfxR .mAR) Rt)
                    ((.L0, d' + 1) :: Lt) (pushLWs (k + 1) tailL)
                    ((.RW, dr'' + 2) :: Rt) Rt (4 * k + 5) := by
                  cases d' with
                  | zero =>
                    have hL_hu : HalfUpdate specL ([(.L0, 1)] ++ Lt)
                        (pushLWs (k + 1) Lt) 2 (4 * k + 4) false := by
                      have h := hu_prepend specL [(.L0, 1)] Lt (pushLWs (k + 1) Lt)
                        (hu_pushLWs (k + 1) Lt)
                      have hlen : guardedStackBitLen specL [(.L0, 1)] + 0 = 2 := by
                        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
                      have hwr : 4 * (k + 1) = 4 * k + 4 := by omega
                      rwa [hlen, hwr] at h
                    exact jblu_flip_LR rfl rfl (by omega) hL_hu hR_hu
                      (by omega) (by omega) (Or.inl rfl)
                  | succ m =>
                    have hL_hu : HalfUpdate specL ((.L0, m + 2) :: Lt)
                        ([(.LW, k)] ++ (.L0, m) :: Lt) 2 (4 * k + 4) true :=
                      Or.inr ⟨[], [(.LW, k)], .L0, m + 2, m, Lt, rfl, rfl, by decide,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                        by simp [show m < m + 2 ∧ 2 ≤ m + 2 by omega]⟩
                    have hcons : guardedStackBitLen specL ((.L0, m + 2) :: Lt) +
                        guardedStackBitLen specR ((.RW, dr'' + 2) :: Rt) ≤
                        guardedStackBitLen specL ([(.LW, k)] ++ (.L0, m) :: Lt) +
                          guardedStackBitLen specR Rt := by
                      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, specR]; try omega
                    exact jblu_flip_LR rfl rfl (by omega) hL_hu hR_hu
                      (by omega) (by omega) (Or.inr hcons)
                exact pack_LR rfl hval (4 * k + 5) hjblu hdir hms
              · have hev_f : (dr'' % 2 == 0) = false := Bool.eq_false_iff.mpr hev
                rw [hev_f] at hst
                simp only [Bool.false_eq_true, ↓reduceIte] at hst
                injection hst with hs'; subst hs'
                exact step_sound_mDL_L0_succ_default d' Lt _ hL hR hacc

private theorem step_sound_mFL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    {s' : GuardedStackState StackMode TokL TokR}
    (hL : wfL L) (hR : wfR R) (hacc : accL .mFL (rKeyR R) (qTopL L) = true)
    (hst : stepStack ⟨.mFL, L, R⟩ = some s') :
    StepSoundPost ⟨.mFL, L, R⟩ s' := by
  have hrk13 : rKeyR R = 1 ∨ rKeyR R = 3 := dfa_mFL_rk13_only (rKeyR R) (qTopL L) hacc
  have hrk_ne0 : rKeyR R ≠ 0 := by rcases hrk13 with h | h <;> simp [h]
  cases L with
  | nil => cases hst
  | cons f Lt =>
    rcases f with ⟨t, d⟩
    cases t with
    | L0 | LW => cases hst
    | L1 =>
      cases d with
      | succ d' =>
        dsimp only [stepStack] at hst
        injection hst with hs'; subst hs'
        set tailL := match d' with | 0 => Lt | m + 1 => (.L1, m) :: Lt
        have htailL_wf : wfL tailL := by
          cases d' with
          | zero => exact wfL_tail hL
          | succ m =>
            cases Lt with
            | nil => exact ⟨rfl, rfl⟩
            | cons _ _ =>
              exact wfL_mk_cons (wfL_cons_head hL).1 (fun ⟨hc, _⟩ => by cases hc)
                (wfL_cons_head hL).2.2
        have hq_tail : qTopL tailL = listDfa (([1] : List (Fin 2)) ^ d') (qTopL Lt) := by
          cases d' with
          | zero => rfl
          | succ m => rw [qTopL_cons, specL]
        have hval : evalOneSidedValid guardSpec
            ⟨.mAR, push0L 1 tailL, push1R 1 R⟩ = true := by
          rw [evalOneSidedValid_iff]
          refine ⟨push0L_wf 1 htailL_wf, push1R_wf 1 hR, ?_⟩
          dsimp only
          rw [rKeyR_push1R_one]
          simp only [hrk_ne0, ↓reduceIte]
          rw [qTopL_push0L, list_pow_one, listDfa_cons, listDfa_nil, hq_tail]
          rw [qTopL_cons, specL] at hacc
          rcases listDfa_ones_cap d' (qTopL Lt) with ⟨c, hc⟩
          have hpow : listDfa (([1] : List (Fin 2)) ^ (d' + 2)) (qTopL Lt) =
              listDfa (([1] : List (Fin 2)) ^ (c.val + 2)) (qTopL Lt) := by
            rw [show d' + 2 = 2 + d' by omega, list_pow_add, listDfa_append, hc,
                ← listDfa_append, ← list_pow_add, show 2 + c.val = c.val + 2 by omega]
          rw [hpow] at hacc
          rw [hc]
          exact dfa_mFL_L1_succ (rKeyR R) c (qTopL Lt) hacc
        have hencL_in : encGuardedHalf specL ((.L1, d' + 1) :: Lt) =
            ([1, 1] : List (Fin 2)) +> encGuardedHalf specL tailL := by
          cases d' with
          | zero => rw [encL_cons, specL]; rfl
          | succ m =>
            rw [encL_cons, encL_cons]; dsimp only [specL, tailL]
            rw [list_pow_succ, list_pow_succ]; rfl
        have hraw := reach_FL_11 (encGuardedHalf specL tailL) (encGuardedHalf specR R)
        have hms : (evalStackCfg ⟨.mFL, (.L1, d' + 1) :: Lt, R⟩) [target_tm]⊢^{2}
            evalStackCfg ⟨.mAR, push0L 1 tailL, push1R 1 R⟩ := by
          dsimp only [evalStackCfg]
          rw [hencL_in, encL_push0L, list_pow_one, encR_push1R, list_pow_one]
          exact hraw.1
        have hdir : GSFinalStepDir target_tm
            (evalStackCfg ⟨.mFL, (.L1, d' + 1) :: Lt, R⟩) 2 Dir.right := by
          dsimp only [evalStackCfg]
          rw [hencL_in]
          exact hraw.2
        have hjblu : UnifiedJBLU specL specR (modeIsRight .mFL) (modeIsRight .mAR)
            (gsEffCushionLen specL (modePfxL .mFL) ((.L1, d' + 1) :: Lt))
            (gsEffCushionLen specR (modePfxR .mFL) R)
            (gsEffCushionLen specL (modePfxL .mAR) (push0L 1 tailL))
            (gsEffCushionLen specR (modePfxR .mAR) (push1R 1 R))
            ((.L1, d' + 1) :: Lt) (push0L 1 tailL) R (push1R 1 R) 2 := by
          rcases d' with _ | _ | _ | m
          · have hnot1 : ∀ d2 r2, Lt ≠ (.L1, d2) :: r2 := by
              intro d2 r2 hr; subst hr; exact (wfL_cons_head hL).1 rfl
            rcases hu_pfx_push0L_not_L1 [(.L1, 1)] Lt hnot1 with ⟨wrL, hwrL, hL_hu⟩
            exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
              (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
              (by omega) (Or.inl rfl)
          · have hL_hu : HalfUpdate specL ((.L1, 2) :: Lt)
                ([(.L0, 0)] ++ (.L1, 0) :: Lt) 2 1 true :=
              Or.inr ⟨[], [(.L0, 0)], .L1, 2, 0, Lt, rfl, rfl, by decide,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
            have hcons : guardedStackBitLen specL ((.L1, 2) :: Lt) + guardedStackBitLen specR R ≤
                guardedStackBitLen specL ([(.L0, 0)] ++ (.L1, 0) :: Lt) +
                  guardedStackBitLen specR (push1R 1 R) := by
              rw [bitLen_push1R]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
            exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
              (by omega) (by omega) (Or.inr hcons)
          · have hL_hu : HalfUpdate specL ((.L1, 3) :: Lt)
                ([(.L0, 0)] ++ (.L1, 1) :: Lt) 2 1 true :=
              Or.inr ⟨[], [(.L0, 0)], .L1, 3, 1, Lt, rfl, rfl, by decide,
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL], rfl⟩
            have hcons : guardedStackBitLen specL ((.L1, 3) :: Lt) + guardedStackBitLen specR R ≤
                guardedStackBitLen specL ([(.L0, 0)] ++ (.L1, 1) :: Lt) +
                  guardedStackBitLen specR (push1R 1 R) := by
              rw [bitLen_push1R]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
            exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
              (by omega) (by omega) (Or.inr hcons)
          · cases m with
            | zero =>
              have hL_hu : HalfUpdate specL ([(.L1, 4)] ++ Lt) (pushLWs 1 Lt) 5 4 false := by
                have h := hu_prepend specL [(.L1, 4)] Lt (pushLWs 1 Lt) (hu_pushLWs 1 Lt)
                simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
              exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
                (by omega) (by omega) (Or.inl rfl)
            | succ m2 =>
              have hL_hu : HalfUpdate specL ((.L1, m2 + 5) :: Lt)
                  ([(.LW, 0)] ++ (.L1, m2) :: Lt) 5 4 true :=
                Or.inr ⟨[], [(.LW, 0)], .L1, m2 + 5, m2, Lt, rfl, rfl, by decide,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; try omega,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                  by simp [show m2 < m2 + 5 ∧ 2 ≤ m2 + 5 by omega]⟩
              have hcons : guardedStackBitLen specL ((.L1, m2 + 5) :: Lt) +
                  guardedStackBitLen specR R ≤
                  guardedStackBitLen specL ([(.LW, 0)] ++ (.L1, m2) :: Lt) +
                    guardedStackBitLen specR (push1R 1 R) := by
                rw [bitLen_push1R]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
              exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 1 R)
                (by omega) (by omega) (Or.inr hcons)
        exact pack_LR rfl hval 2 hjblu hdir hms
      | zero =>
        cases Lt with
        | nil => cases hst
        | cons f2 Lt2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | L1 => cases hst
          | LW =>
            dsimp only [stepStack] at hst
            injection hst with hs'; subst hs'
            have hLt : wfL ((.LW, d2) :: Lt2) := wfL_tail hL
            set tailLW := match d2 with | 0 => Lt2 | m + 1 => (.LW, m) :: Lt2
            have htailLW_wf : wfL tailLW := by
              cases d2 with
              | zero => exact wfL_tail hLt
              | succ m =>
                cases Lt2 with
                | nil => exact ⟨rfl, rfl⟩
                | cons _ _ =>
                  exact wfL_mk_cons (wfL_cons_head hLt).1 (fun ⟨hc, _⟩ => by cases hc)
                    (wfL_cons_head hLt).2.2
            have hq_tail : qTopL tailLW =
                listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ d2) (qTopL Lt2) := by
              cases d2 with
              | zero => rfl
              | succ m => rw [qTopL_cons, specL]
            have hval : evalOneSidedValid guardSpec
                ⟨.mAR, push0L 1 (push1L 1 tailLW), push1R 3 R⟩ = true := by
              rw [evalOneSidedValid_iff]
              refine ⟨push0L_wf 1 (push1L_wf 1 htailLW_wf), push1R_wf 3 hR, ?_⟩
              dsimp only
              rw [rKeyR_push1R_ge2 1 R, qTopL_push0L, list_pow_one, qTopL_push1L,
                  list_pow_one, listDfa_cons, listDfa_nil, listDfa_cons, listDfa_nil, hq_tail]
              rw [qTopL_cons, qTopL_cons, specL, list_pow_one, listDfa_cons, listDfa_nil] at hacc
              rcases listDfa_lw_cap d2 (qTopL Lt2) with ⟨cw, hcw⟩
              have hpow : listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (d2 + 1)) (qTopL Lt2) =
                  listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1)) (qTopL Lt2) := by
                rw [list_pow_succ, listDfa_append, hcw, ← listDfa_append, ← list_pow_succ]
              rw [hpow] at hacc
              rw [hcw]
              exact dfa_mFL_L1_0_LW (rKeyR R) cw (qTopL Lt2) hacc
            have hencL_in : encGuardedHalf specL ((.L1, 0) :: (.LW, d2) :: Lt2) =
                ([1, 0, 1, 1] : List (Fin 2)) +>
                  ((1 : Fin 2) >> encGuardedHalf specL tailLW) := by
              cases d2 with
              | zero =>
                rw [encL_cons, encL_cons]; dsimp only [specL, tailLW]
                rw [list_pow_one, list_pow_one]; rfl
              | succ m =>
                rw [encL_cons, encL_cons, encL_cons]; dsimp only [specL, tailLW]
                rw [list_pow_one, list_pow_succ, lbAppend_append]; rfl
            have hraw := reach_FL_1011 ((1 : Fin 2) >> encGuardedHalf specL tailLW)
              (encGuardedHalf specR R)
            have hms : (evalStackCfg ⟨.mFL, (.L1, 0) :: (.LW, d2) :: Lt2, R⟩) [target_tm]⊢^{4}
                evalStackCfg ⟨.mAR, push0L 1 (push1L 1 tailLW), push1R 3 R⟩ := by
              dsimp only [evalStackCfg]
              rw [hencL_in, encL_push0L, list_pow_one, encL_push1L, list_pow_one, encR_push1R]
              exact hraw.1
            have hdir : GSFinalStepDir target_tm
                (evalStackCfg ⟨.mFL, (.L1, 0) :: (.LW, d2) :: Lt2, R⟩) 4 Dir.right := by
              dsimp only [evalStackCfg]
              rw [hencL_in]
              exact hraw.2
            have hjblu : UnifiedJBLU specL specR (modeIsRight .mFL) (modeIsRight .mAR)
                (gsEffCushionLen specL (modePfxL .mFL) ((.L1, 0) :: (.LW, d2) :: Lt2))
                (gsEffCushionLen specR (modePfxR .mFL) R)
                (gsEffCushionLen specL (modePfxL .mAR) (push0L 1 (push1L 1 tailLW)))
                (gsEffCushionLen specR (modePfxR .mAR) (push1R 3 R))
                ((.L1, 0) :: (.LW, d2) :: Lt2) (push0L 1 (push1L 1 tailLW)) R (push1R 3 R) 4 := by
              cases d2 with
              | succ m =>
                have hL_hu : HalfUpdate specL ([(.L1, 0)] ++ (.LW, m + 1) :: Lt2)
                    ([(.L0, 0), (.L1, 0)] ++ (.LW, m) :: Lt2) 5 2
                    (decide (m < m + 1 ∧ 2 ≤ m + 1)) :=
                  Or.inr ⟨[(.L1, 0)], [(.L0, 0), (.L1, 0)], .LW, m + 1, m, Lt2, rfl, rfl,
                    by decide,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega, rfl⟩
                have hcons : guardedStackBitLen specL ((.L1, 0) :: (.LW, m + 1) :: Lt2) +
                    guardedStackBitLen specR R ≤
                    guardedStackBitLen specL ([(.L0, 0), (.L1, 0)] ++ (.LW, m) :: Lt2) +
                      guardedStackBitLen specR (push1R 3 R) := by
                  rw [bitLen_push1R]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega
                exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 3 R)
                  (by omega) (by omega) (Or.inr hcons)
              | zero =>
                rcases hu_push0L_one (push1L 1 Lt2) with ⟨rd1, wr1, peel1, _, _, _⟩
                cases Lt2 with
                | nil =>
                  have hL_hu : HalfUpdate specL ([(.L1, 0), (.LW, 0)] ++ [])
                      ([(.L0, 0), (.L1, 0)] ++ []) 5 2 false :=
                    hu_caseA specL [(.L1, 0), (.LW, 0)] [(.L0, 0), (.L1, 0)] []
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                  exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 3 R)
                    (by omega) (by omega) (Or.inl rfl)
                | cons f3 r3 =>
                  rcases f3 with ⟨t3, d3⟩
                  cases t3 with
                  | L0 =>
                    have hL_hu : HalfUpdate specL ([(.L1, 0), (.LW, 0)] ++ (.L0, d3) :: r3)
                        ([(.L0, 0), (.L1, 0)] ++ (.L0, d3) :: r3) 5 2 false :=
                      hu_caseA specL [(.L1, 0), (.LW, 0)] [(.L0, 0), (.L1, 0)] ((.L0, d3) :: r3)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 3 R)
                      (by omega) (by omega) (Or.inl rfl)
                  | LW =>
                    have hL_hu : HalfUpdate specL ([(.L1, 0), (.LW, 0)] ++ (.LW, d3) :: r3)
                        ([(.L0, 0), (.L1, 0)] ++ (.LW, d3) :: r3) 5 2 false :=
                      hu_caseA specL [(.L1, 0), (.LW, 0)] [(.L0, 0), (.L1, 0)] ((.LW, d3) :: r3)
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 3 R)
                      (by omega) (by omega) (Or.inl rfl)
                  | L1 =>
                    rcases d3 with _ | _ | m3
                    · have hL_hu : HalfUpdate specL
                          ([(.L1, 0), (.LW, 0), (.L1, 0)] ++ r3)
                          ([(.L0, 0), (.L1, 1)] ++ r3) 6 3 false :=
                        hu_caseA specL [(.L1, 0), (.LW, 0), (.L1, 0)] [(.L0, 0), (.L1, 1)] r3
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                          (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                      exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 3 R)
                        (by omega) (by omega) (Or.inl rfl)
                    · have hL_hu : HalfUpdate specL
                          ([(.L1, 0), (.LW, 0), (.L1, 1)] ++ r3) (pushLWs 1 r3) 7 4 false := by
                        have h := hu_prepend specL [(.L1, 0), (.LW, 0), (.L1, 1)] r3
                          (pushLWs 1 r3) (hu_pushLWs 1 r3)
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
                      exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 3 R)
                        (by omega) (by omega) (Or.inl rfl)
                    · have hL_hu : HalfUpdate specL
                          ([(.L1, 0), (.LW, 0)] ++ (.L1, m3 + 2) :: r3)
                          ([(.LW, 0)] ++ (.L1, m3) :: r3) 7 4 true :=
                        Or.inr ⟨[(.L1, 0), (.LW, 0)], [(.LW, 0)], .L1, m3 + 2, m3, r3, rfl, rfl,
                          by decide,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega,
                          by simp [show m3 < m3 + 2 ∧ 2 ≤ m3 + 2 by omega]⟩
                      have hcons : guardedStackBitLen specL
                          ((.L1, 0) :: (.LW, 0) :: (.L1, m3 + 2) :: r3) +
                          guardedStackBitLen specR R ≤
                          guardedStackBitLen specL ([(.LW, 0)] ++ (.L1, m3) :: r3) +
                            guardedStackBitLen specR (push1R 3 R) := by
                        rw [bitLen_push1R]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]
                        omega
                      exact jblu_flip_LR rfl rfl (by omega) hL_hu (hu_push1R 3 R)
                        (by omega) (by omega) (Or.inr hcons)
            exact pack_LR rfl hval 4 hjblu hdir hms
          | L0 =>
            cases d2 with
            | succ _ => cases hst
            | zero =>
              cases Lt2 with
              | nil => cases hst
              | cons f3 Lt3 =>
                rcases f3 with ⟨t3, d3⟩
                cases t3 with
                | L0 | LW => cases hst
                | L1 =>
                  cases d3 with
                  | zero =>
                    dsimp only [stepStack] at hst
                    injection hst with hs'; subst hs'
                    have hL10_wf : wfL ((.L1, 0) :: Lt3) := wfL_tail (wfL_tail hL)
                    have hnot1 : ∀ d4 r4, Lt3 ≠ (.L1, d4) :: r4 := by
                      intro d4 r4 hr; subst hr; exact (wfL_cons_head hL10_wf).1 rfl
                    rcases qTopL_not_head_L1 hnot1 with ⟨q0, hq0⟩
                    have hval : evalOneSidedValid guardSpec
                        ⟨.mFL, (.L1, 0) :: Lt3, push1R 2 R⟩ = true := by
                      rw [evalOneSidedValid_iff]
                      refine ⟨hL10_wf, push1R_wf 2 hR, ?_⟩
                      dsimp only
                      rw [rKeyR_push1R_ge2 0 R, qTopL_cons, specL, list_pow_one,
                          listDfa_cons, listDfa_nil, hq0]
                      rw [qTopL_cons, qTopL_cons, qTopL_cons, specL,
                          list_pow_one, list_pow_one,
                          ← listDfa_append, ← listDfa_append, hq0] at hacc
                      exact dfa_mFL_101_0 (rKeyR R) q0 hacc
                    have hL_hu : HalfUpdate specL
                        ([(.L1, 0), (.L0, 0), (.L1, 0)] ++ Lt3)
                        ([(.L1, 0)] ++ Lt3) 3 1 false :=
                      hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 0)] [(.L1, 0)] Lt3
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                        (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL])
                    have hjblu := jblu_same_L (m := .mFL) (m' := .mFL) rfl rfl (n := 2)
                      (by omega) hL_hu (hu_push1R 2 R) (by omega) (by omega)
                      (by rw [bitLen_push1R]; omega)
                    have hms : (evalStackCfg ⟨.mFL, (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: Lt3, R⟩)
                        [target_tm]⊢^{2} evalStackCfg ⟨.mFL, (.L1, 0) :: Lt3, push1R 2 R⟩ := by
                      dsimp only [evalStackCfg]
                      rw [encL_cons, encL_cons, encL_cons, specL, list_pow_one, list_pow_one,
                          ← lbAppend_append, ← lbAppend_append, encR_push1R]
                      exact reach_FL_101 (encGuardedHalf specL Lt3) (encGuardedHalf specR R)
                    exact pack_LL rfl rfl hval 2 hjblu hms
                  | succ d3' =>
                    have hd3_zero : d3' = 0 := by
                      by_contra hc
                      exact (wfL_cons_head (wfL_tail hL)).2.1 ⟨rfl, rfl, by omega⟩
                    subst hd3_zero
                    dsimp only [stepStack] at hst
                    injection hst with hs'; subst hs'
                    have hL11_wf : wfL ((.L1, 1) :: Lt3) := wfL_tail (wfL_tail hL)
                    have hnot1 : ∀ d4 r4, Lt3 ≠ (.L1, d4) :: r4 := by
                      intro d4 r4 hr; subst hr; exact (wfL_cons_head hL11_wf).1 rfl
                    have hval : evalOneSidedValid guardSpec
                        ⟨.mAR, push0L 1 Lt3, push1R 3 R⟩ = true := by
                      rw [evalOneSidedValid_iff]
                      refine ⟨push0L_wf 1 (wfL_tail hL11_wf), push1R_wf 3 hR, ?_⟩
                      dsimp only
                      rw [rKeyR_push1R_ge2 1 R, qTopL_push0L, list_pow_one,
                          listDfa_cons, listDfa_nil]
                      rw [qTopL_cons, qTopL_cons, qTopL_cons, specL,
                          list_pow_one, ← listDfa_append, ← listDfa_append] at hacc
                      exact dfa_mFL_101_1 (rKeyR R) (qTopL Lt3) hacc
                    rcases hu_pfx_push0L_not_L1 [(.L1, 0), (.L0, 0), (.L1, 1)] Lt3 hnot1
                      with ⟨wrL, hwrL, hL_hu⟩
                    have hjblu := jblu_flip_LR (m := .mFL) (m' := .mAR) rfl rfl (n := 4)
                      (by omega) hL_hu (hu_push1R 3 R)
                      (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega)
                      (by omega) (Or.inl rfl)
                    have hencL_in : encGuardedHalf specL
                        ((.L1, 0) :: (.L0, 0) :: (.L1, 1) :: Lt3) =
                        ([1, 0, 1, 1] : List (Fin 2)) +> encGuardedHalf specL Lt3 := by
                      rw [encL_cons, encL_cons, encL_cons, specL]; rfl
                    have hraw := reach_FL_1011 (encGuardedHalf specL Lt3) (encGuardedHalf specR R)
                    have hms : (evalStackCfg ⟨.mFL, (.L1, 0) :: (.L0, 0) :: (.L1, 1) :: Lt3, R⟩)
                        [target_tm]⊢^{4} evalStackCfg ⟨.mAR, push0L 1 Lt3, push1R 3 R⟩ := by
                      dsimp only [evalStackCfg]
                      rw [hencL_in, encL_push0L, list_pow_one, encR_push1R]
                      exact hraw.1
                    have hdir : GSFinalStepDir target_tm
                        (evalStackCfg ⟨.mFL, (.L1, 0) :: (.L0, 0) :: (.L1, 1) :: Lt3, R⟩)
                        4 Dir.right := by
                      dsimp only [evalStackCfg]
                      rw [hencL_in]
                      exact hraw.2
                    exact pack_LR rfl hval 4 hjblu hdir hms

theorem one_sided_word_stack_step_sound :
    ∀ s s' : GuardedStackState StackMode TokL TokR,
      evalOneSidedValid guardSpec s = true →
      stepStack s = some s' →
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
  rintro ⟨m, L, R⟩ s' hv hst
  rcases (evalOneSidedValid_iff ⟨m, L, R⟩).mp hv with ⟨hL, hR, hacc⟩
  dsimp only at hL hR hacc
  cases m with
  | mAR => exact step_sound_mAR L R hL hR hacc hst
  | mBR => exact step_sound_mBR L R hL hR hacc hst
  | mCR => exact step_sound_mCR L R hL hR hacc hst
  | mDL => exact step_sound_mDL L R hL hR hacc hst
  | mFL => exact step_sound_mFL L R hL hR hacc hst

/-! ### 6. Blank-Tape Entry, Unbounded Depth/Sweep Witnesses, Orbit Certificates & Main Theorem -/

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 0)], []⟩

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ :=
  ⟨1, by omega, ms_step_left (step_to_HR rfl default default) (ms_zero _)⟩

private def mkAltR : ℕ → List (TokR × ℕ)
  | 0 => [(.R1, 0)]
  | n + 1 => (.R1, 0) :: (.RW, 0) :: mkAltR n

private theorem mkAltR_head (n : ℕ) : ∃ r, mkAltR n = (.R1, 0) :: r := by
  cases n <;> exact ⟨_, rfl⟩

private theorem mkAltR_wf : ∀ n : ℕ, wfR (mkAltR n)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    rcases mkAltR_head n with ⟨r, hr⟩
    have ih := mkAltR_wf n
    rw [hr] at ih
    dsimp only [mkAltR]
    rw [hr]
    exact wfR_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc)
      (wfR_mk_cons (by decide) (fun ⟨hc, _⟩ => by cases hc) ih)

private theorem mkAltR_len : ∀ n : ℕ, (mkAltR n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [mkAltR, List.length_cons, mkAltR_len n]; try omega

private theorem dfa_s_depth_acc : ∀ rk : Fin 4, accL .mAR rk (qTopL [(.LW, 0)]) = true := by
  decide

private def s_depth (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.LW, 0)], mkAltR D⟩

private theorem s_depth_ok (D : ℕ) :
    evalOneSidedValid guardSpec (s_depth D) = true ∧
    D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨?_, ?_⟩
  · rw [evalOneSidedValid_iff]
    exact ⟨⟨rfl, rfl⟩, mkAltR_wf D, dfa_s_depth_acc (rKeyR (mkAltR D))⟩
  · simp only [s_depth, List.length_singleton, mkAltR_len D]
    omega

private theorem dfa_s_sweep_acc : ∀ cw : Fin 2,
    accL .mDL 0 (listDfa (([0, 1, 1, 1] : List (Fin 2)) ^ (cw.val + 1)) 0) = true := by decide

private def s_sweep (D : ℕ) : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.LW, D)], []⟩

private theorem s_sweep_valid (D : ℕ) : evalOneSidedValid guardSpec (s_sweep D) = true := by
  rw [evalOneSidedValid_iff]
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  dsimp only [s_sweep, rKeyR]
  rw [qTopL_cons, specL, qTopL, flatL, listDfa_nil]
  rcases listDfa_lw_pos_cap D 0 with ⟨cw, hcw⟩
  rw [hcw]
  exact dfa_s_sweep_acc cw

private theorem valid_modes_aux :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mAR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBR => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mCR => exact ⟨2, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mDL => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mFL => exact ⟨5, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

-- Concrete kernel-verified blank-tape orbit checkpoints
private def orb_s1 : GuardedStackState StackMode TokL TokR := ⟨.mDL, [], []⟩
private def orb_s3 : GuardedStackState StackMode TokL TokR := ⟨.mCR, [(.L1, 2)], []⟩
private def orb_s4 : GuardedStackState StackMode TokL TokR := ⟨.mFL, [(.L1, 2)], [(.R1, 0)]⟩
private def orb_s5 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L0, 0), (.L1, 0)], [(.R1, 1)]⟩
private def orb_s21 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 5), (.L0, 0), (.L1, 0), (.L0, 1), (.L1, 1)], []⟩
private def orb_s65 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL, [(.L0, 1), (.LW, 0), (.L1, 2)], [(.RW, 4)]⟩
private def orb_s66 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.LW, 3), (.L1, 2)], []⟩
private def orb_s142 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR,
    [(.L1, 0), (.LW, 2), (.L0, 0), (.L1, 0), (.L0, 5), (.L1, 1),
     (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1)],
    [(.R1, 1), (.RW, 1)]⟩
private def orb_s267 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL,
    [(.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.LW, 0), (.L1, 4),
     (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1)],
    [(.RW, 2), (.R1, 2), (.RW, 0), (.R1, 1), (.RW, 2)]⟩
private def orb_s392 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR,
    [(.L1, 0), (.L0, 4), (.LW, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1)],
    [(.R1, 0), (.RW, 0), (.R1, 4), (.RW, 6), (.R1, 2), (.RW, 1)]⟩
private def orb_s515 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL,
    [(.LW, 3), (.L0, 0), (.L1, 0), (.L0, 3), (.L1, 1), (.L0, 0), (.L1, 0),
     (.L0, 0), (.L1, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1)],
    [(.RW, 0), (.R1, 1), (.RW, 5), (.R1, 0), (.RW, 1)]⟩
private def orb_s516 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDL,
    [(.L0, 0), (.L1, 0), (.L0, 3), (.L1, 1), (.L0, 0), (.L1, 0),
     (.L0, 0), (.L1, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1)],
    [(.R1, 1), (.RW, 0), (.R1, 1), (.RW, 0), (.R1, 1), (.RW, 0), (.R1, 1),
     (.RW, 1), (.R1, 1), (.RW, 5), (.R1, 0), (.RW, 1)]⟩

private theorem iter_515 : iterGuardedStack stepStack 515 s₀ = some orb_s515 := by
  have h1 : iterGuardedStack stepStack 142 s₀ = some orb_s142 := rfl
  have h2 : iterGuardedStack stepStack 125 orb_s142 = some orb_s267 := rfl
  have h3 : iterGuardedStack stepStack 125 orb_s267 = some orb_s392 := rfl
  have h4 : iterGuardedStack stepStack 123 orb_s392 = some orb_s515 := rfl
  rw [show (515 : ℕ) = 142 + (125 + (125 + 123)) by rfl,
      GuardedStack.iterGuardedStack_add, h1, Option.bind_some,
      GuardedStack.iterGuardedStack_add, h2, Option.bind_some,
      GuardedStack.iterGuardedStack_add, h3, Option.bind_some, h4]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm :=
  ⟨StackMode, TokL, TokR, 16, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .LW, .RW,
    by decide,
    by decide, by decide,
    (fun {a b} h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)),
    (fun {a b} h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)),
    ⟨[.mAR, .mBR, .mCR, .mDL, .mFL], by decide, by decide, by decide,
      (fun m => by cases m <;> simp)⟩,
    ⟨[.L0, .L1, .LW], [.R0, .R1, .RW], by decide, by decide, by decide, by decide,
      by decide, by decide, by decide,
      (fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide,
        by decide, (fun h => by cases h), (fun _ => by decide),
        (fun h => by first | exact absurd h (by decide) | exact ⟨0, by decide, 1, by decide, by decide⟩)⟩),
      (fun t => by cases t <;> refine ⟨by simp, by decide, by decide, by decide, by decide,
        by decide, (fun h => by cases h), (fun _ => by decide),
        (fun h => by first | exact absurd h (by decide) | exact ⟨0, by decide, 1, by decide, by decide⟩)⟩)⟩,
    valid_modes_aux,
    evalStackCfg_inj,
    (fun _ => Iff.rfl),
    (fun s hs => by
      rcases (evalOneSidedValid_iff s).mp hs with ⟨hL, hR, _⟩
      rcases valid_frames_L hL with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases valid_frames_R hR with ⟨g1, g2, g3, g4, g5, g6⟩
      exact ⟨h1, g1, h2, g2, h3, g3, h4, g4, h5, g5, h6, g6⟩),
    nowhere_dense_L,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      (fun s hs => coalesced_L ((evalOneSidedValid_iff s).mp hs).1)⟩,
    ⟨by decide, by decide, by decide, ⟨1, by decide, by decide⟩,
      (fun s hs => coalesced_R ((evalOneSidedValid_iff s).mp hs).2.1)⟩,
    ⟨4, (fun s _ => by cases hm : s.mode <;> simp [evalStackCfg, hm])⟩,
    one_sided_word_stack_step_sound,
    step_none_halts_aux,
    ⟨s_depth, s_depth_ok⟩,
    ⟨s_sweep, (fun D => by
      refine ⟨s_sweep_valid D, ⟨.mDL, [], push1101R (D + 1) []⟩, 4 * (D + 1), rfl, by omega, ?_,
        (fun h => by cases h), (fun _ h => by cases h), ?_,
        Or.inl ⟨[(.LW, D)], [], [], rfl, rfl,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega⟩⟩
      · dsimp only [s_sweep]
        exact jblu_same_L (m := .mDL) (m' := .mDL) rfl rfl (n := 4 * (D + 1)) (by omega)
          (hu_caseA specL [(.LW, D)] [] [] (rd := 4 * (D + 1)) (wr := 0)
            (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; try omega) rfl)
          (hu_push1101R (D + 1) []) (by omega) (by omega)
          (by rw [bitLen_push1101R]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons])
      · dsimp only [s_sweep, evalStackCfg]
        rw [encL_cons, wLW, encL_nil, encR_nil, encR_push1101R, encR_nil]
        exact reach_DL_LW D default default)⟩,
    ⟨s₀, rfl, by decide, init_reaches_one_sided_word_stack_system,
      ⟨21, 142, orb_s21, orb_s142, by decide, by decide, by decide,
        rfl, rfl, by decide, by decide, by decide⟩,
      ⟨21, 142, orb_s21, orb_s142, by decide, by decide, by decide,
        rfl, rfl, by decide, by decide, by decide⟩,
      ⟨515, orb_s515, orb_s516, by decide, iter_515, rfl,
        3, _, rfl, by decide, ⟨(.LW, 3), rfl⟩⟩,
      ⟨65, orb_s65, orb_s66, by decide, rfl, rfl,
        4, [], rfl, by decide, ⟨(.RW, 4), rfl⟩⟩,
      (fun m => by
        cases m
        · exact ⟨5, orb_s5, by decide, rfl, rfl⟩
        · exact ⟨0, s₀, by decide, rfl, rfl⟩
        · exact ⟨3, orb_s3, by decide, rfl, rfl⟩
        · exact ⟨1, orb_s1, by decide, rfl, rfl⟩
        · exact ⟨4, orb_s4, by decide, rfl, rfl⟩)⟩⟩

-- END GOAL STATEMENT


/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` admits a verified `HasOneSidedWordStackReduction`. -/
theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target :=
  target_eq_target_tm ▸ has_one_sided_word_stack_reduction_tm

end BusyBeaver.M_1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_HHH1LC
