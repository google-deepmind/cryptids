/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import Mathlib.Tactic.Ring

/-!
# Busy Beaver Machine `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS
-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

-- ============================================================================
-- Section 1: Pure Symbolic `GuardedListCounterSys` (NO TM / tape refs)
-- ============================================================================

inductive ListCounterMode
  | mCL
  | mAR
  deriving DecidableEq, Repr

inductive TokR
  | L1
  | L01
  | L001
  | L0001
  deriving DecidableEq, Repr

inductive TokL
  | R0
  | R1
  | R01
  | R001
  | R101
  deriving DecidableEq, Repr

structure CoreState where
  mode : ListCounterMode
  L : List (TokR × ℕ)
  R : List (TokL × ℕ)
  deriving DecidableEq, Repr

def specR : CounterRecordSpec (Fin 2) TokR where
  delim _ := []
  body
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L001 => [0, 0, 1]
    | .L0001 => [0, 0, 0, 1]
  sfx _ := []
  offset _ := 1
  stride _ := 1

def specL : CounterRecordSpec (Fin 2) TokL where
  delim _ := []
  body
    | .R0 => [0]
    | .R1 => [1]
    | .R01 => [0, 1]
    | .R001 => [0, 0, 1]
    | .R101 => [1, 0, 1]
  sfx _ := []
  offset _ := 1
  stride _ := 1

def validLDfa : Bool → List (TokR × ℕ) → Bool
  | _, [] => true
  | b, (t, d) :: rest =>
      (match rest with | [] => true | (t₂, _) :: _ => t != t₂) &&
      match t with
      | .L1 => validLDfa (if d % 2 == 0 then !b else b) rest
      | .L01 => validLDfa false rest
      | .L001 => validLDfa false rest
      | .L0001 => !b && validLDfa false rest

def validARL : List (TokR × ℕ) → Bool
  | [(.L1, 0)] => true
  | (.L1, 0) :: (.L01, d) :: rest => validLDfa false ((.L01, d) :: rest)
  | (.L1, 0) :: (.L001, d) :: rest => validLDfa false ((.L001, d) :: rest)
  | (.L01, d) :: rest => validLDfa false ((.L01, d) :: rest)
  | _ => false

def validR : List (TokL × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(_, _)] => true
  | (.R0, d) :: (.R1, d₂) :: rest => decide (2 ≤ d) && validR ((.R1, d₂) :: rest)
  | (.R0, d) :: (.R101, d₂) :: rest => decide (2 ≤ d) && validR ((.R101, d₂) :: rest)
  | (.R0, _) :: _ :: _ => false
  | (.R1, _) :: (.R01, _) :: _ => false
  | (t₁, _) :: (t₂, d₂) :: rest => (t₁ != t₂) && validR ((t₂, d₂) :: rest)

def coreValidState (s : CoreState) : Bool :=
  validR s.R &&
    match s.mode with
    | .mCL => validLDfa false s.L || validLDfa true s.L
    | .mAR => validARL s.L

def decHead {Tok : Type*} : List (Tok × ℕ) → List (Tok × ℕ)
  | [] => []
  | (_, 0) :: rest => rest
  | (t, d + 1) :: rest => (t, d) :: rest

def pushL (t : TokR) (cnt : ℕ) (L : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match cnt with
  | 0 => L
  | c + 1 =>
      match L with
      | (t', d) :: rest => if t' == t then (t, d + c + 1) :: rest else (t, c) :: (t', d) :: rest
      | [] => [(t, c)]

def push0L : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.L1, 0) :: rest => pushL .L01 1 rest
  | (.L1, d + 1) :: rest => (.L01, 0) :: (.L1, d) :: rest
  | (.L01, 0) :: rest => pushL .L001 1 rest
  | (.L01, d + 1) :: rest => (.L001, 0) :: (.L01, d) :: rest
  | (.L001, 0) :: rest => pushL .L0001 1 rest
  | (.L001, d + 1) :: rest => (.L0001, 0) :: (.L001, d) :: rest
  | (.L0001, d) :: rest => (.L0001, d) :: rest

def pushRRaw (t : TokL) (cnt : ℕ) (R : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match cnt with
  | 0 => R
  | c + 1 =>
      match R with
      | (t', d) :: rest => if t' == t then (t, d + c + 1) :: rest else (t, c) :: (t', d) :: rest
      | [] => [(t, c)]

def pushR1 (cnt : ℕ) (R : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match cnt with
  | 0 => R
  | c + 1 =>
      match R with
      | (.R01, 0) :: rest => pushRRaw .R1 c (pushRRaw .R101 1 rest)
      | (.R01, d + 1) :: rest => pushRRaw .R1 c ((.R101, 0) :: (.R01, d) :: rest)
      | _ => pushRRaw .R1 (c + 1) R

def pushR01 (cnt : ℕ) (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushRRaw .R01 cnt R
def pushR001 (cnt : ℕ) (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushRRaw .R001 cnt R
def pushR101 (cnt : ℕ) (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushRRaw .R101 cnt R

def push0kR (k : ℕ) (R : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match k, R with
  | 0, R => R
  | _, [] => []
  | k, (.R0, d) :: rest => (.R0, d + k) :: rest
  | 1, (.R1, 0) :: rest => pushR01 1 rest
  | 1, (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest
  | 2, (.R1, 0) :: rest => pushR001 1 rest
  | 2, (.R1, d + 1) :: rest => (.R001, 0) :: (.R1, d) :: rest
  | k + 3, (.R1, d) :: rest => (.R0, k + 2) :: (.R1, d) :: rest
  | 1, (.R101, 0) :: rest => pushR01 2 rest
  | 1, (.R101, d + 1) :: rest => (.R01, 1) :: (.R101, d) :: rest
  | 2, (.R101, 0) :: rest => pushR001 1 (pushR01 1 rest)
  | 2, (.R101, d + 1) :: rest => (.R001, 0) :: (.R01, 0) :: (.R101, d) :: rest
  | k + 3, (.R101, d) :: rest => (.R0, k + 2) :: (.R101, d) :: rest
  | 1, (.R01, 0) :: rest => pushR001 1 rest
  | 1, (.R01, d + 1) :: rest => (.R001, 0) :: (.R01, d) :: rest
  | k + 2, (.R01, 0) :: rest => (.R0, k + 2) :: pushR1 1 rest
  | k + 2, (.R01, d + 1) :: rest => (.R0, k + 2) :: pushR1 1 ((.R01, d) :: rest)
  | k + 1, (.R001, 0) :: rest => (.R0, k + 2) :: pushR1 1 rest
  | k + 1, (.R001, d + 1) :: rest => (.R0, k + 2) :: (.R1, 0) :: (.R001, d) :: rest

def coreStepMacro (s : CoreState) :
    Option (CoreState) :=
  match s.mode with
  | .mCL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L01, 0), (.L1, 0)], s.R⟩
      | (.L1, d) :: rest => some ⟨.mCL, rest, push0kR (d + 1) s.R⟩
      | (.L001, d) :: rest => some ⟨.mCL, rest, pushR001 (d + 1) s.R⟩
      | (.L0001, 0) :: rest => some ⟨.mAR, pushL .L01 1 (pushL .L1 2 rest), s.R⟩
      | (.L0001, d + 1) :: rest => some ⟨.mAR, (.L01, 0) :: (.L1, 1) :: (.L0001, d) :: rest, s.R⟩
      | (.L01, d) :: rest =>
          if (d + 1) % 2 == 0 then
            let q := (d + 1) / 2
            some ⟨.mCL, rest, pushR01 (2 * q) s.R⟩
          else
            let q := d / 2
            let rMid := pushR01 (2 * q) s.R
            match rest with
            | [] => some ⟨.mCL, [], pushR101 1 rMid⟩
            | (.L1, d₂) :: rest₂ =>
                let tail₂ := match d₂ with | 0 => rest₂ | d₂' + 1 => (.L1, d₂') :: rest₂
                some ⟨.mAR, pushL .L01 1 (push0L tail₂), rMid⟩
            | (.L001, d₂) :: rest₂ =>
                some ⟨.mCL, pushL .L01 1 rest₂, pushR101 (d₂ + 1) rMid⟩
            | (.L0001, 0) :: rest₂ =>
                some ⟨.mCL, rest₂, pushR001 1 (pushR101 1 rMid)⟩
            | (.L0001, d₂ + 1) :: rest₂ =>
                let tail₂ := match d₂ with | 0 => rest₂ | d₂' + 1 => (.L0001, d₂') :: rest₂
                some ⟨.mAR, pushL .L01 1 (pushL .L1 2 tail₂), pushR001 1 (pushR101 1 rMid)⟩
            | (.L01, _) :: _ => none
  | .mAR =>
      match s.R with
      | [] => some ⟨.mCL, s.L, [(.R01, 0)]⟩
      | (.R01, d) :: rest => some ⟨.mAR, pushL .L01 (d + 1) s.L, rest⟩
      | (.R001, d) :: rest =>
          let tail := match d with | 0 => rest | d' + 1 => (.R001, d') :: rest
          some ⟨.mCL, s.L, pushR01 1 (pushR1 1 tail)⟩
      | (.R0, d) :: rest => some ⟨.mCL, s.L, pushR01 1 (push0kR (d - 1) rest)⟩
      | (.R101, d + 1) :: rest =>
          let L₁ := pushL .L1 1 (push0L s.L)
          let L₂ := push0L L₁
          let tail := match d with | 0 => rest | d' + 1 => (.R101, d') :: rest
          some ⟨.mCL, L₂, pushR001 1 tail⟩
      | (.R101, 0) :: rest =>
          let L₁ := pushL .L1 1 (push0L s.L)
          match rest with
          | [] => some ⟨.mAR, L₁, [(.R1, 0)]⟩
          | (.R01, d₂) :: rest₂ =>
              some ⟨.mAR, pushL .L1 1 (pushL .L01 (d₂ + 1) (push0L s.L)), pushR1 1 rest₂⟩
          | (.R1, 0) :: r₃ =>
              let L₂ := push0L L₁
              match r₃ with
              | [] => some ⟨.mCL, L₂, []⟩
              | (.R01, 0) :: r₄ => some ⟨.mCL, L₂, pushR001 1 r₄⟩
              | (.R01, d₃ + 1) :: r₄ => some ⟨.mCL, L₂, (.R001, 0) :: (.R01, d₃) :: r₄⟩
              | (.R001, 0) :: r₄ => some ⟨.mCL, L₂, push0kR 3 (pushR1 1 r₄)⟩
              | (.R001, d₃ + 1) :: r₄ => some ⟨.mCL, L₂, (.R0, 2) :: (.R1, 0) :: (.R001, d₃) :: r₄⟩
              | (.R0, d₃) :: r₄ => some ⟨.mCL, L₂, (.R0, d₃ + 1) :: r₄⟩
              | (.R101, _) :: _ => none
              | (.R1, _) :: _ => none
          | (.R1, _ + 1) :: _ => none
          | (.R001, d₂) :: rest₂ => some ⟨.mAR, L₁, (.R1, 0) :: (.R001, d₂) :: rest₂⟩
          | (.R0, d₂) :: rest₂ => some ⟨.mAR, L₁, (.R1, 0) :: (.R0, d₂) :: rest₂⟩
          | (.R101, _) :: _ => none
      | (.R1, d + 2) :: _ => none
      | (.R1, 1) :: rest =>
          match rest with
          | [] => some ⟨.mCL, push0L s.L, []⟩
          | (.R001, 0) :: r₃ => some ⟨.mCL, push0L s.L, push0kR 3 (pushR1 1 r₃)⟩
          | (.R001, d₂ + 1) :: r₃ => some ⟨.mCL, push0L s.L, (.R0, 2) :: (.R1, 0) :: (.R001, d₂) :: r₃⟩
          | (.R0, d₂) :: r₃ => some ⟨.mCL, push0L s.L, (.R0, d₂ + 1) :: r₃⟩
          | (.R101, _) :: _ => none
          | _ => none
      | (.R1, 0) :: rest =>
          match rest with
          | [] => some ⟨.mAR, pushL .L1 1 (push0L s.L), []⟩
          | (.R101, d₂) :: r₃ =>
              let tail := match d₂ with | 0 => r₃ | d₂' + 1 => (.R101, d₂') :: r₃
              some ⟨.mCL, push0L s.L, pushR001 1 tail⟩
          | (.R001, 0) :: r₃ => some ⟨.mAR, pushL .L1 1 (push0L s.L), pushR01 1 r₃⟩
          | (.R001, d₂ + 1) :: r₃ =>
              let Lp := pushL .L01 1 (pushL .L1 1 (push0L s.L))
              let tail := match d₂ with | 0 => r₃ | d₂' + 1 => (.R001, d₂') :: r₃
              some ⟨.mCL, Lp, pushR01 1 (pushR1 1 tail)⟩
          | (.R0, d₂) :: r₃ =>
              let Lp := pushL .L1 1 (push0L s.L)
              let inner := match d₂ - 2 with | 0 => r₃ | rem => push0kR rem r₃
              some ⟨.mCL, Lp, pushR01 1 inner⟩
          | _ => none

def coreStartState : CoreState :=
  ⟨.mAR, [(.L1, 0)], [(.R01, 0)]⟩

def toCore (s : GLCState ListCounterMode TokL TokR) : CoreState :=
  ⟨s.mode, s.R, s.L⟩

def fromCore (c : CoreState) : GLCState ListCounterMode TokL TokR :=
  ⟨c.mode, c.R, c.L⟩

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  coreValidState (toCore s)

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  (coreStepMacro (toCore s)).map fromCore

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [(.R01, 0)], [(.L1, 0)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

-- ============================================================================
-- Section 2: Orientation, Modes, Tape & List-Power Utilities
-- ============================================================================

def cfgR (l : ListBlank (Fin 2)) (q : Fin 6) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  r <{{q}} l

def cfgL (l : ListBlank (Fin 2)) (q : Fin 6) (r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  r {{q}}> l

def CoreStrictProgress
    (M : Machine (Fin 2) (Fin 6))
    (sA : CounterRecordSpec (Fin 2) TokR) (sB : CounterRecordSpec (Fin 2) TokL)
    (evalCfg : CoreState → Cfg (Fin 2) (Fin 6))
    (mIsRight : ListCounterMode → Bool)
    (mPfxA mPfxB : ListCounterMode → List (Fin 2))
    (s s' : CoreState) (k : ℕ) : Prop :=
  let cA := glcEffCushionLen (mPfxA s.mode) s.L
  let cB := glcEffCushionLen (mPfxB s.mode) s.R
  let cA' := glcEffCushionLen (mPfxA s'.mode) s'.L
  let cB' := glcEffCushionLen (mPfxB s'.mode) s'.R
  CounterUnifiedJBLU sA sB (mIsRight s.mode) (mIsRight s'.mode)
    cA cB cA' cB' s.L s'.L s.R s'.R k ∧
  (mIsRight s.mode = true → mIsRight s'.mode = false →
    GLCFinalStepDir M (evalCfg s) k Dir.right) ∧
  (mIsRight s.mode = false → mIsRight s'.mode = true →
    GLCFinalStepDir M (evalCfg s) k Dir.left)

def coreModeIsRight : ListCounterMode → Bool
  | .mCL => false
  | .mAR => true

def coreModePfxL : ListCounterMode → List (Fin 2)
  | _ => []

def coreModePfxR : ListCounterMode → List (Fin 2)
  | _ => []

def coreEvalCfg (s : CoreState) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mCL => cfgL ((encCounterHalf specR s.L)) 0 ((encCounterHalf specL s.R))
  | .mAR => cfgR ((encCounterHalf specR s.L)) 3 ((encCounterHalf specL s.R))



theorem eval_mCL (L : List (TokR × ℕ)) (R : List (TokL × ℕ)) :
    coreEvalCfg ⟨.mCL, L, R⟩ = cfgL ((encCounterHalf specR L)) 0 ((encCounterHalf specL R)) := rfl

theorem eval_mAR (L : List (TokR × ℕ)) (R : List (TokL × ℕ)) :
    coreEvalCfg ⟨.mAR, L, R⟩ = cfgR ((encCounterHalf specR L)) 3 ((encCounterHalf specL R)) := rfl

theorem list_pow_zero {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl
theorem list_pow_one {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := List.append_nil l
theorem list_pow_succ_left {α : Type*} (l : List α) (n : ℕ) : l ^ (n + 1) = l ++ (l ^ n) := rfl

theorem list_pow_add {α : Type*} (l : List α) (m n : ℕ) :
    l ^ (m + n) = (l ^ m) ++ (l ^ n) := by
  induction m with
  | zero => change l ^ (0 + n) = [] ++ (l ^ n); simp
  | succ m ih => rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

theorem list_pow_len {α : Type*} (l : List α) (n : ℕ) : (l ^ n).length = n * l.length := by
  induction n with
  | zero => simp [list_pow_zero]
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih]; ring

theorem append_assoc_lb (a b : List (Fin 2)) (s : ListBlank (Fin 2)) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i; cases i <;> rfl

theorem default_head_lb : (default : ListBlank (Fin 2)).head = 0 := rfl
theorem default_tail_lb : (default : ListBlank (Fin 2)).tail = default := rfl
theorem nth_default_lb (n : ℕ) : (default : ListBlank (Fin 2)).nth n = 0 := rfl
theorem nth_cons_zero_lb (a : Fin 2) (s : ListBlank (Fin 2)) : (a >> s).nth 0 = a := by
  simp [ListBlank.nth_zero, ListBlank.head_cons]
theorem nth_cons_succ_lb (a : Fin 2) (s : ListBlank (Fin 2)) (n : ℕ) :
    (a >> s).nth (n + 1) = s.nth n := by
  simp [ListBlank.nth_succ, ListBlank.tail_cons]

theorem cons_inj_lb {a b : Fin 2} {x y : ListBlank (Fin 2)}
    (h : a >> x = b >> y) : a = b ∧ x = y := by
  constructor
  · have := congrArg ListBlank.head h; simpa [ListBlank.head_cons] using this
  · have := congrArg ListBlank.tail h; simpa [ListBlank.tail_cons] using this

theorem pow0_succ (n : ℕ) (s : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (n + 1)) +> s = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> s) := by
  rw [list_pow_succ_left, append_assoc_lb]; rfl

theorem pow1_succ (n : ℕ) (s : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (n + 1)) +> s = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> s) := by
  rw [list_pow_succ_left, append_assoc_lb]; rfl

theorem pow0_default (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow0_succ, ih, zero_cons_default_lb]

theorem list_pow_01_succ (n : ℕ) (s : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ (n + 1)) +> s =
      (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ n) +> s) := by
  rw [list_pow_succ_left, append_assoc_lb]; rfl

theorem list_pow_001_succ (n : ℕ) (s : ListBlank (Fin 2)) :
    (([0, 0, 1] : List (Fin 2)) ^ (n + 1)) +> s =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ n) +> s) := by
  rw [list_pow_succ_left, append_assoc_lb]; rfl

theorem list_pow_0001_succ (n : ℕ) (s : ListBlank (Fin 2)) :
    (([0, 0, 0, 1] : List (Fin 2)) ^ (n + 1)) +> s =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ n) +> s) := by
  rw [list_pow_succ_left, append_assoc_lb]; rfl

theorem list_pow_101_succ (n : ℕ) (s : ListBlank (Fin 2)) :
    (([1, 0, 1] : List (Fin 2)) ^ (n + 1)) +> s =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([1, 0, 1] : List (Fin 2)) ^ n) +> s) := by
  rw [list_pow_succ_left, append_assoc_lb]; rfl

-- Record eval & bitlen helpers
theorem specL_stride (t : TokR) : specR.stride t = 1 := by cases t <;> rfl
theorem specR_stride (t : TokL) : specL.stride t = 1 := by cases t <;> rfl
theorem bodyLenL_L1 : (specR.body .L1).length = 1 := rfl
theorem bodyLenL_L01 : (specR.body .L01).length = 2 := rfl
theorem bodyLenL_L001 : (specR.body .L001).length = 3 := rfl
theorem bodyLenL_L0001 : (specR.body .L0001).length = 4 := rfl
theorem bodyLenR_R0 : (specL.body .R0).length = 1 := rfl
theorem bodyLenR_R1 : (specL.body .R1).length = 1 := rfl
theorem bodyLenR_R01 : (specL.body .R01).length = 2 := rfl
theorem bodyLenR_R001 : (specL.body .R001).length = 3 := rfl
theorem bodyLenR_R101 : (specL.body .R101).length = 3 := rfl
theorem specL_body_L1 : specR.body .L1 = [1] := rfl
theorem specL_body_L01 : specR.body .L01 = [0, 1] := rfl
theorem specL_body_L001 : specR.body .L001 = [0, 0, 1] := rfl
theorem specL_body_L0001 : specR.body .L0001 = [0, 0, 0, 1] := rfl
theorem specR_body_R0 : specL.body .R0 = [0] := rfl
theorem specR_body_R1 : specL.body .R1 = [1] := rfl
theorem specR_body_R01 : specL.body .R01 = [0, 1] := rfl
theorem specR_body_R001 : specL.body .R001 = [0, 0, 1] := rfl
theorem specR_body_R101 : specL.body .R101 = [1, 0, 1] := rfl

theorem evalRecL_L1 (d : ℕ) : evalCounterRecord specR (.L1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
theorem evalRecL_L01 (d : ℕ) : evalCounterRecord specR (.L01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
theorem evalRecL_L001 (d : ℕ) : evalCounterRecord specR (.L001, d) = ([0, 0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
theorem evalRecL_L0001 (d : ℕ) : evalCounterRecord specR (.L0001, d) = ([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]

theorem evalRecR_R0 (d : ℕ) : evalCounterRecord specL (.R0, d) = ([0] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
theorem evalRecR_R1 (d : ℕ) : evalCounterRecord specL (.R1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
theorem evalRecR_R01 (d : ℕ) : evalCounterRecord specL (.R01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
theorem evalRecR_R001 (d : ℕ) : evalCounterRecord specL (.R001, d) = ([0, 0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
theorem evalRecR_R101 (d : ℕ) : evalCounterRecord specL (.R101, d) = ([1, 0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

theorem recLenL_L1 (d : ℕ) : recordBitLen specR (.L1, d) = d + 1 := by
  simp [recordBitLen, evalRecL_L1, list_pow_len]
theorem recLenL_L01 (d : ℕ) : recordBitLen specR (.L01, d) = 2 * (d + 1) := by
  simp [recordBitLen, evalRecL_L01, list_pow_len]; ring
theorem recLenL_L001 (d : ℕ) : recordBitLen specR (.L001, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecL_L001, list_pow_len]; ring
theorem recLenL_L0001 (d : ℕ) : recordBitLen specR (.L0001, d) = 4 * (d + 1) := by
  simp [recordBitLen, evalRecL_L0001, list_pow_len]; ring

theorem recLenR_R0 (d : ℕ) : recordBitLen specL (.R0, d) = d + 1 := by
  simp [recordBitLen, evalRecR_R0, list_pow_len]
theorem recLenR_R1 (d : ℕ) : recordBitLen specL (.R1, d) = d + 1 := by
  simp [recordBitLen, evalRecR_R1, list_pow_len]
theorem recLenR_R01 (d : ℕ) : recordBitLen specL (.R01, d) = 2 * (d + 1) := by
  simp [recordBitLen, evalRecR_R01, list_pow_len]; ring
theorem recLenR_R001 (d : ℕ) : recordBitLen specL (.R001, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecR_R001, list_pow_len]; ring
theorem recLenR_R101 (d : ℕ) : recordBitLen specL (.R101, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecR_R101, list_pow_len]; ring

theorem encL_nil : encCounterHalf specR [] = default := rfl
theorem encR_nil : encCounterHalf specL [] = default := rfl

theorem encL_cons (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((t, d) :: rest) =
      evalCounterRecord specR (t, d) +> encCounterHalf specR rest := rfl

theorem encR_cons (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((t, d) :: rest) =
      evalCounterRecord specL (t, d) +> encCounterHalf specL rest := rfl

theorem encL_L1 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.L1, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalRecL_L1]
theorem encL_L01 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.L01, d) :: rest) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalRecL_L01]
theorem encL_L001 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.L001, d) :: rest) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalRecL_L001]
theorem encL_L0001 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.L0001, d) :: rest) = (([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalRecL_L0001]

theorem encR_R0 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.R0, d) :: rest) = (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalRecR_R0]
theorem encR_R1 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.R1, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalRecR_R1]
theorem encR_R01 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.R01, d) :: rest) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalRecR_R01]
theorem encR_R001 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.R001, d) :: rest) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalRecR_R001]
theorem encR_R101 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.R101, d) :: rest) = (([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalRecR_R101]

-- ============================================================================
-- Section 3: Canonicality (`MergedCounterSide`, `AnchoredCounterSide`),
--            `NoFactor [0, 0, 0, 0, 1]`, and Injectivity (`coreEvalCfg_inj`)
-- ============================================================================

theorem validARL_imp_validLDfa : ∀ {L : List (TokR × ℕ)}, validARL L = true →
    validLDfa false L = true
  | [(.L1, 0)], _ => rfl
  | (.L1, 0) :: (.L01, d) :: rest, h => by
      simpa [validARL, validLDfa] using h
  | (.L1, 0) :: (.L001, d) :: rest, h => by
      simpa [validARL, validLDfa] using h
  | (.L01, d) :: rest, h => by
      simpa [validARL] using h
  | [], h => by simp [validARL] at h
  | (.L1, _ + 1) :: _, h => by simp [validARL] at h
  | (.L1, 0) :: (.L1, _) :: _, h => by simp [validARL] at h
  | (.L1, 0) :: (.L0001, _) :: _, h => by simp [validARL] at h
  | (.L001, _) :: _, h => by simp [validARL] at h
  | (.L0001, _) :: _, h => by simp [validARL] at h

theorem validARL_ne_nil {L : List (TokR × ℕ)} (h : validARL L = true) : L ≠ [] := by
  intro he; rw [he] at h; simp [validARL] at h

theorem noAdjSameL_of_validLDfa : ∀ {b : Bool} {L : List (TokR × ℕ)},
    validLDfa b L = true →
    MergedCounterSide specR L ∧ AnchoredCounterSide specR L
  | _, [], _ => ⟨trivial, trivial⟩
  | _, [(t, d)], _ => by
      refine ⟨by cases t <;> simp [MergedCounterSide, specR], ?_⟩
      cases t with
      | L1 => simp only [AnchoredCounterSide, evalRecL_L1]; exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
      | L01 => simp only [AnchoredCounterSide, evalRecL_L01]; exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
      | L001 => simp only [AnchoredCounterSide, evalRecL_L001]; exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
      | L0001 => simp only [AnchoredCounterSide, evalRecL_L0001]; exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩
  | b, (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      simp only [validLDfa, Bool.and_eq_true, bne_iff_ne] at h
      have hne : t₁ ≠ t₂ := h.1
      have hsub : MergedCounterSide specR ((t₂, d₂) :: rest) ∧ AnchoredCounterSide specR ((t₂, d₂) :: rest) := by
        cases t₁ with
        | L1 => exact noAdjSameL_of_validLDfa h.2
        | L01 => exact noAdjSameL_of_validLDfa h.2
        | L001 => exact noAdjSameL_of_validLDfa h.2
        | L0001 => exact noAdjSameL_of_validLDfa (Bool.and_eq_true _ _ |>.mp h.2).2
      refine ⟨⟨by cases t₁ <;> simp [specR], by cases t₁ <;> simp [specR],
        by cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | simp [specR],
        ?_, hsub.1⟩, hsub.2⟩
      cases rest with
      | nil => trivial
      | cons r _ => cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | simp [specR]

theorem validR_tail {r : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validR (r :: rest) = true) : validR rest = true := by
  cases rest with
  | nil => rfl
  | cons r₂ rs =>
      rcases r with ⟨t₁, d₁⟩; rcases r₂ with ⟨t₂, d₂⟩
      cases t₁ <;> cases t₂ <;> simp [validR] at h ⊢ <;> first | exact h | exact h.2

theorem validR_merged_anchored : ∀ {R : List (TokL × ℕ)}, validR R = true →
    MergedCounterSide specL R ∧ AnchoredCounterSide specL R
  | [], _ => ⟨trivial, trivial⟩
  | [(t, d)], h => by
      cases t with
      | R0 => simp [validR] at h
      | R1 => exact ⟨by simp [MergedCounterSide, specL], by simp only [AnchoredCounterSide, evalRecR_R1]; exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩⟩
      | R01 => exact ⟨by simp [MergedCounterSide, specL], by simp only [AnchoredCounterSide, evalRecR_R01]; exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩⟩
      | R001 => exact ⟨by simp [MergedCounterSide, specL], by simp only [AnchoredCounterSide, evalRecR_R001]; exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩⟩
      | R101 => exact ⟨by simp [MergedCounterSide, specL], by simp only [AnchoredCounterSide, evalRecR_R101]; exact ⟨1, by rw [list_pow_succ_left]; simp, by decide⟩⟩
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      have hne : t₁ ≠ t₂ := by
        cases t₁ <;> cases t₂ <;> simp [validR] at h ⊢
      have hs := validR_merged_anchored (validR_tail h)
      refine ⟨⟨by cases t₁ <;> simp [specL], by cases t₁ <;> simp [specL],
        by cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | simp [specL],
        ?_, hs.1⟩, hs.2⟩
      cases rest with
      | nil => trivial
      | cons r _ => cases t₁ <;> cases t₂ <;> first | exact absurd rfl hne | simp [specL]

-- `NoFactor [0, 0, 0, 0, 1]` holds UNCONDITIONALLY for ALL `L : List (TokR × ℕ)`!
theorem no00001_default (n : ℕ) :
    ¬((default : ListBlank (Fin 2)).nth n = 0 ∧
      (default : ListBlank (Fin 2)).nth (n + 1) = 0 ∧
      (default : ListBlank (Fin 2)).nth (n + 2) = 0 ∧
      (default : ListBlank (Fin 2)).nth (n + 3) = 0 ∧
      (default : ListBlank (Fin 2)).nth (n + 4) = 1) := by
  intro ⟨_, _, _, _, h4⟩
  have : (default : ListBlank (Fin 2)).nth (n + 4) = 0 := rfl
  rw [this] at h4; cases h4

theorem no00001_cons_1 {s : ListBlank (Fin 2)}
    (hs : ∀ n, ¬(s.nth n = 0 ∧ s.nth (n + 1) = 0 ∧ s.nth (n + 2) = 0 ∧ s.nth (n + 3) = 0 ∧ s.nth (n + 4) = 1)) :
    ∀ n, ¬(((1 : Fin 2) >> s).nth n = 0 ∧ ((1 : Fin 2) >> s).nth (n + 1) = 0 ∧
      ((1 : Fin 2) >> s).nth (n + 2) = 0 ∧ ((1 : Fin 2) >> s).nth (n + 3) = 0 ∧
      ((1 : Fin 2) >> s).nth (n + 4) = 1) := by
  intro n ⟨h0, h1, h2, h3, h4⟩
  cases n with
  | zero => simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
  | succ m =>
      simp only [nth_cons_succ_lb] at h0 h1 h2 h3 h4
      exact hs m ⟨h0, h1, h2, h3, h4⟩

theorem no00001_cons_01 {s : ListBlank (Fin 2)}
    (hs : ∀ n, ¬(s.nth n = 0 ∧ s.nth (n + 1) = 0 ∧ s.nth (n + 2) = 0 ∧ s.nth (n + 3) = 0 ∧ s.nth (n + 4) = 1)) :
    ∀ n, ¬(((0 : Fin 2) >> (1 : Fin 2) >> s).nth n = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 1) = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 2) = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 3) = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 4) = 1) := by
  intro n ⟨h0, h1, h2, h3, h4⟩
  rcases n with _ | _ | m
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
  · simp only [nth_cons_succ_lb] at h0 h1 h2 h3 h4; exact hs m ⟨h0, h1, h2, h3, h4⟩

theorem no00001_cons_001 {s : ListBlank (Fin 2)}
    (hs : ∀ n, ¬(s.nth n = 0 ∧ s.nth (n + 1) = 0 ∧ s.nth (n + 2) = 0 ∧ s.nth (n + 3) = 0 ∧ s.nth (n + 4) = 1)) :
    ∀ n, ¬(((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth n = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 1) = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 2) = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 3) = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 4) = 1) := by
  intro n ⟨h0, h1, h2, h3, h4⟩
  rcases n with _ | _ | _ | m
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
  · simp only [nth_cons_succ_lb] at h0 h1 h2 h3 h4; exact hs m ⟨h0, h1, h2, h3, h4⟩

theorem no00001_cons_0001 {s : ListBlank (Fin 2)}
    (hs : ∀ n, ¬(s.nth n = 0 ∧ s.nth (n + 1) = 0 ∧ s.nth (n + 2) = 0 ∧ s.nth (n + 3) = 0 ∧ s.nth (n + 4) = 1)) :
    ∀ n, ¬(((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth n = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 1) = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 2) = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 3) = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> s).nth (n + 4) = 1) := by
  intro n ⟨h0, h1, h2, h3, h4⟩
  rcases n with _ | _ | _ | _ | m
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h3
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
  · simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
  · simp only [nth_cons_succ_lb] at h0 h1 h2 h3 h4; exact hs m ⟨h0, h1, h2, h3, h4⟩

theorem no00001_encL : ∀ (L : List (TokR × ℕ)) (n : ℕ),
    ¬((encCounterHalf specR L).nth n = 0 ∧
      (encCounterHalf specR L).nth (n + 1) = 0 ∧
      (encCounterHalf specR L).nth (n + 2) = 0 ∧
      (encCounterHalf specR L).nth (n + 3) = 0 ∧
      (encCounterHalf specR L).nth (n + 4) = 1)
  | [], n => no00001_default n
  | (t, d) :: rest, n => by
      have ih := no00001_encL rest
      cases t with
      | L1 =>
          rw [encL_L1]
          induction d generalizing n with
          | zero => rw [list_pow_one]; exact no00001_cons_1 ih n
          | succ d ihd => rw [pow1_succ]; exact no00001_cons_1 ihd n
      | L01 =>
          rw [encL_L01]
          induction d generalizing n with
          | zero => rw [list_pow_one]; exact no00001_cons_01 ih n
          | succ d ihd => rw [list_pow_01_succ]; exact no00001_cons_01 ihd n
      | L001 =>
          rw [encL_L001]
          induction d generalizing n with
          | zero => rw [list_pow_one]; exact no00001_cons_001 ih n
          | succ d ihd => rw [list_pow_001_succ]; exact no00001_cons_001 ihd n
      | L0001 =>
          rw [encL_L0001]
          induction d generalizing n with
          | zero => rw [list_pow_one]; exact no00001_cons_0001 ih n
          | succ d ihd => rw [list_pow_0001_succ]; exact no00001_cons_0001 ihd n

theorem core_left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : CoreState => coreValidState s = true)
      (fun s => encCounterHalf specR s.L) := by
  intro _ _ n
  refine ⟨[(0 : Fin 2), 0, 0, 0, 1], by decide, fun s' _ ⟨_, hmatch⟩ => ?_⟩
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  have h3 := hmatch 3 (by decide)
  have h4 := hmatch 4 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4
  exact no00001_encL s'.L n ⟨h0, h1, h2, h3, h4⟩

-- Helper: non-empty `L` or `R` never equals `default`!
theorem encL_ne_default {L : List (TokR × ℕ)} (hne : L ≠ []) :
    encCounterHalf specR L ≠ default := by
  cases L with
  | nil => exact absurd rfl hne
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          intro h; rw [encL_L1, pow1_succ] at h
          have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
      | L01 =>
          intro h; rw [encL_L01, list_pow_01_succ] at h
          have := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
      | L001 =>
          intro h; rw [encL_L001, list_pow_001_succ] at h
          have := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
      | L0001 =>
          intro h; rw [encL_L0001, list_pow_0001_succ] at h
          have := congrArg (fun x : ListBlank (Fin 2) => x.nth 3) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this

theorem encR_ne_default : ∀ {R : List (TokL × ℕ)}, validR R = true → R ≠ [] →
    encCounterHalf specL R ≠ default
  | [], _, hne => absurd rfl hne
  | (.R0, d) :: rest, hv, _ => by
      cases rest with
      | nil => simp [validR] at hv
      | cons g rs =>
          rcases g with ⟨t₂, d₂⟩
          cases t₂ with
          | R1 =>
              intro h; rw [encR_R0, encR_R1, pow1_succ] at h
              have hnth := congrArg (fun x : ListBlank (Fin 2) => x.nth (d + 1)) h
              have hshift : ∀ (k : ℕ) (s : ListBlank (Fin 2)), ((([0] : List (Fin 2)) ^ k) +> s).nth k = s.nth 0 := by
                intro k; induction k with
                | zero => intro s; rfl
                | succ k ih => intro s; rw [pow0_succ, nth_cons_succ_lb, ih]
              rw [hshift] at hnth
              have : (default : ListBlank (Fin 2)).nth (d + 1) = 0 := rfl
              rw [this] at hnth; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at hnth
          | R101 =>
              intro h; rw [encR_R0, encR_R101, list_pow_101_succ] at h
              have hnth := congrArg (fun x : ListBlank (Fin 2) => x.nth (d + 1)) h
              have hshift : ∀ (k : ℕ) (s : ListBlank (Fin 2)), ((([0] : List (Fin 2)) ^ k) +> s).nth k = s.nth 0 := by
                intro k; induction k with
                | zero => intro s; rfl
                | succ k ih => intro s; rw [pow0_succ, nth_cons_succ_lb, ih]
              rw [hshift] at hnth
              have : (default : ListBlank (Fin 2)).nth (d + 1) = 0 := rfl
              rw [this] at hnth; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at hnth
          | R0 | R01 | R001 => simp [validR] at hv
  | (.R1, d) :: rest, _, _ => by
      intro h; rw [encR_R1, pow1_succ] at h
      have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
  | (.R01, d) :: rest, _, _ => by
      intro h; rw [encR_R01, list_pow_01_succ] at h
      have := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
  | (.R001, d) :: rest, _, _ => by
      intro h; rw [encR_R001, list_pow_001_succ] at h
      have := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
  | (.R101, d) :: rest, _, _ => by
      intro h; rw [encR_R101, list_pow_101_succ] at h
      have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this

-- Leading bit facts for `encL` (`TokR` is prefix-free!)
def noAdjL : List (TokR × ℕ) → Prop
  | [] => True
  | [_] => True
  | (t₁, _) :: (t₂, d₂) :: rest => t₁ ≠ t₂ ∧ noAdjL ((t₂, d₂) :: rest)

theorem noAdjL_of_validLDfa : ∀ {b : Bool} {L : List (TokR × ℕ)},
    validLDfa b L = true → noAdjL L
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | b, (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      simp only [validLDfa, Bool.and_eq_true, bne_iff_ne] at h
      refine ⟨h.1, ?_⟩
      cases t₁ with
      | L1 => exact noAdjL_of_validLDfa h.2
      | L01 => exact noAdjL_of_validLDfa h.2
      | L001 => exact noAdjL_of_validLDfa h.2
      | L0001 => exact noAdjL_of_validLDfa (Bool.and_eq_true _ _ |>.mp h.2).2

def headNeL (t : TokR) : List (TokR × ℕ) → Prop
  | [] => True
  | (t', _) :: _ => t ≠ t'

theorem encL_head_ne_of_t {L : List (TokR × ℕ)} :
    ∀ (t : TokR), headNeL t L →
      match t with
      | .L1 => (encCounterHalf specR L).nth 0 = 0
      | .L01 => ¬((encCounterHalf specR L).nth 0 = 0 ∧ (encCounterHalf specR L).nth 1 = 1)
      | .L001 => ¬((encCounterHalf specR L).nth 0 = 0 ∧ (encCounterHalf specR L).nth 1 = 0 ∧ (encCounterHalf specR L).nth 2 = 1)
      | .L0001 => ¬((encCounterHalf specR L).nth 0 = 0 ∧ (encCounterHalf specR L).nth 1 = 0 ∧ (encCounterHalf specR L).nth 2 = 0 ∧ (encCounterHalf specR L).nth 3 = 1) := by
  intro t hne
  cases L with
  | nil =>
      cases t with
      | L1 => exact nth_default_lb 0
      | L01 => rintro ⟨_, h1⟩; rw [encL_nil, nth_default_lb] at h1; cases h1
      | L001 => rintro ⟨_, _, h2⟩; rw [encL_nil, nth_default_lb] at h2; cases h2
      | L0001 => rintro ⟨_, _, _, h3⟩; rw [encL_nil, nth_default_lb] at h3; cases h3
  | cons f rest =>
      rcases f with ⟨t', d'⟩
      have : t ≠ t' := hne
      cases t <;> cases t'
      all_goals try exact absurd rfl this
      · rw [encL_L01, list_pow_01_succ, nth_cons_zero_lb]
      · rw [encL_L001, list_pow_001_succ, nth_cons_zero_lb]
      · rw [encL_L0001, list_pow_0001_succ, nth_cons_zero_lb]
      · rw [encL_L1, pow1_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      · rw [encL_L001, list_pow_001_succ]; rintro ⟨_, h1⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
      · rw [encL_L0001, list_pow_0001_succ]; rintro ⟨_, h1⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
      · rw [encL_L1, pow1_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      · rw [encL_L01, list_pow_01_succ]; rintro ⟨_, h1, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
      · rw [encL_L0001, list_pow_0001_succ]; rintro ⟨_, _, h2⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2
      · rw [encL_L1, pow1_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      · rw [encL_L01, list_pow_01_succ]; rintro ⟨_, h1, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
      · rw [encL_L001, list_pow_001_succ]; rintro ⟨_, _, h2, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2

theorem encL_inj_aux (w : List (Fin 2)) (m n : ℕ) (s₁ s₂ : ListBlank (Fin 2))
    (h1 : ∀ h : w ≠ [], True)
    (hw_strip : ∀ a b, (w +> a = w +> b) → a = b)
    (hno1 : ∀ x, s₁ = w +> x → False) (hno2 : ∀ x, s₂ = w +> x → False)
    (heq : (w ^ m) +> s₁ = (w ^ n) +> s₂) : m = n ∧ s₁ = s₂ := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => exact ⟨rfl, heq⟩
      | succ n =>
          rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at heq
          exact False.elim (hno1 _ heq)
  | succ m ih =>
      cases n with
      | zero =>
          rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at heq
          exact False.elim (hno2 _ heq.symm)
      | succ n =>
          rw [list_pow_succ_left, list_pow_succ_left, append_assoc_lb, append_assoc_lb] at heq
          have ⟨hm, hs⟩ := ih n (hw_strip _ _ heq)
          exact ⟨congrArg Nat.succ hm, hs⟩

theorem strip_cons {a : Fin 2} {x y : ListBlank (Fin 2)} (h : a >> x = a >> y) : x = y :=
  (cons_inj_lb h).2

theorem strip_list (w : List (Fin 2)) {x y : ListBlank (Fin 2)} (h : w +> x = w +> y) : x = y := by
  induction w with
  | nil => exact h
  | cons a ws ih => exact ih (strip_cons h)

theorem encL_inj : ∀ {L₁ L₂ : List (TokR × ℕ)},
    noAdjL L₁ → noAdjL L₂ →
    encCounterHalf specR L₁ = encCounterHalf specR L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, _, h => absurd h.symm (encL_ne_default (List.cons_ne_nil r rs))
  | r :: rs, [], _, _, h => absurd h (encL_ne_default (List.cons_ne_nil r rs))
  | (t₁, d₁) :: rest₁, (t₂, d₂) :: rest₂, ha₁, ha₂, h => by
      have ht : t₁ = t₂ := by
        cases t₁ <;> cases t₂
        all_goals try rfl
        all_goals
          first
          | (rw [encL_L1, pow1_succ] at h)
          | (rw [encL_L01, list_pow_01_succ] at h)
          | (rw [encL_L001, list_pow_001_succ] at h)
          | (rw [encL_L0001, list_pow_0001_succ] at h)
        all_goals
          first
          | (rw [encL_L1, pow1_succ] at h)
          | (rw [encL_L01, list_pow_01_succ] at h)
          | (rw [encL_L001, list_pow_001_succ] at h)
          | (rw [encL_L0001, list_pow_0001_succ] at h)
        all_goals
          (try (have h0 := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0))
          (try (have h1 := congrArg (fun x : ListBlank (Fin 2) => x.nth 1) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1))
          (try (have h2 := congrArg (fun x : ListBlank (Fin 2) => x.nth 2) h; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2))
      subst ht
      have hr₁ : noAdjL rest₁ := by cases rest₁ with | nil => trivial | cons _ _ => exact ha₁.2
      have hr₂ : noAdjL rest₂ := by cases rest₂ with | nil => trivial | cons _ _ => exact ha₂.2
      have hne₁ : headNeL t₁ rest₁ := by cases rest₁ with | nil => trivial | cons _ _ => exact ha₁.1
      have hne₂ : headNeL t₁ rest₂ := by cases rest₂ with | nil => trivial | cons _ _ => exact ha₂.1
      have hd_and_rest : d₁ = d₂ ∧ encCounterHalf specR rest₁ = encCounterHalf specR rest₂ := by
        cases t₁ with
        | L1 =>
            rw [encL_L1, encL_L1] at h
            have h1 := encL_head_ne_of_t .L1 hne₁
            have h2 := encL_head_ne_of_t .L1 hne₂
            have ⟨hm, hs⟩ := encL_inj_aux [1] (d₁ + 1) (d₂ + 1) _ _ (fun _ => trivial) (fun _ _ => strip_list [1])
              (fun x hx => by rw [hx] at h1; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb] at h1)
              (fun x hx => by rw [hx] at h2; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2) h
            exact ⟨Nat.succ.inj hm, hs⟩
        | L01 =>
            rw [encL_L01, encL_L01] at h
            have h1 := encL_head_ne_of_t .L01 hne₁
            have h2 := encL_head_ne_of_t .L01 hne₂
            have ⟨hm, hs⟩ := encL_inj_aux [0, 1] (d₁ + 1) (d₂ + 1) _ _ (fun _ => trivial) (fun _ _ => strip_list [0, 1])
              (fun x hx => h1 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]))
              (fun x hx => h2 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb])) h
            exact ⟨Nat.succ.inj hm, hs⟩
        | L001 =>
            rw [encL_L001, encL_L001] at h
            have h1 := encL_head_ne_of_t .L001 hne₁
            have h2 := encL_head_ne_of_t .L001 hne₂
            have ⟨hm, hs⟩ := encL_inj_aux [0, 0, 1] (d₁ + 1) (d₂ + 1) _ _ (fun _ => trivial) (fun _ _ => strip_list [0, 0, 1])
              (fun x hx => h1 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]))
              (fun x hx => h2 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb])) h
            exact ⟨Nat.succ.inj hm, hs⟩
        | L0001 =>
            rw [encL_L0001, encL_L0001] at h
            have h1 := encL_head_ne_of_t .L0001 hne₁
            have h2 := encL_head_ne_of_t .L0001 hne₂
            have ⟨hm, hs⟩ := encL_inj_aux [0, 0, 0, 1] (d₁ + 1) (d₂ + 1) _ _ (fun _ => trivial) (fun _ _ => strip_list [0, 0, 0, 1])
              (fun x hx => h1 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]))
              (fun x hx => h2 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb])) h
            exact ⟨Nat.succ.inj hm, hs⟩
      rw [hd_and_rest.1, encL_inj hr₁ hr₂ hd_and_rest.2]

-- Leading-bit helpers for `encR_inj`!
theorem encR_not_start_0 {R : List (TokL × ℕ)} (hv : validR R = true)
    (hhead : match R with | (.R1, _) :: _ => True | (.R101, _) :: _ => True | _ => False) :
    (encCounterHalf specL R).nth 0 = 1 := by
  cases R with
  | nil => exact False.elim hhead
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => rw [encR_R1, pow1_succ, nth_cons_zero_lb]
      | R101 => rw [encR_R101, list_pow_101_succ, nth_cons_zero_lb]
      | R0 | R01 | R001 => exact False.elim hhead

theorem encR_R0_starts_000 {d : ℕ} {rest : List (TokL × ℕ)} (hv : validR ((.R0, d) :: rest) = true) :
    (encCounterHalf specL ((.R0, d) :: rest)).nth 0 = 0 ∧
    (encCounterHalf specL ((.R0, d) :: rest)).nth 1 = 0 ∧
    (encCounterHalf specL ((.R0, d) :: rest)).nth 2 = 0 := by
  have hd : 2 ≤ d := by
    cases rest with
    | nil => simp [validR] at hv
    | cons g rs => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv; exact hv.1; exact hv.1
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [encR_R0, show k + 2 + 1 = 3 + k by omega, list_pow_add, append_assoc_lb]
  have h3 : (([0] : List (Fin 2)) ^ 3) +> ((([0] : List (Fin 2)) ^ k) +> encCounterHalf specL rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ k) +> encCounterHalf specL rest) := by
    simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
  rw [h3]
  simp [nth_cons_zero_lb, nth_cons_succ_lb]

theorem encR_after_R1_not_1 {R : List (TokL × ℕ)} (hv : validR R = true)
    (hnt : match R with | [] => True | (.R1, _) :: _ => False | (.R101, _) :: _ => True | _ => True) :
    match R with
    | [] => (encCounterHalf specL R).nth 0 = 0
    | (.R0, _) :: _ => (encCounterHalf specL R).nth 0 = 0
    | (.R01, _) :: _ => (encCounterHalf specL R).nth 0 = 0
    | (.R001, _) :: _ => (encCounterHalf specL R).nth 0 = 0
    | (.R1, _) :: _ => True
    | (.R101, _) :: _ => True := by
  cases R with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => rw [encR_R0, pow0_succ, nth_cons_zero_lb]
      | R01 => rw [encR_R01, list_pow_01_succ, nth_cons_zero_lb]
      | R001 => rw [encR_R001, list_pow_001_succ, nth_cons_zero_lb]
      | R1 => trivial
      | R101 => trivial

-- Key uniqueness fact: for valid `R`, if `encR R` starts with `1, 0, 1`, `R` CANNOT start with `R1`!
theorem encR_R1_not_101 : ∀ {d : ℕ} {rest : List (TokL × ℕ)},
    validR ((.R1, d) :: rest) = true →
    ¬((encCounterHalf specL ((.R1, d) :: rest)).nth 0 = 1 ∧
      (encCounterHalf specL ((.R1, d) :: rest)).nth 1 = 0 ∧
      (encCounterHalf specL ((.R1, d) :: rest)).nth 2 = 1) := by
  intro d rest hv ⟨h0, h1, h2⟩
  cases d with
  | succ d' =>
      rw [encR_R1, pow1_succ, pow1_succ] at h1
      simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
  | zero =>
      rw [encR_R1, list_pow_one] at h1 h2
      cases rest with
      | nil => rw [encR_nil] at h2; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2
      | cons g rs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R1 => simp [validR] at hv
          | R01 => simp [validR] at hv
          | R101 =>
              rw [encR_R101, list_pow_101_succ] at h1
              simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb] at h1
          | R001 =>
              rw [encR_R001, list_pow_001_succ] at h2
              simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2
          | R0 =>
              have h000 := encR_R0_starts_000 (validR_tail hv)
              have hnth2 : (([1] : List (Fin 2)) +> encCounterHalf specL ((.R0, dg) :: rs)).nth 2 =
                  (encCounterHalf specL ((.R0, dg) :: rs)).nth 1 := by simp [ListBlank.append, nth_cons_succ_lb]
              rw [hnth2, h000.2.1] at h2; cases h2

theorem encR_after_R01_not_01 {R : List (TokL × ℕ)} (hv : validR R = true)
    (hne : match R with | (.R01, _) :: _ => False | _ => True) :
    ¬((encCounterHalf specL R).nth 0 = 0 ∧ (encCounterHalf specL R).nth 1 = 1) := by
  cases R with
  | nil => rintro ⟨_, h1⟩; rw [encR_nil, nth_default_lb] at h1; cases h1
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 => exact False.elim hne
      | R1 => rw [encR_R1, pow1_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      | R101 => rw [encR_R101, list_pow_101_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      | R001 => rw [encR_R001, list_pow_001_succ]; rintro ⟨_, h1⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
      | R0 => have h000 := encR_R0_starts_000 hv; rintro ⟨_, h1⟩; rw [h000.2.1] at h1; cases h1

theorem encR_after_R001_not_001 {R : List (TokL × ℕ)} (hv : validR R = true)
    (hne : match R with | (.R001, _) :: _ => False | _ => True) :
    ¬((encCounterHalf specL R).nth 0 = 0 ∧ (encCounterHalf specL R).nth 1 = 0 ∧ (encCounterHalf specL R).nth 2 = 1) := by
  cases R with
  | nil => rintro ⟨_, _, h2⟩; rw [encR_nil, nth_default_lb] at h2; cases h2
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 => exact False.elim hne
      | R1 => rw [encR_R1, pow1_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      | R101 => rw [encR_R101, list_pow_101_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      | R01 => rw [encR_R01, list_pow_01_succ]; rintro ⟨_, h1, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
      | R0 => have h000 := encR_R0_starts_000 hv; rintro ⟨_, _, h2⟩; rw [h000.2.2] at h2; cases h2

theorem encR_after_R101_not_101 {R : List (TokL × ℕ)} (hv : validR R = true)
    (hne : match R with | (.R101, _) :: _ => False | _ => True) :
    ¬((encCounterHalf specL R).nth 0 = 1 ∧ (encCounterHalf specL R).nth 1 = 0 ∧ (encCounterHalf specL R).nth 2 = 1) := by
  cases R with
  | nil => rintro ⟨h0, _⟩; rw [encR_nil, nth_default_lb] at h0; cases h0
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | R101 => exact False.elim hne
      | R1 => exact encR_R1_not_101 hv
      | R0 => rw [encR_R0, pow0_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      | R01 => rw [encR_R01, list_pow_01_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
      | R001 => rw [encR_R001, list_pow_001_succ]; rintro ⟨h0, _⟩; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0

theorem encR_pow1_eq {m n : ℕ} {R₁ R₂ : List (TokL × ℕ)}
    (hv₁ : validR ((.R1, m) :: R₁) = true) (hv₂ : validR ((.R1, n) :: R₂) = true)
    (heq : (([1] : List (Fin 2)) ^ (m + 1)) +> encCounterHalf specL R₁ =
           (([1] : List (Fin 2)) ^ (n + 1)) +> encCounterHalf specL R₂) :
    m = n ∧ encCounterHalf specL R₁ = encCounterHalf specL R₂ := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => exact ⟨rfl, strip_list [1] heq⟩
      | succ n =>
          rw [list_pow_one, pow1_succ] at heq
          have h1 : encCounterHalf specL R₁ = (([1] : List (Fin 2)) ^ (n + 1)) +> encCounterHalf specL R₂ :=
            strip_cons (by simpa [ListBlank.append] using heq)
          -- Now `encR R₁ = 1 >> (1^n +> encR R₂)`!
          -- In validR ((.R1, 0) :: R₁), R₁ can start with R101 (1, 0, 1) OR R0/R001/[] (0)!
          -- Wait: if R₁ starts with R101, then `1 >> (1^n +> encR R₂)` starts with `1, 0, 1` -> contradiction with `encR_R1_not_101`!
          have hn' : validR ((.R1, n) :: R₂) = true := by
            cases R₂ with
            | nil => rfl
            | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simp [validR] at hv₂ ⊢ <;> exact hv₂
          cases R₁ with
          | nil =>
              rw [encR_nil, pow1_succ] at h1
              have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h1; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
          | cons g rs =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | R1 => simp [validR] at hv₁
              | R01 => simp [validR] at hv₁
              | R0 =>
                  rw [encR_R0, pow0_succ, pow1_succ] at h1
                  have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h1; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
              | R001 =>
                  rw [encR_R001, list_pow_001_succ, pow1_succ] at h1
                  have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h1; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
              | R101 =>
                  have h101 : (encCounterHalf specL ((.R101, dg) :: rs)).nth 0 = 1 ∧
                      (encCounterHalf specL ((.R101, dg) :: rs)).nth 1 = 0 ∧
                      (encCounterHalf specL ((.R101, dg) :: rs)).nth 2 = 1 := by
                    rw [encR_R101, list_pow_101_succ]; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]
                  rw [h1] at h101
                  rw [← encR_R1] at h101
                  exact False.elim (encR_R1_not_101 hn' h101)
  | succ m ih =>
      cases n with
      | zero =>
          rw [list_pow_one, pow1_succ] at heq
          have h1 : encCounterHalf specL R₂ = (([1] : List (Fin 2)) ^ (m + 1)) +> encCounterHalf specL R₁ :=
            strip_cons (by simpa [ListBlank.append] using heq.symm)
          have hm' : validR ((.R1, m) :: R₁) = true := by
            cases R₁ with
            | nil => rfl
            | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simp [validR] at hv₁ ⊢ <;> exact hv₁
          cases R₂ with
          | nil =>
              rw [encR_nil, pow1_succ] at h1
              have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h1; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
          | cons g rs =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | R1 => simp [validR] at hv₂
              | R01 => simp [validR] at hv₂
              | R0 =>
                  rw [encR_R0, pow0_succ, pow1_succ] at h1
                  have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h1; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
              | R001 =>
                  rw [encR_R001, list_pow_001_succ, pow1_succ] at h1
                  have := congrArg (fun x : ListBlank (Fin 2) => x.nth 0) h1; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at this
              | R101 =>
                  have h101 : (encCounterHalf specL ((.R101, dg) :: rs)).nth 0 = 1 ∧
                      (encCounterHalf specL ((.R101, dg) :: rs)).nth 1 = 0 ∧
                      (encCounterHalf specL ((.R101, dg) :: rs)).nth 2 = 1 := by
                    rw [encR_R101, list_pow_101_succ]; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]
                  rw [h1] at h101
                  rw [← encR_R1] at h101
                  exact False.elim (encR_R1_not_101 hm' h101)
      | succ n =>
          have hm' : validR ((.R1, m) :: R₁) = true := by
            cases R₁ with
            | nil => rfl
            | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simp [validR] at hv₁ ⊢ <;> exact hv₁
          have hn' : validR ((.R1, n) :: R₂) = true := by
            cases R₂ with
            | nil => rfl
            | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simp [validR] at hv₂ ⊢ <;> exact hv₂
          rw [pow1_succ, pow1_succ] at heq
          have ⟨hmn, hs⟩ := ih hm' hn' (strip_cons heq)
          exact ⟨congrArg Nat.succ hmn, hs⟩

theorem encR_inj : ∀ {R₁ R₂ : List (TokL × ℕ)},
    validR R₁ = true → validR R₂ = true →
    encCounterHalf specL R₁ = encCounterHalf specL R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, hv₂, h => absurd h.symm (encR_ne_default hv₂ (List.cons_ne_nil r rs))
  | r :: rs, [], hv₁, _, h => absurd h (encR_ne_default hv₁ (List.cons_ne_nil r rs))
  | (t₁, d₁) :: rest₁, (t₂, d₂) :: rest₂, hv₁, hv₂, h => by
      have ht : t₁ = t₂ := by
        cases t₁ <;> cases t₂
        all_goals try rfl
        · have h0 := (encR_R0_starts_000 hv₁).1; rw [h, encR_R1, pow1_succ] at h0; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
        · have h1 := (encR_R0_starts_000 hv₁).2.1; rw [h, encR_R01, list_pow_01_succ] at h1; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
        · have h2 := (encR_R0_starts_000 hv₁).2.2; rw [h, encR_R001, list_pow_001_succ] at h2; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2
        · have h0 := (encR_R0_starts_000 hv₁).1; rw [h, encR_R101, list_pow_101_succ] at h0; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
        · have h0 := (encR_R0_starts_000 hv₂).1; rw [← h, encR_R1, pow1_succ] at h0; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
        · rw [encR_R1, pow1_succ, encR_R01, list_pow_01_succ] at h; have := (cons_inj_lb h).1; cases this
        · rw [encR_R1, pow1_succ, encR_R001, list_pow_001_succ] at h; have := (cons_inj_lb h).1; cases this
        · have h101 : (encCounterHalf specL ((.R101, d₂) :: rest₂)).nth 0 = 1 ∧
              (encCounterHalf specL ((.R101, d₂) :: rest₂)).nth 1 = 0 ∧
              (encCounterHalf specL ((.R101, d₂) :: rest₂)).nth 2 = 1 := by
            rw [encR_R101, list_pow_101_succ]; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]
          rw [← h] at h101; exact False.elim (encR_R1_not_101 hv₁ h101)
        · have h1 := (encR_R0_starts_000 hv₂).2.1; rw [← h, encR_R01, list_pow_01_succ] at h1; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h1
        · rw [encR_R01, list_pow_01_succ, encR_R1, pow1_succ] at h; have := (cons_inj_lb h).1; cases this
        · rw [encR_R01, list_pow_01_succ, encR_R001, list_pow_001_succ] at h
          have := (cons_inj_lb (cons_inj_lb h).2).1; cases this
        · rw [encR_R01, list_pow_01_succ, encR_R101, list_pow_101_succ] at h; have := (cons_inj_lb h).1; cases this
        · have h2 := (encR_R0_starts_000 hv₂).2.2; rw [← h, encR_R001, list_pow_001_succ] at h2; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h2
        · rw [encR_R001, list_pow_001_succ, encR_R1, pow1_succ] at h; have := (cons_inj_lb h).1; cases this
        · rw [encR_R001, list_pow_001_succ, encR_R01, list_pow_01_succ] at h
          have := (cons_inj_lb (cons_inj_lb h).2).1; cases this
        · rw [encR_R001, list_pow_001_succ, encR_R101, list_pow_101_succ] at h; have := (cons_inj_lb h).1; cases this
        · have h0 := (encR_R0_starts_000 hv₂).1; rw [← h, encR_R101, list_pow_101_succ] at h0; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb, default_head_lb, default_tail_lb] at h0
        · have h101 : (encCounterHalf specL ((.R101, d₁) :: rest₁)).nth 0 = 1 ∧
              (encCounterHalf specL ((.R101, d₁) :: rest₁)).nth 1 = 0 ∧
              (encCounterHalf specL ((.R101, d₁) :: rest₁)).nth 2 = 1 := by
            rw [encR_R101, list_pow_101_succ]; simp [nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]
          rw [h] at h101; exact False.elim (encR_R1_not_101 hv₂ h101)
        · rw [encR_R101, list_pow_101_succ, encR_R01, list_pow_01_succ] at h; have := (cons_inj_lb h).1; cases this
        · rw [encR_R101, list_pow_101_succ, encR_R001, list_pow_001_succ] at h; have := (cons_inj_lb h).1; cases this
      subst ht
      have hrt₁ := validR_tail hv₁
      have hrt₂ := validR_tail hv₂
      have hd_rest : d₁ = d₂ ∧ encCounterHalf specL rest₁ = encCounterHalf specL rest₂ := by
        cases t₁ with
        | R0 =>
            rw [encR_R0, encR_R0] at h
            have hs₁ : (encCounterHalf specL rest₁).nth 0 = 1 := by
              apply encR_not_start_0 hrt₁
              cases rest₁ with | nil => simp [validR] at hv₁ | cons g rs => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv₁ ⊢
            have hs₂ : (encCounterHalf specL rest₂).nth 0 = 1 := by
              apply encR_not_start_0 hrt₂
              cases rest₂ with | nil => simp [validR] at hv₂ | cons g rs => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv₂ ⊢
            have ⟨hm, hs⟩ := encL_inj_aux [0] (d₁ + 1) (d₂ + 1) _ _ (fun _ => trivial) (fun _ _ => strip_list [0])
              (fun x hx => by rw [hx] at hs₁; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb] at hs₁)
              (fun x hx => by rw [hx] at hs₂; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb] at hs₂) h
            exact ⟨Nat.succ.inj hm, hs⟩
        | R1 =>
            rw [encR_R1, encR_R1] at h
            exact encR_pow1_eq hv₁ hv₂ h
        | R01 =>
            rw [encR_R01, encR_R01] at h
            have h1 := encR_after_R01_not_01 hrt₁ (by cases rest₁ with | nil => trivial | cons g _ => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv₁ ⊢)
            have h2 := encR_after_R01_not_01 hrt₂ (by cases rest₂ with | nil => trivial | cons g _ => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv₂ ⊢)
            have ⟨hm, hs⟩ := encL_inj_aux [0, 1] (d₁ + 1) (d₂ + 1) _ _ (fun _ => trivial) (fun _ _ => strip_list [0, 1])
              (fun x hx => h1 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]))
              (fun x hx => h2 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb])) h
            exact ⟨Nat.succ.inj hm, hs⟩
        | R001 =>
            rw [encR_R001, encR_R001] at h
            have h1 := encR_after_R001_not_001 hrt₁ (by cases rest₁ with | nil => trivial | cons g _ => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv₁ ⊢)
            have h2 := encR_after_R001_not_001 hrt₂ (by cases rest₂ with | nil => trivial | cons g _ => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv₂ ⊢)
            have ⟨hm, hs⟩ := encL_inj_aux [0, 0, 1] (d₁ + 1) (d₂ + 1) _ _ (fun _ => trivial) (fun _ _ => strip_list [0, 0, 1])
              (fun x hx => h1 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]))
              (fun x hx => h2 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb])) h
            exact ⟨Nat.succ.inj hm, hs⟩
        | R101 =>
            rw [encR_R101, encR_R101] at h
            have h1 := encR_after_R101_not_101 hrt₁ (by cases rest₁ with | nil => trivial | cons g _ => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv₁ ⊢)
            have h2 := encR_after_R101_not_101 hrt₂ (by cases rest₂ with | nil => trivial | cons g _ => rcases g with ⟨t, _⟩; cases t <;> simp [validR] at hv₂ ⊢)
            have ⟨hm, hs⟩ := encL_inj_aux [1, 0, 1] (d₁ + 1) (d₂ + 1) _ _ (fun _ => trivial) (fun _ _ => strip_list [1, 0, 1])
              (fun x hx => h1 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb]))
              (fun x hx => h2 (by rw [hx]; simp [ListBlank.append, nth_cons_zero_lb, nth_cons_succ_lb, nth_default_lb])) h
            exact ⟨Nat.succ.inj hm, hs⟩
      rw [hd_rest.1, encR_inj hrt₁ hrt₂ hd_rest.2]
termination_by R₁ _ _ _ _ => R₁.length

theorem coreEvalCfg_inj (s₁ s₂ : CoreState)
    (hv₁ : coreValidState s₁ = true) (hv₂ : coreValidState s₂ = true)
    (heq : coreEvalCfg s₁ = coreEvalCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩; rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [coreValidState, Bool.and_eq_true] at hv₁ hv₂
  have hnoL₁ : noAdjL L₁ := by
    cases m₁ with
    | mCL => rcases Bool.or_eq_true _ _ |>.mp hv₁.2 with h | h <;> exact noAdjL_of_validLDfa h
    | mAR => exact noAdjL_of_validLDfa (validARL_imp_validLDfa hv₁.2)
  have hnoL₂ : noAdjL L₂ := by
    cases m₂ with
    | mCL => rcases Bool.or_eq_true _ _ |>.mp hv₂.2 with h | h <;> exact noAdjL_of_validLDfa h
    | mAR => exact noAdjL_of_validLDfa (validARL_imp_validLDfa hv₂.2)
  have hq := congrArg Cfg.q heq
  have heq : (⟨(coreEvalCfg ⟨m₁, L₁, R₁⟩).q,
      ⟨(coreEvalCfg ⟨m₁, L₁, R₁⟩).tape.head, (coreEvalCfg ⟨m₁, L₁, R₁⟩).tape.right,
       (coreEvalCfg ⟨m₁, L₁, R₁⟩).tape.left⟩⟩ : Cfg (Fin 2) (Fin 6)) =
      ⟨(coreEvalCfg ⟨m₂, L₂, R₂⟩).q,
      ⟨(coreEvalCfg ⟨m₂, L₂, R₂⟩).tape.head, (coreEvalCfg ⟨m₂, L₂, R₂⟩).tape.right,
       (coreEvalCfg ⟨m₂, L₂, R₂⟩).tape.left⟩⟩ := by rw [heq]
  cases m₁ <;> cases m₂ <;> simp [coreEvalCfg, cfgR, cfgL] at hq heq
  · have hht : (encCounterHalf specR L₁).head = (encCounterHalf specR L₂).head ∧
        (encCounterHalf specR L₁).tail = (encCounterHalf specR L₂).tail ∧
        encCounterHalf specL R₁ = encCounterHalf specL R₂ := by
      simpa using heq
    have hL : encCounterHalf specR L₁ = encCounterHalf specR L₂ := by
      apply ListBlank.ext; intro i; cases i with
      | zero => simpa [ListBlank.nth_zero] using hht.1
      | succ i => simpa [ListBlank.nth_succ] using congrArg (fun t : ListBlank (Fin 2) => t.nth i) hht.2.1
    rw [encL_inj hnoL₁ hnoL₂ hL, encR_inj hv₁.1 hv₂.1 hht.2.2]
  · have hht : (encCounterHalf specL R₁).head = (encCounterHalf specL R₂).head ∧
        encCounterHalf specR L₁ = encCounterHalf specR L₂ ∧
        (encCounterHalf specL R₁).tail = (encCounterHalf specL R₂).tail := by
      simpa using heq
    have hR : encCounterHalf specL R₁ = encCounterHalf specL R₂ := by
      apply ListBlank.ext; intro i; cases i with
      | zero => simpa [ListBlank.nth_zero] using hht.1
      | succ i => simpa [ListBlank.nth_succ] using congrArg (fun t : ListBlank (Fin 2) => t.nth i) hht.2.2
    rw [encL_inj hnoL₁ hnoL₂ hht.2.1, encR_inj hv₁.1 hv₂.1 hR]

-- ============================================================================
-- Section 4: `target_tm` Multi-Step Lemmas, Direction Lemmas & Inductive Sweeps
-- ============================================================================

theorem ms_zero (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c := rfl
theorem ms_succ (c : Cfg (Fin 2) (Fin 6)) (k : ℕ) :
    multiStep target_tm c (k + 1) = (multiStep target_tm c k).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {a b : ℕ}
    (h1 : multiStep target_tm c₁ a = some c₂) (h2 : multiStep target_tm c₂ b = some c₃) :
    multiStep target_tm c₁ (a + b) = some c₃ := by
  induction b generalizing c₃ with
  | zero => simp [ms_zero] at h2; subst h2; exact h1
  | succ b ih =>
      rw [Nat.add_succ, ms_succ]
      rw [ms_succ] at h2
      cases hp : multiStep target_tm c₂ b with
      | none => rw [hp] at h2; simp at h2
      | some cm => rw [hp, Option.bind_some] at h2; rw [ih hp, Option.bind_some]; exact h2

theorem step_to_state0_is_right {c c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm c = some c') (hq : c'.q = some 3) :
    glcStepMoveDir target_tm c = some Dir.left := by
  rcases c with ⟨q, T⟩
  cases q with
  | none => simp [step] at h
  | some q0 =>
      rcases T with ⟨s, l, r⟩
      match q0, s with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 1 | 3, 0 | 3, 1 | 4, 0 | 5, 0 | 5, 1 =>
          simp [step, target_tm] at h
          try (subst h; simp at hq)
      | 2, 0 => rfl
      | 4, 1 => rfl

theorem step_to_state2_is_left {c c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm c = some c') (hq : c'.q = some 0) :
    glcStepMoveDir target_tm c = some Dir.right := by
  rcases c with ⟨q, T⟩
  cases q with
  | none => simp [step] at h
  | some q0 =>
      rcases T with ⟨s, l, r⟩
      match q0, s with
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 4, 1 | 5, 1 =>
          simp [step, target_tm] at h
          try (subst h; simp at hq)
      | 0, 1 => rfl
      | 4, 0 => rfl
      | 5, 0 => rfl

theorem finalStepDir_of_state0 {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hms : multiStep target_tm c k = some c') (hq : c'.q = some 3) :
    GLCFinalStepDir target_tm c k Dir.left := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, ms_succ] at hms
  cases hp : multiStep target_tm c (k - 1) with
  | none => rw [hp] at hms; simp at hms
  | some cp => rw [hp, Option.bind_some] at hms; exact ⟨cp, hp, step_to_state0_is_right hms hq⟩

theorem finalStepDir_of_state2 {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hms : multiStep target_tm c k = some c') (hq : c'.q = some 0) :
    GLCFinalStepDir target_tm c k Dir.right := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, ms_succ] at hms
  cases hp : multiStep target_tm c (k - 1) with
  | none => rw [hp] at hms; simp at hms
  | some cp => rw [hp, Option.bind_some] at hms; exact ⟨cp, hp, step_to_state2_is_left hms hq⟩

-- Atomic multi-step lemmas (exact bit-for-bit rules of this machine)
theorem step_C_nil (r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL ((default : ListBlank (Fin 2))) 0 (r)) 5 =
      some (cfgR (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default)) 3 (r)) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb]

theorem step_C_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((1 : Fin 2) >> l)) 0 (r)) 1 =
      some (cfgL (l) 0 (((0 : Fin 2) >> r))) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_C_001 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l)) 0 (r)) 5 =
      some (cfgL (l) 0 (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r))) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_C_0001 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l)) 0 (r)) 5 =
      some (cfgR (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l)) 3 (r)) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_C_0101 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l)) 0 (r)) 4 =
      some (cfgL (l) 0 (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r))) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_C_010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)) 0 (r)) 3 =
      some (cfgL (l) 0 (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r))) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_C_011 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l)) 0 (r)) 5 =
      some (cfgR (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)) 3 (r)) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_A_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR (l) 3 ((default : ListBlank (Fin 2)))) 3 =
      some (cfgL (l) 0 (((0 : Fin 2) >> (1 : Fin 2) >> default))) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb]

theorem step_A_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR (l) 3 (((0 : Fin 2) >> (1 : Fin 2) >> r))) 2 =
      some (cfgR (((0 : Fin 2) >> (1 : Fin 2) >> l)) 3 (r)) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_A_00 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR (l) 3 (((0 : Fin 2) >> (0 : Fin 2) >> r))) 3 =
      some (cfgL (l) 0 (((0 : Fin 2) >> (1 : Fin 2) >> r))) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_A_10 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR (l) 3 (((1 : Fin 2) >> (0 : Fin 2) >> r))) 2 =
      some (cfgR (((1 : Fin 2) >> (0 : Fin 2) >> l)) 3 (r)) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_A_110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR (l) 3 (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r))) 4 =
      some (cfgL (((0 : Fin 2) >> l)) 0 (((0 : Fin 2) >> (0 : Fin 2) >> r))) := by
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

theorem step_A_111_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm (cfgR (l) 3 (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r))) 2 = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  refine ⟨⟨some 5, ⟨1, r, (1 : Fin 2) >> (0 : Fin 2) >> l⟩⟩, ?_, rfl⟩
  simp only [cfgR, cfgL, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Inductive multi-step sweeps
theorem step_C_L1_run (k : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((([1] : List (Fin 2)) ^ k) +> l)) 0 (r)) k =
      some (cfgL (l) 0 (((([0] : List (Fin 2)) ^ k) +> r))) := by
  induction k generalizing r with
  | zero => simp [list_pow_zero, ListBlank.append, ms_zero]
  | succ k ih =>
      rw [pow1_succ]
      have h1 := step_C_1 ((([1] : List (Fin 2)) ^ k) +> l) r
      have h2 := ih ((0 : Fin 2) >> r)
      have hms := ms_add h1 h2
      have hpow : (([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> r) =
          (([0] : List (Fin 2)) ^ (k + 1)) +> r := by
        have : (0 : Fin 2) >> r = (([0] : List (Fin 2)) ^ 1) +> r := rfl
        rw [this, ← append_assoc_lb, ← list_pow_add]
      rw [hpow] at hms
      rwa [show 1 + k = k + 1 by omega] at hms

theorem step_C_L001_run (k : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((([0, 0, 1] : List (Fin 2)) ^ k) +> l)) 0 (r)) (5 * k) =
      some (cfgL (l) 0 (((([0, 0, 1] : List (Fin 2)) ^ k) +> r))) := by
  induction k generalizing r with
  | zero => simp [list_pow_zero, ListBlank.append, ms_zero]
  | succ k ih =>
      rw [list_pow_001_succ]
      have h1 := step_C_001 ((([0, 0, 1] : List (Fin 2)) ^ k) +> l) r
      have h2 := ih ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)
      have hms := ms_add h1 h2
      have hpow : (([0, 0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r) =
          (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) +> r := by
        have : (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r = (([0, 0, 1] : List (Fin 2)) ^ 1) +> r := by
          simp [list_pow_one, ListBlank.append]
        rw [this, ← append_assoc_lb, ← list_pow_add]
      rw [hpow] at hms
      rwa [show 5 + 5 * k = 5 * (k + 1) by omega] at hms

theorem step_C_L01_pairs (q : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((([0, 1] : List (Fin 2)) ^ (2 * q)) +> l)) 0 (r)) (4 * q) =
      some (cfgL (l) 0 (((([0, 1] : List (Fin 2)) ^ (2 * q)) +> r))) := by
  induction q generalizing r with
  | zero => simp [list_pow_zero, ListBlank.append, ms_zero]
  | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q) + 2 by omega, show 2 * q + 2 = 2 + 2 * q by omega,
          list_pow_add, append_assoc_lb]
      have hstep : multiStep target_tm
          (cfgL ((((([0, 1] : List (Fin 2)) ^ 2) +> ((([0, 1] : List (Fin 2)) ^ (2 * q)) +> l)))) 0 (r)) 4 =
          some (cfgL (((([0, 1] : List (Fin 2)) ^ (2 * q)) +> l)) 0 (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r))) := by
        simpa [list_pow_succ_left, list_pow_zero, ListBlank.append] using
          step_C_0101 ((([0, 1] : List (Fin 2)) ^ (2 * q)) +> l) r
      have h2 := ih ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)
      have hms := ms_add hstep h2
      have hpow : (([0, 1] : List (Fin 2)) ^ (2 * q)) +>
          ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r) =
          (([0, 1] : List (Fin 2)) ^ (2 + 2 * q)) +> r := by
        have : (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r =
            (([0, 1] : List (Fin 2)) ^ 2) +> r := by
          simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
        rw [this, ← append_assoc_lb, ← list_pow_add, show 2 * q + 2 = 2 + 2 * q by omega]
      rw [hpow, show 4 + 4 * q = 4 * (q + 1) by omega] at hms
      rwa [← list_pow_add]

theorem step_C_01_L001_run (k : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL (((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ k) +> l))) 0 (r)) (3 * k) =
      some (cfgL (((0 : Fin 2) >> (1 : Fin 2) >> l)) 0 (((([1, 0, 1] : List (Fin 2)) ^ k) +> r))) := by
  induction k generalizing r with
  | zero => simp [list_pow_zero, ListBlank.append, ms_zero]
  | succ k ih =>
      rw [list_pow_001_succ]
      have h1 := step_C_010 ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ k) +> l)) r
      have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)
      have hms := ms_add h1 h2
      have hpow : (([1, 0, 1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r) =
          (([1, 0, 1] : List (Fin 2)) ^ (k + 1)) +> r := by
        have : (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r = (([1, 0, 1] : List (Fin 2)) ^ 1) +> r := by
          simp [list_pow_one, ListBlank.append]
        rw [this, ← append_assoc_lb, ← list_pow_add]
      rw [hpow] at hms
      rwa [show 3 + 3 * k = 3 * (k + 1) by omega] at hms

theorem step_A_R01_run (k : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR (l) 3 (((([0, 1] : List (Fin 2)) ^ k) +> r))) (2 * k) =
      some ((cfgR (((([0, 1] : List (Fin 2)) ^ k) +> l)) 3 (r))) := by
  induction k generalizing l with
  | zero => simp [list_pow_zero, ListBlank.append, ms_zero]
  | succ k ih =>
      rw [list_pow_01_succ]
      have h1 := step_A_01 l ((([0, 1] : List (Fin 2)) ^ k) +> r)
      have h2 := ih ((0 : Fin 2) >> (1 : Fin 2) >> l)
      have hms := ms_add h1 h2
      have hpow : (([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> l) =
          (([0, 1] : List (Fin 2)) ^ (k + 1)) +> l := by
        have : (0 : Fin 2) >> (1 : Fin 2) >> l = (([0, 1] : List (Fin 2)) ^ 1) +> l := by
          simp [list_pow_one, ListBlank.append]
        rw [this, ← append_assoc_lb, ← list_pow_add]
      rw [hpow] at hms
      rwa [show 2 + 2 * k = 2 * (k + 1) by omega] at hms

theorem step_A_1_R01_run (m : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR (l) 3 (((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (m + 1)) +> r)))) (2 * (m + 1)) =
      some (cfgR (((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> l)))) 3 (((1 : Fin 2) >> r))) := by
  induction m generalizing l with
      | zero =>
          simp only [list_pow_zero, list_pow_one, ListBlank.append, Nat.mul_one]
          exact step_A_10 l ((1 : Fin 2) >> r)
      | succ m ih =>
          rw [list_pow_01_succ]
          have h1 := step_A_10 l ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (m + 1)) +> r))
          have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> l)
          have hms := ms_add h1 h2
          have hpow : (([0, 1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) =
              (([0, 1] : List (Fin 2)) ^ (m + 1)) +> ((0 : Fin 2) >> l) := by
            have : (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l =
                (([0, 1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> l) := by
              simp [list_pow_one, ListBlank.append]
            rw [this, ← append_assoc_lb, ← list_pow_add]
          rw [hpow] at hms
          rwa [show 2 + 2 * (m + 1) = 2 * (m + 1 + 1) by omega] at hms

-- ============================================================================
-- Section 5: Structural Validity, Bit-Encoding, Bit-Length, & `CounterHalfUpdate`
--            Combinators for `pushL`, `push0L`, `pushRRaw`, `pushR1`, `push0kR`
-- ============================================================================

theorem hu_refl {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    CounterHalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

theorem hu_caseA {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest)
      (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

theorem hu_caseB {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (hst : 1 ≤ spec.stride t) :
    CounterHalfUpdate spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest)
      (stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length)
      (stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length)
      (decide (d' < d ∧ 2 ≤ d)) :=
  Or.inr ⟨u, v, t, d, d', rest, rfl, rfl, hst, rfl, rfl, rfl⟩

-- `pushL` properties
theorem tokLenL (t : TokR) : (specR.body t).length = match t with
    | .L1 => 1 | .L01 => 2 | .L001 => 3 | .L0001 => 4 := by
  cases t <;> rfl

theorem enc_pushL (t : TokR) (cnt : ℕ) (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushL t cnt L) =
      ((specR.body t) ^ cnt) +> encCounterHalf specR L := by
  cases cnt with
  | zero => simp [pushL, list_pow_zero, ListBlank.append]
  | succ c =>
      cases L with
      | nil =>
          cases t <;> simp [pushL, encL_L1, encL_L01, encL_L001, encL_L0001,
            specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001]
      | cons f rest =>
          rcases f with ⟨t', d⟩
          by_cases he : t' = t
          · subst he
            cases t' <;> simp [pushL, encL_L1, encL_L01, encL_L001, encL_L0001,
              specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001,
              show d + c + 1 + 1 = (c + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          · have hbeq : (t' == t) = false := beq_false_of_ne he
            cases t <;> simp [pushL, hbeq, encL_L1, encL_L01, encL_L001, encL_L0001,
              specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001]

theorem bl_pushL (t : TokR) (cnt : ℕ) (L : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushL t cnt L) =
      stackRecordBitLen specR L + cnt * (specR.body t).length := by
  cases cnt with
  | zero => simp [pushL]
  | succ c =>
      cases L with
      | nil =>
          cases t <;> simp [pushL, stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001, recLenL_L0001,
            bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001] <;> ring
      | cons f rest =>
          rcases f with ⟨t', d⟩
          by_cases he : t' = t
          · subst he
            cases t' <;> simp [pushL, stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001, recLenL_L0001,
              bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001] <;> ring
          · have hbeq : (t' == t) = false := beq_false_of_ne he
            cases t <;> simp [pushL, hbeq, stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001, recLenL_L0001,
              bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001] <;> ring

theorem hu_pushL (t : TokR) (cnt : ℕ) (L : List (TokR × ℕ)) :
    CounterHalfUpdate specR L (pushL t cnt L) 0 (cnt * (specR.body t).length) false := by
  cases cnt with
  | zero => simpa [pushL] using hu_refl specR L
  | succ c =>
      cases L with
      | nil =>
          have h := hu_caseA specR [] [(t, c)] []
          have hlen : stackRecordBitLen specR [(t, c)] = (c + 1) * (specR.body t).length := by
            cases t <;> simp [stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001, recLenL_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001] <;> ring
          rw [hlen] at h; simpa [pushL, stackRecordBitLen] using h
      | cons f rest =>
          rcases f with ⟨t', d⟩
          by_cases he : t' = t
          · subst he
            have h := hu_caseB specR [] [] rest t' d (d + c + 1) (by rw [specL_stride])
            have hd1 : d - (d + c + 1) = 0 := by omega
            have hd2 : d + c + 1 - d = c + 1 := by omega
            have hdec : decide (d + c + 1 < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
            simpa [pushL, stackRecordBitLen, specL_stride, hd1, hd2, hdec] using h
          · have hbeq : (t' == t) = false := beq_false_of_ne he
            have h := hu_caseA specR [] [(t, c)] ((t', d) :: rest)
            have hlen : stackRecordBitLen specR [(t, c)] = (c + 1) * (specR.body t).length := by
              cases t <;> simp [stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001, recLenL_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001] <;> ring
            rw [hlen] at h; simpa [pushL, hbeq, stackRecordBitLen] using h

-- Validity preservation for `pushL`
theorem validLDfa_pushL_L01 (cnt : ℕ) (hc : 1 ≤ cnt) {b : Bool} {L : List (TokR × ℕ)}
    (h : validLDfa false L = true) : validLDfa b (pushL .L01 cnt L) = true := by
  obtain ⟨c, rfl⟩ : ∃ c, cnt = c + 1 := ⟨cnt - 1, by omega⟩
  cases L with
  | nil => simp [pushL, validLDfa]
  | cons f rest =>
      rcases f with ⟨t', d⟩
      cases t' with
      | L01 => simpa [pushL, validLDfa] using h
      | L1 | L001 | L0001 => simpa [pushL, validLDfa] using h

theorem validARL_pushL_L01 (cnt : ℕ) (hc : 1 ≤ cnt) {L : List (TokR × ℕ)}
    (h : validLDfa false L = true) : validARL (pushL .L01 cnt L) = true := by
  obtain ⟨c, rfl⟩ : ∃ c, cnt = c + 1 := ⟨cnt - 1, by omega⟩
  cases L with
  | nil => simp [pushL, validARL, validLDfa]
  | cons f rest =>
      rcases f with ⟨t', d⟩
      cases t' with
      | L01 => simpa [pushL, validARL, validLDfa] using h
      | L1 | L001 | L0001 => simpa [pushL, validARL, validLDfa] using h

theorem validLDfa_pushL_L1_2 {L : List (TokR × ℕ)}
    (h : validLDfa false L = true) : validLDfa false (pushL .L1 2 L) = true := by
  cases L with
  | nil => simp [pushL, validLDfa]
  | cons f rest =>
      rcases f with ⟨t', d⟩
      cases t' with
      | L1 =>
          simp only [pushL, beq_self_eq_true, ↓reduceIte, validLDfa]
          simp only [validLDfa] at h
          have hmod : (d + 1 + 1) % 2 = d % 2 := by omega
          simpa [hmod] using h
      | L01 | L001 | L0001 => simpa [pushL, validLDfa] using h

theorem validLDfa_L01_of_push0L_true {L : List (TokR × ℕ)} (h : validLDfa true L = true) :
    validLDfa false (push0L L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0001 => simp [validLDfa] at h
      | L1 =>
          cases d with
          | zero =>
              simp only [validLDfa, Bool.and_eq_true] at h
              simp only [push0L]
              have hrest : validLDfa false rest = true := by simpa using h.2
              exact validLDfa_pushL_L01 1 (by decide) hrest
          | succ d' =>
              simp only [validLDfa, Bool.and_eq_true] at h
              have hr : validLDfa (if d' % 2 == 0 then true else false) rest = true := by
                by_cases hp : d' % 2 = 0
                · have h1 : (d' + 1) % 2 ≠ 0 := by omega
                  simpa [hp, h1] using h.2
                · have h1 : (d' + 1) % 2 = 0 := by omega
                  simpa [hp, h1] using h.2
              cases rest with
              | nil => simp [push0L, validLDfa]
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  have hne : TokR.L1 ≠ tg := by simpa [bne_iff_ne] using h.1
                  have hne' : (TokR.L1 != tg) = true := by simp [hne]
                  simpa [push0L, validLDfa, hne'] using hr
      | L01 =>
          simp only [validLDfa, Bool.and_eq_true] at h
          cases d with
          | zero =>
              cases rest with
              | nil => simp [push0L, pushL, validLDfa]
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L001 => simpa [push0L, pushL, validLDfa] using h.2
                  | L01 => simp at h
                  | L1 | L0001 => simpa [push0L, pushL, validLDfa] using h.2
          | succ d' =>
              cases rest with
              | nil => simp [push0L, validLDfa]
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg <;> simpa [push0L, validLDfa] using h
      | L001 =>
          simp only [validLDfa, Bool.and_eq_true] at h
          cases d with
          | zero =>
              cases rest with
              | nil => simp [push0L, pushL, validLDfa]
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L0001 => simpa [push0L, pushL, validLDfa] using h.2
                  | L001 => simp at h
                  | L1 | L01 => simpa [push0L, pushL, validLDfa] using h.2
          | succ d' =>
              cases rest with
              | nil => simp [push0L, validLDfa]
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg <;> simpa [push0L, validLDfa] using h

def notL0001 : List (TokR × ℕ) → Prop
  | (.L0001, _) :: _ => False
  | _ => True

theorem enc_push0L {L : List (TokR × ℕ)} (hn3 : notL0001 L) :
    encCounterHalf specR (push0L L) = (0 : Fin 2) >> encCounterHalf specR L := by
  cases L with
  | nil => simp [push0L, encL_nil, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0001 => exact False.elim hn3
      | L1 =>
          cases d with
          | zero =>
              rw [push0L, enc_pushL, encL_L1]
              simp [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append]
          | succ d' =>
              rw [push0L, encL_L01, encL_L1, encL_L1, list_pow_one, pow1_succ, pow1_succ, pow1_succ]
              simp [ListBlank.append]
      | L01 =>
          cases d with
          | zero =>
              rw [push0L, enc_pushL, encL_L01]
              simp [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append]
          | succ d' =>
              rw [push0L, encL_L001, encL_L01, encL_L01, list_pow_one, list_pow_01_succ, list_pow_01_succ, list_pow_01_succ]
              simp [ListBlank.append]
      | L001 =>
          cases d with
          | zero =>
              rw [push0L, enc_pushL, encL_L001]
              simp [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append]
          | succ d' =>
              rw [push0L, encL_L0001, encL_L001, encL_L001, list_pow_one, list_pow_001_succ, list_pow_001_succ, list_pow_001_succ]
              simp [ListBlank.append]

theorem validARL_push0L_validCL {L : List (TokR × ℕ)} (h : validARL L = true) :
    (validLDfa false (push0L L) || validLDfa true (push0L L)) = true := by
  have hf : validLDfa false (push0L L) = true := by
    cases L with
    | nil => simp [validARL] at h
    | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t with
        | L001 | L0001 => simp [validARL] at h
        | L1 =>
            cases d with
            | succ _ => simp [validARL] at h
            | zero =>
                cases rest with
                | nil => rfl
                | cons g rs =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L1 | L0001 => simp [validARL] at h
                    | L01 => simpa [push0L, pushL, validARL, validLDfa] using h
                    | L001 => simpa [push0L, pushL, validARL, validLDfa] using h
        | L01 =>
            cases d with
            | zero =>
                cases rest with
                | nil => rfl
                | cons g rs =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L01 => simp [validARL, validLDfa] at h
                    | L001 => simpa [push0L, pushL, validARL, validLDfa] using h
                    | L1 | L0001 => simpa [push0L, pushL, validARL, validLDfa] using h
            | succ d' =>
                simp only [validARL] at h
                cases rest with
                | nil => simp [push0L, validLDfa]
                | cons g rs =>
                    rcases g with ⟨tg, dg⟩
                    cases tg <;> simpa [push0L, validLDfa] using h
  simp [hf]

theorem validARL_L1_push0L {L : List (TokR × ℕ)} (h : validARL L = true) :
    validARL (pushL .L1 1 (push0L L)) = true := by
  cases L with
  | nil => simp [validARL] at h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 | L0001 => simp [validARL] at h
      | L1 =>
          cases d with
          | succ _ => simp [validARL] at h
          | zero =>
              cases rest with
              | nil => rfl
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L1 | L0001 => simp [validARL] at h
                  | L01 => simpa [push0L, pushL, validARL, validLDfa] using h
                  | L001 => simpa [push0L, pushL, validARL, validLDfa] using h
      | L01 =>
          cases d with
          | zero =>
              cases rest with
              | nil => rfl
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L01 => simp [validARL, validLDfa] at h
                  | L001 => simpa [push0L, pushL, validARL, validLDfa] using h
                  | L1 | L0001 => simpa [push0L, pushL, validARL, validLDfa] using h
          | succ d' =>
              simp only [validARL] at h
              cases rest with
              | nil => rfl
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg <;> simpa [push0L, pushL, validARL, validLDfa] using h

theorem validARL_L1_L01_push0L (cnt : ℕ) (hc : 1 ≤ cnt) {L : List (TokR × ℕ)} (h : validARL L = true) :
    validARL (pushL .L1 1 (pushL .L01 cnt (push0L L))) = true := by
  have hp0 : validLDfa false (push0L L) = true := by
    have hv := validARL_L1_push0L h
    cases hp : push0L L with
    | nil => rfl
    | cons f rest =>
        rw [hp] at hv; rcases f with ⟨t, d⟩
        cases t with
        | L1 | L0001 => simp [pushL, validARL] at hv
        | L01 => simpa [pushL, validARL] using hv
        | L001 => simpa [pushL, validARL] using hv
  obtain ⟨c, rfl⟩ : ∃ c, cnt = c + 1 := ⟨cnt - 1, by omega⟩
  have h1 := validLDfa_pushL_L01 (c + 1) (by omega) (b := false) hp0
  cases hp : push0L L with
  | nil =>
      rw [hp] at h1
      simpa [pushL, validARL] using h1
  | cons x xs =>
      rw [hp] at h1
      rcases x with ⟨tx, dx⟩
      cases tx <;> simpa [pushL, validARL] using h1

theorem validARL_not_L0001 {L : List (TokR × ℕ)} (h : validARL L = true) :
    notL0001 L := by
  cases L with
  | nil => simp [validARL] at h
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | trivial | simp [validARL] at h

theorem validARL_push0L_bl_hu {L : List (TokR × ℕ)} (h : validARL L = true) :
    stackRecordBitLen specR (push0L L) = stackRecordBitLen specR L + 1 ∧
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 3 ∧ CounterHalfUpdate specR L (push0L L) rd wr p := by
  cases L with
  | nil => simp [validARL] at h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 | L0001 => simp [validARL] at h
      | L1 =>
          cases d with
          | succ _ => simp [validARL] at h
          | zero =>
              refine ⟨by rw [push0L, bl_pushL]; simp [stackRecordBitLen, recLenL_L1, specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001]; omega, ?_⟩
              cases rest with
              | nil =>
                  refine ⟨1, 2, false, by decide, by decide, ?_⟩
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                    hu_caseA specR [(.L1, 0)] [(.L01, 0)] []
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L01 =>
                      refine ⟨1, 2, false, by decide, by decide, ?_⟩
                      have hu := hu_caseB specR [(.L1, 0)] [] rs .L01 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, specL_stride, bodyLenL_L01, h1, h2, hd] using hu
                  | L1 =>
                      refine ⟨1, 2, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L01, 0)] ((.L1, dg) :: rs)
                  | L001 =>
                      refine ⟨1, 2, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L01, 0)] ((.L001, dg) :: rs)
                  | L0001 =>
                      refine ⟨1, 2, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L01, 0)] ((.L0001, dg) :: rs)
      | L01 =>
          cases d with
          | zero =>
              refine ⟨by rw [push0L, bl_pushL]; simp [stackRecordBitLen, recLenL_L01, specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001]; omega, ?_⟩
              cases rest with
              | nil =>
                  refine ⟨2, 3, false, by decide, by decide, ?_⟩
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001] using
                    hu_caseA specR [(.L01, 0)] [(.L001, 0)] []
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L001 =>
                      refine ⟨2, 3, false, by decide, by decide, ?_⟩
                      have hu := hu_caseB specR [(.L01, 0)] [] rs .L001 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, specL_stride, bodyLenL_L001, h1, h2, hd] using hu
                  | L1 =>
                      refine ⟨2, 3, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001] using
                        hu_caseA specR [(.L01, 0)] [(.L001, 0)] ((.L1, dg) :: rs)
                  | L01 =>
                      refine ⟨2, 3, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001] using
                        hu_caseA specR [(.L01, 0)] [(.L001, 0)] ((.L01, dg) :: rs)
                  | L0001 =>
                      refine ⟨2, 3, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001] using
                        hu_caseA specR [(.L01, 0)] [(.L001, 0)] ((.L0001, dg) :: rs)
          | succ d' =>
              refine ⟨by simp [push0L, stackRecordBitLen, recLenL_L01, recLenL_L001]; omega, ?_⟩
              refine ⟨2, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by decide, by decide, ?_⟩
              have hu := hu_caseB specR [] [(.L001, 0)] rest .L01 (d' + 1) d' (by decide)
              have h1 : (d' + 1) - d' = 1 := by omega
              have h2 : d' - (d' + 1) = 0 := by omega
              simpa [push0L, stackRecordBitLen, recLenL_L001, specL_stride, bodyLenL_L01, h1, h2] using hu

theorem validARL_pushL_prefix_push0L (t_pref : List (TokR × ℕ)) {L : List (TokR × ℕ)} (h : validARL L = true)
    (hn : match push0L L with | [] => False | _ :: _ => True) : True := trivial

-- Helper for `pushL .L1 1 (push0L L)`, `pushL .L01 1 (pushL .L1 1 (push0L L))`, `pushL .L1 1 (pushL .L01 (d₂+1) (push0L L))`, `push0L (pushL .L1 1 (push0L L))`!
theorem hu_L_L1_push0L {L : List (TokR × ℕ)} (h : validARL L = true) :
    stackRecordBitLen specR (pushL .L1 1 (push0L L)) = stackRecordBitLen specR L + 2 ∧
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 4 ∧ CounterHalfUpdate specR L (pushL .L1 1 (push0L L)) rd wr p := by
  have ⟨hbl, _⟩ := validARL_push0L_bl_hu h
  refine ⟨by rw [bl_pushL, hbl]; simp [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001]; try omega, ?_⟩
  cases L with
  | nil => simp [validARL] at h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 | L0001 => simp [validARL] at h
      | L1 =>
          cases d with
          | succ _ => simp [validARL] at h
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨1, 3, false, by decide, by decide, ?_⟩
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                    hu_caseA specR [(.L1, 0)] [(.L1, 0), (.L01, 0)] []
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L01 =>
                      refine ⟨1, 3, false, by decide, by decide, ?_⟩
                      have hu := hu_caseB specR [(.L1, 0)] [(.L1, 0)] rs .L01 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, specL_stride, bodyLenL_L01, h1, h2, hd] using hu
                  | L1 =>
                      refine ⟨1, 3, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L1, 0), (.L01, 0)] ((.L1, dg) :: rs)
                  | L001 =>
                      refine ⟨1, 3, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L1, 0), (.L01, 0)] ((.L001, dg) :: rs)
                  | L0001 =>
                      refine ⟨1, 3, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L1, 0), (.L01, 0)] ((.L0001, dg) :: rs)
      | L01 =>
          cases d with
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨2, 4, false, by decide, by decide, ?_⟩
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001, recLenL_L1] using
                    hu_caseA specR [(.L01, 0)] [(.L1, 0), (.L001, 0)] []
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L001 =>
                      refine ⟨2, 4, false, by decide, by decide, ?_⟩
                      have hu := hu_caseB specR [(.L01, 0)] [(.L1, 0)] rs .L001 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, specL_stride, bodyLenL_L001, h1, h2, hd] using hu
                  | L1 =>
                      refine ⟨2, 4, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001, recLenL_L1] using
                        hu_caseA specR [(.L01, 0)] [(.L1, 0), (.L001, 0)] ((.L1, dg) :: rs)
                  | L01 =>
                      refine ⟨2, 4, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001, recLenL_L1] using
                        hu_caseA specR [(.L01, 0)] [(.L1, 0), (.L001, 0)] ((.L01, dg) :: rs)
                  | L0001 =>
                      refine ⟨2, 4, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001, recLenL_L1] using
                        hu_caseA specR [(.L01, 0)] [(.L1, 0), (.L001, 0)] ((.L0001, dg) :: rs)
          | succ d' =>
              refine ⟨2, 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by decide, by decide, ?_⟩
              have hu := hu_caseB specR [] [(.L1, 0), (.L001, 0)] rest .L01 (d' + 1) d' (by decide)
              have h1 : (d' + 1) - d' = 1 := by omega
              have h2 : d' - (d' + 1) = 0 := by omega
              simpa [push0L, pushL, stackRecordBitLen, recLenL_L001, recLenL_L1, specL_stride, bodyLenL_L01, h1, h2] using hu

theorem push0L_L1_push0L_eq {L : List (TokR × ℕ)} (h : validARL L = true) :
    push0L (pushL .L1 1 (push0L L)) = pushL .L01 1 (push0L L) := by
  have hp : match push0L L with | (.L1, _) :: _ => False | [] => False | _ => True := by
    cases L with
    | nil => simp [validARL] at h
    | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t with
        | L001 | L0001 => simp [validARL] at h
        | L1 =>
            cases d with
            | succ _ => simp [validARL] at h
            | zero =>
                cases rest with
                | nil => trivial
                | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> trivial
        | L01 =>
            cases d with
            | zero =>
                cases rest with
                | nil => trivial
                | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> trivial
            | succ _ => trivial
  cases hq : push0L L with
  | nil => rw [hq] at hp; exact False.elim hp
  | cons g rs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | L1 => rw [hq] at hp; exact False.elim hp
      | L01 | L001 | L0001 => simp [pushL, push0L]

theorem hu_L_L01_cnt_push0L (k : ℕ) {L : List (TokR × ℕ)} (h : validARL L = true) :
    stackRecordBitLen specR (pushL .L01 (k + 1) (push0L L)) = stackRecordBitLen specR L + 2 * (k + 1) + 1 ∧
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 2 * k + 5 ∧
      CounterHalfUpdate specR L (pushL .L01 (k + 1) (push0L L)) rd wr p := by
  have ⟨hbl, _⟩ := validARL_push0L_bl_hu h
  refine ⟨by rw [bl_pushL, hbl]; simp [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001]; try omega, ?_⟩
  cases L with
  | nil => simp [validARL] at h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 | L0001 => simp [validARL] at h
      | L1 =>
          cases d with
          | succ _ => simp [validARL] at h
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨1, 2 * (k + 2), false, by decide, by omega, ?_⟩
                  have hu := hu_caseA specR [(.L1, 0)] [(.L01, k + 1)] []
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01, show 0 + k + 1 = k + 1 by omega] using hu
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L01 =>
                      refine ⟨1, 2 * (k + 2), false, by decide, by omega, ?_⟩
                      have hu := hu_caseB specR [(.L1, 0)] [] rs .L01 dg (dg + 1 + k + 1) (by decide)
                      have h1 : dg - (dg + 1 + k + 1) = 0 := by omega
                      have h2 : dg + 1 + k + 1 - dg = k + 2 := by omega
                      have hd : decide (dg + 1 + k + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      have heq : (dg + 0 + 1) + k + 1 = dg + 1 + k + 1 := by omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, specL_stride, bodyLenL_L01, h1, h2, hd, heq,
                        show (k + 2) * 2 = 2 * (k + 2) by omega] using hu
                  | L1 =>
                      refine ⟨1, 2 * (k + 2), false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L1, 0)] [(.L01, k + 1)] ((.L1, dg) :: rs)
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01, show 0 + k + 1 = k + 1 by omega] using hu
                  | L001 =>
                      refine ⟨1, 2 * (k + 2), false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L1, 0)] [(.L01, k + 1)] ((.L001, dg) :: rs)
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01, show 0 + k + 1 = k + 1 by omega] using hu
                  | L0001 =>
                      refine ⟨1, 2 * (k + 2), false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L1, 0)] [(.L01, k + 1)] ((.L0001, dg) :: rs)
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01, show 0 + k + 1 = k + 1 by omega] using hu
      | L01 =>
          cases d with
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨2, 2 * (k + 1) + 3, false, by decide, by omega, ?_⟩
                  have hu := hu_caseA specR [(.L01, 0)] [(.L01, k), (.L001, 0)] []
                  have hbl_v : stackRecordBitLen specR [(.L01, k), (.L001, 0)] = 2 * (k + 1) + 3 := by
                    simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                  rw [hbl_v] at hu
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L001 =>
                      refine ⟨2, 2 * (k + 1) + 3, false, by decide, by omega, ?_⟩
                      have hu := hu_caseB specR [(.L01, 0)] [(.L01, k)] rs .L001 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, specL_stride, bodyLenL_L001, h1, h2, hd] using hu
                  | L1 =>
                      refine ⟨2, 2 * (k + 1) + 3, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L01, 0)] [(.L01, k), (.L001, 0)] ((.L1, dg) :: rs)
                      have hbl_v : stackRecordBitLen specR [(.L01, k), (.L001, 0)] = 2 * (k + 1) + 3 := by
                        simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                      rw [hbl_v] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
                  | L01 =>
                      refine ⟨2, 2 * (k + 1) + 3, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L01, 0)] [(.L01, k), (.L001, 0)] ((.L01, dg) :: rs)
                      have hbl_v : stackRecordBitLen specR [(.L01, k), (.L001, 0)] = 2 * (k + 1) + 3 := by
                        simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                      rw [hbl_v] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
                  | L0001 =>
                      refine ⟨2, 2 * (k + 1) + 3, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L01, 0)] [(.L01, k), (.L001, 0)] ((.L0001, dg) :: rs)
                      have hbl_v : stackRecordBitLen specR [(.L01, k), (.L001, 0)] = 2 * (k + 1) + 3 := by
                        simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                      rw [hbl_v] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
          | succ d' =>
              refine ⟨2, 2 * (k + 1) + 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by decide, by omega, ?_⟩
              have hu := hu_caseB specR [] [(.L01, k), (.L001, 0)] rest .L01 (d' + 1) d' (by decide)
              have h1 : (d' + 1) - d' = 1 := by omega
              have h2 : d' - (d' + 1) = 0 := by omega
              have hbl_v : stackRecordBitLen specR [(.L01, k), (.L001, 0)] = 2 * (k + 1) + 3 := by
                simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
              simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L001, specL_stride, bodyLenL_L01, h1, h2, hbl_v] using hu

theorem hu_L_L1_L01_push0L (k : ℕ) {L : List (TokR × ℕ)} (h : validARL L = true) :
    stackRecordBitLen specR (pushL .L1 1 (pushL .L01 (k + 1) (push0L L))) =
      stackRecordBitLen specR L + 2 * (k + 1) + 2 ∧
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 2 * k + 6 ∧
      CounterHalfUpdate specR L (pushL .L1 1 (pushL .L01 (k + 1) (push0L L))) rd wr p := by
  have ⟨hbl, _⟩ := hu_L_L01_cnt_push0L k h
  refine ⟨by rw [bl_pushL, hbl]; simp [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001]; try omega, ?_⟩
  cases L with
  | nil => simp [validARL] at h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 | L0001 => simp [validARL] at h
      | L1 =>
          cases d with
          | succ _ => simp [validARL] at h
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨1, 2 * k + 5, false, by decide, by omega, ?_⟩
                  have hu := hu_caseA specR [(.L1, 0)] [(.L1, 0), (.L01, k + 1)] []
                  have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k + 1)] = 2 * k + 5 := by
                    simp [stackRecordBitLen, recLenL_L1, recLenL_L01]; omega
                  rw [hv] at hu
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, show 0 + k + 1 = k + 1 by omega] using hu
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L01 =>
                      refine ⟨1, 2 * k + 5, false, by decide, by omega, ?_⟩
                      have hu := hu_caseB specR [(.L1, 0)] [(.L1, 0)] rs .L01 dg (dg + 1 + k + 1) (by decide)
                      have h1 : dg - (dg + 1 + k + 1) = 0 := by omega
                      have h2 : dg + 1 + k + 1 - dg = k + 2 := by omega
                      have hd : decide (dg + 1 + k + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      have heq : (dg + 0 + 1) + k + 1 = dg + 1 + k + 1 := by omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, specL_stride, bodyLenL_L01, h1, h2, hd, heq,
                        show 1 + (k + 2) * 2 = 2 * k + 5 by omega] using hu
                  | L1 =>
                      refine ⟨1, 2 * k + 5, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L1, 0)] [(.L1, 0), (.L01, k + 1)] ((.L1, dg) :: rs)
                      have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k + 1)] = 2 * k + 5 := by
                        simp [stackRecordBitLen, recLenL_L1, recLenL_L01]; omega
                      rw [hv] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, show 0 + k + 1 = k + 1 by omega] using hu
                  | L001 =>
                      refine ⟨1, 2 * k + 5, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L1, 0)] [(.L1, 0), (.L01, k + 1)] ((.L001, dg) :: rs)
                      have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k + 1)] = 2 * k + 5 := by
                        simp [stackRecordBitLen, recLenL_L1, recLenL_L01]; omega
                      rw [hv] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, show 0 + k + 1 = k + 1 by omega] using hu
                  | L0001 =>
                      refine ⟨1, 2 * k + 5, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L1, 0)] [(.L1, 0), (.L01, k + 1)] ((.L0001, dg) :: rs)
                      have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k + 1)] = 2 * k + 5 := by
                        simp [stackRecordBitLen, recLenL_L1, recLenL_L01]; omega
                      rw [hv] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, show 0 + k + 1 = k + 1 by omega] using hu
      | L01 =>
          cases d with
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨2, 2 * k + 6, false, by decide, by omega, ?_⟩
                  have hu := hu_caseA specR [(.L01, 0)] [(.L1, 0), (.L01, k), (.L001, 0)] []
                  have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k), (.L001, 0)] = 2 * k + 6 := by
                    simp [stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001]; omega
                  rw [hv] at hu
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L001 =>
                      refine ⟨2, 2 * k + 6, false, by decide, by omega, ?_⟩
                      have hu := hu_caseB specR [(.L01, 0)] [(.L1, 0), (.L01, k)] rs .L001 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k)] = 2 * k + 3 := by
                        simp [stackRecordBitLen, recLenL_L1, recLenL_L01]; omega
                      rw [hv] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, specL_stride, bodyLenL_L001, h1, h2, hd,
                        show 2 * k + 3 + 3 = 2 * k + 6 by omega] using hu
                  | L1 =>
                      refine ⟨2, 2 * k + 6, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L01, 0)] [(.L1, 0), (.L01, k), (.L001, 0)] ((.L1, dg) :: rs)
                      have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k), (.L001, 0)] = 2 * k + 6 := by
                        simp [stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001]; omega
                      rw [hv] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
                  | L01 =>
                      refine ⟨2, 2 * k + 6, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L01, 0)] [(.L1, 0), (.L01, k), (.L001, 0)] ((.L01, dg) :: rs)
                      have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k), (.L001, 0)] = 2 * k + 6 := by
                        simp [stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001]; omega
                      rw [hv] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
                  | L0001 =>
                      refine ⟨2, 2 * k + 6, false, by decide, by omega, ?_⟩
                      have hu := hu_caseA specR [(.L01, 0)] [(.L1, 0), (.L01, k), (.L001, 0)] ((.L0001, dg) :: rs)
                      have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k), (.L001, 0)] = 2 * k + 6 := by
                        simp [stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001]; omega
                      rw [hv] at hu
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
          | succ d' =>
              refine ⟨2, 2 * k + 6, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by decide, by omega, ?_⟩
              have hu := hu_caseB specR [] [(.L1, 0), (.L01, k), (.L001, 0)] rest .L01 (d' + 1) d' (by decide)
              have h1 : (d' + 1) - d' = 1 := by omega
              have h2 : d' - (d' + 1) = 0 := by omega
              have hv : stackRecordBitLen specR [(.L1, 0), (.L01, k), (.L001, 0)] = 2 * k + 6 := by
                simp [stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_L001]; omega
              rw [hv] at hu
              simpa [push0L, pushL, stackRecordBitLen, specL_stride, bodyLenL_L01, h1, h2] using hu

theorem hu_L_L01_L1_push0L {L : List (TokR × ℕ)} (h : validARL L = true) :
    stackRecordBitLen specR (pushL .L01 1 (pushL .L1 1 (push0L L))) =
      stackRecordBitLen specR L + 4 ∧
    ∃ rd wr p, rd ≤ 2 ∧ wr ≤ 6 ∧
      CounterHalfUpdate specR L (pushL .L01 1 (pushL .L1 1 (push0L L))) rd wr p := by
  have ⟨hbl, _⟩ := hu_L_L1_push0L h
  refine ⟨by rw [bl_pushL, hbl]; simp [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001]; try omega, ?_⟩
  cases L with
  | nil => simp [validARL] at h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 | L0001 => simp [validARL] at h
      | L1 =>
          cases d with
          | succ _ => simp [validARL] at h
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨1, 5, false, by decide, by decide, ?_⟩
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                    hu_caseA specR [(.L1, 0)] [(.L01, 0), (.L1, 0), (.L01, 0)] []
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L01 =>
                      refine ⟨1, 5, false, by decide, by decide, ?_⟩
                      have hu := hu_caseB specR [(.L1, 0)] [(.L01, 0), (.L1, 0)] rs .L01 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01, specL_stride, bodyLenL_L01, h1, h2, hd] using hu
                  | L1 =>
                      refine ⟨1, 5, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L01, 0), (.L1, 0), (.L01, 0)] ((.L1, dg) :: rs)
                  | L001 =>
                      refine ⟨1, 5, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L01, 0), (.L1, 0), (.L01, 0)] ((.L001, dg) :: rs)
                  | L0001 =>
                      refine ⟨1, 5, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L1, recLenL_L01] using
                        hu_caseA specR [(.L1, 0)] [(.L01, 0), (.L1, 0), (.L01, 0)] ((.L0001, dg) :: rs)
      | L01 =>
          cases d with
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨2, 6, false, by decide, by decide, ?_⟩
                  simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001] using
                    hu_caseA specR [(.L01, 0)] [(.L01, 0), (.L1, 0), (.L001, 0)] []
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L001 =>
                      refine ⟨2, 6, false, by decide, by decide, ?_⟩
                      have hu := hu_caseB specR [(.L01, 0)] [(.L01, 0), (.L1, 0)] rs .L001 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, specL_stride, bodyLenL_L001, h1, h2, hd] using hu
                  | L1 =>
                      refine ⟨2, 6, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001] using
                        hu_caseA specR [(.L01, 0)] [(.L01, 0), (.L1, 0), (.L001, 0)] ((.L1, dg) :: rs)
                  | L01 =>
                      refine ⟨2, 6, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001] using
                        hu_caseA specR [(.L01, 0)] [(.L01, 0), (.L1, 0), (.L001, 0)] ((.L01, dg) :: rs)
                  | L0001 =>
                      refine ⟨2, 6, false, by decide, by decide, ?_⟩
                      simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001] using
                        hu_caseA specR [(.L01, 0)] [(.L01, 0), (.L1, 0), (.L001, 0)] ((.L0001, dg) :: rs)
          | succ d' =>
              refine ⟨2, 6, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by decide, by decide, ?_⟩
              have hu := hu_caseB specR [] [(.L01, 0), (.L1, 0), (.L001, 0)] rest .L01 (d' + 1) d' (by decide)
              have h1 : (d' + 1) - d' = 1 := by omega
              have h2 : d' - (d' + 1) = 0 := by omega
              simpa [push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001, specL_stride, bodyLenL_L01, h1, h2] using hu

-- `pushRRaw`, `pushR01`, `pushR001`, `pushR101`, `pushR1` properties
theorem enc_pushRRaw (t : TokL) (cnt : ℕ) (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushRRaw t cnt R) =
      ((specL.body t) ^ cnt) +> encCounterHalf specL R := by
  cases cnt with
  | zero => simp [pushRRaw, list_pow_zero, ListBlank.append]
  | succ c =>
      cases R with
      | nil => cases t <;> simp [pushRRaw, encR_R0, encR_R1, encR_R01, encR_R001, encR_R101, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101]
      | cons f rest =>
          rcases f with ⟨t', d⟩
          by_cases he : t' = t
          · subst he
            cases t' <;> simp [pushRRaw, encR_R0, encR_R1, encR_R01, encR_R001, encR_R101, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101,
              show d + c + 1 + 1 = (c + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          · have hbeq : (t' == t) = false := beq_false_of_ne he
            cases t <;> simp [pushRRaw, hbeq, encR_R0, encR_R1, encR_R01, encR_R001, encR_R101, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101]

theorem bl_pushRRaw (t : TokL) (cnt : ℕ) (R : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushRRaw t cnt R) =
      stackRecordBitLen specL R + cnt * (specL.body t).length := by
  cases cnt with
  | zero => simp [pushRRaw]
  | succ c =>
      cases R with
      | nil =>
          cases t <;> simp [pushRRaw, stackRecordBitLen, recLenR_R0, recLenR_R1, recLenR_R01, recLenR_R001, recLenR_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> ring
      | cons f rest =>
          rcases f with ⟨t', d⟩
          by_cases he : t' = t
          · subst he
            cases t' <;> simp [pushRRaw, stackRecordBitLen, recLenR_R0, recLenR_R1, recLenR_R01, recLenR_R001, recLenR_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> ring
          · have hbeq : (t' == t) = false := beq_false_of_ne he
            cases t <;> simp [pushRRaw, hbeq, stackRecordBitLen, recLenR_R0, recLenR_R1, recLenR_R01, recLenR_R001, recLenR_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> ring

theorem hu_pushRRaw (t : TokL) (cnt : ℕ) (R : List (TokL × ℕ)) :
    CounterHalfUpdate specL R (pushRRaw t cnt R) 0 (cnt * (specL.body t).length) false := by
  cases cnt with
  | zero => simpa [pushRRaw] using hu_refl specL R
  | succ c =>
      cases R with
      | nil =>
          have h := hu_caseA specL [] [(t, c)] []
          have hlen : stackRecordBitLen specL [(t, c)] = (c + 1) * (specL.body t).length := by
            cases t <;> simp [stackRecordBitLen, recLenR_R0, recLenR_R1, recLenR_R01, recLenR_R001, recLenR_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> ring
          rw [hlen] at h; simpa [pushRRaw, stackRecordBitLen] using h
      | cons f rest =>
          rcases f with ⟨t', d⟩
          by_cases he : t' = t
          · subst he
            have h := hu_caseB specL [] [] rest t' d (d + c + 1) (by rw [specR_stride])
            have hd1 : d - (d + c + 1) = 0 := by omega
            have hd2 : d + c + 1 - d = c + 1 := by omega
            have hdec : decide (d + c + 1 < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
            simpa [pushRRaw, stackRecordBitLen, specR_stride, hd1, hd2, hdec] using h
          · have hbeq : (t' == t) = false := beq_false_of_ne he
            have h := hu_caseA specL [] [(t, c)] ((t', d) :: rest)
            have hlen : stackRecordBitLen specL [(t, c)] = (c + 1) * (specL.body t).length := by
              cases t <;> simp [stackRecordBitLen, recLenR_R0, recLenR_R1, recLenR_R01, recLenR_R001, recLenR_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> ring
            rw [hlen] at h; simpa [pushRRaw, hbeq, stackRecordBitLen] using h

theorem validR_pushR01 (cnt : ℕ) {R : List (TokL × ℕ)} (h : validR R = true) :
    validR (pushR01 cnt R) = true := by
  cases cnt with
  | zero => exact h
  | succ c =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t', d⟩
          cases t' with
          | R01 =>
              cases rest with
              | nil => rfl
              | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [pushR01, pushRRaw, validR] using h
          | R0 | R1 | R001 | R101 => simpa [pushR01, pushRRaw, validR] using h

theorem validR_pushR001 (cnt : ℕ) {R : List (TokL × ℕ)} (h : validR R = true) :
    validR (pushR001 cnt R) = true := by
  cases cnt with
  | zero => exact h
  | succ c =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t', d⟩
          cases t' with
          | R001 =>
              cases rest with
              | nil => rfl
              | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [pushR001, pushRRaw, validR] using h
          | R0 | R1 | R01 | R101 => simpa [pushR001, pushRRaw, validR] using h

theorem validR_pushR101 (cnt : ℕ) {R : List (TokL × ℕ)} (h : validR R = true) :
    validR (pushR101 cnt R) = true := by
  cases cnt with
  | zero => exact h
  | succ c =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t', d⟩
          cases t' with
          | R101 =>
              cases rest with
              | nil => rfl
              | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [pushR101, pushRRaw, validR] using h
          | R0 | R1 | R01 | R001 => simpa [pushR101, pushRRaw, validR] using h

theorem validR_pushR1_one {R : List (TokL × ℕ)} (h : validR R = true) :
    validR (pushR1 1 R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 =>
          cases d with
          | zero =>
              have hp1 : pushR1 1 ((.R01, 0) :: rest) = pushR101 1 rest := rfl
              rw [hp1]; exact validR_pushR101 1 (validR_tail h)
          | succ d' =>
              have hrt := validR_tail h
              have hv : validR ((.R01, d') :: rest) = true := by
                cases rest with | nil => rfl | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [validR] using h
              simpa [pushR1, pushRRaw, validR] using hv
      | R1 =>
          cases rest with
          | nil => rfl
          | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [pushR1, pushRRaw, validR] using h
      | R0 | R001 | R101 => simpa [pushR1, pushRRaw, validR] using h

def startsR1or101 : List (TokL × ℕ) → Prop
  | (.R1, _) :: _ => True
  | (.R101, _) :: _ => True
  | _ => False

theorem pushR1_one_starts_R1_or_R101 (R : List (TokL × ℕ)) :
    startsR1or101 (pushR1 1 R) := by
  cases R with
  | nil => trivial
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 =>
          cases d with
          | zero => cases rest with | nil => trivial | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> trivial
          | succ _ => trivial
      | R0 | R1 | R001 | R101 => trivial

theorem enc_pushR1_one (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushR1 1 R) = (1 : Fin 2) >> encCounterHalf specL R := by
  cases R with
  | nil => simp [pushR1, pushRRaw, encR_R1, list_pow_one, ListBlank.append]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 =>
          cases d with
          | zero =>
              rw [pushR1, pushRRaw, enc_pushRRaw, encR_R01]
              simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append]
          | succ d' =>
              rw [pushR1, pushRRaw, encR_R101, encR_R01, encR_R01, list_pow_one, list_pow_01_succ, list_pow_01_succ, list_pow_01_succ]
              simp [ListBlank.append]
      | R0 =>
          have := enc_pushRRaw .R1 1 ((.R0, d) :: rest)
          simpa [pushR1, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append] using this

      | R1 =>
          have := enc_pushRRaw .R1 1 ((.R1, d) :: rest)
          simpa [pushR1, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append] using this

      | R001 =>
          have := enc_pushRRaw .R1 1 ((.R001, d) :: rest)
          simpa [pushR1, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append] using this

      | R101 =>
          have := enc_pushRRaw .R1 1 ((.R101, d) :: rest)
          simpa [pushR1, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append] using this

theorem bl_pushR1_one (R : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushR1 1 R) = stackRecordBitLen specL R + 1 := by
  cases R with
  | nil => simp [pushR1, pushRRaw, stackRecordBitLen, recLenR_R1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 =>
          cases d with
          | zero =>
              have hp1 : pushR1 1 ((.R01, 0) :: rest) = pushRRaw .R101 1 rest := rfl
              rw [hp1, bl_pushRRaw]; simp [stackRecordBitLen, recLenR_R01, bodyLenR_R101]; omega
          | succ d' => simp [pushR1, pushRRaw, stackRecordBitLen, recLenR_R101, recLenR_R01]; omega
      | R0 =>
          have := bl_pushRRaw .R1 1 ((.R0, d) :: rest)
          simpa [pushR1, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] using this

      | R1 =>
          have := bl_pushRRaw .R1 1 ((.R1, d) :: rest)
          simpa [pushR1, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] using this

      | R001 =>
          have := bl_pushRRaw .R1 1 ((.R001, d) :: rest)
          simpa [pushR1, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] using this

      | R101 =>
          have := bl_pushRRaw .R1 1 ((.R101, d) :: rest)
          simpa [pushR1, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] using this

theorem validR_R0_pushR1_one (k : ℕ) (hk : 2 ≤ k) {R : List (TokL × ℕ)} (h : validR R = true) :
    validR ((.R0, k) :: pushR1 1 R) = true := by
  have hv := validR_pushR1_one h
  have hs := pushR1_one_starts_R1_or_R101 R
  cases hp : pushR1 1 R with
  | nil => rw [hp] at hs; exact False.elim hs
  | cons g rs =>
      rw [hp] at hs hv
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R1 => simp [validR, hk, hv]
      | R101 => simp [validR, hk, hv]
      | R0 | R01 | R001 => exact False.elim hs

theorem validR_push0kR (k : ℕ) {R : List (TokL × ℕ)} (h : validR R = true) :
    validR (push0kR k R) = true := by
  cases k with
  | zero => exact h
  | succ k' =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          have hrt := validR_tail h
          cases t with
          | R0 =>
              cases rest with
              | nil => simp [validR] at h
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R1 => simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h; simp [push0kR, validR, h.2]; omega
                  | R101 => simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h; simp [push0kR, validR, h.2]; omega
                  | R0 | R01 | R001 => simp [validR] at h
          | R1 =>
              match k' with
              | 0 =>
                  cases d with
                  | zero => simpa [push0kR] using validR_pushR01 1 hrt
                  | succ d' =>
                      have hv : validR ((.R1, d') :: rest) = true := by
                        cases rest with | nil => rfl | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [validR] using h
                      simpa [push0kR, validR] using hv
              | 1 =>
                  cases d with
                  | zero => simpa [push0kR] using validR_pushR001 1 hrt
                  | succ d' =>
                      have hv : validR ((.R1, d') :: rest) = true := by
                        cases rest with | nil => rfl | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [validR] using h
                      simpa [push0kR, validR] using hv
              | m + 2 => simpa [push0kR, validR] using h
          | R101 =>
              match k' with
              | 0 =>
                  cases d with
                  | zero => simpa [push0kR] using validR_pushR01 2 hrt
                  | succ d' =>
                      have hv : validR ((.R101, d') :: rest) = true := by
                        cases rest with | nil => rfl | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [validR] using h
                      simpa [push0kR, validR] using hv
              | 1 =>
                  cases d with
                  | zero => simpa [push0kR] using validR_pushR001 1 (validR_pushR01 1 hrt)
                  | succ d' =>
                      have hv : validR ((.R101, d') :: rest) = true := by
                        cases rest with | nil => rfl | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [validR] using h
                      simpa [push0kR, validR] using hv
              | m + 2 => simpa [push0kR, validR] using h
          | R01 =>
              match k' with
              | 0 =>
                  cases d with
                  | zero => simpa [push0kR] using validR_pushR001 1 hrt
                  | succ d' =>
                      have hv : validR ((.R01, d') :: rest) = true := by
                        cases rest with | nil => rfl | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [validR] using h
                      simpa [push0kR, validR] using hv
              | m + 1 =>
                  cases d with
                  | zero => exact validR_R0_pushR1_one (m + 2) (by omega) hrt
                  | succ d' =>
                      have hv : validR ((.R01, d') :: rest) = true := by
                        cases rest with | nil => rfl | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [validR] using h
                      exact validR_R0_pushR1_one (m + 2) (by omega) hv
          | R001 =>
              cases d with
              | zero => exact validR_R0_pushR1_one (k' + 2) (by omega) hrt
              | succ d' =>
                  have hv : validR ((.R001, d') :: rest) = true := by
                    cases rest with | nil => rfl | cons g rs => rcases g with ⟨tg, _⟩; cases tg <;> simpa [validR] using h
                  simpa [push0kR, validR] using hv

theorem enc_push0kR (k : ℕ) (R : List (TokL × ℕ)) :
    encCounterHalf specL (push0kR k R) =
      (([0] : List (Fin 2)) ^ k) +> encCounterHalf specL R := by
  cases k with
  | zero => simp [push0kR, list_pow_zero, ListBlank.append]
  | succ k' =>
      cases R with
      | nil => simp [push0kR, encR_nil, pow0_default]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              have hp0 : push0kR (k' + 1) ((.R0, d) :: rest) = (.R0, d + (k' + 1)) :: rest := rfl
              rw [hp0, encR_R0, encR_R0, show d + (k' + 1) + 1 = (k' + 1) + (d + 1) by omega,
                  list_pow_add, append_assoc_lb]
          | R1 =>
              match k' with
              | 0 =>
                  cases d with
                  | zero =>
                      rw [push0kR, pushR01, enc_pushRRaw, encR_R1]
                      simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append]
                  | succ d' =>
                      rw [push0kR, encR_R01, encR_R1, encR_R1, pow0_succ, pow1_succ, pow1_succ, pow1_succ, list_pow_zero, list_pow_one]
                      simp [ListBlank.append]
              | 1 =>
                  cases d with
                  | zero =>
                      rw [push0kR, pushR001, enc_pushRRaw, encR_R1]
                      simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, pow0_succ, list_pow_zero, ListBlank.append]
                  | succ d' =>
                      rw [push0kR, encR_R001, encR_R1, encR_R1, pow0_succ, pow0_succ, pow1_succ, pow1_succ, pow1_succ, list_pow_zero, list_pow_one]
                      simp [ListBlank.append]
              | m + 2 =>
                  rw [push0kR, encR_R0]
          | R101 =>
              match k' with
              | 0 =>
                  cases d with
                  | zero =>
                      rw [push0kR, pushR01, enc_pushRRaw, encR_R101]
                      simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_succ_left, list_pow_zero, ListBlank.append]
                  | succ d' =>
                      rw [push0kR, encR_R01, encR_R101, encR_R101, pow0_succ, list_pow_zero, list_pow_101_succ, list_pow_101_succ, list_pow_101_succ]
                      simp [list_pow_succ_left, list_pow_zero, ListBlank.append]
              | 1 =>
                  cases d with
                  | zero =>
                      rw [push0kR, pushR001, pushR01, enc_pushRRaw, enc_pushRRaw, encR_R101]
                      simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_succ_left, list_pow_zero, ListBlank.append]
                  | succ d' =>
                      rw [push0kR, encR_R001, encR_R01, encR_R101, encR_R101, pow0_succ, pow0_succ, list_pow_zero, list_pow_101_succ, list_pow_101_succ, list_pow_101_succ]
                      simp [list_pow_one, ListBlank.append]
              | m + 2 =>
                  rw [push0kR, encR_R0]
          | R01 =>
              match k' with
              | 0 =>
                  cases d with
                  | zero =>
                      rw [push0kR, pushR001, enc_pushRRaw, encR_R01]
                      simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append]
                  | succ d' =>
                      rw [push0kR, encR_R001, encR_R01, encR_R01, pow0_succ, list_pow_zero, list_pow_01_succ, list_pow_01_succ, list_pow_01_succ]
                      simp [list_pow_one, ListBlank.append]
              | m + 1 =>
                  cases d with
                  | zero =>
                      rw [push0kR, encR_R0, enc_pushR1_one, encR_R01, list_pow_one]
                      have : (([0] : List (Fin 2)) ^ (m + 2 + 1)) +> ((1 : Fin 2) >> encCounterHalf specL rest) =
                          (([0] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) := by
                        rw [show m + 2 + 1 = (m + 2) + 1 by omega, list_pow_add, append_assoc_lb]; rfl
                      simpa [ListBlank.append] using this
                  | succ d' =>
                      rw [push0kR, encR_R0, enc_pushR1_one]
                      have h1 : (([0] : List (Fin 2)) ^ (m + 2 + 1)) +> ((1 : Fin 2) >> encCounterHalf specL ((.R01, d') :: rest)) =
                          (([0] : List (Fin 2)) ^ (m + 2)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.R01, d') :: rest)) := by
                        rw [show m + 2 + 1 = (m + 2) + 1 by omega, list_pow_add, append_assoc_lb]; rfl
                      rw [h1, encR_R01, encR_R01, list_pow_01_succ, list_pow_01_succ, list_pow_01_succ, show m + 1 + 1 = m + 2 by omega]
          | R001 =>
              cases d with
              | zero =>
                  rw [push0kR, encR_R0, enc_pushR1_one, encR_R001, list_pow_one]
                  have : (([0] : List (Fin 2)) ^ (k' + 2 + 1)) +> ((1 : Fin 2) >> encCounterHalf specL rest) =
                      (([0] : List (Fin 2)) ^ (k' + 1)) +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) := by
                    rw [show k' + 2 + 1 = (k' + 1) + 2 by omega, list_pow_add, append_assoc_lb]; rfl
                  simpa [ListBlank.append] using this
              | succ d' =>
                  rw [push0kR, encR_R0, encR_R1, list_pow_one]
                  have h1 : (([0] : List (Fin 2)) ^ (k' + 2 + 1)) +> ((1 : Fin 2) >> encCounterHalf specL ((.R001, d') :: rest)) =
                      (([0] : List (Fin 2)) ^ (k' + 1)) +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.R001, d') :: rest)) := by
                    rw [show k' + 2 + 1 = (k' + 1) + 2 by omega, list_pow_add, append_assoc_lb]; rfl
                  rw [show ([1] : List (Fin 2)) +> encCounterHalf specL ((.R001, d') :: rest) = (1 : Fin 2) >> encCounterHalf specL ((.R001, d') :: rest) from rfl]
                  rw [h1, encR_R001, encR_R001, list_pow_001_succ, list_pow_001_succ, list_pow_001_succ]

theorem bl_append_r (u v : List (TokL × ℕ)) :
    stackRecordBitLen specL (u ++ v) = stackRecordBitLen specL u + stackRecordBitLen specL v := by
  induction u with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp [stackRecordBitLen, ih]; omega

-- Unified `CounterHalfUpdate` + bitlen lemma for `push0kR (k + 1) R`!
theorem hu_pushR1_one_any (u : List (TokL × ℕ)) (v : List (TokL × ℕ)) (R : List (TokL × ℕ)) :
    ∃ rd wr p, rd ≤ stackRecordBitLen specL u + 2 ∧ wr ≤ stackRecordBitLen specL v + 3 ∧
      CounterHalfUpdate specL (u ++ R) (v ++ pushR1 1 R) rd wr p := by
  cases R with
  | nil =>
      refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + 1, false, by omega, by omega, ?_⟩
      have h := hu_caseA specL u (v ++ [(.R1, 0)]) []
      have hlen : stackRecordBitLen specL (v ++ [(.R1, 0)]) = stackRecordBitLen specL v + 1 := by
        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R1]
      simpa [pushR1, pushRRaw, List.append_assoc, hlen] using h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + 1, false, by omega, by omega, ?_⟩
          have h := hu_caseB specL u v rest .R1 d (d + 1) (by decide)
          have h1 : d - (d + 1) = 0 := by omega
          have h2 : d + 1 - d = 1 := by omega
          have hd : decide (d + 1 < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
          simpa [pushR1, pushRRaw, specR_stride, bodyLenR_R1, h1, h2, hd] using h
      | R01 =>
          cases d with
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3, false, by omega, by omega, ?_⟩
                  have h := hu_caseA specL (u ++ [(.R01, 0)]) (v ++ [(.R101, 0)]) []
                  have hlu : stackRecordBitLen specL (u ++ [(.R01, 0)]) = stackRecordBitLen specL u + 2 := by
                    rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R01]
                  have hlv : stackRecordBitLen specL (v ++ [(.R101, 0)]) = stackRecordBitLen specL v + 3 := by
                    rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R101]
                  simpa [pushR1, pushRRaw, List.append_assoc, hlu, hlv] using h
              | cons g rs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R101 =>
                      refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3, false, by omega, by omega, ?_⟩
                      have h := hu_caseB specL (u ++ [(.R01, 0)]) v rs .R101 dg (dg + 1) (by decide)
                      have h1 : dg - (dg + 1) = 0 := by omega
                      have h2 : dg + 1 - dg = 1 := by omega
                      have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                      have hlu : stackRecordBitLen specL (u ++ [(.R01, 0)]) = stackRecordBitLen specL u + 2 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R01]
                      simpa [pushR1, pushRRaw, List.append_assoc, hlu, specR_stride, bodyLenR_R101, h1, h2, hd] using h
                  | R0 =>
                      refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3, false, by omega, by omega, ?_⟩
                      have h := hu_caseA specL (u ++ [(.R01, 0)]) (v ++ [(.R101, 0)]) ((.R0, dg) :: rs)
                      have hlu : stackRecordBitLen specL (u ++ [(.R01, 0)]) = stackRecordBitLen specL u + 2 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R01]
                      have hlv : stackRecordBitLen specL (v ++ [(.R101, 0)]) = stackRecordBitLen specL v + 3 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R101]
                      simpa [pushR1, pushRRaw, List.append_assoc, hlu, hlv] using h
                  | R1 =>
                      refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3, false, by omega, by omega, ?_⟩
                      have h := hu_caseA specL (u ++ [(.R01, 0)]) (v ++ [(.R101, 0)]) ((.R1, dg) :: rs)
                      have hlu : stackRecordBitLen specL (u ++ [(.R01, 0)]) = stackRecordBitLen specL u + 2 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R01]
                      have hlv : stackRecordBitLen specL (v ++ [(.R101, 0)]) = stackRecordBitLen specL v + 3 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R101]
                      simpa [pushR1, pushRRaw, List.append_assoc, hlu, hlv] using h
                  | R01 =>
                      refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3, false, by omega, by omega, ?_⟩
                      have h := hu_caseA specL (u ++ [(.R01, 0)]) (v ++ [(.R101, 0)]) ((.R01, dg) :: rs)
                      have hlu : stackRecordBitLen specL (u ++ [(.R01, 0)]) = stackRecordBitLen specL u + 2 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R01]
                      have hlv : stackRecordBitLen specL (v ++ [(.R101, 0)]) = stackRecordBitLen specL v + 3 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R101]
                      simpa [pushR1, pushRRaw, List.append_assoc, hlu, hlv] using h
                  | R001 =>
                      refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3, false, by omega, by omega, ?_⟩
                      have h := hu_caseA specL (u ++ [(.R01, 0)]) (v ++ [(.R101, 0)]) ((.R001, dg) :: rs)
                      have hlu : stackRecordBitLen specL (u ++ [(.R01, 0)]) = stackRecordBitLen specL u + 2 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R01]
                      have hlv : stackRecordBitLen specL (v ++ [(.R101, 0)]) = stackRecordBitLen specL v + 3 := by
                        rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R101]
                      simpa [pushR1, pushRRaw, List.append_assoc, hlu, hlv] using h
          | succ d' =>
              refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3,
                decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
              have h := hu_caseB specL u (v ++ [(.R101, 0)]) rest .R01 (d' + 1) d' (by decide)
              have h1 : (d' + 1) - d' = 1 := by omega
              have h2 : d' - (d' + 1) = 0 := by omega
              have hlv : stackRecordBitLen specL (v ++ [(.R101, 0)]) = stackRecordBitLen specL v + 3 := by
                rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R101]
              simpa [pushR1, pushRRaw, List.append_assoc, hlv, specR_stride, bodyLenR_R01, h1, h2] using h
      | R0 =>
          refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + 1, false, by omega, by omega, ?_⟩
          have h := hu_caseA specL u (v ++ [(.R1, 0)]) ((.R0, d) :: rest)
          have hlv : stackRecordBitLen specL (v ++ [(.R1, 0)]) = stackRecordBitLen specL v + 1 := by
            rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R1]
          simpa [pushR1, pushRRaw, List.append_assoc, hlv] using h

      | R001 =>
          refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + 1, false, by omega, by omega, ?_⟩
          have h := hu_caseA specL u (v ++ [(.R1, 0)]) ((.R001, d) :: rest)
          have hlv : stackRecordBitLen specL (v ++ [(.R1, 0)]) = stackRecordBitLen specL v + 1 := by
            rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R1]
          simpa [pushR1, pushRRaw, List.append_assoc, hlv] using h

      | R101 =>
          refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + 1, false, by omega, by omega, ?_⟩
          have h := hu_caseA specL u (v ++ [(.R1, 0)]) ((.R101, d) :: rest)
          have hlv : stackRecordBitLen specL (v ++ [(.R1, 0)]) = stackRecordBitLen specL v + 1 := by
            rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R1]
          simpa [pushR1, pushRRaw, List.append_assoc, hlv] using h

theorem bl_push0kR (k : ℕ) (R : List (TokL × ℕ)) :
    (R = [] ∧ push0kR k R = []) ∨
    stackRecordBitLen specL (push0kR k R) = stackRecordBitLen specL R + k := by
  cases k with
  | zero => cases R with | nil => left; exact ⟨rfl, rfl⟩ | cons _ _ => right; simp [push0kR]
  | succ k' =>
      cases R with
      | nil => left; exact ⟨rfl, rfl⟩
      | cons f rest =>
          right; rcases f with ⟨t, d⟩
          cases t with
          | R0 => simp [push0kR, stackRecordBitLen, recLenR_R0]; omega
          | R1 =>
              match k' with
              | 0 => cases d <;> simp [push0kR, pushR01, bl_pushRRaw, stackRecordBitLen, recLenR_R1, recLenR_R01, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> omega
              | 1 => cases d <;> simp [push0kR, pushR001, bl_pushRRaw, stackRecordBitLen, recLenR_R1, recLenR_R001, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> omega
              | m + 2 => simp [push0kR, stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
          | R101 =>
              match k' with
              | 0 => cases d <;> simp [push0kR, pushR01, bl_pushRRaw, stackRecordBitLen, recLenR_R101, recLenR_R01, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> omega
              | 1 => cases d <;> simp [push0kR, pushR001, pushR01, bl_pushRRaw, stackRecordBitLen, recLenR_R101, recLenR_R001, recLenR_R01, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> omega
              | m + 2 => simp [push0kR, stackRecordBitLen, recLenR_R0, recLenR_R101]; omega
          | R01 =>
              match k' with
              | 0 => cases d <;> simp [push0kR, pushR001, bl_pushRRaw, stackRecordBitLen, recLenR_R01, recLenR_R001, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> omega
              | m + 1 =>
                  cases d with
                  | zero => simp [push0kR, stackRecordBitLen, recLenR_R0, recLenR_R01, bl_pushR1_one]; omega
                  | succ d' => simp [push0kR, stackRecordBitLen, recLenR_R0, recLenR_R01, bl_pushR1_one]; omega
          | R001 =>
              cases d with
              | zero => simp [push0kR, stackRecordBitLen, recLenR_R0, recLenR_R001, bl_pushR1_one]; omega
              | succ d' => simp [push0kR, stackRecordBitLen, recLenR_R0, recLenR_R1, recLenR_R001]; omega

theorem hu_pushRRaw_any (t : TokL) (cnt : ℕ) (hc : 1 ≤ cnt) (u v : List (TokL × ℕ)) (R : List (TokL × ℕ)) :
    CounterHalfUpdate specL (u ++ R) (v ++ pushRRaw t cnt R)
      (stackRecordBitLen specL u) (stackRecordBitLen specL v + cnt * (specL.body t).length) false := by
  obtain ⟨c, rfl⟩ : ∃ c, cnt = c + 1 := ⟨cnt - 1, by omega⟩
  cases R with
  | nil =>
      have h := hu_caseA specL u (v ++ [(t, c)]) []
      have ht : stackRecordBitLen specL [(t, c)] = (c + 1) * (specL.body t).length := by
        cases t <;> simp [stackRecordBitLen, recLenR_R0, recLenR_R1, recLenR_R01, recLenR_R001, recLenR_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> ring
      simpa [pushRRaw, bl_append_r, ht, List.append_assoc] using h
  | cons f rest =>
      rcases f with ⟨t', d⟩
      by_cases he : t' = t
      · subst he
        have h := hu_caseB specL u v rest t' d (d + c + 1) (by rw [specR_stride])
        have h1 : d - (d + c + 1) = 0 := by omega
        have h2 : d + c + 1 - d = c + 1 := by omega
        have hd : decide (d + c + 1 < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
        simpa [pushRRaw, specR_stride, h1, h2, hd] using h
      · have hbeq : (t' == t) = false := beq_false_of_ne he
        have h := hu_caseA specL u (v ++ [(t, c)]) ((t', d) :: rest)
        have ht : stackRecordBitLen specL [(t, c)] = (c + 1) * (specL.body t).length := by
          cases t <;> simp [stackRecordBitLen, recLenR_R0, recLenR_R1, recLenR_R01, recLenR_R001, recLenR_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101] <;> ring
        simpa [pushRRaw, hbeq, bl_append_r, ht, List.append_assoc] using h

theorem hu_push0kR_any (k : ℕ) (hk : 1 ≤ k) (u v : List (TokL × ℕ)) (R : List (TokL × ℕ)) :
    ∃ rd wr p, rd ≤ stackRecordBitLen specL u + 5 ∧
      wr ≤ stackRecordBitLen specL v + k + 5 ∧
      CounterHalfUpdate specL (u ++ R) (v ++ push0kR k R) rd wr p := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases R with
  | nil =>
      exact ⟨stackRecordBitLen specL u, stackRecordBitLen specL v, false, by omega, by omega,
        by simpa [push0kR] using hu_caseA specL u v []⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + (k' + 1), false, by omega, by omega, ?_⟩
          have h := hu_caseB specL u v rest .R0 d (d + (k' + 1)) (by decide)
          have h1 : d - (d + (k' + 1)) = 0 := by omega
          have h2 : d + (k' + 1) - d = k' + 1 := by omega
          have hd : decide (d + (k' + 1) < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
          simpa [push0kR, specR_stride, bodyLenR_R0, h1, h2, hd] using h
      | R1 =>
          match k' with
          | 0 =>
              cases d with
              | zero =>
                  refine ⟨stackRecordBitLen specL u + 1, stackRecordBitLen specL v + 2, false, by omega, by omega, ?_⟩
                  have h := hu_pushRRaw_any .R01 1 (by decide) (u ++ [(.R1, 0)]) v rest
                  simpa [push0kR, pushR01, bl_append_r, stackRecordBitLen, recLenR_R1, bodyLenR_R01, List.append_assoc] using h
              | succ d' =>
                  refine ⟨stackRecordBitLen specL u + 1, stackRecordBitLen specL v + 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                  have h := hu_caseB specL u (v ++ [(.R01, 0)]) rest .R1 (d' + 1) d' (by decide)
                  have h1 : (d' + 1) - d' = 1 := by omega
                  have h2 : d' - (d' + 1) = 0 := by omega
                  simpa [push0kR, bl_append_r, stackRecordBitLen, recLenR_R01, specR_stride, bodyLenR_R1, h1, h2, List.append_assoc] using h
          | 1 =>
              cases d with
              | zero =>
                  refine ⟨stackRecordBitLen specL u + 1, stackRecordBitLen specL v + 3, false, by omega, by omega, ?_⟩
                  have h := hu_pushRRaw_any .R001 1 (by decide) (u ++ [(.R1, 0)]) v rest
                  simpa [push0kR, pushR001, bl_append_r, stackRecordBitLen, recLenR_R1, bodyLenR_R001, List.append_assoc] using h
              | succ d' =>
                  refine ⟨stackRecordBitLen specL u + 1, stackRecordBitLen specL v + 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                  have h := hu_caseB specL u (v ++ [(.R001, 0)]) rest .R1 (d' + 1) d' (by decide)
                  have h1 : (d' + 1) - d' = 1 := by omega
                  have h2 : d' - (d' + 1) = 0 := by omega
                  simpa [push0kR, bl_append_r, stackRecordBitLen, recLenR_R001, specR_stride, bodyLenR_R1, h1, h2, List.append_assoc] using h
          | m + 2 =>
              refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + (m + 3), false, by omega, by omega, ?_⟩
              have h := hu_caseA specL u (v ++ [(.R0, m + 2)]) ((.R1, d) :: rest)
              simpa [push0kR, bl_append_r, stackRecordBitLen, recLenR_R0, List.append_assoc] using h
      | R101 =>
          match k' with
          | 0 =>
              cases d with
              | zero =>
                  refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 4, false, by omega, by omega, ?_⟩
                  have h := hu_pushRRaw_any .R01 2 (by decide) (u ++ [(.R101, 0)]) v rest
                  simpa [push0kR, pushR01, bl_append_r, stackRecordBitLen, recLenR_R101, bodyLenR_R01, List.append_assoc] using h
              | succ d' =>
                  refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                  have h := hu_caseB specL u (v ++ [(.R01, 1)]) rest .R101 (d' + 1) d' (by decide)
                  have h1 : (d' + 1) - d' = 1 := by omega
                  have h2 : d' - (d' + 1) = 0 := by omega
                  simpa [push0kR, bl_append_r, stackRecordBitLen, recLenR_R01, specR_stride, bodyLenR_R101, h1, h2, List.append_assoc] using h
          | 1 =>
              cases d with
              | zero =>
                  -- pushR001 1 (pushR01 1 rest)
                  cases rest with
                  | nil =>
                      refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 5, false, by omega, by omega, ?_⟩
                      have h := hu_caseA specL (u ++ [(.R101, 0)]) (v ++ [(.R001, 0), (.R01, 0)]) []
                      simpa [push0kR, pushR001, pushR01, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R101, recLenR_R001, recLenR_R01, List.append_assoc] using h
                  | cons g rs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R01 =>
                          refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 5, false, by omega, by omega, ?_⟩
                          have h := hu_caseB specL (u ++ [(.R101, 0)]) (v ++ [(.R001, 0)]) rs .R01 dg (dg + 1) (by decide)
                          have h1 : dg - (dg + 1) = 0 := by omega
                          have h2 : dg + 1 - dg = 1 := by omega
                          have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                          simpa [push0kR, pushR001, pushR01, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R101, recLenR_R001, specR_stride, bodyLenR_R01, h1, h2, hd, List.append_assoc,
                            show stackRecordBitLen specL v + 3 + 2 = stackRecordBitLen specL v + 5 by omega] using h
                      | R0 =>
                          refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 5, false, by omega, by omega, ?_⟩
                          have h := hu_caseA specL (u ++ [(.R101, 0)]) (v ++ [(.R001, 0), (.R01, 0)]) ((.R0, dg) :: rs)
                          simpa [push0kR, pushR001, pushR01, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R101, recLenR_R001, recLenR_R01, List.append_assoc] using h
                      | R1 =>
                          refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 5, false, by omega, by omega, ?_⟩
                          have h := hu_caseA specL (u ++ [(.R101, 0)]) (v ++ [(.R001, 0), (.R01, 0)]) ((.R1, dg) :: rs)
                          simpa [push0kR, pushR001, pushR01, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R101, recLenR_R001, recLenR_R01, List.append_assoc] using h
                      | R001 =>
                          refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 5, false, by omega, by omega, ?_⟩
                          have h := hu_caseA specL (u ++ [(.R101, 0)]) (v ++ [(.R001, 0), (.R01, 0)]) ((.R001, dg) :: rs)
                          simpa [push0kR, pushR001, pushR01, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R101, recLenR_R001, recLenR_R01, List.append_assoc] using h
                      | R101 =>
                          refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 5, false, by omega, by omega, ?_⟩
                          have h := hu_caseA specL (u ++ [(.R101, 0)]) (v ++ [(.R001, 0), (.R01, 0)]) ((.R101, dg) :: rs)
                          simpa [push0kR, pushR001, pushR01, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R101, recLenR_R001, recLenR_R01, List.append_assoc] using h
              | succ d' =>
                  refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                  have h := hu_caseB specL u (v ++ [(.R001, 0), (.R01, 0)]) rest .R101 (d' + 1) d' (by decide)
                  have h1 : (d' + 1) - d' = 1 := by omega
                  have h2 : d' - (d' + 1) = 0 := by omega
                  simpa [push0kR, bl_append_r, stackRecordBitLen, recLenR_R001, recLenR_R01, specR_stride, bodyLenR_R101, h1, h2, List.append_assoc] using h
          | m + 2 =>
              refine ⟨stackRecordBitLen specL u, stackRecordBitLen specL v + (m + 3), false, by omega, by omega, ?_⟩
              have h := hu_caseA specL u (v ++ [(.R0, m + 2)]) ((.R101, d) :: rest)
              simpa [push0kR, bl_append_r, stackRecordBitLen, recLenR_R0, List.append_assoc] using h
      | R01 =>
          match k' with
          | 0 =>
              cases d with
              | zero =>
                  refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3, false, by omega, by omega, ?_⟩
                  have h := hu_pushRRaw_any .R001 1 (by decide) (u ++ [(.R01, 0)]) v rest
                  simpa [push0kR, pushR001, bl_append_r, stackRecordBitLen, recLenR_R01, bodyLenR_R001, List.append_assoc] using h
              | succ d' =>
                  refine ⟨stackRecordBitLen specL u + 2, stackRecordBitLen specL v + 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
                  have h := hu_caseB specL u (v ++ [(.R001, 0)]) rest .R01 (d' + 1) d' (by decide)
                  have h1 : (d' + 1) - d' = 1 := by omega
                  have h2 : d' - (d' + 1) = 0 := by omega
                  simpa [push0kR, bl_append_r, stackRecordBitLen, recLenR_R001, specR_stride, bodyLenR_R01, h1, h2, List.append_assoc] using h
          | m + 1 =>
              cases d with
              | zero =>
                  obtain ⟨rd, wr, p, hrd, hwr, hhu⟩ := hu_pushR1_one_any (u ++ [(.R01, 0)]) (v ++ [(.R0, m + 2)]) rest
                  refine ⟨rd, wr, p, ?_, ?_, ?_⟩
                  · simp [bl_append_r, stackRecordBitLen, recLenR_R01] at hrd; omega
                  · simp [bl_append_r, stackRecordBitLen, recLenR_R0] at hwr; omega
                  · simpa [push0kR, List.append_assoc] using hhu
              | succ d' =>
                  -- `(.R01, d' + 1) :: rest` -> `(.R0, m + 2) :: pushR1 1 ((.R01, d') :: rest)`!
                  cases d' with
                  | zero =>
                      cases rest with
                      | nil =>
                          refine ⟨stackRecordBitLen specL u + 4, stackRecordBitLen specL v + (m + 3) + 3, false, by omega, by omega, ?_⟩
                          have h := hu_caseA specL (u ++ [(.R01, 1)]) (v ++ [(.R0, m + 2), (.R101, 0)]) []
                          have hsum : stackRecordBitLen specL (v ++ [(.R0, m + 2), (.R101, 0)]) = stackRecordBitLen specL v + (m + 3) + 3 := by rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R0, recLenR_R101]; omega
                          rw [hsum] at h
                          simpa [push0kR, pushR1, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R01, List.append_assoc] using h
                      | cons g rs =>
                          rcases g with ⟨tg, dg⟩
                          cases tg with
                          | R101 =>
                              refine ⟨stackRecordBitLen specL u + 4, stackRecordBitLen specL v + (m + 3) + 3, false, by omega, by omega, ?_⟩
                              have h := hu_caseB specL (u ++ [(.R01, 1)]) (v ++ [(.R0, m + 2)]) rs .R101 dg (dg + 1) (by decide)
                              have h1 : dg - (dg + 1) = 0 := by omega
                              have h2 : dg + 1 - dg = 1 := by omega
                              have hd : decide (dg + 1 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                              simpa [push0kR, pushR1, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R01, recLenR_R0, specR_stride, bodyLenR_R101, h1, h2, hd, List.append_assoc] using h
                          | R0 =>
                              refine ⟨stackRecordBitLen specL u + 4, stackRecordBitLen specL v + (m + 3) + 3, false, by omega, by omega, ?_⟩
                              have h := hu_caseA specL (u ++ [(.R01, 1)]) (v ++ [(.R0, m + 2), (.R101, 0)]) ((.R0, dg) :: rs)
                              have hsum : stackRecordBitLen specL (v ++ [(.R0, m + 2), (.R101, 0)]) = stackRecordBitLen specL v + (m + 3) + 3 := by rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R0, recLenR_R101]; omega
                              rw [hsum] at h
                              simpa [push0kR, pushR1, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R01, List.append_assoc] using h
                          | R1 =>
                              refine ⟨stackRecordBitLen specL u + 4, stackRecordBitLen specL v + (m + 3) + 3, false, by omega, by omega, ?_⟩
                              have h := hu_caseA specL (u ++ [(.R01, 1)]) (v ++ [(.R0, m + 2), (.R101, 0)]) ((.R1, dg) :: rs)
                              have hsum : stackRecordBitLen specL (v ++ [(.R0, m + 2), (.R101, 0)]) = stackRecordBitLen specL v + (m + 3) + 3 := by rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R0, recLenR_R101]; omega
                              rw [hsum] at h
                              simpa [push0kR, pushR1, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R01, List.append_assoc] using h
                          | R01 =>
                              refine ⟨stackRecordBitLen specL u + 4, stackRecordBitLen specL v + (m + 3) + 3, false, by omega, by omega, ?_⟩
                              have h := hu_caseA specL (u ++ [(.R01, 1)]) (v ++ [(.R0, m + 2), (.R101, 0)]) ((.R01, dg) :: rs)
                              have hsum : stackRecordBitLen specL (v ++ [(.R0, m + 2), (.R101, 0)]) = stackRecordBitLen specL v + (m + 3) + 3 := by rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R0, recLenR_R101]; omega
                              rw [hsum] at h
                              simpa [push0kR, pushR1, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R01, List.append_assoc] using h
                          | R001 =>
                              refine ⟨stackRecordBitLen specL u + 4, stackRecordBitLen specL v + (m + 3) + 3, false, by omega, by omega, ?_⟩
                              have h := hu_caseA specL (u ++ [(.R01, 1)]) (v ++ [(.R0, m + 2), (.R101, 0)]) ((.R001, dg) :: rs)
                              have hsum : stackRecordBitLen specL (v ++ [(.R0, m + 2), (.R101, 0)]) = stackRecordBitLen specL v + (m + 3) + 3 := by rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R0, recLenR_R101]; omega
                              rw [hsum] at h
                              simpa [push0kR, pushR1, pushRRaw, bl_append_r, stackRecordBitLen, recLenR_R01, List.append_assoc] using h
                  | succ d'' =>
                      refine ⟨stackRecordBitLen specL u + 4, stackRecordBitLen specL v + (m + 3) + 3,
                        decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2), by omega, by omega, ?_⟩
                      have h := hu_caseB specL u (v ++ [(.R0, m + 2), (.R101, 0)]) rest .R01 (d'' + 2) d'' (by decide)
                      have h1 : (d'' + 2) - d'' = 2 := by omega
                      have h2 : d'' - (d'' + 2) = 0 := by omega
                      have hsum : stackRecordBitLen specL (v ++ [(.R0, m + 2), (.R101, 0)]) = stackRecordBitLen specL v + (m + 3) + 3 := by rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R0, recLenR_R101]; omega
                      rw [hsum] at h
                      simpa [push0kR, pushR1, pushRRaw, specR_stride, bodyLenR_R01, h1, h2, List.append_assoc, show d'' + 2 = d'' + 1 + 1 by omega] using h
      | R001 =>
          cases d with
          | zero =>
              obtain ⟨rd, wr, p, hrd, hwr, hhu⟩ := hu_pushR1_one_any (u ++ [(.R001, 0)]) (v ++ [(.R0, k' + 2)]) rest
              refine ⟨rd, wr, p, ?_, ?_, ?_⟩
              · simp [bl_append_r, stackRecordBitLen, recLenR_R001] at hrd; omega
              · simp [bl_append_r, stackRecordBitLen, recLenR_R0] at hwr; omega
              · simpa [push0kR, List.append_assoc] using hhu
          | succ d' =>
              refine ⟨stackRecordBitLen specL u + 3, stackRecordBitLen specL v + (k' + 3) + 1,
                decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_⟩
              have h := hu_caseB specL u (v ++ [(.R0, k' + 2), (.R1, 0)]) rest .R001 (d' + 1) d' (by decide)
              have h1 : (d' + 1) - d' = 1 := by omega
              have h2 : d' - (d' + 1) = 0 := by omega
              have hsum : stackRecordBitLen specL (v ++ [(.R0, k' + 2), (.R1, 0)]) = stackRecordBitLen specL v + (k' + 3) + 1 := by rw [bl_append_r]; simp [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
              rw [hsum] at h
              simpa [push0kR, specR_stride, bodyLenR_R001, h1, h2, List.append_assoc] using h

-- Also `pushR01 1 (pushR1 1 R)` helper (used in `mAR` on `R001` & `R1(0)::R001`!)
theorem hu_pushR01_pushR1_one (u : List (TokL × ℕ)) (R : List (TokL × ℕ)) :
    ∃ rd wr p, rd ≤ stackRecordBitLen specL u + 2 ∧ wr ≤ 5 ∧
      CounterHalfUpdate specL (u ++ R) (pushR01 1 (pushR1 1 R)) rd wr p := by
  have hp1 := pushR1_one_starts_R1_or_R101 R
  have hpush : pushR01 1 (pushR1 1 R) = (.R01, 0) :: pushR1 1 R := by
    cases h : pushR1 1 R with
    | nil => rw [h] at hp1; exact False.elim hp1
    | cons g rs =>
        rw [h] at hp1; rcases g with ⟨tg, dg⟩
        cases tg with
        | R1 | R101 => rfl
        | R0 | R01 | R001 => exact False.elim hp1
  rw [hpush]
  obtain ⟨rd, wr, p, hrd, hwr, hhu⟩ := hu_pushR1_one_any u [(.R01, 0)] R
  refine ⟨rd, wr, p, hrd, ?_, hhu⟩
  simp [stackRecordBitLen, recLenR_R01] at hwr; omega

-- Helper builders for `CoreStrictProgress` (all cushions are `0` since `coreModePfxL = coreModePfxR = []`!)
theorem mk_scp_ff {m m' : ListCounterMode} {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {peelR : Bool}
    (hm : m = .mCL) (hm' : m' = .mCL) (hk : 1 ≤ k)
    (huL : CounterHalfUpdate specR L L' rdL wrL false)
    (huR : CounterHalfUpdate specL R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hgrow : R' = [] ∨ stackRecordBitLen specL R ≤ stackRecordBitLen specL R')
    (hpeelR : peelR = true → stackRecordBitLen specL R < stackRecordBitLen specL R') :
    CoreStrictProgress target_tm specR specL coreEvalCfg coreModeIsRight coreModePfxL coreModePfxR
      ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  subst hm; subst hm'
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hk, rdL, wrL, rdR, wrR, false, peelR, huL, huR, hrd, hwr, by simp,
      fun _ => ⟨by simpa [glcEffCushionLen, coreModePfxR] using hgrow, rfl⟩, (fun h => nomatch h),
      fun hp => Or.inl (by simpa [glcEffCushionLen, coreModePfxR] using hpeelR hp)⟩
  · intro h; cases h
  · intro _ h; cases h

theorem mk_scp_ft {m m' : ListCounterMode} {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {peelL : Bool}
    (hm : m = .mCL) (hm' : m' = .mAR) (hk : 1 ≤ k)
    (huL : CounterHalfUpdate specR L L' rdL wrL peelL)
    (huR : CounterHalfUpdate specL R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpeelL : peelL = true →
      stackRecordBitLen specR L + stackRecordBitLen specL R ≤
        stackRecordBitLen specR L' + stackRecordBitLen specL R')
    (hms : multiStep target_tm (coreEvalCfg ⟨m, L, R⟩) k = some (coreEvalCfg ⟨m', L', R'⟩)) :
    CoreStrictProgress target_tm specR specL coreEvalCfg coreModeIsRight coreModePfxL coreModePfxR
      ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  subst hm; subst hm'
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hk, rdL, wrL, rdR, wrR, peelL, false, huL, huR, hrd, hwr, by simp,
      (fun h => nomatch h),
      fun hp => Or.inr ⟨rfl, rfl, by have := hpeelL hp; simp [glcEffCushionLen, coreModePfxL, coreModePfxR]; omega⟩,
      (fun h => nomatch h)⟩
  · intro h; cases h
  · intro _ _; exact finalStepDir_of_state0 hk hms rfl

theorem mk_scp_tt {m m' : ListCounterMode} {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {peelL : Bool}
    (hm : m = .mAR) (hm' : m' = .mAR) (hk : 1 ≤ k)
    (huL : CounterHalfUpdate specR L L' rdL wrL peelL)
    (huR : CounterHalfUpdate specL R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hgrow : stackRecordBitLen specR L < stackRecordBitLen specR L') :
    CoreStrictProgress target_tm specR specL coreEvalCfg coreModeIsRight coreModePfxL coreModePfxR
      ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  subst hm; subst hm'
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hk, rdL, wrL, rdR, wrR, peelL, false, huL, huR, hrd, hwr, by simp,
      fun _ => ⟨Or.inr (by simp [glcEffCushionLen, coreModePfxL]; omega), rfl⟩,
      fun _ => Or.inl (by simp [glcEffCushionLen, coreModePfxL]; omega),
      (fun h => nomatch h)⟩
  · intro _ h; cases h
  · intro h; cases h

theorem mk_scp_tf {m m' : ListCounterMode} {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {peelL peelR : Bool}
    (hm : m = .mAR) (hm' : m' = .mCL) (hk : 1 ≤ k)
    (huL : CounterHalfUpdate specR L L' rdL wrL peelL)
    (huR : CounterHalfUpdate specL R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpeelL : peelL = true → stackRecordBitLen specR L < stackRecordBitLen specR L')
    (hpeelR : peelR = true →
      stackRecordBitLen specR L + stackRecordBitLen specL R ≤
        stackRecordBitLen specR L' + stackRecordBitLen specL R')
    (hms : multiStep target_tm (coreEvalCfg ⟨m, L, R⟩) k = some (coreEvalCfg ⟨m', L', R'⟩)) :
    CoreStrictProgress target_tm specR specL coreEvalCfg coreModeIsRight coreModePfxL coreModePfxR
      ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  subst hm; subst hm'
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hk, rdL, wrL, rdR, wrR, peelL, peelR, huL, huR, hrd, hwr,
      by rintro ⟨⟨hpL, hng⟩, _⟩; exact hng (by have := hpeelL hpL; simp [glcEffCushionLen, coreModePfxL]; omega),
      (fun h => nomatch h),
      fun hp => Or.inl (by have := hpeelL hp; simp [glcEffCushionLen, coreModePfxL]; omega),
      fun hp => Or.inr ⟨rfl, rfl, by have := hpeelR hp; simp [glcEffCushionLen, coreModePfxL, coreModePfxR]; omega⟩⟩
  · intro _ _; exact finalStepDir_of_state2 hk hms rfl
  · intro h; cases h

-- ============================================================================
-- Section 6: Main Simulation Theorems (`step_sound` & `halt_sound`)
-- ============================================================================

-- Helper for `mCL` on `L = (.L01, d) :: (.L1, d₂) :: rest₂` (`d = 2 * q`, odd count of `01`!)
theorem bl_append_l (u v : List (TokR × ℕ)) :
    stackRecordBitLen specR (u ++ v) = stackRecordBitLen specR u + stackRecordBitLen specR v := by
  induction u with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp [stackRecordBitLen, ih]; omega

def decL1 (d₂ : ℕ) (rest₂ : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match d₂ with | 0 => rest₂ | d₂' + 1 => (.L1, d₂') :: rest₂

theorem hu_mCL_01_L1 (q d₂ : ℕ) (rest₂ : List (TokR × ℕ))
    (hv : validLDfa false ((.L01, 2 * q) :: (.L1, d₂) :: rest₂) = true ∨
          validLDfa true ((.L01, 2 * q) :: (.L1, d₂) :: rest₂) = true) :
    validARL (pushL .L01 1 (push0L (decL1 d₂ rest₂))) = true ∧
    notL0001 (decL1 d₂ rest₂) ∧
    (∃ rdL wrL pL, rdL ≤ 4 * q + 6 ∧ wrL ≤ 6 ∧
      CounterHalfUpdate specR ((.L01, 2 * q) :: (.L1, d₂) :: rest₂) (pushL .L01 1 (push0L (decL1 d₂ rest₂))) rdL wrL pL ∧
      (pL = true → stackRecordBitLen specR (pushL .L01 1 (push0L (decL1 d₂ rest₂))) + 4 * q =
        stackRecordBitLen specR ((.L01, 2 * q) :: (.L1, d₂) :: rest₂))) := by
  let tail₂ := decL1 d₂ rest₂
  let L := (.L01, 2 * q) :: (.L1, d₂) :: rest₂
  let L' := pushL .L01 1 (push0L tail₂)
  change validARL L' = true ∧ notL0001 tail₂ ∧
    (∃ rdL wrL pL, rdL ≤ 4 * q + 6 ∧ wrL ≤ 6 ∧
      CounterHalfUpdate specR L L' rdL wrL pL ∧
      (pL = true → stackRecordBitLen specR L' + 4 * q = stackRecordBitLen specR L))
  have h1 : validLDfa false ((.L1, d₂) :: rest₂) = true := by
    rcases hv with h | h <;> simpa [validLDfa] using (Bool.and_eq_true _ _ |>.mp h).2
  have htail_true : validLDfa true tail₂ = true := by
    cases d₂ with
    | zero =>
        simp only [validLDfa, Bool.and_eq_true] at h1
        simpa [tail₂, decL1] using h1.2
    | succ d₂' =>
        simp only [validLDfa, Bool.and_eq_true] at h1
        have hr : validLDfa (if d₂' % 2 == 0 then false else true) rest₂ = true := by
          by_cases hp : d₂' % 2 = 0
          · have h1' : (d₂' + 1) % 2 ≠ 0 := by omega
            simpa [hp, h1'] using h1.2
          · have h1' : (d₂' + 1) % 2 = 0 := by omega
            simpa [hp, h1'] using h1.2
        simpa [tail₂, decL1, validLDfa] using And.intro h1.1 hr
  have hv_p0 : validLDfa false (push0L tail₂) = true := validLDfa_L01_of_push0L_true htail_true
  have hvar : validARL L' = true := validARL_pushL_L01 1 (by decide) hv_p0
  have hn3 : notL0001 tail₂ := by
    cases ht : tail₂ with
    | nil => trivial
    | cons g _ => rw [ht] at htail_true; rcases g with ⟨tg, _⟩; cases tg <;> first | trivial | simp [validLDfa] at htail_true
  refine ⟨hvar, hn3, ?_⟩
  cases d₂ with
  | zero =>
      cases rest₂ with
      | nil =>
          refine ⟨4 * q + 3, 2, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
          have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0)] [(.L01, 0)] []
          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0)] = 4 * q + 3 := by
            simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
          rw [hlu] at hu; simpa [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
      | cons g rs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | L1 => simp [validLDfa] at h1
          | L0001 => exact False.elim hn3
          | L01 =>
              cases dg with
              | zero =>
                  cases rs with
                  | nil =>
                      refine ⟨4 * q + 5, 5, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                      have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] [(.L01, 0), (.L001, 0)] []
                      have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] = 4 * q + 5 := by
                        simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                      have hlv : stackRecordBitLen specR [(.L01, 0), (.L001, 0)] = 5 := by
                        simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                      simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv] using hu
                  | cons x xs =>
                      rcases x with ⟨tx, dx⟩
                      cases tx with
                      | L001 =>
                          refine ⟨4 * q + 5, 5, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                          have hu := hu_caseB specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] [(.L01, 0)] xs .L001 dx (dx + 1) (by decide)
                          have h1' : dx - (dx + 1) = 0 := by omega
                          have h2' : dx + 1 - dx = 1 := by omega
                          have hd : decide (dx + 1 < dx ∧ 2 ≤ dx) = false := by simp only [decide_eq_false_iff_not]; omega
                          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] = 4 * q + 5 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                          rw [hlu] at hu; simpa [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01, specL_stride, bodyLenL_L001, h1', h2', hd] using hu
                      | L1 =>
                          refine ⟨4 * q + 5, 5, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                          have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] [(.L01, 0), (.L001, 0)] ((.L1, dx) :: xs)
                          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] = 4 * q + 5 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                          have hlv : stackRecordBitLen specR [(.L01, 0), (.L001, 0)] = 5 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                          simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv] using hu
                      | L01 =>
                          refine ⟨4 * q + 5, 5, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                          have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] [(.L01, 0), (.L001, 0)] ((.L01, dx) :: xs)
                          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] = 4 * q + 5 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                          have hlv : stackRecordBitLen specR [(.L01, 0), (.L001, 0)] = 5 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                          simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv] using hu
                      | L0001 =>
                          refine ⟨4 * q + 5, 5, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                          have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] [(.L01, 0), (.L001, 0)] ((.L0001, dx) :: xs)
                          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L01, 0)] = 4 * q + 5 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                          have hlv : stackRecordBitLen specR [(.L01, 0), (.L001, 0)] = 5 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                          simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv] using hu
              | succ dg' =>
                  refine ⟨4 * q + 5, 5, decide (dg' < dg' + 1 ∧ 2 ≤ dg' + 1), by omega, by decide, ?_, ?_⟩
                  · have hu := hu_caseB specR [(.L01, 2 * q), (.L1, 0)] [(.L01, 0), (.L001, 0)] rs .L01 (dg' + 1) dg' (by decide)
                    have h1' : (dg' + 1) - dg' = 1 := by omega
                    have h2' : dg' - (dg' + 1) = 0 := by omega
                    have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0)] = 4 * q + 3 := by
                      simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                    have hlv : stackRecordBitLen specR [(.L01, 0), (.L001, 0)] = 5 := by
                      simp [stackRecordBitLen, recLenL_L01, recLenL_L001]
                    simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv, specL_stride, bodyLenL_L01, h1', h2'] using hu
                  · intro _; simp [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001]; omega
          | L001 =>
              cases dg with
              | zero =>
                  cases rs with
                  | nil =>
                      refine ⟨4 * q + 6, 6, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                      have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] [(.L01, 0), (.L0001, 0)] []
                      have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] = 4 * q + 6 := by
                        simp [stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001]; omega
                      have hlv : stackRecordBitLen specR [(.L01, 0), (.L0001, 0)] = 6 := by
                        simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]
                      simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv] using hu
                  | cons x xs =>
                      rcases x with ⟨tx, dx⟩
                      cases tx with
                      | L0001 =>
                          refine ⟨4 * q + 6, 6, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                          have hu := hu_caseB specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] [(.L01, 0)] xs .L0001 dx (dx + 1) (by decide)
                          have h1' : dx - (dx + 1) = 0 := by omega
                          have h2' : dx + 1 - dx = 1 := by omega
                          have hd : decide (dx + 1 < dx ∧ 2 ≤ dx) = false := by simp only [decide_eq_false_iff_not]; omega
                          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] = 4 * q + 6 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001]; omega
                          rw [hlu] at hu; simpa [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01, specL_stride, bodyLenL_L0001, h1', h2', hd] using hu
                      | L1 =>
                          refine ⟨4 * q + 6, 6, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                          have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] [(.L01, 0), (.L0001, 0)] ((.L1, dx) :: xs)
                          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] = 4 * q + 6 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001]; omega
                          have hlv : stackRecordBitLen specR [(.L01, 0), (.L0001, 0)] = 6 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]
                          simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv] using hu
                      | L01 =>
                          refine ⟨4 * q + 6, 6, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                          have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] [(.L01, 0), (.L0001, 0)] ((.L01, dx) :: xs)
                          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] = 4 * q + 6 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001]; omega
                          have hlv : stackRecordBitLen specR [(.L01, 0), (.L0001, 0)] = 6 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]
                          simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv] using hu
                      | L001 =>
                          refine ⟨4 * q + 6, 6, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                          have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] [(.L01, 0), (.L0001, 0)] ((.L001, dx) :: xs)
                          have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0), (.L001, 0)] = 4 * q + 6 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001]; omega
                          have hlv : stackRecordBitLen specR [(.L01, 0), (.L0001, 0)] = 6 := by
                            simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]
                          simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv] using hu
              | succ dg' =>
                  refine ⟨4 * q + 6, 6, decide (dg' < dg' + 1 ∧ 2 ≤ dg' + 1), by omega, by decide, ?_, ?_⟩
                  · have hu := hu_caseB specR [(.L01, 2 * q), (.L1, 0)] [(.L01, 0), (.L0001, 0)] rs .L001 (dg' + 1) dg' (by decide)
                    have h1' : (dg' + 1) - dg' = 1 := by omega
                    have h2' : dg' - (dg' + 1) = 0 := by omega
                    have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 0)] = 4 * q + 3 := by
                      simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                    have hlv : stackRecordBitLen specR [(.L01, 0), (.L0001, 0)] = 6 := by
                      simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]
                    simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv, specL_stride, bodyLenL_L001, h1', h2'] using hu
                  · intro _; simp [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L001, recLenL_L0001]; omega
  | succ d₂' =>
      cases d₂' with
      | zero =>
          cases rest₂ with
          | nil =>
              refine ⟨4 * q + 4, 4, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
              have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 1)] [(.L01, 1)] []
              have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 1)] = 4 * q + 4 := by
                simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
              rw [hlu] at hu; simpa [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
          | cons x xs =>
              rcases x with ⟨tx, dx⟩
              cases tx with
              | L01 =>
                  refine ⟨4 * q + 4, 4, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                  have hu := hu_caseB specR [(.L01, 2 * q), (.L1, 1)] [] xs .L01 dx (dx + 2) (by decide)
                  have h1' : dx - (dx + 2) = 0 := by omega
                  have h2' : dx + 2 - dx = 2 := by omega
                  have hd : decide (dx + 2 < dx ∧ 2 ≤ dx) = false := by simp only [decide_eq_false_iff_not]; omega
                  have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 1)] = 4 * q + 4 := by
                    simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                  have heq : (dx + 0 + 1) + 0 + 1 = dx + 2 := by omega
                  rw [hlu] at hu; simpa [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, specL_stride, bodyLenL_L01, h1', h2', hd, heq] using hu
              | L1 =>
                  refine ⟨4 * q + 4, 4, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                  have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 1)] [(.L01, 1)] ((.L1, dx) :: xs)
                  have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 1)] = 4 * q + 4 := by
                    simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                  rw [hlu] at hu; simpa [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
              | L001 =>
                  refine ⟨4 * q + 4, 4, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                  have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 1)] [(.L01, 1)] ((.L001, dx) :: xs)
                  have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 1)] = 4 * q + 4 := by
                    simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                  rw [hlu] at hu; simpa [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
              | L0001 =>
                  refine ⟨4 * q + 4, 4, false, by omega, by decide, ?_, (fun h => nomatch h)⟩
                  have hu := hu_caseA specR [(.L01, 2 * q), (.L1, 1)] [(.L01, 1)] ((.L0001, dx) :: xs)
                  have hlu : stackRecordBitLen specR [(.L01, 2 * q), (.L1, 1)] = 4 * q + 4 := by
                    simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                  rw [hlu] at hu; simpa [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01] using hu
      | succ d₂'' =>
          refine ⟨4 * q + 4, 4, decide (d₂'' < d₂'' + 2 ∧ 2 ≤ d₂'' + 2), by omega, by decide, ?_, ?_⟩
          · have hu := hu_caseB specR [(.L01, 2 * q)] [(.L01, 1)] rest₂ .L1 (d₂'' + 2) d₂'' (by decide)
            have h1' : (d₂'' + 2) - d₂'' = 2 := by omega
            have h2' : d₂'' - (d₂'' + 2) = 0 := by omega
            have hlu : stackRecordBitLen specR [(.L01, 2 * q)] = 4 * q + 2 := by
              simp [stackRecordBitLen, recLenL_L01]; omega
            have hlv : stackRecordBitLen specR [(.L01, 1)] = 4 := by
              simp [stackRecordBitLen, recLenL_L01]
            simpa [L, L', tail₂, decL1, push0L, pushL, hlu, hlv, specL_stride, bodyLenL_L1, h1', h2'] using hu
          · intro _; simp [L, L', tail₂, decL1, push0L, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1]; omega

-- Helper: compose `pushR01 (2*q) R` with `pushR101 cnt` or `pushR001 1 (pushR101 1 ...)`
theorem hu_pushR101_pushR01 (cnt q : ℕ) (hc : 1 ≤ cnt) (R : List (TokL × ℕ)) :
    CounterHalfUpdate specL R (pushR101 cnt (pushR01 (2 * q) R)) 0 (3 * cnt + 4 * q) false := by
  cases q with
  | zero =>
      have h := hu_pushRRaw .R101 cnt R
      simpa [pushR01, pushR101, pushRRaw, bodyLenR_R101, show cnt * 3 = 3 * cnt by omega] using h
  | succ q' =>
      obtain ⟨c, rfl⟩ : ∃ c, cnt = c + 1 := ⟨cnt - 1, by omega⟩
      have hpos : 2 * (q' + 1) = (2 * q' + 1) + 1 := by omega
      cases R with
      | nil =>
          have h := hu_caseA specL [] [(.R101, c), (.R01, 2 * q' + 1)] []
          have hv : stackRecordBitLen specL [(.R101, c), (.R01, 2 * q' + 1)] = 3 * (c + 1) + 4 * (q' + 1) := by
            simp [stackRecordBitLen, recLenR_R101, recLenR_R01]; omega
          rw [hv] at h; simpa [pushR01, pushR101, pushRRaw, hpos, stackRecordBitLen] using h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 =>
              have h := hu_caseB specL [] [(.R101, c)] rest .R01 d (d + (2 * q' + 1) + 1) (by decide)
              have h1 : d - (d + (2 * q' + 1) + 1) = 0 := by omega
              have h2 : d + (2 * q' + 1) + 1 - d = 2 * q' + 2 := by omega
              have hd : decide (d + (2 * q' + 1) + 1 < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
              simpa [pushR01, pushR101, pushRRaw, hpos, stackRecordBitLen, recLenR_R101, specR_stride, bodyLenR_R01, h1, h2, hd,
                show 3 * (c + 1) + (2 * q' + 2) * 2 = 3 * (c + 1) + 4 * (q' + 1) by omega] using h
          | R0 =>
              have h := hu_caseA specL [] [(.R101, c), (.R01, 2 * q' + 1)] ((.R0, d) :: rest)
              have hv : stackRecordBitLen specL [(.R101, c), (.R01, 2 * q' + 1)] = 3 * (c + 1) + 4 * (q' + 1) := by
                simp [stackRecordBitLen, recLenR_R101, recLenR_R01]; omega
              rw [hv] at h; simpa [pushR01, pushR101, pushRRaw, hpos, stackRecordBitLen] using h

          | R1 =>
              have h := hu_caseA specL [] [(.R101, c), (.R01, 2 * q' + 1)] ((.R1, d) :: rest)
              have hv : stackRecordBitLen specL [(.R101, c), (.R01, 2 * q' + 1)] = 3 * (c + 1) + 4 * (q' + 1) := by
                simp [stackRecordBitLen, recLenR_R101, recLenR_R01]; omega
              rw [hv] at h; simpa [pushR01, pushR101, pushRRaw, hpos, stackRecordBitLen] using h

          | R001 =>
              have h := hu_caseA specL [] [(.R101, c), (.R01, 2 * q' + 1)] ((.R001, d) :: rest)
              have hv : stackRecordBitLen specL [(.R101, c), (.R01, 2 * q' + 1)] = 3 * (c + 1) + 4 * (q' + 1) := by
                simp [stackRecordBitLen, recLenR_R101, recLenR_R01]; omega
              rw [hv] at h; simpa [pushR01, pushR101, pushRRaw, hpos, stackRecordBitLen] using h

          | R101 =>
              have h := hu_caseA specL [] [(.R101, c), (.R01, 2 * q' + 1)] ((.R101, d) :: rest)
              have hv : stackRecordBitLen specL [(.R101, c), (.R01, 2 * q' + 1)] = 3 * (c + 1) + 4 * (q' + 1) := by
                simp [stackRecordBitLen, recLenR_R101, recLenR_R01]; omega
              rw [hv] at h; simpa [pushR01, pushR101, pushRRaw, hpos, stackRecordBitLen] using h

theorem hu_pushR001_pushR101_pushR01 (q : ℕ) (R : List (TokL × ℕ)) :
    CounterHalfUpdate specL R (pushR001 1 (pushR101 1 (pushR01 (2 * q) R))) 0 (6 + 4 * q) false := by
  cases q with
  | zero =>
      cases R with
      | nil =>
          simpa [pushR01, pushR101, pushR001, pushRRaw, stackRecordBitLen, recLenR_R001, recLenR_R101] using
            hu_caseA specL [] [(.R001, 0), (.R101, 0)] []
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R101 =>
              have h := hu_caseB specL [] [(.R001, 0)] rest .R101 d (d + 1) (by decide)
              have h1 : d - (d + 1) = 0 := by omega
              have h2 : d + 1 - d = 1 := by omega
              have hd : decide (d + 1 < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
              simpa [pushR01, pushR101, pushR001, pushRRaw, stackRecordBitLen, recLenR_R001, specR_stride, bodyLenR_R101, h1, h2, hd] using h
          | R0 =>
              simpa [pushR01, pushR101, pushR001, pushRRaw, stackRecordBitLen, recLenR_R001, recLenR_R101] using
                hu_caseA specL [] [(.R001, 0), (.R101, 0)] ((.R0, d) :: rest)
          | R1 =>
              simpa [pushR01, pushR101, pushR001, pushRRaw, stackRecordBitLen, recLenR_R001, recLenR_R101] using
                hu_caseA specL [] [(.R001, 0), (.R101, 0)] ((.R1, d) :: rest)
          | R01 =>
              simpa [pushR01, pushR101, pushR001, pushRRaw, stackRecordBitLen, recLenR_R001, recLenR_R101] using
                hu_caseA specL [] [(.R001, 0), (.R101, 0)] ((.R01, d) :: rest)
          | R001 =>
              simpa [pushR01, pushR101, pushR001, pushRRaw, stackRecordBitLen, recLenR_R001, recLenR_R101] using
                hu_caseA specL [] [(.R001, 0), (.R101, 0)] ((.R001, d) :: rest)
  | succ q' =>
      have hpos : 2 * (q' + 1) = (2 * q' + 1) + 1 := by omega
      cases R with
      | nil =>
          have h := hu_caseA specL [] [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] []
          have hv : stackRecordBitLen specL [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] = 6 + 4 * (q' + 1) := by
            simp [stackRecordBitLen, recLenR_R001, recLenR_R101, recLenR_R01]; omega
          rw [hv] at h; simpa [pushR01, pushR101, pushR001, pushRRaw, hpos, stackRecordBitLen] using h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 =>
              have h := hu_caseB specL [] [(.R001, 0), (.R101, 0)] rest .R01 d (d + (2 * q' + 1) + 1) (by decide)
              have h1 : d - (d + (2 * q' + 1) + 1) = 0 := by omega
              have h2 : d + (2 * q' + 1) + 1 - d = 2 * q' + 2 := by omega
              have hd : decide (d + (2 * q' + 1) + 1 < d ∧ 2 ≤ d) = false := by simp only [decide_eq_false_iff_not]; omega
              simpa [pushR01, pushR101, pushR001, pushRRaw, hpos, stackRecordBitLen, recLenR_R001, recLenR_R101, specR_stride, bodyLenR_R01, h1, h2, hd,
                show 3 + 3 + (2 * q' + 2) * 2 = 6 + 4 * (q' + 1) by omega] using h
          | R0 =>
              have h := hu_caseA specL [] [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] ((.R0, d) :: rest)
              have hv : stackRecordBitLen specL [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] = 6 + 4 * (q' + 1) := by
                simp [stackRecordBitLen, recLenR_R001, recLenR_R101, recLenR_R01]; omega
              rw [hv] at h; simpa [pushR01, pushR101, pushR001, pushRRaw, hpos, stackRecordBitLen] using h

          | R1 =>
              have h := hu_caseA specL [] [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] ((.R1, d) :: rest)
              have hv : stackRecordBitLen specL [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] = 6 + 4 * (q' + 1) := by
                simp [stackRecordBitLen, recLenR_R001, recLenR_R101, recLenR_R01]; omega
              rw [hv] at h; simpa [pushR01, pushR101, pushR001, pushRRaw, hpos, stackRecordBitLen] using h

          | R001 =>
              have h := hu_caseA specL [] [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] ((.R001, d) :: rest)
              have hv : stackRecordBitLen specL [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] = 6 + 4 * (q' + 1) := by
                simp [stackRecordBitLen, recLenR_R001, recLenR_R101, recLenR_R01]; omega
              rw [hv] at h; simpa [pushR01, pushR101, pushR001, pushRRaw, hpos, stackRecordBitLen] using h

          | R101 =>
              have h := hu_caseA specL [] [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] ((.R101, d) :: rest)
              have hv : stackRecordBitLen specL [(.R001, 0), (.R101, 0), (.R01, 2 * q' + 1)] = 6 + 4 * (q' + 1) := by
                simp [stackRecordBitLen, recLenR_R001, recLenR_R101, recLenR_R01]; omega
              rw [hv] at h; simpa [pushR01, pushR101, pushR001, pushRRaw, hpos, stackRecordBitLen] using h

-- Helper: `pushR01 1 (push0kR k R)` for `k >= 1` (`mAR` on `R0` and `R1(0)::R0`)
theorem hu_pushR01_push0kR (k : ℕ) (hk : 1 ≤ k) (u : List (TokL × ℕ)) (R : List (TokL × ℕ)) :
    ∃ rd wr p, rd ≤ stackRecordBitLen specL u + 5 ∧ wr ≤ k + 7 ∧
      CounterHalfUpdate specL (u ++ R) (pushR01 1 (push0kR k R)) rd wr p := by
  have h1 : pushR01 1 (push0kR k R) = pushRRaw .R01 1 (push0kR k R) := rfl
  rw [h1]
  cases hp : push0kR k R with
  | nil =>
      have hRnil : R = [] := by
        cases R with
        | nil => rfl
        | cons f rs =>
            have hbl := bl_push0kR k (f :: rs)
            rcases hbl with ⟨habs, _⟩ | hgt
            · cases habs
            · rw [hp] at hgt; simp [stackRecordBitLen] at hgt; omega
      subst hRnil
      refine ⟨stackRecordBitLen specL u, 2, false, by omega, by omega, ?_⟩
      simpa [pushRRaw, stackRecordBitLen, recLenR_R01] using hu_caseA specL u [(.R01, 0)] []
  | cons g rs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R01 =>
          -- Only happens when `k = 1` and `R` started with `R1` or `R101`! Handle directly by splitting `k` and `R`!
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          cases R with
          | nil => simp [push0kR] at hp
          | cons f rrest =>
              rcases f with ⟨tf, df⟩
              match k', tf with
              | 0, .R1 =>
                  cases df with
                  | zero =>
                      have h := hu_pushRRaw_any .R01 2 (by decide) (u ++ [(.R1, 0)]) [] rrest
                      refine ⟨stackRecordBitLen specL u + 1, 4, false, by omega, by omega, ?_⟩
                      have heq : pushRRaw .R01 1 (pushR01 1 rrest) = pushRRaw .R01 2 rrest := by
                        cases rrest with
                        | nil => rfl
                        | cons x xs =>
                            rcases x with ⟨tx, dx⟩; cases tx <;> simp [pushR01, pushRRaw] <;> omega
                      simp only [push0kR] at hp; rw [← hp, heq]
                      simpa [bl_append_r, stackRecordBitLen, recLenR_R1, bodyLenR_R01, List.append_assoc] using h
                  | succ df' =>
                      refine ⟨stackRecordBitLen specL u + 1, 4, decide (df' < df' + 1 ∧ 2 ≤ df' + 1), by omega, by omega, ?_⟩
                      have h := hu_caseB specL u [(.R01, 1)] rrest .R1 (df' + 1) df' (by decide)
                      have ha : (df' + 1) - df' = 1 := by omega
                      have hb : df' - (df' + 1) = 0 := by omega
                      simp only [push0kR] at hp; rw [← hp]
                      simpa [pushRRaw, stackRecordBitLen, recLenR_R01, specR_stride, bodyLenR_R1, ha, hb] using h
              | 0, .R101 =>
                  cases df with
                  | zero =>
                      have h := hu_pushRRaw_any .R01 3 (by decide) (u ++ [(.R101, 0)]) [] rrest
                      refine ⟨stackRecordBitLen specL u + 3, 6, false, by omega, by omega, ?_⟩
                      have heq : pushRRaw .R01 1 (pushR01 2 rrest) = pushRRaw .R01 3 rrest := by
                        cases rrest with
                        | nil => rfl
                        | cons x xs =>
                            rcases x with ⟨tx, dx⟩; cases tx <;> simp [pushR01, pushRRaw] <;> omega
                      simp only [push0kR] at hp; rw [← hp, heq]
                      simpa [bl_append_r, stackRecordBitLen, recLenR_R101, bodyLenR_R01, List.append_assoc] using h
                  | succ df' =>
                      refine ⟨stackRecordBitLen specL u + 3, 6, decide (df' < df' + 1 ∧ 2 ≤ df' + 1), by omega, by omega, ?_⟩
                      have h := hu_caseB specL u [(.R01, 2)] rrest .R101 (df' + 1) df' (by decide)
                      have ha : (df' + 1) - df' = 1 := by omega
                      have hb : df' - (df' + 1) = 0 := by omega
                      simp only [push0kR] at hp; rw [← hp]
                      simpa [pushRRaw, stackRecordBitLen, recLenR_R01, specR_stride, bodyLenR_R101, ha, hb] using h
              | 0, .R0 => simp [push0kR] at hp
              | 0, .R01 =>
                  cases df <;> cases rrest <;> simp [push0kR, pushR001, pushRRaw] at hp
                  rename_i x xs; rcases x with ⟨tx, _⟩; cases tx <;> simp at hp
              | 0, .R001 => cases df <;> simp [push0kR] at hp
              | 1, .R0 => simp [push0kR] at hp
              | 1, .R1 =>
                  cases df <;> cases rrest <;> simp [push0kR, pushR001, pushRRaw] at hp
                  rename_i x xs; rcases x with ⟨tx, _⟩; cases tx <;> simp at hp
              | 1, .R101 =>
                  cases df <;> cases rrest <;> simp [push0kR, pushR001, pushR01, pushRRaw] at hp
                  rename_i x xs; rcases x with ⟨tx, _⟩; cases tx <;> simp at hp
              | 1, .R01 => cases df <;> simp [push0kR] at hp
              | 1, .R001 => cases df <;> simp [push0kR] at hp
              | _ + 2, .R0 => simp [push0kR] at hp
              | _ + 2, .R1 => simp [push0kR] at hp
              | _ + 2, .R101 => simp [push0kR] at hp
              | _ + 2, .R01 => cases df <;> simp [push0kR] at hp
              | _ + 2, .R001 => cases df <;> simp [push0kR] at hp
      | R0 =>
          have hcons : pushRRaw .R01 1 ((.R0, dg) :: rs) = (.R01, 0) :: (.R0, dg) :: rs := rfl
          rw [hcons, ← hp]
          obtain ⟨rd, wr, p, hrd, hwr, hhu⟩ := hu_push0kR_any k hk u [(.R01, 0)] R
          refine ⟨rd, wr, p, hrd, ?_, hhu⟩
          simp [stackRecordBitLen, recLenR_R01] at hwr; omega

      | R1 =>
          have hcons : pushRRaw .R01 1 ((.R1, dg) :: rs) = (.R01, 0) :: (.R1, dg) :: rs := rfl
          rw [hcons, ← hp]
          obtain ⟨rd, wr, p, hrd, hwr, hhu⟩ := hu_push0kR_any k hk u [(.R01, 0)] R
          refine ⟨rd, wr, p, hrd, ?_, hhu⟩
          simp [stackRecordBitLen, recLenR_R01] at hwr; omega

      | R001 =>
          have hcons : pushRRaw .R01 1 ((.R001, dg) :: rs) = (.R01, 0) :: (.R001, dg) :: rs := rfl
          rw [hcons, ← hp]
          obtain ⟨rd, wr, p, hrd, hwr, hhu⟩ := hu_push0kR_any k hk u [(.R01, 0)] R
          refine ⟨rd, wr, p, hrd, ?_, hhu⟩
          simp [stackRecordBitLen, recLenR_R01] at hwr; omega

      | R101 =>
          have hcons : pushRRaw .R01 1 ((.R101, dg) :: rs) = (.R01, 0) :: (.R101, dg) :: rs := rfl
          rw [hcons, ← hp]
          obtain ⟨rd, wr, p, hrd, hwr, hhu⟩ := hu_push0kR_any k hk u [(.R01, 0)] R
          refine ⟨rd, wr, p, hrd, ?_, hhu⟩
          simp [stackRecordBitLen, recLenR_R01] at hwr; omega

theorem core_step_sound
    (s s' : CoreState)
    (hv : coreValidState s = true) (hs : coreStepMacro s = some s') :
    coreValidState s' = true ∧
    ∃ k_step,
      CoreStrictProgress target_tm specR specL coreEvalCfg
        coreModeIsRight coreModePfxL coreModePfxR s s' k_step ∧
      multiStep target_tm (coreEvalCfg s) k_step = some (coreEvalCfg s') := by
  rcases s with ⟨m, L, R⟩
  simp only [coreValidState, Bool.and_eq_true] at hv
  rcases hv with ⟨hR, hL⟩
  cases m with
  | mCL =>
      simp only [Bool.or_eq_true] at hL
      cases L with
      | nil =>
          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
          have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, [], R⟩) 5 =
              some (coreEvalCfg ⟨.mAR, [(.L01, 0), (.L1, 0)], R⟩) := by
            rw [eval_mCL, eval_mAR, encL_nil, encL_L01, encL_L1, encL_nil]
            simpa [list_pow_one, ListBlank.append] using step_C_nil (encCounterHalf specL R)
          refine ⟨by simp [coreValidState, hR, validARL, validLDfa], 5, ?_, hms⟩
          have huL : CounterHalfUpdate specR [] [(.L01, 0), (.L1, 0)] 0 3 false := by
            simpa [stackRecordBitLen, recLenL_L01, recLenL_L1] using hu_caseA specR [] [(.L01, 0), (.L1, 0)] []
          exact mk_scp_ft rfl rfl (by decide) huL (hu_refl specL R) (by decide) (by decide) (fun h => nomatch h) hms
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
              have hvL' : validLDfa false rest = true ∨ validLDfa true rest = true := by
                rcases hL with h | h
                · simp only [validLDfa, Bool.and_eq_true] at h
                  by_cases hp : d % 2 = 0 <;> simp [hp] at h <;> [exact Or.inr h.2; exact Or.inl h.2]
                · simp only [validLDfa, Bool.and_eq_true] at h
                  by_cases hp : d % 2 = 0 <;> simp [hp] at h <;> [exact Or.inl h.2; exact Or.inr h.2]
              have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L1, d) :: rest, R⟩) (d + 1) =
                  some (coreEvalCfg ⟨.mCL, rest, push0kR (d + 1) R⟩) := by
                rw [eval_mCL, eval_mCL, encL_L1, enc_push0kR]
                exact step_C_L1_run (d + 1) (encCounterHalf specR rest) (encCounterHalf specL R)
              have hv' : coreValidState ⟨.mCL, rest, push0kR (d + 1) R⟩ = true := by
                simp only [coreValidState, Bool.and_eq_true, Bool.or_eq_true]
                exact ⟨validR_push0kR (d + 1) hR, hvL'⟩
              obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ := hu_push0kR_any (d + 1) (by omega) [] [] R
              have huL : CounterHalfUpdate specR ((.L1, d) :: rest) rest (d + 1) 0 false := by
                simpa [stackRecordBitLen, recLenL_L1] using hu_caseA specR [(.L1, d)] [] rest
              have hbl := bl_push0kR (d + 1) R
              refine ⟨hv', d + 1, ?_, hms⟩
              simp only [stackRecordBitLen, List.nil_append] at hrdR hwrR hhuR
              exact mk_scp_ff rfl rfl (by omega) huL hhuR (by omega) (by omega)
                (by rcases hbl with ⟨_, h2⟩ | hgt; exact Or.inl h2; exact Or.inr (by omega))
                (by intro hp; rcases hbl with ⟨h1, _⟩ | hgt
                    · subst h1; simp only [push0kR] at hhuR
                      rcases hhuR with ⟨_, _, _, _, _, _, _, hpf⟩ | ⟨u, v, _, _, _, _, heq, _⟩
                      · rw [hpf] at hp; cases hp
                      · cases u <;> simp at heq
                    · omega)
          | L001 =>
              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
              have hvL' : validLDfa false rest = true := by
                rcases hL with h | h <;> simpa [validLDfa] using (Bool.and_eq_true _ _ |>.mp h).2
              have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L001, d) :: rest, R⟩) (5 * (d + 1)) =
                  some (coreEvalCfg ⟨.mCL, rest, pushR001 (d + 1) R⟩) := by
                rw [eval_mCL, eval_mCL, encL_L001, pushR001, enc_pushRRaw]
                exact step_C_L001_run (d + 1) (encCounterHalf specR rest) (encCounterHalf specL R)
              refine ⟨by simp [coreValidState, validR_pushR001 (d + 1) hR, hvL'], 5 * (d + 1), ?_, hms⟩
              have huL : CounterHalfUpdate specR ((.L001, d) :: rest) rest (3 * (d + 1)) 0 false := by
                simpa [stackRecordBitLen, recLenL_L001] using hu_caseA specR [(.L001, d)] [] rest
              have huR : CounterHalfUpdate specL R (pushR001 (d + 1) R) 0 (3 * (d + 1)) false := by
                simpa [pushR001, bodyLenR_R001, show (d + 1) * 3 = 3 * (d + 1) by omega] using hu_pushRRaw .R001 (d + 1) R
              exact mk_scp_ff rfl rfl (by omega) huL huR (by omega) (by omega)
                (Or.inr (by rw [pushR001, bl_pushRRaw]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101]; try omega)) (fun h => nomatch h)
          | L0001 =>
              have hv_rest : validLDfa false rest = true := by
                rcases hL with h | h
                · simp only [validLDfa, Bool.and_eq_true] at h; exact h.2.2
                · simp [validLDfa] at h
              cases d with
              | zero =>
                  simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                  have hvL' : validARL (pushL .L01 1 (pushL .L1 2 rest)) = true :=
                    validARL_pushL_L01 1 (by decide) (validLDfa_pushL_L1_2 hv_rest)
                  have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L0001, 0) :: rest, R⟩) 5 =
                      some (coreEvalCfg ⟨.mAR, pushL .L01 1 (pushL .L1 2 rest), R⟩) := by
                    rw [eval_mCL, eval_mAR, encL_L0001, enc_pushL, enc_pushL]
                    simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_succ_left, list_pow_zero, list_pow_one, ListBlank.append] using
                      step_C_0001 (encCounterHalf specR rest) (encCounterHalf specL R)
                  refine ⟨by simp [coreValidState, hR, hvL'], 5, ?_, hms⟩
                  cases rest with
                  | nil =>
                      have huL : CounterHalfUpdate specR [(.L0001, 0)] [(.L01, 0), (.L1, 1)] 4 4 false := by
                        simpa [stackRecordBitLen, recLenL_L0001, recLenL_L01, recLenL_L1] using
                          hu_caseA specR [(.L0001, 0)] [(.L01, 0), (.L1, 1)] []
                      exact mk_scp_ft rfl rfl (by decide) huL (hu_refl specL R) (by decide) (by decide) (fun h => nomatch h) hms
                  | cons g rs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | L1 =>
                          have huL : CounterHalfUpdate specR ((.L0001, 0) :: (.L1, dg) :: rs)
                              ((.L01, 0) :: (.L1, dg + 2) :: rs) 4 4 false := by
                            have h := hu_caseB specR [(.L0001, 0)] [(.L01, 0)] rs .L1 dg (dg + 2) (by decide)
                            have h1 : dg - (dg + 2) = 0 := by omega
                            have h2 : dg + 2 - dg = 2 := by omega
                            have hd : decide (dg + 2 < dg ∧ 2 ≤ dg) = false := by simp only [decide_eq_false_iff_not]; omega
                            simpa [stackRecordBitLen, recLenL_L0001, recLenL_L01, specL_stride, bodyLenL_L1, h1, h2, hd] using h
                          have huL' : CounterHalfUpdate specR ((.L0001, 0) :: (.L1, dg) :: rs)
                              (pushL .L01 1 (pushL .L1 2 ((.L1, dg) :: rs))) 4 4 false := by
                            simpa [pushL, show dg + 1 + 1 = dg + 2 by omega] using huL
                          exact mk_scp_ft rfl rfl (by decide) huL'
                            (hu_refl specL R) (by decide) (by decide) (fun h => nomatch h) hms
                      | L01 =>
                          have huL : CounterHalfUpdate specR ((.L0001, 0) :: (.L01, dg) :: rs)
                              (pushL .L01 1 (pushL .L1 2 ((.L01, dg) :: rs))) 4 4 false := by
                            simpa [pushL, stackRecordBitLen, recLenL_L0001, recLenL_L01, recLenL_L1] using
                              hu_caseA specR [(.L0001, 0)] [(.L01, 0), (.L1, 1)] ((.L01, dg) :: rs)
                          exact mk_scp_ft rfl rfl (by decide) huL (hu_refl specL R) (by decide) (by decide) (fun h => nomatch h) hms
                      | L001 =>
                          have huL : CounterHalfUpdate specR ((.L0001, 0) :: (.L001, dg) :: rs)
                              (pushL .L01 1 (pushL .L1 2 ((.L001, dg) :: rs))) 4 4 false := by
                            simpa [pushL, stackRecordBitLen, recLenL_L0001, recLenL_L01, recLenL_L1] using
                              hu_caseA specR [(.L0001, 0)] [(.L01, 0), (.L1, 1)] ((.L001, dg) :: rs)
                          exact mk_scp_ft rfl rfl (by decide) huL (hu_refl specL R) (by decide) (by decide) (fun h => nomatch h) hms
                      | L0001 =>
                          have huL : CounterHalfUpdate specR ((.L0001, 0) :: (.L0001, dg) :: rs)
                              (pushL .L01 1 (pushL .L1 2 ((.L0001, dg) :: rs))) 4 4 false := by
                            simpa [pushL, stackRecordBitLen, recLenL_L0001, recLenL_L01, recLenL_L1] using
                              hu_caseA specR [(.L0001, 0)] [(.L01, 0), (.L1, 1)] ((.L0001, dg) :: rs)
                          exact mk_scp_ft rfl rfl (by decide) huL (hu_refl specL R) (by decide) (by decide) (fun h => nomatch h) hms
              | succ d' =>
                  simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                  have hv_l0001 : validLDfa false ((.L0001, d') :: rest) = true := by
                    rcases hL with h | h
                    · simpa [validLDfa] using h
                    · simp [validLDfa] at h
                  have hvL' : validARL ((.L01, 0) :: (.L1, 1) :: (.L0001, d') :: rest) = true := by
                    simpa [validARL, validLDfa] using hv_l0001
                  have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L0001, d' + 1) :: rest, R⟩) 5 =
                      some (coreEvalCfg ⟨.mAR, (.L01, 0) :: (.L1, 1) :: (.L0001, d') :: rest, R⟩) := by
                    rw [eval_mCL, eval_mAR, encL_L0001, encL_L01, encL_L1, encL_L0001, list_pow_0001_succ]
                    simpa [list_pow_succ_left, list_pow_zero, list_pow_one, ListBlank.append] using
                      step_C_0001 ((([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR rest) (encCounterHalf specL R)
                  refine ⟨by simp [coreValidState, hR, hvL'], 5, ?_, hms⟩
                  have huL : CounterHalfUpdate specR ((.L0001, d' + 1) :: rest)
                      ((.L01, 0) :: (.L1, 1) :: (.L0001, d') :: rest) 4 4 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                    have h := hu_caseB specR [] [(.L01, 0), (.L1, 1)] rest .L0001 (d' + 1) d' (by decide)
                    have h1 : (d' + 1) - d' = 1 := by omega
                    have h2 : d' - (d' + 1) = 0 := by omega
                    simpa [stackRecordBitLen, recLenL_L01, recLenL_L1, specL_stride, bodyLenL_L0001, h1, h2] using h
                  exact mk_scp_ft rfl rfl (by decide) huL (hu_refl specL R) (by decide) (by decide)
                    (by intro _; simp [stackRecordBitLen, recLenL_L0001, recLenL_L01, recLenL_L1]; omega) hms
          | L01 =>
              by_cases heven : (d + 1) % 2 = 0
              · have heq_b : ((d + 1) % 2 == 0) = true := by simp [heven]
                simp only [coreStepMacro, heq_b, ↓reduceIte, Option.some.injEq] at hs; subst hs
                set q := (d + 1) / 2
                have hd : d + 1 = 2 * q := by omega
                have hq_pos : 1 ≤ q := by omega
                have hv_rest : validLDfa false rest = true := by
                  rcases hL with h | h <;> simpa [validLDfa] using (Bool.and_eq_true _ _ |>.mp h).2
                have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L01, d) :: rest, R⟩) (4 * q) =
                    some (coreEvalCfg ⟨.mCL, rest, pushR01 (2 * q) R⟩) := by
                  rw [eval_mCL, eval_mCL, encL_L01, hd, pushR01, enc_pushRRaw]
                  exact step_C_L01_pairs q (encCounterHalf specR rest) (encCounterHalf specL R)
                refine ⟨by simp [coreValidState, validR_pushR01 (2 * q) hR, hv_rest], 4 * q, ?_, hms⟩
                have huL : CounterHalfUpdate specR ((.L01, d) :: rest) rest (4 * q) 0 false := by
                  have h := hu_caseA specR [(.L01, d)] [] rest
                  have hbl : stackRecordBitLen specR [(.L01, d)] = 4 * q := by
                    simp [stackRecordBitLen, recLenL_L01]; omega
                  rw [hbl] at h; simpa [stackRecordBitLen] using h
                have huR : CounterHalfUpdate specL R (pushR01 (2 * q) R) 0 (4 * q) false := by
                  simpa [pushR01, bodyLenR_R01, show 2 * q * 2 = 4 * q by omega] using hu_pushRRaw .R01 (2 * q) R
                exact mk_scp_ff rfl rfl (by omega) huL huR (by omega) (by omega)
                  (Or.inr (by rw [pushR01, bl_pushRRaw]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101]; try omega)) (fun h => nomatch h)
              · have heq_b : ((d + 1) % 2 == 0) = false := by simp [heven]
                set q := d / 2
                have hd : d = 2 * q := by omega
                have hd_succ : d + 1 = 2 * q + 1 := by omega
                have hrmid_v : validR (pushR01 (2 * q) R) = true := validR_pushR01 (2 * q) hR
                have hstep_pairs : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L01, d) :: rest, R⟩) (4 * q) =
                    some (cfgL (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest)) 0 (encCounterHalf specL (pushR01 (2 * q) R))) := by
                  rw [eval_mCL, encL_L01, hd_succ, list_pow_add, append_assoc_lb, pushR01, enc_pushRRaw]
                  have h1 : (([0, 1] : List (Fin 2)) ^ 1) +> encCounterHalf specR rest =
                      (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest := by simp [list_pow_one, ListBlank.append]
                  rw [h1, specR_body_R01]
                  exact step_C_L01_pairs q ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest) (encCounterHalf specL R)
                cases rest with
                | nil =>
                    simp only [coreStepMacro, heq_b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
                    have h2 := step_C_010 default (encCounterHalf specL (pushR01 (2 * q) R))
                    rw [zero_cons_default_lb] at h2
                    have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, [(.L01, d)], R⟩) (4 * q + 3) =
                        some (coreEvalCfg ⟨.mCL, [], pushR101 1 (pushR01 (2 * q) R)⟩) := by
                      have := ms_add hstep_pairs (by simpa [encL_nil] using h2)
                      have hrhs : coreEvalCfg ⟨.mCL, [], pushR101 1 (pushR01 (2 * q) R)⟩ =
                          (cfgL (default) 0 (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (pushR01 (2 * q) R)))) := by
                        rw [eval_mCL, encL_nil, pushR101, enc_pushRRaw, specR_body_R101, list_pow_one]; rfl
                      rw [hrhs]; exact this
                    refine ⟨by simpa [coreValidState, validLDfa] using validR_pushR101 1 hrmid_v, 4 * q + 3, ?_, hms⟩
                    have huL : CounterHalfUpdate specR [(.L01, d)] [] (4 * q + 2) 0 false := by
                      have h := hu_caseA specR [(.L01, d)] [] []
                      have hbl : stackRecordBitLen specR [(.L01, d)] = 4 * q + 2 := by simp [stackRecordBitLen, recLenL_L01]; omega
                      rw [hbl] at h; simpa [stackRecordBitLen] using h
                    have huR : CounterHalfUpdate specL R (pushR101 1 (pushR01 (2 * q) R)) 0 (3 + 4 * q) false := by
                      simpa using hu_pushR101_pushR01 1 q (by decide) R
                    exact mk_scp_ff rfl rfl (by omega) huL huR (by omega) (by omega)
                      (Or.inr (by rw [pushR101, pushR01, bl_pushRRaw, bl_pushRRaw]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101]; omega)) (fun h => nomatch h)
                | cons g rest₂ =>
                    rcases g with ⟨t₂, d₂⟩
                    cases t₂ with
                    | L01 => rcases hL with h | h <;> simp [validLDfa] at h
                    | L1 =>
                        simp only [coreStepMacro, heq_b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
                        have hL2 : validLDfa false ((.L01, 2 * q) :: (.L1, d₂) :: rest₂) = true ∨
                            validLDfa true ((.L01, 2 * q) :: (.L1, d₂) :: rest₂) = true := by rwa [← hd]
                        obtain ⟨hvar, hn3, rdL, wrL, pL, hrdL, hwrL, hhuL, hpeelL⟩ := hu_mCL_01_L1 q d₂ rest₂ hL2
                        let tail₂ := decL1 d₂ rest₂
                        have henc_tail : (1 : Fin 2) >> encCounterHalf specR tail₂ = encCounterHalf specR ((.L1, d₂) :: rest₂) := by
                          cases d₂ with
                          | zero => dsimp only [tail₂, decL1]; rw [encL_L1, list_pow_one]; rfl
                          | succ d₂' => dsimp only [tail₂, decL1]; rw [encL_L1, encL_L1, pow1_succ, pow1_succ, pow1_succ]
                        have h2 := step_C_011 (encCounterHalf specR tail₂) (encCounterHalf specL (pushR01 (2 * q) R))
                        rw [henc_tail] at h2
                        have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L01, d) :: (.L1, d₂) :: rest₂, R⟩) (4 * q + 5) =
                            some (coreEvalCfg ⟨.mAR, pushL .L01 1 (push0L tail₂), pushR01 (2 * q) R⟩) := by
                          have := ms_add hstep_pairs h2
                          have hrhs : coreEvalCfg ⟨.mAR, pushL .L01 1 (push0L tail₂), pushR01 (2 * q) R⟩ =
                              (cfgR (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR tail₂)) 3 (encCounterHalf specL (pushR01 (2 * q) R))) := by
                            rw [eval_mAR, enc_pushL, specL_body_L01, list_pow_one, enc_push0L hn3]; rfl
                          rw [hrhs]; exact this
                        refine ⟨by simp [coreValidState]; exact ⟨hrmid_v, hvar⟩, 4 * q + 5, ?_, hms⟩
                        have huR : CounterHalfUpdate specL R (pushR01 (2 * q) R) 0 (4 * q) false := by
                          simpa [pushR01, bodyLenR_R01, show 2 * q * 2 = 4 * q by omega] using hu_pushRRaw .R01 (2 * q) R
                        have hhuL' : CounterHalfUpdate specR ((.L01, d) :: (.L1, d₂) :: rest₂)
                            (pushL .L01 1 (push0L tail₂)) rdL wrL pL := by rwa [hd]
                        exact mk_scp_ft rfl rfl (by omega) hhuL' huR (by omega) (by omega)
                          (by intro hp; have hle := hpeelL hp
                              have hbr : stackRecordBitLen specL (pushR01 (2 * q) R) = stackRecordBitLen specL R + 4 * q := by
                                rw [pushR01, bl_pushRRaw]; simp [bodyLenR_R01]; omega
                              have heqL : stackRecordBitLen specR ((.L01, d) :: (.L1, d₂) :: rest₂) =
                                  stackRecordBitLen specR ((.L01, 2 * q) :: (.L1, d₂) :: rest₂) := by rw [hd]
                              have hqeq : pushR01 (2 * (d / 2)) R = pushR01 (2 * q) R := rfl
                              change stackRecordBitLen specR ((.L01, d) :: (.L1, d₂) :: rest₂) + stackRecordBitLen specL R ≤
                                stackRecordBitLen specR (pushL .L01 1 (push0L (decL1 d₂ rest₂))) + stackRecordBitLen specL (pushR01 (2 * q) R)
                              omega) hms
                    | L001 =>
                        simp only [coreStepMacro, heq_b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
                        have hv_r2 : validLDfa false rest₂ = true := by
                          rcases hL with h | h <;> (simp only [validLDfa, Bool.and_eq_true] at h; exact h.2.2)
                        have h2 := step_C_01_L001_run (d₂ + 1) (encCounterHalf specR rest₂) (encCounterHalf specL (pushR01 (2 * q) R))
                        have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L01, d) :: (.L001, d₂) :: rest₂, R⟩) (4 * q + 3 * (d₂ + 1)) =
                            some (coreEvalCfg ⟨.mCL, pushL .L01 1 rest₂, pushR101 (d₂ + 1) (pushR01 (2 * q) R)⟩) := by
                          rw [encL_L001] at hstep_pairs
                          have := ms_add hstep_pairs h2
                          have hrhs : coreEvalCfg ⟨.mCL, pushL .L01 1 rest₂, pushR101 (d₂ + 1) (pushR01 (2 * q) R)⟩ =
                              (cfgL (((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest₂)) 0 (((([1, 0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> encCounterHalf specL (pushR01 (2 * q) R)))) := by
                            rw [eval_mCL, enc_pushL, specL_body_L01, list_pow_one, pushR101, enc_pushRRaw, specR_body_R101]; rfl
                          rw [hrhs]; exact this
                        refine ⟨by simp [coreValidState]; exact ⟨validR_pushR101 (d₂ + 1) hrmid_v, Or.inl (validLDfa_pushL_L01 1 (by decide) (b := false) hv_r2)⟩,
                          4 * q + 3 * (d₂ + 1), ?_, hms⟩
                        have huL : CounterHalfUpdate specR ((.L01, d) :: (.L001, d₂) :: rest₂) (pushL .L01 1 rest₂)
                            (4 * q + 2 + 3 * (d₂ + 1)) 2 false := by
                          cases rest₂ with
                          | nil =>
                              have h := hu_caseA specR [(.L01, d), (.L001, d₂)] [(.L01, 0)] []
                              have hlu : stackRecordBitLen specR [(.L01, d), (.L001, d₂)] = 4 * q + 2 + 3 * (d₂ + 1) := by
                                simp [stackRecordBitLen, recLenL_L01, recLenL_L001]; omega
                              rw [hlu] at h; simpa [pushL, stackRecordBitLen, recLenL_L01] using h
                          | cons x xs =>
                              rcases x with ⟨tx, dx⟩
                              cases tx with
                              | L01 =>
                                  have h := hu_caseB specR [(.L01, d), (.L001, d₂)] [] xs .L01 dx (dx + 1) (by decide)
                                  have h1 : dx - (dx + 1) = 0 := by omega
                                  have h2' : dx + 1 - dx = 1 := by omega
                                  have hd' : decide (dx + 1 < dx ∧ 2 ≤ dx) = false := by simp only [decide_eq_false_iff_not]; omega
                                  have hlu : stackRecordBitLen specR [(.L01, d), (.L001, d₂)] = 4 * q + 2 + 3 * (d₂ + 1) := by
                                    simp [stackRecordBitLen, recLenL_L01, recLenL_L001]; omega
                                  rw [hlu] at h; simpa [pushL, stackRecordBitLen, specL_stride, bodyLenL_L01, h1, h2', hd'] using h
                              | L1 =>
                                  have h := hu_caseA specR [(.L01, d), (.L001, d₂)] [(.L01, 0)] ((.L1, dx) :: xs)
                                  have hlu : stackRecordBitLen specR [(.L01, d), (.L001, d₂)] = 4 * q + 2 + 3 * (d₂ + 1) := by
                                    simp [stackRecordBitLen, recLenL_L01, recLenL_L001]; omega
                                  rw [hlu] at h; simpa [pushL, stackRecordBitLen, recLenL_L01] using h
                              | L001 =>
                                  have h := hu_caseA specR [(.L01, d), (.L001, d₂)] [(.L01, 0)] ((.L001, dx) :: xs)
                                  have hlu : stackRecordBitLen specR [(.L01, d), (.L001, d₂)] = 4 * q + 2 + 3 * (d₂ + 1) := by
                                    simp [stackRecordBitLen, recLenL_L01, recLenL_L001]; omega
                                  rw [hlu] at h; simpa [pushL, stackRecordBitLen, recLenL_L01] using h
                              | L0001 =>
                                  have h := hu_caseA specR [(.L01, d), (.L001, d₂)] [(.L01, 0)] ((.L0001, dx) :: xs)
                                  have hlu : stackRecordBitLen specR [(.L01, d), (.L001, d₂)] = 4 * q + 2 + 3 * (d₂ + 1) := by
                                    simp [stackRecordBitLen, recLenL_L01, recLenL_L001]; omega
                                  rw [hlu] at h; simpa [pushL, stackRecordBitLen, recLenL_L01] using h
                        have huR := hu_pushR101_pushR01 (d₂ + 1) q (by omega) R
                        exact mk_scp_ff rfl rfl (by omega) huL huR (by omega) (by omega)
                          (Or.inr (by rw [pushR101, pushR01, bl_pushRRaw, bl_pushRRaw]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101]; omega)) (fun h => nomatch h)
                    | L0001 =>
                        have hv_r2 : validLDfa false rest₂ = true := by
                          rcases hL with h | h <;> (simp only [validLDfa, Bool.and_eq_true] at h; exact h.2.2.2)
                        cases d₂ with
                        | zero =>
                            simp only [coreStepMacro, heq_b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
                            have h2 := step_C_010 ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest₂)
                              (encCounterHalf specL (pushR01 (2 * q) R))
                            have h3 := step_C_001 (encCounterHalf specR rest₂)
                              ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (pushR01 (2 * q) R))
                            have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L01, d) :: (.L0001, 0) :: rest₂, R⟩) (4 * q + 8) =
                                some (coreEvalCfg ⟨.mCL, rest₂, pushR001 1 (pushR101 1 (pushR01 (2 * q) R))⟩) := by
                              have henc0 : encCounterHalf specR ((.L0001, 0) :: rest₂) =
                                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest₂ := by
                                rw [encL_L0001, list_pow_one]; rfl
                              rw [henc0] at hstep_pairs
                              have h12 := ms_add hstep_pairs h2
                              have h123 := ms_add h12 h3
                              have hrhs : coreEvalCfg ⟨.mCL, rest₂, pushR001 1 (pushR101 1 (pushR01 (2 * q) R))⟩ =
                                  (cfgL (encCounterHalf specR rest₂) 0 (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (pushR01 (2 * q) R)))) := by
                                rw [eval_mCL, pushR001, pushR101, enc_pushRRaw, enc_pushRRaw, specR_body_R001, specR_body_R101, list_pow_one]; rfl
                              rw [hrhs]; simpa [show 4 * q + 3 + 5 = 4 * q + 8 by omega] using h123
                            refine ⟨by simp [coreValidState]; exact ⟨validR_pushR001 1 (validR_pushR101 1 hrmid_v), Or.inl hv_r2⟩, 4 * q + 8, ?_, hms⟩
                            have huL : CounterHalfUpdate specR ((.L01, d) :: (.L0001, 0) :: rest₂) rest₂ (4 * q + 6) 0 false := by
                              have h := hu_caseA specR [(.L01, d), (.L0001, 0)] [] rest₂
                              have hlu : stackRecordBitLen specR [(.L01, d), (.L0001, 0)] = 4 * q + 6 := by
                                simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]; omega
                              rw [hlu] at h; simpa [stackRecordBitLen] using h
                            exact mk_scp_ff rfl rfl (by omega) huL (hu_pushR001_pushR101_pushR01 q R) (by omega) (by omega)
                              (Or.inr (by rw [pushR001, pushR101, pushR01, bl_pushRRaw, bl_pushRRaw, bl_pushRRaw]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101]; omega))
                              (fun h => nomatch h)
                        | succ d₂' =>
                            simp only [coreStepMacro, heq_b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
                            let tail₂ := match d₂' with | 0 => rest₂ | d₂'' + 1 => (.L0001, d₂'') :: rest₂
                            have hv_t2 : validLDfa false tail₂ = true := by
                              cases d₂' with
                              | zero => exact hv_r2
                              | succ d₂'' =>
                                  rcases hL with h | h <;> (simp only [validLDfa, Bool.and_eq_true] at h; simpa [tail₂, validLDfa] using h.2)
                            have hvar : validARL (pushL .L01 1 (pushL .L1 2 tail₂)) = true :=
                              validARL_pushL_L01 1 (by decide) (validLDfa_pushL_L1_2 hv_t2)
                            have henc_rem : encCounterHalf specR ((.L0001, d₂' + 1) :: rest₂) =
                                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                                  ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR tail₂) := by
                              cases d₂' with
                              | zero =>
                                  dsimp only [tail₂]; rw [encL_L0001, list_pow_0001_succ, list_pow_one]; rfl
                              | succ d₂'' =>
                                  dsimp only [tail₂]; rw [encL_L0001, list_pow_0001_succ, list_pow_0001_succ, encL_L0001]
                            have h2 := step_C_010
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR tail₂)
                              (encCounterHalf specL (pushR01 (2 * q) R))
                            have h3 := step_C_001
                              ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR tail₂)
                              ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (pushR01 (2 * q) R))
                            have h4 := step_C_0001 (encCounterHalf specR tail₂)
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (pushR01 (2 * q) R))
                            have hms : multiStep target_tm (coreEvalCfg ⟨.mCL, (.L01, d) :: (.L0001, d₂' + 1) :: rest₂, R⟩) (4 * q + 13) =
                                some (coreEvalCfg ⟨.mAR, pushL .L01 1 (pushL .L1 2 tail₂), pushR001 1 (pushR101 1 (pushR01 (2 * q) R))⟩) := by
                              rw [henc_rem] at hstep_pairs
                              have h1234 := ms_add (ms_add (ms_add hstep_pairs h2) h3) h4
                              have hrhs : coreEvalCfg ⟨.mAR, pushL .L01 1 (pushL .L1 2 tail₂), pushR001 1 (pushR101 1 (pushR01 (2 * q) R))⟩ =
                                  (cfgR (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR tail₂)) 3 (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (pushR01 (2 * q) R)))) := by
                                rw [eval_mAR, enc_pushL, enc_pushL, specL_body_L01, specL_body_L1,
                                    pushR001, pushR101, enc_pushRRaw, enc_pushRRaw, specR_body_R001, specR_body_R101]
                                simp [list_pow_succ_left, list_pow_zero, list_pow_one, ListBlank.append]
                              rw [hrhs]
                              simpa [show 4 * q + 3 + 5 + 5 = 4 * q + 13 by omega] using h1234
                            refine ⟨by simp [coreValidState]; exact ⟨validR_pushR001 1 (validR_pushR101 1 hrmid_v), hvar⟩, 4 * q + 13, ?_, hms⟩
                            cases d₂' with
                            | zero =>
                                cases rest₂ with
                                | nil =>
                                    have huL : CounterHalfUpdate specR [(.L01, d), (.L0001, 1)] [(.L01, 0), (.L1, 1)] (4 * q + 10) 4 false := by
                                      have h := hu_caseA specR [(.L01, d), (.L0001, 1)] [(.L01, 0), (.L1, 1)] []
                                      have hlu : stackRecordBitLen specR [(.L01, d), (.L0001, 1)] = 4 * q + 10 := by
                                        simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]; omega
                                      rw [hlu] at h; simpa [stackRecordBitLen, recLenL_L01, recLenL_L1] using h
                                    exact mk_scp_ft rfl rfl (by omega) huL (hu_pushR001_pushR101_pushR01 q R) (by omega) (by omega) (fun h => nomatch h) hms
                                | cons x xs =>
                                    rcases x with ⟨tx, dx⟩
                                    cases tx with
                                    | L1 =>
                                        have huL : CounterHalfUpdate specR ((.L01, d) :: (.L0001, 1) :: (.L1, dx) :: xs)
                                            (pushL .L01 1 (pushL .L1 2 ((.L1, dx) :: xs))) (4 * q + 10) 4 false := by
                                          have h := hu_caseB specR [(.L01, d), (.L0001, 1)] [(.L01, 0)] xs .L1 dx (dx + 2) (by decide)
                                          have h1 : dx - (dx + 2) = 0 := by omega
                                          have h2' : dx + 2 - dx = 2 := by omega
                                          have hd' : decide (dx + 2 < dx ∧ 2 ≤ dx) = false := by simp only [decide_eq_false_iff_not]; omega
                                          have hlu : stackRecordBitLen specR [(.L01, d), (.L0001, 1)] = 4 * q + 10 := by
                                            simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]; omega
                                          rw [hlu] at h; simpa [pushL, show dx + 1 + 1 = dx + 2 by omega, stackRecordBitLen, recLenL_L01, specL_stride, bodyLenL_L1, h1, h2', hd'] using h
                                        exact mk_scp_ft rfl rfl (by omega) huL (hu_pushR001_pushR101_pushR01 q R) (by omega) (by omega) (fun h => nomatch h) hms
                                    | L01 =>
                                        have huL : CounterHalfUpdate specR ((.L01, d) :: (.L0001, 1) :: (.L01, dx) :: xs)
                                            (pushL .L01 1 (pushL .L1 2 ((.L01, dx) :: xs))) (4 * q + 10) 4 false := by
                                          have h := hu_caseA specR [(.L01, d), (.L0001, 1)] [(.L01, 0), (.L1, 1)] ((.L01, dx) :: xs)
                                          have hlu : stackRecordBitLen specR [(.L01, d), (.L0001, 1)] = 4 * q + 10 := by
                                            simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]; omega
                                          rw [hlu] at h; simpa [pushL, stackRecordBitLen, recLenL_L01, recLenL_L1] using h
                                        exact mk_scp_ft rfl rfl (by omega) huL (hu_pushR001_pushR101_pushR01 q R) (by omega) (by omega) (fun h => nomatch h) hms
                                    | L001 =>
                                        have huL : CounterHalfUpdate specR ((.L01, d) :: (.L0001, 1) :: (.L001, dx) :: xs)
                                            (pushL .L01 1 (pushL .L1 2 ((.L001, dx) :: xs))) (4 * q + 10) 4 false := by
                                          have h := hu_caseA specR [(.L01, d), (.L0001, 1)] [(.L01, 0), (.L1, 1)] ((.L001, dx) :: xs)
                                          have hlu : stackRecordBitLen specR [(.L01, d), (.L0001, 1)] = 4 * q + 10 := by
                                            simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]; omega
                                          rw [hlu] at h; simpa [pushL, stackRecordBitLen, recLenL_L01, recLenL_L1] using h
                                        exact mk_scp_ft rfl rfl (by omega) huL (hu_pushR001_pushR101_pushR01 q R) (by omega) (by omega) (fun h => nomatch h) hms
                                    | L0001 =>
                                        have huL : CounterHalfUpdate specR ((.L01, d) :: (.L0001, 1) :: (.L0001, dx) :: xs)
                                            (pushL .L01 1 (pushL .L1 2 ((.L0001, dx) :: xs))) (4 * q + 10) 4 false := by
                                          have h := hu_caseA specR [(.L01, d), (.L0001, 1)] [(.L01, 0), (.L1, 1)] ((.L0001, dx) :: xs)
                                          have hlu : stackRecordBitLen specR [(.L01, d), (.L0001, 1)] = 4 * q + 10 := by
                                            simp [stackRecordBitLen, recLenL_L01, recLenL_L0001]; omega
                                          rw [hlu] at h; simpa [pushL, stackRecordBitLen, recLenL_L01, recLenL_L1] using h
                                        exact mk_scp_ft rfl rfl (by omega) huL (hu_pushR001_pushR101_pushR01 q R) (by omega) (by omega) (fun h => nomatch h) hms
                            | succ d₂'' =>
                                have huL : CounterHalfUpdate specR ((.L01, d) :: (.L0001, d₂'' + 2) :: rest₂)
                                    ((.L01, 0) :: (.L1, 1) :: (.L0001, d₂'') :: rest₂) (4 * q + 10) 4 true := by
                                  have h := hu_caseB specR [(.L01, d)] [(.L01, 0), (.L1, 1)] rest₂ .L0001 (d₂'' + 2) d₂'' (by decide)
                                  have h1 : (d₂'' + 2) - d₂'' = 2 := by omega
                                  have h2' : d₂'' - (d₂'' + 2) = 0 := by omega
                                  have hdec : decide (d₂'' < d₂'' + 2 ∧ 2 ≤ d₂'' + 2) = true := by simp only [decide_eq_true_eq]; omega
                                  have hlu : stackRecordBitLen specR [(.L01, d)] = 4 * q + 2 := by simp [stackRecordBitLen, recLenL_L01]; omega
                                  have hlv : stackRecordBitLen specR [(.L01, 0), (.L1, 1)] = 4 := by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]
                                  simpa [hlu, hlv, specL_stride, bodyLenL_L0001, h1, h2', hdec, show 4 * q + 2 + 2 * 4 = 4 * q + 10 by omega] using h
                                exact mk_scp_ft rfl rfl (by omega)
                                  (by simpa [tail₂, pushL] using huL)
                                  (hu_pushR001_pushR101_pushR01 q R) (by omega) (by omega)
                                  (by intro _
                                      have hbr : stackRecordBitLen specL (pushR001 1 (pushR101 1 (pushR01 (2 * q) R))) =
                                          stackRecordBitLen specL R + 6 + 4 * q := by
                                        rw [pushR001, pushR101, pushR01, bl_pushRRaw, bl_pushRRaw, bl_pushRRaw]; simp [bodyLenR_R001, bodyLenR_R101, bodyLenR_R01]; omega
                                      change stackRecordBitLen specR ((.L01, d) :: (.L0001, d₂'' + 1 + 1) :: rest₂) + stackRecordBitLen specL R ≤
                                        stackRecordBitLen specR (pushL .L01 1 (pushL .L1 2 tail₂)) + stackRecordBitLen specL (pushR001 1 (pushR101 1 (pushR01 (2 * q) R)))
                                      rw [hbr]
                                      simp [tail₂, pushL, stackRecordBitLen, recLenL_L01, recLenL_L1, recLenL_L0001]; omega) hms
  | mAR =>
      have hL_df : validLDfa false L = true := validARL_imp_validLDfa hL
      have hL_not3 := validARL_not_L0001 hL
      cases R with
      | nil =>
          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, []⟩) 3 =
              some (coreEvalCfg ⟨.mCL, L, [(.R01, 0)]⟩) := by
            rw [eval_mAR, eval_mCL, encR_nil, encR_R01, encR_nil]
            simpa [list_pow_one, ListBlank.append] using step_A_nil (encCounterHalf specR L)
          refine ⟨by simp [coreValidState, hL_df, validR], 3, ?_, hms⟩
          have huR : CounterHalfUpdate specL [] [(.R01, 0)] 0 2 false := by
            simpa [stackRecordBitLen, recLenR_R01] using hu_caseA specL [] [(.R01, 0)] []
          exact mk_scp_tf rfl rfl (by decide) (hu_refl specR L) huR (by decide) (by decide) (fun h => nomatch h) (fun h => nomatch h) hms
      | cons f rest =>
          rcases f with ⟨t, d⟩
          have hrt := validR_tail hR
          cases t with
          | R01 =>
              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
              have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R01, d) :: rest⟩) (2 * (d + 1)) =
                  some (coreEvalCfg ⟨.mAR, pushL .L01 (d + 1) L, rest⟩) := by
                rw [eval_mAR, eval_mAR, encR_R01, enc_pushL]
                exact step_A_R01_run (d + 1) (encCounterHalf specR L) (encCounterHalf specL rest)
              refine ⟨by simp [coreValidState, hrt, validARL_pushL_L01 (d + 1) (by omega) hL_df], 2 * (d + 1), ?_, hms⟩
              have huL : CounterHalfUpdate specR L (pushL .L01 (d + 1) L) 0 (2 * (d + 1)) false := by
                simpa [bodyLenL_L01, show (d + 1) * 2 = 2 * (d + 1) by omega] using hu_pushL .L01 (d + 1) L
              have huR : CounterHalfUpdate specL ((.R01, d) :: rest) rest (2 * (d + 1)) 0 false := by
                simpa [stackRecordBitLen, recLenR_R01] using hu_caseA specL [(.R01, d)] [] rest
              exact mk_scp_tt rfl rfl (by omega) huL huR (by omega) (by omega)
                (by rw [bl_pushL]; simp [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001]; try omega)
          | R001 =>
              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
              let tail := match d with | 0 => rest | d' + 1 => (.R001, d') :: rest
              have hv_tail : validR tail = true := by
                cases d with
                | zero => exact hrt
                | succ d' => cases rest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simpa [tail, validR] using hR
              have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R001, d) :: rest⟩) 3 =
                  some (coreEvalCfg ⟨.mCL, L, pushR01 1 (pushR1 1 tail)⟩) := by
                rw [eval_mAR, eval_mCL, pushR01, enc_pushRRaw, enc_pushR1_one]
                have henc : encCounterHalf specL ((.R001, d) :: rest) =
                    (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL tail := by
                  cases d with | zero => dsimp only [tail]; rw [encR_R001, list_pow_one]; rfl | succ d' => dsimp only [tail]; rw [encR_R001, encR_R001, list_pow_001_succ]
                rw [henc]
                simpa [specR_body_R01, list_pow_one, ListBlank.append] using step_A_00 (encCounterHalf specR L) ((1 : Fin 2) >> encCounterHalf specL tail)
              refine ⟨by simp [coreValidState]; exact ⟨validR_pushR01 1 (validR_pushR1_one hv_tail), Or.inl hL_df⟩, 3, ?_, hms⟩
              cases d with
              | zero =>
                  obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ := hu_pushR01_pushR1_one [(.R001, 0)] rest
                  simp only [stackRecordBitLen, recLenR_R001] at hrdR
                  exact mk_scp_tf rfl rfl (by decide) (hu_refl specR L) hhuR (by omega) (by omega) (fun h => nomatch h)
                    (by intro _; rw [pushR01, bl_pushRRaw, bl_pushR1_one]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, stackRecordBitLen, recLenR_R001]; omega) hms
              | succ d' =>
                  have hp : pushR01 1 (pushR1 1 ((.R001, d') :: rest)) = (.R01, 0) :: (.R1, 0) :: (.R001, d') :: rest := rfl
                  have huR : CounterHalfUpdate specL ((.R001, d' + 1) :: rest) ((.R01, 0) :: (.R1, 0) :: (.R001, d') :: rest)
                      3 3 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                    have h := hu_caseB specL [] [(.R01, 0), (.R1, 0)] rest .R001 (d' + 1) d' (by decide)
                    have h1 : (d' + 1) - d' = 1 := by omega
                    have h2 : d' - (d' + 1) = 0 := by omega
                    simpa [stackRecordBitLen, recLenR_R01, recLenR_R1, specR_stride, bodyLenR_R001, h1, h2] using h
                  exact mk_scp_tf rfl rfl (by decide) (hu_refl specR L) (by simpa [tail, hp] using huR)
                    (by decide) (by decide) (fun h => nomatch h)
                    (by intro _; simp [tail, hp, stackRecordBitLen, recLenR_R01, recLenR_R1, recLenR_R001]; omega) hms
          | R0 =>
              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
              have hd2 : 2 ≤ d := by
                cases rest with
                | nil => simp [validR] at hR
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [validR] at hR; exact hR.1; exact hR.1
              have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R0, d) :: rest⟩) 3 =
                  some (coreEvalCfg ⟨.mCL, L, pushR01 1 (push0kR (d - 1) rest)⟩) := by
                rw [eval_mAR, eval_mCL, encR_R0, pushR01, enc_pushRRaw, enc_push0kR]
                rw [show d + 1 = 2 + (d - 1) by omega, list_pow_add, append_assoc_lb]
                simpa [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_succ_left, list_pow_zero, list_pow_one, ListBlank.append] using
                  step_A_00 (encCounterHalf specR L) ((([0] : List (Fin 2)) ^ (d - 1)) +> encCounterHalf specL rest)
              refine ⟨by simp [coreValidState, hL_df, validR_pushR01 1 (validR_push0kR (d - 1) hrt)], 3, ?_, hms⟩
              have hrest_ne : rest ≠ [] := by intro he; rw [he] at hR; simp [validR] at hR
              match d, hd2 with
              | 2, _ =>
                  obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ := hu_pushR01_push0kR 1 (by decide) [(.R0, 2)] rest
                  simp only [stackRecordBitLen, recLenR_R0] at hrdR
                  exact mk_scp_tf rfl rfl (by decide) (hu_refl specR L) (by simpa using hhuR) (by omega) (by omega) (fun h => nomatch h)
                    (by intro _
                        have hbl := bl_push0kR 1 rest
                        rcases hbl with ⟨h1, _⟩ | hgt
                        · exact absurd h1 hrest_ne
                        · rw [pushR01, bl_pushRRaw]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, stackRecordBitLen, recLenR_R0]; omega) hms
              | 3, _ =>
                  obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ := hu_pushR01_push0kR 2 (by decide) [(.R0, 3)] rest
                  simp only [stackRecordBitLen, recLenR_R0] at hrdR
                  exact mk_scp_tf rfl rfl (by decide) (hu_refl specR L) (by simpa using hhuR) (by omega) (by omega) (fun h => nomatch h)
                    (by intro _
                        have hbl := bl_push0kR 2 rest
                        rcases hbl with ⟨h1, _⟩ | hgt
                        · exact absurd h1 hrest_ne
                        · rw [pushR01, bl_pushRRaw]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, stackRecordBitLen, recLenR_R0]; omega) hms
              | m + 4, _ =>
                  -- `d - 1 = m + 3 >= 3`, and `rest` starts with `R1` or `R101`! So `push0kR (m+3) rest = (.R0, m+2) :: rest`!
                  have hpush : pushR01 1 (push0kR (m + 3) rest) = (.R01, 0) :: (.R0, m + 2) :: rest := by
                    cases rest with
                    | nil => exact absurd rfl hrest_ne
                    | cons g rs => rcases g with ⟨tg, dg⟩; cases tg with
                        | R1 | R101 => simp [push0kR, pushR01, pushRRaw]
                        | R0 | R01 | R001 => simp [validR] at hR
                  have huR : CounterHalfUpdate specL ((.R0, m + 4) :: rest) ((.R01, 0) :: (.R0, m + 2) :: rest) 2 2 true := by
                    have h := hu_caseB specL [] [(.R01, 0)] rest .R0 (m + 4) (m + 2) (by decide)
                    have h1 : (m + 4) - (m + 2) = 2 := by omega
                    have h2 : (m + 2) - (m + 4) = 0 := by omega
                    have hdec : decide (m + 2 < m + 4 ∧ 2 ≤ m + 4) = true := by simp only [decide_eq_true_eq]; omega
                    simpa [stackRecordBitLen, recLenR_R01, specR_stride, bodyLenR_R0, h1, h2, hdec] using h
                  exact mk_scp_tf rfl rfl (by decide) (hu_refl specR L) (by simpa [show m + 4 - 1 = m + 3 by omega, hpush] using huR)
                    (by decide) (by decide) (fun h => nomatch h)
                    (by intro _; simp [show m + 4 - 1 = m + 3 by omega, hpush, stackRecordBitLen, recLenR_R0, recLenR_R01]; omega) hms
          | R101 =>
              have hL1_v : validARL (pushL .L1 1 (push0L L)) = true := validARL_L1_push0L hL
              have hL1_not3 := validARL_not_L0001 hL1_v
              have hL2_eq : push0L (pushL .L1 1 (push0L L)) = pushL .L01 1 (push0L L) := push0L_L1_push0L_eq hL
              have hL2_cl : (validLDfa false (push0L (pushL .L1 1 (push0L L))) ||
                  validLDfa true (push0L (pushL .L1 1 (push0L L)))) = true := validARL_push0L_validCL hL1_v
              cases d with
              | succ d' =>
                  simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                  let tail := match d' with | 0 => rest | d'' + 1 => (.R101, d'') :: rest
                  have hv_tail : validR tail = true := by
                    cases d' with
                    | zero => exact hrt
                    | succ d'' => cases rest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simpa [tail, validR] using hR
                  have hencR : encCounterHalf specL ((.R101, d' + 1) :: rest) =
                      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL tail := by
                    cases d' with
                    | zero => dsimp only [tail]; rw [encR_R101, list_pow_101_succ, list_pow_one]; rfl
                    | succ d'' => dsimp only [tail]; rw [encR_R101, list_pow_101_succ, list_pow_101_succ, encR_R101]
                  have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R101, d' + 1) :: rest⟩) 6 =
                      some (coreEvalCfg ⟨.mCL, push0L (pushL .L1 1 (push0L L)), pushR001 1 tail⟩) := by
                    rw [eval_mAR, eval_mCL, hencR, enc_push0L hL1_not3, enc_pushL, enc_push0L hL_not3, pushR001, enc_pushRRaw]
                    have h1 := step_A_10 (encCounterHalf specR L)
                      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL tail)
                    have h2 := step_A_110 ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                      ((1 : Fin 2) >> encCounterHalf specL tail)
                    simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append] using ms_add h1 h2
                  refine ⟨by simp [coreValidState]; exact ⟨validR_pushR001 1 hv_tail, by simpa [Bool.or_eq_true] using hL2_cl⟩, 6, ?_, hms⟩
                  obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L01_cnt_push0L 0 hL
                  rw [← hL2_eq] at hblL hhuL
                  cases d' with
                  | zero =>
                      have huR : CounterHalfUpdate specL ((.R101, 1) :: rest) (pushR001 1 rest) 6 3 false := by
                        simpa [stackRecordBitLen, recLenR_R101, pushR001, bodyLenR_R001] using
                          hu_pushRRaw_any .R001 1 (by decide) [(.R101, 1)] [] rest
                      exact mk_scp_tf rfl rfl (by decide) hhuL huR (by omega) (by omega)
                        (by intro _; omega) (fun h => nomatch h) hms
                  | succ d'' =>
                      have huR : CounterHalfUpdate specL ((.R101, d'' + 2) :: rest) ((.R001, 0) :: (.R101, d'') :: rest) 6 3 true := by
                        have h := hu_caseB specL [] [(.R001, 0)] rest .R101 (d'' + 2) d'' (by decide)
                        have h1 : (d'' + 2) - d'' = 2 := by omega
                        have h2 : d'' - (d'' + 2) = 0 := by omega
                        have hd : decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2) = true := by simp only [decide_eq_true_eq]; omega
                        simpa [stackRecordBitLen, recLenR_R001, specR_stride, bodyLenR_R101, h1, h2, hd] using h
                      exact mk_scp_tf rfl rfl (by decide) hhuL (by simpa [tail, pushR001, pushRRaw] using huR)
                        (by omega) (by omega) (by intro _; omega)
                        (by intro _; simp [tail, pushR001, pushRRaw, stackRecordBitLen, recLenR_R101, recLenR_R001]; omega) hms
              | zero =>
                  cases rest with
                  | nil =>
                      simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                      have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, [(.R101, 0)]⟩) 2 =
                          some (coreEvalCfg ⟨.mAR, pushL .L1 1 (push0L L), [(.R1, 0)]⟩) := by
                        rw [eval_mAR, eval_mAR, encR_R101, encR_R1, encR_nil, enc_pushL, enc_push0L hL_not3]
                        simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append] using step_A_10 (encCounterHalf specR L) ((1 : Fin 2) >> (default : ListBlank (Fin 2)))
                      refine ⟨by simp [coreValidState, validR, hL1_v], 2, ?_, hms⟩
                      obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L1_push0L hL
                      have huR : CounterHalfUpdate specL [(.R101, 0)] [(.R1, 0)] 3 1 false := by
                        simpa [stackRecordBitLen, recLenR_R101, recLenR_R1] using hu_caseA specL [(.R101, 0)] [(.R1, 0)] []
                      exact mk_scp_tt rfl rfl (by decide) hhuL huR (by omega) (by omega) (by omega)
                  | cons g rest₂ =>
                      rcases g with ⟨t₂, d₂⟩
                      have hrt2 := validR_tail hrt
                      cases t₂ with
                      | R101 => simp [validR] at hR
                      | R01 =>
                          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R101, 0) :: (.R01, d₂) :: rest₂⟩) (2 * (d₂ + 2)) =
                              some (coreEvalCfg ⟨.mAR, pushL .L1 1 (pushL .L01 (d₂ + 1) (push0L L)), pushR1 1 rest₂⟩) := by
                            rw [eval_mAR, eval_mAR, encR_R101, encR_R01, enc_pushL, enc_pushL, enc_push0L hL_not3, enc_pushR1_one]
                            have h1 := step_A_10 (encCounterHalf specR L)
                              ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> encCounterHalf specL rest₂))
                            have h2 := step_A_1_R01_run d₂ ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L) (encCounterHalf specL rest₂)
                            have hpow : (([0, 1] : List (Fin 2)) ^ d₂) +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L) =
                                (([0, 1] : List (Fin 2)) ^ (d₂ + 1)) +> ((0 : Fin 2) >> encCounterHalf specR L) := by
                              have : (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L =
                                  (([0, 1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encCounterHalf specR L) := by
                                simp [list_pow_one, ListBlank.append]
                              rw [this, ← append_assoc_lb, ← list_pow_add]
                            have hsum := ms_add h1 h2
                            rw [hpow] at hsum
                            simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append, show 2 + 2 * (d₂ + 1) = 2 * (d₂ + 2) by omega] using hsum
                          refine ⟨by simp [coreValidState, validR_pushR1_one hrt2, validARL_L1_L01_push0L (d₂ + 1) (by omega) hL],
                            2 * (d₂ + 2), ?_, hms⟩
                          obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L1_L01_push0L d₂ hL
                          -- `rest₂` CANNOT start with `R01` (because `(.R01, d₂) :: rest₂` is valid!), so `pushR1 1 rest₂` has `peelR = false`!
                          have hne_r01 : match rest₂ with | (.R01, _) :: _ => False | _ => True := by
                            cases rest₂ with | nil => trivial | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> first | trivial | simp [validR] at hrt
                          have huR : CounterHalfUpdate specL ((.R101, 0) :: (.R01, d₂) :: rest₂) (pushR1 1 rest₂)
                              (3 + 2 * (d₂ + 1)) 1 false := by
                            cases rest₂ with
                            | nil =>
                                have h := hu_caseA specL [(.R101, 0), (.R01, d₂)] [(.R1, 0)] []
                                have hlu : stackRecordBitLen specL [(.R101, 0), (.R01, d₂)] = 3 + 2 * (d₂ + 1) := by
                                  simp [stackRecordBitLen, recLenR_R101, recLenR_R01]
                                rw [hlu] at h; simpa [pushR1, pushRRaw, stackRecordBitLen, recLenR_R1] using h
                            | cons x xs =>
                                rcases x with ⟨tx, dx⟩
                                cases tx with
                                | R01 => exact False.elim hne_r01
                                | R1 =>
                                    have h := hu_caseB specL [(.R101, 0), (.R01, d₂)] [] xs .R1 dx (dx + 1) (by decide)
                                    have h1 : dx - (dx + 1) = 0 := by omega
                                    have h2 : dx + 1 - dx = 1 := by omega
                                    have hd : decide (dx + 1 < dx ∧ 2 ≤ dx) = false := by simp only [decide_eq_false_iff_not]; omega
                                    have hlu : stackRecordBitLen specL [(.R101, 0), (.R01, d₂)] = 3 + 2 * (d₂ + 1) := by
                                      simp [stackRecordBitLen, recLenR_R101, recLenR_R01]
                                    rw [hlu] at h; simpa [pushR1, pushRRaw, stackRecordBitLen, specR_stride, bodyLenR_R1, h1, h2, hd] using h
                                | R0 =>
                                    have h := hu_caseA specL [(.R101, 0), (.R01, d₂)] [(.R1, 0)] ((.R0, dx) :: xs)
                                    have hlu : stackRecordBitLen specL [(.R101, 0), (.R01, d₂)] = 3 + 2 * (d₂ + 1) := by
                                      simp [stackRecordBitLen, recLenR_R101, recLenR_R01]
                                    rw [hlu] at h; simpa [pushR1, pushRRaw, stackRecordBitLen, recLenR_R1] using h
                                | R001 =>
                                    have h := hu_caseA specL [(.R101, 0), (.R01, d₂)] [(.R1, 0)] ((.R001, dx) :: xs)
                                    have hlu : stackRecordBitLen specL [(.R101, 0), (.R01, d₂)] = 3 + 2 * (d₂ + 1) := by
                                      simp [stackRecordBitLen, recLenR_R101, recLenR_R01]
                                    rw [hlu] at h; simpa [pushR1, pushRRaw, stackRecordBitLen, recLenR_R1] using h
                                | R101 =>
                                    have h := hu_caseA specL [(.R101, 0), (.R01, d₂)] [(.R1, 0)] ((.R101, dx) :: xs)
                                    have hlu : stackRecordBitLen specL [(.R101, 0), (.R01, d₂)] = 3 + 2 * (d₂ + 1) := by
                                      simp [stackRecordBitLen, recLenR_R101, recLenR_R01]
                                    rw [hlu] at h; simpa [pushR1, pushRRaw, stackRecordBitLen, recLenR_R1] using h
                          exact mk_scp_tt rfl rfl (by omega) hhuL huR (by omega) (by omega) (by omega)
                      | R001 =>
                          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R101, 0) :: (.R001, d₂) :: rest₂⟩) 2 =
                              some (coreEvalCfg ⟨.mAR, pushL .L1 1 (push0L L), (.R1, 0) :: (.R001, d₂) :: rest₂⟩) := by
                            rw [eval_mAR, eval_mAR, encR_R101, encR_R1, enc_pushL, enc_push0L hL_not3]
                            simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append] using
                              step_A_10 (encCounterHalf specR L) ((1 : Fin 2) >> encCounterHalf specL ((.R001, d₂) :: rest₂))
                          have hvr' : validR ((.R1, 0) :: (.R001, d₂) :: rest₂) = true := by
                            simpa [validR] using hrt
                          refine ⟨by simp [coreValidState, hvr', hL1_v], 2, ?_, hms⟩
                          obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L1_push0L hL
                          have huR : CounterHalfUpdate specL ((.R101, 0) :: (.R001, d₂) :: rest₂) ((.R1, 0) :: (.R001, d₂) :: rest₂) 3 1 false := by
                            simpa [stackRecordBitLen, recLenR_R101, recLenR_R1] using
                              hu_caseA specL [(.R101, 0)] [(.R1, 0)] ((.R001, d₂) :: rest₂)
                          exact mk_scp_tt rfl rfl (by decide) hhuL huR (by omega) (by omega) (by omega)
                      | R0 =>
                          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R101, 0) :: (.R0, d₂) :: rest₂⟩) 2 =
                              some (coreEvalCfg ⟨.mAR, pushL .L1 1 (push0L L), (.R1, 0) :: (.R0, d₂) :: rest₂⟩) := by
                            rw [eval_mAR, eval_mAR, encR_R101, encR_R1, enc_pushL, enc_push0L hL_not3]
                            simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append] using
                              step_A_10 (encCounterHalf specR L) ((1 : Fin 2) >> encCounterHalf specL ((.R0, d₂) :: rest₂))
                          have hvr' : validR ((.R1, 0) :: (.R0, d₂) :: rest₂) = true := by
                            simpa [validR] using hrt
                          refine ⟨by simp [coreValidState, hvr', hL1_v], 2, ?_, hms⟩
                          obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L1_push0L hL
                          have huR : CounterHalfUpdate specL ((.R101, 0) :: (.R0, d₂) :: rest₂) ((.R1, 0) :: (.R0, d₂) :: rest₂) 3 1 false := by
                            simpa [stackRecordBitLen, recLenR_R101, recLenR_R1] using
                              hu_caseA specL [(.R101, 0)] [(.R1, 0)] ((.R0, d₂) :: rest₂)
                          exact mk_scp_tt rfl rfl (by decide) hhuL huR (by omega) (by omega) (by omega)
                      | R1 =>
                          cases d₂ with
                          | succ _ => simp [coreStepMacro] at hs
                          | zero =>
                              obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L01_cnt_push0L 0 hL
                              rw [← hL2_eq] at hblL hhuL
                              cases rest₂ with
                              | nil =>
                                  simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                                  have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, [(.R101, 0), (.R1, 0)]⟩) 6 =
                                      some (coreEvalCfg ⟨.mCL, push0L (pushL .L1 1 (push0L L)), []⟩) := by
                                    rw [eval_mAR, eval_mCL, encR_R101, encR_R1, encR_nil, enc_push0L hL1_not3, enc_pushL, enc_push0L hL_not3]
                                    have h1 := step_A_10 (encCounterHalf specR L) ((1 : Fin 2) >> (1 : Fin 2) >> default)
                                    have h2 := step_A_110 ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L) default
                                    rw [zero_cons_default_lb] at h2
                                    simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append, zero_cons_default_lb] using ms_add h1 h2
                                  refine ⟨by simp [coreValidState, validR, hL2_cl], 6, ?_, hms⟩
                                  have huR : CounterHalfUpdate specL [(.R101, 0), (.R1, 0)] [] 4 0 false := by
                                    simpa [stackRecordBitLen, recLenR_R101, recLenR_R1] using hu_caseA specL [(.R101, 0), (.R1, 0)] [] []
                                  exact mk_scp_tf rfl rfl (by decide) hhuL huR (by omega) (by omega) (by intro _; omega) (fun h => nomatch h) hms
                              | cons h3 r4 =>
                                  rcases h3 with ⟨t₃, d₃⟩
                                  have hrt3 := validR_tail hrt2
                                  cases t₃ with
                                  | R1 => simp [validR] at hrt
                                  | R101 => simp [coreStepMacro] at hs
                                  | R01 => simp [validR] at hrt
                                  | R001 =>
                                      cases d₃ with
                                      | zero =>
                                          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                                          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R101, 0) :: (.R1, 0) :: (.R001, 0) :: r4⟩) 6 =
                                              some (coreEvalCfg ⟨.mCL, push0L (pushL .L1 1 (push0L L)), push0kR 3 (pushR1 1 r4)⟩) := by
                                            rw [eval_mAR, eval_mCL, encR_R101, encR_R1, encR_R001, enc_push0L hL1_not3, enc_pushL, enc_push0L hL_not3, enc_push0kR, enc_pushR1_one]
                                            have h1 := step_A_10 (encCounterHalf specR L)
                                              ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL r4)
                                            have h2 := step_A_110 ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                                              ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL r4)
                                            simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_succ_left, list_pow_zero, list_pow_one, ListBlank.append] using ms_add h1 h2
                                          refine ⟨by simp [coreValidState, validR_push0kR 3 (validR_pushR1_one hrt3), hL2_cl], 6, ?_, hms⟩
                                          have hpush3 : push0kR 3 (pushR1 1 r4) = (.R0, 2) :: pushR1 1 r4 := by
                                            have hs1 := pushR1_one_starts_R1_or_R101 r4
                                            cases hp : pushR1 1 r4 with
                                            | nil => rw [hp] at hs1; exact False.elim hs1
                                            | cons x _ => rw [hp] at hs1; rcases x with ⟨tx, _⟩; cases tx with
                                                | R1 | R101 => simp [push0kR]
                                                | R0 | R01 | R001 => exact False.elim hs1
                                          obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ :=
                                            hu_pushR1_one_any [(.R101, 0), (.R1, 0), (.R001, 0)] [(.R0, 2)] r4
                                          simp only [stackRecordBitLen, recLenR_R101, recLenR_R1, recLenR_R001, recLenR_R0] at hrdR hwrR
                                          exact mk_scp_tf rfl rfl (by decide) hhuL (by simpa [hpush3] using hhuR) (by omega) (by omega)
                                            (by intro _; omega)
                                            (by intro _; rw [hpush3]; simp [stackRecordBitLen, recLenR_R101, recLenR_R1, recLenR_R001, recLenR_R0, bl_pushR1_one]; omega) hms
                                      | succ d₃' =>
                                          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                                          have hv' : validR ((.R0, 2) :: (.R1, 0) :: (.R001, d₃') :: r4) = true := by
                                            have hv_sub : validR ((.R001, d₃') :: r4) = true := by
                                              cases r4 with | nil => rfl | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> simpa [validR] using hrt2
                                            simpa [validR] using hv_sub
                                          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R101, 0) :: (.R1, 0) :: (.R001, d₃' + 1) :: r4⟩) 6 =
                                              some (coreEvalCfg ⟨.mCL, push0L (pushL .L1 1 (push0L L)), (.R0, 2) :: (.R1, 0) :: (.R001, d₃') :: r4⟩) := by
                                            rw [eval_mAR, eval_mCL, encR_R101, encR_R1, encR_R001, encR_R0, encR_R1, encR_R001, enc_push0L hL1_not3, enc_pushL, enc_push0L hL_not3, list_pow_001_succ]
                                            have h1 := step_A_10 (encCounterHalf specR L)
                                              ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d₃' + 1)) +> encCounterHalf specL r4))
                                            have h2 := step_A_110 ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                                              ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d₃' + 1)) +> encCounterHalf specL r4))
                                            simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_succ_left, list_pow_zero, list_pow_one, ListBlank.append] using ms_add h1 h2
                                          refine ⟨by simp [coreValidState, hv', hL2_cl], 6, ?_, hms⟩
                                          have huR : CounterHalfUpdate specL ((.R101, 0) :: (.R1, 0) :: (.R001, d₃' + 1) :: r4)
                                              ((.R0, 2) :: (.R1, 0) :: (.R001, d₃') :: r4) 7 4 (decide (d₃' < d₃' + 1 ∧ 2 ≤ d₃' + 1)) := by
                                            have h := hu_caseB specL [(.R101, 0), (.R1, 0)] [(.R0, 2), (.R1, 0)] r4 .R001 (d₃' + 1) d₃' (by decide)
                                            have h1 : (d₃' + 1) - d₃' = 1 := by omega
                                            have h2 : d₃' - (d₃' + 1) = 0 := by omega
                                            simpa [stackRecordBitLen, recLenR_R101, recLenR_R1, recLenR_R0, specR_stride, bodyLenR_R001, h1, h2] using h
                                          exact mk_scp_tf rfl rfl (by decide) hhuL huR (by omega) (by omega)
                                            (by intro _; omega)
                                            (by intro _; simp [stackRecordBitLen, recLenR_R101, recLenR_R1, recLenR_R001, recLenR_R0]; omega) hms
                                  | R0 =>
                                      simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                                      have hv' : validR ((.R0, d₃ + 1) :: r4) = true := by
                                        cases r4 with
                                        | nil => simp [validR] at hrt2
                                        | cons x _ =>
                                            rcases x with ⟨tx, _⟩
                                            cases tx with
                                            | R1 => simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at hrt2 ⊢; exact ⟨by omega, hrt2.2⟩
                                            | R101 => simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at hrt2 ⊢; exact ⟨by omega, hrt2.2⟩
                                            | R0 | R01 | R001 => simp [validR] at hrt2
                                      have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R101, 0) :: (.R1, 0) :: (.R0, d₃) :: r4⟩) 6 =
                                          some (coreEvalCfg ⟨.mCL, push0L (pushL .L1 1 (push0L L)), (.R0, d₃ + 1) :: r4⟩) := by
                                        rw [eval_mAR, eval_mCL, encR_R101, encR_R1, encR_R0, encR_R0, enc_push0L hL1_not3, enc_pushL, enc_push0L hL_not3, pow0_succ]
                                        have h1 := step_A_10 (encCounterHalf specR L)
                                          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d₃) +> encCounterHalf specL r4))
                                        have h2 := step_A_110 ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                                          ((([0] : List (Fin 2)) ^ d₃) +> encCounterHalf specL r4)
                                        rw [pow0_succ, pow0_succ]
                                        simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append] using ms_add h1 h2
                                      refine ⟨by simp [coreValidState, hv', hL2_cl], 6, ?_, hms⟩
                                      have huR : CounterHalfUpdate specL ((.R101, 0) :: (.R1, 0) :: (.R0, d₃) :: r4)
                                          ((.R0, d₃ + 1) :: r4) 4 1 false := by
                                        have h := hu_caseB specL [(.R101, 0), (.R1, 0)] [] r4 .R0 d₃ (d₃ + 1) (by decide)
                                        have h1 : d₃ - (d₃ + 1) = 0 := by omega
                                        have h2 : d₃ + 1 - d₃ = 1 := by omega
                                        have hd : decide (d₃ + 1 < d₃ ∧ 2 ≤ d₃) = false := by simp only [decide_eq_false_iff_not]; omega
                                        simpa [stackRecordBitLen, recLenR_R101, recLenR_R1, specR_stride, bodyLenR_R0, h1, h2, hd] using h
                                      exact mk_scp_tf rfl rfl (by decide) hhuL huR (by omega) (by omega) (by intro _; omega) (fun h => nomatch h) hms
          | R1 =>
              match d with
              | _ + 2 => simp [coreStepMacro] at hs
              | 1 =>
                  obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := validARL_push0L_bl_hu hL
                  have hL_cl := validARL_push0L_validCL hL
                  cases rest with
                  | nil =>
                      simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                      have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, [(.R1, 1)]⟩) 4 =
                          some (coreEvalCfg ⟨.mCL, push0L L, []⟩) := by
                        rw [eval_mAR, eval_mCL, encR_R1, encR_nil, enc_push0L hL_not3]
                        have h2 := step_A_110 (encCounterHalf specR L) default
                        rw [zero_cons_default_lb] at h2
                        simpa [list_pow_succ_left, list_pow_zero, ListBlank.append, zero_cons_default_lb] using h2
                      refine ⟨by simp [coreValidState, validR, hL_cl], 4, ?_, hms⟩
                      have huR : CounterHalfUpdate specL [(.R1, 1)] [] 2 0 false := by
                        simpa [stackRecordBitLen, recLenR_R1] using hu_caseA specL [(.R1, 1)] [] []
                      exact mk_scp_tf rfl rfl (by decide) hhuL huR (by omega) (by omega) (by intro _; omega) (fun h => nomatch h) hms
                  | cons g r3 =>
                      rcases g with ⟨t₂, d₂⟩
                      have hrt2 := validR_tail hrt
                      cases t₂ with
                      | R1 | R01 => simp [validR] at hR
                      | R101 => simp [coreStepMacro] at hs
                      | R001 =>
                          cases d₂ with
                          | zero =>
                              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                              have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R1, 1) :: (.R001, 0) :: r3⟩) 4 =
                                  some (coreEvalCfg ⟨.mCL, push0L L, push0kR 3 (pushR1 1 r3)⟩) := by
                                rw [eval_mAR, eval_mCL, encR_R1, encR_R001, enc_push0L hL_not3, enc_push0kR, enc_pushR1_one]
                                have h2 := step_A_110 (encCounterHalf specR L) ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL r3)
                                simpa [list_pow_succ_left, list_pow_zero, list_pow_one, ListBlank.append] using h2
                              refine ⟨by simp [coreValidState, validR_push0kR 3 (validR_pushR1_one hrt2), hL_cl], 4, ?_, hms⟩
                              have hpush3 : push0kR 3 (pushR1 1 r3) = (.R0, 2) :: pushR1 1 r3 := by
                                have hs1 := pushR1_one_starts_R1_or_R101 r3
                                cases hp : pushR1 1 r3 with
                                | nil => rw [hp] at hs1; exact False.elim hs1
                                | cons x _ => rw [hp] at hs1; rcases x with ⟨tx, _⟩; cases tx with
                                    | R1 | R101 => simp [push0kR]
                                    | R0 | R01 | R001 => exact False.elim hs1
                              obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ :=
                                hu_pushR1_one_any [(.R1, 1), (.R001, 0)] [(.R0, 2)] r3
                              simp only [stackRecordBitLen, recLenR_R1, recLenR_R001, recLenR_R0] at hrdR hwrR
                              exact mk_scp_tf rfl rfl (by decide) hhuL (by simpa [hpush3] using hhuR) (by omega) (by omega)
                                (by intro _; omega)
                                (by intro _; rw [hpush3]; simp [stackRecordBitLen, recLenR_R1, recLenR_R001, recLenR_R0, bl_pushR1_one]; omega) hms
                          | succ d₂' =>
                              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                              have hv' : validR ((.R0, 2) :: (.R1, 0) :: (.R001, d₂') :: r3) = true := by
                                have hv_sub : validR ((.R001, d₂') :: r3) = true := by
                                  cases r3 with | nil => rfl | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> simpa [validR] using hrt
                                simpa [validR] using hv_sub
                              have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R1, 1) :: (.R001, d₂' + 1) :: r3⟩) 4 =
                                  some (coreEvalCfg ⟨.mCL, push0L L, (.R0, 2) :: (.R1, 0) :: (.R001, d₂') :: r3⟩) := by
                                rw [eval_mAR, eval_mCL, encR_R1, encR_R001, encR_R0, encR_R1, encR_R001, enc_push0L hL_not3, list_pow_001_succ]
                                have h2 := step_A_110 (encCounterHalf specR L)
                                  ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encCounterHalf specL r3))
                                simpa [list_pow_succ_left, list_pow_zero, list_pow_one, ListBlank.append] using h2
                              refine ⟨by simp [coreValidState, hv', hL_cl], 4, ?_, hms⟩
                              have huR : CounterHalfUpdate specL ((.R1, 1) :: (.R001, d₂' + 1) :: r3)
                                  ((.R0, 2) :: (.R1, 0) :: (.R001, d₂') :: r3) 5 4 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) := by
                                have h := hu_caseB specL [(.R1, 1)] [(.R0, 2), (.R1, 0)] r3 .R001 (d₂' + 1) d₂' (by decide)
                                have h1 : (d₂' + 1) - d₂' = 1 := by omega
                                have h2 : d₂' - (d₂' + 1) = 0 := by omega
                                simpa [stackRecordBitLen, recLenR_R1, recLenR_R0, specR_stride, bodyLenR_R001, h1, h2] using h
                              exact mk_scp_tf rfl rfl (by decide) hhuL huR (by omega) (by omega)
                                (by intro _; omega)
                                (by intro _; simp [stackRecordBitLen, recLenR_R1, recLenR_R001, recLenR_R0]; omega) hms
                      | R0 =>
                          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                          have hv' : validR ((.R0, d₂ + 1) :: r3) = true := by
                            cases r3 with
                            | nil => simp [validR] at hrt
                            | cons x _ =>
                                rcases x with ⟨tx, _⟩
                                cases tx with
                                | R1 => simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at hrt ⊢; exact ⟨by omega, hrt.2⟩
                                | R101 => simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at hrt ⊢; exact ⟨by omega, hrt.2⟩
                                | R0 | R01 | R001 => simp [validR] at hrt
                          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R1, 1) :: (.R0, d₂) :: r3⟩) 4 =
                              some (coreEvalCfg ⟨.mCL, push0L L, (.R0, d₂ + 1) :: r3⟩) := by
                            rw [eval_mAR, eval_mCL, encR_R1, encR_R0, encR_R0, enc_push0L hL_not3, pow0_succ]
                            have h2 := step_A_110 (encCounterHalf specR L) ((([0] : List (Fin 2)) ^ d₂) +> encCounterHalf specL r3)
                            rw [pow0_succ, pow0_succ]
                            simpa [list_pow_succ_left, list_pow_zero, ListBlank.append] using h2
                          refine ⟨by simp [coreValidState, hv', hL_cl], 4, ?_, hms⟩
                          have huR : CounterHalfUpdate specL ((.R1, 1) :: (.R0, d₂) :: r3) ((.R0, d₂ + 1) :: r3) 2 1 false := by
                            have h := hu_caseB specL [(.R1, 1)] [] r3 .R0 d₂ (d₂ + 1) (by decide)
                            have h1 : d₂ - (d₂ + 1) = 0 := by omega
                            have h2 : d₂ + 1 - d₂ = 1 := by omega
                            have hd : decide (d₂ + 1 < d₂ ∧ 2 ≤ d₂) = false := by simp only [decide_eq_false_iff_not]; omega
                            simpa [stackRecordBitLen, recLenR_R1, specR_stride, bodyLenR_R0, h1, h2, hd] using h
                          exact mk_scp_tf rfl rfl (by decide) hhuL huR (by omega) (by omega) (by intro _; omega) (fun h => nomatch h) hms
              | 0 =>
                  cases rest with
                  | nil =>
                      simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                      have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, [(.R1, 0)]⟩) 2 =
                          some (coreEvalCfg ⟨.mAR, pushL .L1 1 (push0L L), []⟩) := by
                        rw [eval_mAR, eval_mAR, encR_R1, encR_nil, enc_pushL, enc_push0L hL_not3]
                        have h1 := step_A_10 (encCounterHalf specR L) default
                        rw [zero_cons_default_lb] at h1
                        simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, list_pow_one, ListBlank.append] using h1
                      refine ⟨by simp [coreValidState, validR, validARL_L1_push0L hL], 2, ?_, hms⟩
                      obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L1_push0L hL
                      have huR : CounterHalfUpdate specL [(.R1, 0)] [] 1 0 false := by
                        simpa [stackRecordBitLen, recLenR_R1] using hu_caseA specL [(.R1, 0)] [] []
                      exact mk_scp_tt rfl rfl (by decide) hhuL huR (by omega) (by omega) (by omega)
                  | cons g r3 =>
                      rcases g with ⟨t₂, d₂⟩
                      have hrt2 := validR_tail hrt
                      cases t₂ with
                      | R1 | R01 => simp [validR] at hR
                      | R101 =>
                          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                          let tail := match d₂ with | 0 => r3 | d₂' + 1 => (.R101, d₂') :: r3
                          have hv_tail : validR tail = true := by
                            cases d₂ with | zero => exact hrt2 | succ _ => cases r3 with | nil => rfl | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> simpa [tail, validR] using hrt
                          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R1, 0) :: (.R101, d₂) :: r3⟩) 4 =
                              some (coreEvalCfg ⟨.mCL, push0L L, pushR001 1 tail⟩) := by
                            rw [eval_mAR, eval_mCL, encR_R1, enc_push0L hL_not3, pushR001, enc_pushRRaw]
                            have henc : encCounterHalf specL ((.R101, d₂) :: r3) =
                                (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL tail := by
                              cases d₂ with | zero => dsimp only [tail]; rw [encR_R101, list_pow_one]; rfl | succ _ => dsimp only [tail]; rw [encR_R101, encR_R101, list_pow_101_succ]
                            rw [henc]
                            simpa [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append] using
                              step_A_110 (encCounterHalf specR L) ((1 : Fin 2) >> encCounterHalf specL tail)
                          refine ⟨by simp [coreValidState]; exact ⟨validR_pushR001 1 hv_tail, by simpa [Bool.or_eq_true] using validARL_push0L_validCL hL⟩, 4, ?_, hms⟩
                          obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := validARL_push0L_bl_hu hL
                          cases d₂ with
                          | zero =>
                              have huR : CounterHalfUpdate specL ((.R1, 0) :: (.R101, 0) :: r3) (pushR001 1 r3) 4 3 false := by
                                simpa [stackRecordBitLen, recLenR_R1, recLenR_R101, pushR001, bodyLenR_R001] using
                                  hu_pushRRaw_any .R001 1 (by decide) [(.R1, 0), (.R101, 0)] [] r3
                              exact mk_scp_tf rfl rfl (by decide) hhuL huR (by omega) (by omega) (by intro _; omega) (fun h => nomatch h) hms
                          | succ d₂' =>
                              have huR : CounterHalfUpdate specL ((.R1, 0) :: (.R101, d₂' + 1) :: r3)
                                  ((.R001, 0) :: (.R101, d₂') :: r3) 4 3 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) := by
                                have h := hu_caseB specL [(.R1, 0)] [(.R001, 0)] r3 .R101 (d₂' + 1) d₂' (by decide)
                                have h1 : (d₂' + 1) - d₂' = 1 := by omega
                                have h2 : d₂' - (d₂' + 1) = 0 := by omega
                                simpa [stackRecordBitLen, recLenR_R1, recLenR_R001, specR_stride, bodyLenR_R101, h1, h2] using h
                              exact mk_scp_tf rfl rfl (by decide) hhuL (by simpa [tail, pushR001, pushRRaw] using huR)
                                (by omega) (by omega) (by intro _; omega)
                                (by intro _; simp [tail, pushR001, pushRRaw, stackRecordBitLen, recLenR_R1, recLenR_R101, recLenR_R001]; omega) hms
                      | R001 =>
                          cases d₂ with
                          | zero =>
                              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                              have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R1, 0) :: (.R001, 0) :: r3⟩) 2 =
                                  some (coreEvalCfg ⟨.mAR, pushL .L1 1 (push0L L), pushR01 1 r3⟩) := by
                                rw [eval_mAR, eval_mAR, encR_R1, encR_R001, enc_pushL, enc_push0L hL_not3, pushR01, enc_pushRRaw]
                                simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append] using
                                  step_A_10 (encCounterHalf specR L) ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL r3)
                              refine ⟨by simp [coreValidState, validR_pushR01 1 hrt2, validARL_L1_push0L hL], 2, ?_, hms⟩
                              obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L1_push0L hL
                              have huR : CounterHalfUpdate specL ((.R1, 0) :: (.R001, 0) :: r3) (pushR01 1 r3) 4 2 false := by
                                simpa [stackRecordBitLen, recLenR_R1, recLenR_R001, pushR01, bodyLenR_R01] using
                                  hu_pushRRaw_any .R01 1 (by decide) [(.R1, 0), (.R001, 0)] [] r3
                              exact mk_scp_tt rfl rfl (by decide) hhuL huR (by omega) (by omega) (by omega)
                          | succ d₂' =>
                              simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                              let tail := match d₂' with | 0 => r3 | d₂'' + 1 => (.R001, d₂'') :: r3
                              have hv_tail : validR tail = true := by
                                cases d₂' with | zero => exact hrt2 | succ _ => cases r3 with | nil => rfl | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> simpa [tail, validR] using hrt
                              have hLp_cl : (validLDfa false (pushL .L01 1 (pushL .L1 1 (push0L L))) ||
                                  validLDfa true (pushL .L01 1 (pushL .L1 1 (push0L L)))) = true := by
                                have hv1 := validARL_imp_validLDfa (validARL_L1_push0L hL)
                                simp [validLDfa_pushL_L01 1 (by decide) (b := false) hv1]
                              have hencR : encCounterHalf specL ((.R001, d₂' + 1) :: r3) =
                                  (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL tail := by
                                cases d₂' with
                                | zero => dsimp only [tail]; rw [encR_R001, list_pow_001_succ, list_pow_one]; rfl
                                | succ _ => dsimp only [tail]; rw [encR_R001, list_pow_001_succ, list_pow_001_succ, encR_R001]
                              have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R1, 0) :: (.R001, d₂' + 1) :: r3⟩) 7 =
                                  some (coreEvalCfg ⟨.mCL, pushL .L01 1 (pushL .L1 1 (push0L L)), pushR01 1 (pushR1 1 tail)⟩) := by
                                rw [eval_mAR, eval_mCL, encR_R1, hencR, enc_pushL, enc_pushL, enc_push0L hL_not3, pushR01, enc_pushRRaw, enc_pushR1_one]
                                have h1 := step_A_10 (encCounterHalf specR L)
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL tail)
                                have h2 := step_A_01 ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                                  ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL tail)
                                have h3 := step_A_00 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                                  ((1 : Fin 2) >> encCounterHalf specL tail)
                                simpa [specL_body_L1, specL_body_L01, specL_body_L001, specL_body_L0001, bodyLenL_L1, bodyLenL_L01, bodyLenL_L001, bodyLenL_L0001, specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, list_pow_one, ListBlank.append] using ms_add (ms_add h1 h2) h3
                              refine ⟨by simp [coreValidState]; exact ⟨validR_pushR01 1 (validR_pushR1_one hv_tail), by simpa [Bool.or_eq_true] using hLp_cl⟩, 7, ?_, hms⟩
                              obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L01_L1_push0L hL
                              cases d₂' with
                              | zero =>
                                  obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ := hu_pushR01_pushR1_one [(.R1, 0), (.R001, 1)] r3
                                  simp only [stackRecordBitLen, recLenR_R1, recLenR_R001] at hrdR
                                  exact mk_scp_tf rfl rfl (by decide) hhuL hhuR (by omega) (by omega)
                                    (by intro _; omega)
                                    (by intro _; rw [pushR01, bl_pushRRaw, bl_pushR1_one]; simp [specR_body_R0, specR_body_R1, specR_body_R01, specR_body_R001, specR_body_R101, bodyLenR_R0, bodyLenR_R1, bodyLenR_R01, bodyLenR_R001, bodyLenR_R101, stackRecordBitLen, recLenR_R1, recLenR_R001]; omega) hms
                              | succ d₂'' =>
                                  have hp : pushR01 1 (pushR1 1 ((.R001, d₂'') :: r3)) = (.R01, 0) :: (.R1, 0) :: (.R001, d₂'') :: r3 := rfl
                                  have huR : CounterHalfUpdate specL ((.R1, 0) :: (.R001, d₂'' + 2) :: r3)
                                      ((.R01, 0) :: (.R1, 0) :: (.R001, d₂'') :: r3) 7 3 true := by
                                    have h := hu_caseB specL [(.R1, 0)] [(.R01, 0), (.R1, 0)] r3 .R001 (d₂'' + 2) d₂'' (by decide)
                                    have h1 : (d₂'' + 2) - d₂'' = 2 := by omega
                                    have h2 : d₂'' - (d₂'' + 2) = 0 := by omega
                                    have hd : decide (d₂'' < d₂'' + 2 ∧ 2 ≤ d₂'' + 2) = true := by simp only [decide_eq_true_eq]; omega
                                    simpa [stackRecordBitLen, recLenR_R1, recLenR_R01, specR_stride, bodyLenR_R001, h1, h2, hd] using h
                                  exact mk_scp_tf rfl rfl (by decide) hhuL (by simpa [tail, hp] using huR)
                                    (by omega) (by omega) (by intro _; omega)
                                    (by intro _; simp [tail, hp, stackRecordBitLen, recLenR_R1, recLenR_R001, recLenR_R01]; omega) hms
                      | R0 =>
                          simp only [coreStepMacro, Option.some.injEq] at hs; subst hs
                          have hd2 : 2 ≤ d₂ := by
                            cases r3 with
                            | nil => simp [validR] at hrt
                            | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> simp [validR] at hrt; exact hrt.1; exact hrt.1
                          have hL1_cl : (validLDfa false (pushL .L1 1 (push0L L)) ||
                              validLDfa true (pushL .L1 1 (push0L L))) = true := by
                            simp [validARL_imp_validLDfa (validARL_L1_push0L hL)]
                          have hv_in : validR (match d₂ - 2 with | 0 => r3 | rem => push0kR rem r3) = true := by
                            cases hrem : d₂ - 2 with
                            | zero => exact hrt2
                            | succ m => exact validR_push0kR (m + 1) hrt2
                          have henc_in : encCounterHalf specL (match d₂ - 2 with | 0 => r3 | rem => push0kR rem r3) =
                              (([0] : List (Fin 2)) ^ (d₂ - 2)) +> encCounterHalf specL r3 := by
                            cases hrem : d₂ - 2 with
                            | zero => simp [list_pow_zero, ListBlank.append]
                            | succ m => simp [enc_push0kR]
                          have hms : multiStep target_tm (coreEvalCfg ⟨.mAR, L, (.R1, 0) :: (.R0, d₂) :: r3⟩) 5 =
                              some (coreEvalCfg ⟨.mCL, pushL .L1 1 (push0L L),
                                pushR01 1 (match d₂ - 2 with | 0 => r3 | rem => push0kR rem r3)⟩) := by
                            rw [eval_mAR, eval_mCL, encR_R1, encR_R0, enc_pushL, enc_push0L hL_not3, pushR01, enc_pushRRaw, henc_in]
                            have h03 : (([0] : List (Fin 2)) ^ (d₂ + 1)) +> encCounterHalf specL r3 =
                                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂ - 2)) +> encCounterHalf specL r3) := by
                              rw [show d₂ + 1 = (d₂ - 2) + 3 by omega, show (d₂ - 2) + 3 = 3 + (d₂ - 2) by omega,
                                  list_pow_add, append_assoc_lb]
                              rfl
                            rw [h03]
                            have h1 := step_A_10 (encCounterHalf specR L)
                              ((0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂ - 2)) +> encCounterHalf specL r3))
                            have h2 := step_A_00 ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                              ((([0] : List (Fin 2)) ^ (d₂ - 2)) +> encCounterHalf specL r3)
                            simpa [specL_body_L1, specR_body_R01, list_pow_one, ListBlank.append] using ms_add h1 h2
                          refine ⟨by simp [coreValidState]; exact ⟨validR_pushR01 1 hv_in, by simpa [Bool.or_eq_true] using hL1_cl⟩, 5, ?_, hms⟩
                          obtain ⟨hblL, rdL, wrL, pL, hrdL, hwrL, hhuL⟩ := hu_L_L1_push0L hL
                          have hr3_ne : r3 ≠ [] := by intro he; rw [he] at hrt; simp [validR] at hrt
                          match d₂, hd2, hrt, hR, hv_in, henc_in, hms with
                          | 2, _, _, _, _, _, hms2 =>
                              have huR : CounterHalfUpdate specL ((.R1, 0) :: (.R0, 2) :: r3)
                                  (pushR01 1 r3) 4 2 false := by
                                simpa [stackRecordBitLen, recLenR_R1, recLenR_R0, pushR01, bodyLenR_R01] using
                                  hu_pushRRaw_any .R01 1 (by decide) [(.R1, 0), (.R0, 2)] [] r3
                              exact mk_scp_tf rfl rfl (by decide) hhuL huR
                                (by omega) (by omega) (by intro _; omega) (fun h => nomatch h) hms2
                          | 3, _, _, _, _, _, hms3 =>
                              obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ := hu_pushR01_push0kR 1 (by decide) [(.R1, 0), (.R0, 3)] r3
                              simp only [stackRecordBitLen, recLenR_R1, recLenR_R0] at hrdR
                              exact mk_scp_tf rfl rfl (by decide) hhuL hhuR (by omega) (by omega)
                                (by intro _; omega)
                                (by intro _
                                    have hbl := bl_push0kR 1 r3
                                    rcases hbl with ⟨h1, _⟩ | hgt
                                    · exact absurd h1 hr3_ne
                                    · rw [pushR01, bl_pushRRaw]; simp [bodyLenR_R01, stackRecordBitLen, recLenR_R1, recLenR_R0]; omega) hms3
                          | 4, _, _, _, _, _, hms4 =>
                              obtain ⟨rdR, wrR, pR, hrdR, hwrR, hhuR⟩ := hu_pushR01_push0kR 2 (by decide) [(.R1, 0), (.R0, 4)] r3
                              simp only [stackRecordBitLen, recLenR_R1, recLenR_R0] at hrdR
                              exact mk_scp_tf rfl rfl (by decide) hhuL hhuR (by omega) (by omega)
                                (by intro _; omega)
                                (by intro _
                                    have hbl := bl_push0kR 2 r3
                                    rcases hbl with ⟨h1, _⟩ | hgt
                                    · exact absurd h1 hr3_ne
                                    · rw [pushR01, bl_pushRRaw]; simp [bodyLenR_R01, stackRecordBitLen, recLenR_R1, recLenR_R0]; omega) hms4
                          | m + 5, _, hrtm, _, _, _, hmsm =>
                              have hpush : pushR01 1 (push0kR (m + 3) r3) = (.R01, 0) :: (.R0, m + 2) :: r3 := by
                                cases r3 with
                                | nil => exact absurd rfl hr3_ne
                                | cons x _ => rcases x with ⟨tx, _⟩; cases tx with
                                    | R1 | R101 => simp [push0kR, pushR01, pushRRaw]
                                    | R0 | R01 | R001 => simp [validR] at hrtm
                              have heq_in : (match m + 5 - 2 with | 0 => r3 | rem => push0kR rem r3) = push0kR (m + 3) r3 := by
                                rw [show m + 5 - 2 = m + 3 by omega]; rfl
                              have huR : CounterHalfUpdate specL ((.R1, 0) :: (.R0, m + 5) :: r3)
                                  (pushR01 1 (match m + 5 - 2 with | 0 => r3 | rem => push0kR rem r3)) 4 2 true := by
                                rw [heq_in, hpush]
                                have h := hu_caseB specL [(.R1, 0)] [(.R01, 0)] r3 .R0 (m + 5) (m + 2) (by decide)
                                have h1 : (m + 5) - (m + 2) = 3 := by omega
                                have h2 : (m + 2) - (m + 5) = 0 := by omega
                                have hdec : decide (m + 2 < m + 5 ∧ 2 ≤ m + 5) = true := by simp only [decide_eq_true_eq]; omega
                                simpa [stackRecordBitLen, recLenR_R1, recLenR_R01, specR_stride, bodyLenR_R0, h1, h2, hdec] using h
                              exact mk_scp_tf rfl rfl (by decide) hhuL huR
                                (by omega) (by omega) (by intro _; omega)
                                (by intro _; rw [heq_in, hpush]; simp [stackRecordBitLen, recLenR_R1, recLenR_R0, recLenR_R01]; omega) hmsm

theorem core_halt_sound
    (s : CoreState)
    (hv : coreValidState s = true) (hnone : coreStepMacro s = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep target_tm (coreEvalCfg s) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  simp only [coreValidState, Bool.and_eq_true] at hv
  rcases hv with ⟨hR, hL⟩
  cases m with
  | mCL =>
      simp only [Bool.or_eq_true] at hL
      cases L with
      | nil => simp [coreStepMacro] at hnone
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 | L001 => simp [coreStepMacro] at hnone
          | L0001 => cases d <;> simp [coreStepMacro] at hnone
          | L01 =>
              by_cases he : (d + 1) % 2 = 0
              · simp [coreStepMacro, he] at hnone
              · have hfb : ((d + 1) % 2 == 0) = false := by simp [he]
                cases rest with
                | nil => simp [coreStepMacro, hfb] at hnone
                | cons g rs =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | L01 => rcases hL with h | h <;> simp [validLDfa] at h
                    | L1 | L001 => simp [coreStepMacro, hfb] at hnone
                    | L0001 => cases dg <;> simp [coreStepMacro, hfb] at hnone
  | mAR =>
      cases R with
      | nil => simp [coreStepMacro] at hnone
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 | R001 | R0 => simp [coreStepMacro] at hnone
          | R101 =>
              cases d with
              | succ _ => simp [coreStepMacro] at hnone
              | zero =>
                  cases rest with
                  | nil => simp [coreStepMacro] at hnone
                  | cons g rs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R101 => simp [validR] at hR
                      | R01 | R001 | R0 => simp [coreStepMacro] at hnone
                      | R1 =>
                          cases dg with
                          | succ dg' =>
                              -- `101 :: 1^{dg'+2}` = `10` (2) + `111` halt (2) = `4` steps!
                              obtain ⟨cfg_h, hms2, hhalt⟩ := step_A_111_halt
                                ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                                ((([1] : List (Fin 2)) ^ dg') +> encCounterHalf specL rs)
                              refine ⟨4, cfg_h, by decide, ?_, hhalt⟩
                              rw [eval_mAR, encR_R101, encR_R1, list_pow_one, pow1_succ, pow1_succ]
                              have h1 := step_A_10 (encCounterHalf specR L)
                                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ dg') +> encCounterHalf specL rs))
                              simpa [ListBlank.append] using ms_add h1 hms2
                          | zero =>
                              cases rs with
                              | nil => simp [coreStepMacro] at hnone
                              | cons h3 r4 =>
                                  rcases h3 with ⟨t₃, d₃⟩
                                  cases t₃ with
                                  | R1 => simp [validR] at hR
                                  | R01 => simp [validR] at hR
                                  | R0 => simp [coreStepMacro] at hnone
                                  | R001 => cases d₃ <;> simp [coreStepMacro] at hnone
                                  | R101 =>
                                      -- `101 :: 1 :: 101` = `10` (2) + `111` halt (2) = `4` steps!
                                      obtain ⟨cfg_h, hms2, hhalt⟩ := step_A_111_halt
                                        ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR L)
                                        ((0 : Fin 2) >> (1 : Fin 2) >> ((([1, 0, 1] : List (Fin 2)) ^ d₃) +> encCounterHalf specL r4))
                                      refine ⟨4, cfg_h, by decide, ?_, hhalt⟩
                                      rw [eval_mAR, encR_R101, encR_R1, encR_R101, list_pow_one, list_pow_one, list_pow_101_succ]
                                      have h1 := step_A_10 (encCounterHalf specR L)
                                        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([1, 0, 1] : List (Fin 2)) ^ d₃) +> encCounterHalf specL r4))
                                      simpa [ListBlank.append] using ms_add h1 hms2
          | R1 =>
              match d with
              | d' + 2 =>
                  obtain ⟨cfg_h, hms, hhalt⟩ := step_A_111_halt (encCounterHalf specR L)
                    ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specL rest)
                  refine ⟨2, cfg_h, by decide, ?_, hhalt⟩
                  rw [eval_mAR, encR_R1, pow1_succ, pow1_succ, pow1_succ]
                  exact hms
              | 1 =>
                  cases rest with
                  | nil => simp [coreStepMacro] at hnone
                  | cons g r3 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R1 | R01 => simp [validR] at hR
                      | R0 => simp [coreStepMacro] at hnone
                      | R001 => cases dg <;> simp [coreStepMacro] at hnone
                      | R101 =>
                          obtain ⟨cfg_h, hms, hhalt⟩ := step_A_111_halt (encCounterHalf specR L)
                            ((0 : Fin 2) >> (1 : Fin 2) >> ((([1, 0, 1] : List (Fin 2)) ^ dg) +> encCounterHalf specL r3))
                          refine ⟨2, cfg_h, by decide, ?_, hhalt⟩
                          rw [eval_mAR, encR_R1, encR_R101, pow1_succ, pow1_succ, list_pow_zero, list_pow_101_succ]
                          simpa [ListBlank.append] using hms
              | 0 =>
                  cases rest with
                  | nil => simp [coreStepMacro] at hnone
                  | cons g r3 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R1 | R01 => simp [validR] at hR
                      | R101 | R0 => simp [coreStepMacro] at hnone
                      | R001 => cases dg <;> simp [coreStepMacro] at hnone


-- ============================================================================
-- Section 7: Canonical Mirrored Wrapper (this machine: `L` = `{R0..R101}`, `R` = `{L1..L0001}`)
-- ============================================================================

def modeIsRight : ListCounterMode → Bool
  | .mCL => true
  | .mAR => false

def modePfxL : ListCounterMode → List (Fin 2)
  | _ => []

def modePfxR : ListCounterMode → List (Fin 2)
  | _ => []

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  coreEvalCfg (toCore s)

theorem validState_iff_core (s : GLCState ListCounterMode TokL TokR) :
    sys.validState s = true ↔ coreValidState (toCore s) = true := Iff.rfl

theorem toCore_fromCore (c : CoreState) : toCore (fromCore c) = c := rfl
theorem fromCore_toCore (s : GLCState ListCounterMode TokL TokR) : fromCore (toCore s) = s := rfl

theorem stepMacro_eq_some_iff {s s' : GLCState ListCounterMode TokL TokR} :
    sys.stepMacro s = some s' ↔ coreStepMacro (toCore s) = some (toCore s') := by
  simp only [sys, stepMacro, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c', hc', rfl⟩; exact hc'
  · intro h; exact ⟨toCore s', h, fromCore_toCore s'⟩

theorem stepMacro_eq_none_iff {s : GLCState ListCounterMode TokL TokR} :
    sys.stepMacro s = none ↔ coreStepMacro (toCore s) = none := by
  simp [sys, stepMacro]

theorem jblu_mirror {ir ir' : Bool} {cA cB cA' cB' k : ℕ}
    {A A' : List (TokR × ℕ)} {B B' : List (TokL × ℕ)}
    (h : CounterUnifiedJBLU specR specL ir ir' cA cB cA' cB' A A' B B' k) :
    CounterUnifiedJBLU specL specR (!ir) (!ir') cB cA cB' cA' B B' A A' k := by
  rcases h with ⟨hk, rdA, wrA, rdB, wrB, pA, pB, huA, huB, hrd, hwr, hno, hsame, hpA, hpB⟩
  refine ⟨hk, rdB, wrB, rdA, wrA, pB, pA, huB, huA, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩; exact hno ⟨h2, h1⟩
  · intro heq
    have hir : ir = ir' := by cases ir <;> cases ir' <;> simp at heq ⊢
    have hs := hsame hir
    cases ir with
    | true => simpa using hs
    | false => simpa using hs
  · intro hp
    rcases hpB hp with hgrow | ⟨hir, hir', htot⟩
    · exact Or.inl hgrow
    · right
      refine ⟨by simp [hir], by simp [hir'], by omega⟩
  · intro hp
    rcases hpA hp with hgrow | ⟨hir, hir', htot⟩
    · exact Or.inl hgrow
    · right
      refine ⟨by simp [hir], by simp [hir'], by omega⟩

theorem evalListCounterCfg_inj (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (hv₁ : sys.validState s₁ = true) (hv₂ : sys.validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  have hc := coreEvalCfg_inj (toCore s₁) (toCore s₂) hv₁ hv₂ heq
  exact congrArg fromCore hc

theorem guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hs : sys.stepMacro s = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
        modeIsRight modePfxL modePfxR s s' k_step ∧
      multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  have hs_c := stepMacro_eq_some_iff.mp hs
  obtain ⟨hv'_c, k, ⟨hjblu, hdir_rl, hdir_lr⟩, hms⟩ :=
    core_step_sound (toCore s) (toCore s') hv hs_c
  refine ⟨hv'_c, k, ⟨?_, ?_, ?_⟩, hms⟩
  · have hm : modeIsRight s.mode = !(coreModeIsRight s.mode) := by cases s.mode <;> rfl
    have hm' : modeIsRight s'.mode = !(coreModeIsRight s'.mode) := by cases s'.mode <;> rfl
    have hL : modePfxL s.mode = coreModePfxR s.mode := by cases s.mode <;> rfl
    have hR : modePfxR s.mode = coreModePfxL s.mode := by cases s.mode <;> rfl
    have hL' : modePfxL s'.mode = coreModePfxR s'.mode := by cases s'.mode <;> rfl
    have hR' : modePfxR s'.mode = coreModePfxL s'.mode := by cases s'.mode <;> rfl
    simpa only [sys, hm, hm', hL, hR, hL', hR', toCore] using jblu_mirror hjblu
  · intro h1 h2
    have h1' : coreModeIsRight (toCore s).mode = false := by cases hm : s.mode <;> simp [modeIsRight, coreModeIsRight, toCore, hm] at h1 ⊢
    have h2' : coreModeIsRight (toCore s').mode = true := by cases hm : s'.mode <;> simp [modeIsRight, coreModeIsRight, toCore, hm] at h2 ⊢
    exact hdir_lr h1' h2'
  · intro h1 h2
    have h1' : coreModeIsRight (toCore s).mode = true := by cases hm : s.mode <;> simp [modeIsRight, coreModeIsRight, toCore, hm] at h1 ⊢
    have h2' : coreModeIsRight (toCore s').mode = false := by cases hm : s'.mode <;> simp [modeIsRight, coreModeIsRight, toCore, hm] at h2 ⊢
    exact hdir_rl h1' h2'

theorem guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hnone : sys.stepMacro s = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone :=
  core_halt_sound (toCore s) hv (stepMacro_eq_none_iff.mp hnone)

theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specR s.R) := by
  intro _ _ n
  refine ⟨[(0 : Fin 2), 0, 0, 0, 1], by decide, fun s' _ ⟨_, hmatch⟩ => ?_⟩
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  have h3 := hmatch 3 (by decide)
  have h4 := hmatch 4 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4
  exact no00001_encL s'.R n ⟨h0, h1, h2, h3, h4⟩

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨3, by decide, ?_⟩
  have hinit : init ([] : List (Fin 2)) = (default {{(0 : Fin 6)}}> default) := rfl
  rw [hinit]
  rw [show sys.start = startState from rfl, startState, evalListCounterCfg, toCore, eval_mAR,
      encL_L1, encL_nil, encR_R01, encR_nil, show (0 + 1 : ℕ) = 1 from rfl, list_pow_one, list_pow_one]
  simp only [cfgR, ListBlank.append, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb]

def hasModeAt (n : ℕ) (m : ListCounterMode) : Bool :=
  match iterGuardedMacro stepMacro n startState with
  | some s => s.mode == m
  | none => false

theorem visit_mCL : hasModeAt 2 .mCL = true := by decide +kernel

theorem modes_visited_witness :
    ∀ m : ListCounterMode, ∃ n_m s_m, n_m ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mAR => exact ⟨0, startState, by decide, rfl, rfl⟩
  | mCL =>
      have h := visit_mCL
      unfold hasModeAt at h
      cases hi : iterGuardedMacro stepMacro 2 startState with
      | none => rw [hi] at h; cases h
      | some s => rw [hi] at h; exact ⟨2, s, by decide, hi, by simpa using h⟩

def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (2 ≤ s.R.length) && s.R.any (fun r => 12 ≤ recordBitLen specR r)

def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (3 ≤ s.L.length + s.R.length) &&
    (s.L.any (fun r => 2 ≤ r.2 && 12 ≤ r.2 * (specL.body r.1).length) ||
     s.R.any (fun r => 2 ≤ r.2 && 12 ≤ r.2 * (specR.body r.1).length))

def is_sw_mAR (s : GLCState ListCounterMode TokL TokR) : Bool :=
  match s.mode, s.L with
  | .mAR, (.R01, d) :: _ => decide (5 ≤ d)
  | _, _ => false

theorem orbit_nd_check :
    (match iterGuardedMacro stepMacro 29 startState with
     | some s => pred_nd s
     | none => false) = true := by
  decide +kernel

theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro stepMacro 29 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_nd, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hrb⟩⟩
      exact ⟨29, s, by decide, hiter, hlen, r, hmem, hrb⟩

theorem orbit_grow_check :
    (match iterGuardedMacro stepMacro 107 startState with
     | some s => pred_grow s
     | none => false) = true := by
  decide +kernel

theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) := by
  have h := orbit_grow_check
  cases hiter : iterGuardedMacro stepMacro 107 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_grow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hd, hb⟩ | ⟨r, hmem, hd, hb⟩⟩
      · refine ⟨107, s, by decide, hiter, hlen, Or.inl ⟨r, hmem, hd, ?_⟩⟩
        rw [show sys.specL.stride r.1 = 1 from specR_stride r.1, Nat.mul_one]; exact hb
      · refine ⟨107, s, by decide, hiter, hlen, Or.inr ⟨r, hmem, hd, ?_⟩⟩
        rw [show sys.specR.stride r.1 = 1 from specL_stride r.1, Nat.mul_one]; exact hb

theorem orbit_sw_check :
    (match iterGuardedMacro stepMacro 221 startState with
     | some s => is_sw_mAR s
     | none => false) = true := by
  decide +kernel

theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  have h := orbit_sw_check
  cases hiter : iterGuardedMacro stepMacro 221 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      rcases s with ⟨m, L, R⟩
      cases m <;> simp [is_sw_mAR] at h
      cases L with
      | nil => simp at h
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 | R1 | R001 | R101 => simp at h
          | R01 =>
              simp only [decide_eq_true_eq] at h
              let s' : GLCState ListCounterMode TokL TokR := ⟨.mAR, Ls, pushL .L01 (d + 1) R⟩
              have hs : sys.stepMacro ⟨.mAR, (.R01, d) :: Ls, R⟩ = some s' := rfl
              refine ⟨221, ⟨.mAR, (.R01, d) :: Ls, R⟩, s', 2 * (d + 1), by decide, hiter, hs, by omega, ?_, ?_⟩
              · rw [evalListCounterCfg, evalListCounterCfg, toCore, toCore, eval_mAR, eval_mAR, encR_R01, enc_pushL]
                exact step_A_R01_run (d + 1) (encCounterHalf specR R) (encCounterHalf specL Ls)
              · refine Or.inl ⟨⟨(.R01, d), Ls, rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
                simp only [sys, topRecordBitLen, recLenR_R01]; omega

def depthStack : ℕ → List (TokR × ℕ)
  | 0 => []
  | n + 1 => (.L01, 0) :: (.L001, 0) :: depthStack n

theorem validLDfa_depthStack : ∀ n : ℕ, validLDfa false (depthStack n) = true
  | 0 => rfl
  | n + 1 => by
      have ih := validLDfa_depthStack n
      cases n with
      | zero => rfl
      | succ m => simpa [depthStack, validLDfa] using ih

theorem len_depthStack : ∀ n : ℕ, n ≤ (depthStack n).length
  | 0 => by simp [depthStack]
  | n + 1 => by have := len_depthStack n; simp [depthStack]; omega

theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length :=
  ⟨⟨.mCL, [], depthStack D⟩, by simp [sys, validState, coreValidState, toCore, validLDfa_depthStack D, validR],
    by have := len_depthStack D; simp; omega⟩

def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mCL, [], [(.L001, n)]⟩

theorem parametric_sweep_family :
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (sf n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (sf n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧
              n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨
           (ConsumesTopCounter sys.specR (sf n).R s'.R ∧
              n + 1 ≤ topRecordBitLen sys.specR (sf n).R)) := by
  refine ⟨s_fam, fun n => ?_⟩
  refine ⟨by simp [sys, validState, coreValidState, toCore, s_fam, validLDfa, validR],
    ⟨.mCL, pushR001 (n + 1) [], []⟩, 5 * (n + 1), rfl, by omega, ?_, ?_⟩
  · rw [s_fam, evalListCounterCfg, evalListCounterCfg, toCore, toCore, eval_mCL, eval_mCL,
        encL_L001, encL_nil, encR_nil, pushR001, enc_pushRRaw, specR_body_R001]
    exact step_C_L001_run (n + 1) default default
  · refine Or.inr ⟨⟨(.L001, n), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenL_L001]; omega

theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mCL, .mAR], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.R0, .R1, .R01, .R001, .R101], [.L1, .L01, .L001, .L0001],
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> simp,
    fun t => by cases t <;> simp⟩

theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

theorem audit_oriented_modes :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mCL => exact ⟨by decide, by decide, 0, fun L R => rfl⟩
  | mAR => exact ⟨by decide, by decide, 3, fun L R => rfl⟩

theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, coreValidState, toCore, Bool.and_eq_true] at hv
  have hL := validR_merged_anchored hv.1
  have hR : MergedCounterSide specR R ∧ AnchoredCounterSide specR R := by
    cases m with
    | mCL =>
        have h2 : validLDfa false R = true ∨ validLDfa true R = true := by simpa [Bool.or_eq_true] using hv.2
        rcases h2 with h | h <;> exact noAdjSameL_of_validLDfa h
    | mAR => exact noAdjSameL_of_validLDfa (validARL_imp_validLDfa hv.2)
  exact ⟨hL.1, hR.1, hL.2, hR.2⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg, toCore, coreEvalCfg, cfgR, cfgL]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm :=
  ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes, audit_toks,
    audit_specL, audit_specR,
    audit_oriented_modes,
    audit_canonical, evalListCounterCfg_inj,
    Or.inr ⟨right_truly_nowhere_dense, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    guarded_list_counter_halt_sound,
    by decide, by decide,
    init_reaches_guarded_list_counter_system,
    modes_visited_witness,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RAHHH.PriorGuarded
