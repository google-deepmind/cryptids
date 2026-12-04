/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS


-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

private def Local_HalfUpdate {Γ Tok : Type*} (spec : CounterRecordSpec Γ Tok) (xs xs' : List (Tok × ℕ))
    (rd wr : ℕ) (peeledSameTok : Bool) : Prop :=
  (∃ u v rest, xs = u ++ rest ∧ xs' = v ++ rest ∧
    v.length ≤ u.length + 4 ∧
    rd = stackRecordBitLen spec u ∧ wr = stackRecordBitLen spec v ∧
    peeledSameTok = false) ∨
  (∃ u v t d d' rest, xs = u ++ (t, d) :: rest ∧ xs' = v ++ (t, d') :: rest ∧
    1 ≤ spec.stride t ∧
    v.length ≤ u.length + 4 ∧
    rd = stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length ∧
    wr = stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length ∧
    peeledSameTok = decide (d' < d ∧ 2 ≤ d))

private def Local_UnifiedJBLU {Γ TokL TokR : Type*}
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (isRight isRight' : Bool) (cL cR cL' cR' : ℕ)
    (L L' : List (TokL × ℕ)) (R R' : List (TokR × ℕ)) (n : ℕ) : Prop :=
  1 ≤ n ∧
  ∃ rdL wrL rdR wrR peelL peelR,
    Local_HalfUpdate specL L L' rdL wrL peelL ∧
    Local_HalfUpdate specR R R' rdR wrR peelR ∧
    rdL + rdR ≤ n + 16 ∧
    wrL + wrR ≤ n + 16 ∧
    ¬ (peelL = true ∧ peelR = true) ∧
    (peelL = true →
      cL + stackRecordBitLen specL L < cL' + stackRecordBitLen specL L' ∨
      (isRight = false ∧ isRight' = true ∧
        cL + cR + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
          cL' + cR' + stackRecordBitLen specL L' + stackRecordBitLen specR R')) ∧
    (peelR = true →
      cR + stackRecordBitLen specR R < cR' + stackRecordBitLen specR R' ∨
      (isRight = true ∧ isRight' = false ∧
        cL + cR + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
          cL' + cR' + stackRecordBitLen specL L' + stackRecordBitLen specR R'))

-- ============================================================================
-- Section 1: Purely Symbolic Guarded List-Counter System (`sys`)
-- ============================================================================

/-- Three nullary head modes of Holdout this machine (`1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---`).
    Eliminates 3 raw TM states: `A` (`0`), `E` (`4`), and `F` (`5`). -/
inductive ListCounterMode
  | mAL
  | mCR
  | mDR
  deriving DecidableEq, Repr

/-- Left stack record tags (strictly `NoFactor [0, 0, 0, 1]`, ZERO adjacent `stride = 0` tokens):
    - `L101`: `[1, 0, 1] ^ (d + 1)` (`stride = 1, offset = 1`)
    - `L1`:   `[1] ^ (d + 1)` (`stride = 1, offset = 1`)
    - `L001`: `[0, 0, 1] ^ (d + 1)` (`stride = 1, offset = 1`)
    - `L01`:  `[0, 1]` (`stride = 0, offset = 1`, `.L01 :: .L01` forbidden!) -/
inductive TokL
  | L101
  | L1
  | L001
  | L01
  deriving DecidableEq, Repr

/-- Right stack record tags (ALL `stride = 1, offset = 1`, ZERO `stride = 0` tokens on `R`):
    - `R100`: `[1, 0, 0] ^ (d + 1)`
    - `Z`:    `[0] ^ (d + 1)`
    - `O`:    `[1] ^ (d + 1)` -/
inductive TokR
  | R100
  | Z
  | O
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L101 => [1, 0, 1]
    | .L1 => [1]
    | .L001 => [0, 0, 1]
    | .L01 => [0, 1]
  sfx := fun _ => []
  stride
    | .L101 => 1
    | .L1 => 1
    | .L001 => 1
    | .L01 => 0
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R100 => [1, 0, 0]
    | .Z => [0]
    | .O => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

/-- Canonical left stack: `.L01` has `d = 0`, no adjacent identical tags (hence no `.L01 :: .L01`,
    giving `NoAdjStride0`), and no `.L1 :: .L01` (must merge `1 :: 0 :: 1` into `.L101`). -/
def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L01, d)] => d == 0
  | [(_, _)] => true
  | (.L101, _) :: (.L101, _) :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L1, _) :: (.L01, _) :: _ => false
  | (.L001, _) :: (.L001, _) :: _ => false
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L01, d) :: l₂ :: rest => d == 0 && validL (l₂ :: rest)
  | _ :: l₂ :: rest => validL (l₂ :: rest)

/-- Canonical right stack: no adjacent identical tags, no `.O :: (.Z, d + 1)` (must bind
    `1 :: 0 :: 0` into `.R100`), and bottom-most (last) tag is `.O` (anchored in `1`). -/
def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.O, _)] => true
  | [(_, _)] => false
  | (.R100, _) :: (.R100, _) :: _ => false
  | (.Z, _) :: (.Z, _) :: _ => false
  | (.O, _) :: (.O, _) :: _ => false
  | (.O, _) :: (.Z, _ + 1) :: _ => false
  | _ :: r₂ :: rest => validR (r₂ :: rest)

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R

def pushZ (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.Z, d) :: rest => (.Z, d + k + 1) :: rest
  | R => (.Z, k) :: R

def pushR100 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => match k with
          | 0 => [(.O, 0)]
          | k' + 1 => [(.R100, k'), (.O, 0)]
  | (.R100, d) :: rest => (.R100, d + k + 1) :: rest
  | R => (.R100, k) :: R

def pushO (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.O, k)]
  | (.O, d) :: rest => (.O, d + k + 1) :: rest
  | (.Z, 1) :: rest =>
      match k with
      | 0 => pushR100 0 rest
      | k' + 1 => (.O, k') :: pushR100 0 rest
  | (.Z, d + 2) :: rest =>
      match k with
      | 0 => (.R100, 0) :: (.Z, d) :: rest
      | k' + 1 => (.O, k') :: (.R100, 0) :: (.Z, d) :: rest
  | R => (.O, k) :: R

def push10 (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushO 0 (pushZ 0 R)

def push1010 (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  push10 (push10 R)

def pushL101 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L101, d) :: rest => (.L101, d + k + 1) :: rest
  | L => (.L101, k) :: L

def pushL001 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L001, d) :: rest => (.L001, d + k + 1) :: rest
  | L => (.L001, k) :: L

def pushL1 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, k)]
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | (.L01, _) :: rest =>
      match k with
      | 0 => pushL101 0 rest
      | k' + 1 => (.L1, k') :: pushL101 0 rest
  | L => (.L1, k) :: L

def stepDR (R : List (TokR × ℕ)) (L : List (TokL × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match R with
  | [] => some ⟨.mCR, pushL101 0 L, []⟩
  | (.R100, 0) :: rest0 => some ⟨.mCR, pushL1 3 L, rest0⟩
  | (.R100, d0 + 1) :: rest0 => some ⟨.mCR, pushL101 d0 (pushL1 3 L), rest0⟩
  | (.Z, 0) :: (.R100, d1) :: rest1 => some ⟨.mDR, pushL001 d1 L, pushZ 0 rest1⟩
  | (.Z, 0) :: (.O, 0) :: [] => some ⟨.mDR, pushL001 0 L, []⟩
  | (.Z, 0) :: (.O, 0) :: (.Z, 0) :: rest2 => some ⟨.mDR, pushL001 0 L, rest2⟩
  | (.Z, 0) :: (.O, 0) :: (.R100, 0) :: rest2 =>
      some ⟨.mAL, L, push1010 (pushZ 1 rest2)⟩
  | (.Z, 0) :: (.O, 0) :: (.R100, d2 + 1) :: rest2 =>
      some ⟨.mAL, L, push1010 (pushZ 1 ((.R100, d2) :: rest2))⟩
  | (.Z, 0) :: (.O, 1) :: rest1 => some ⟨.mAL, L, push1010 rest1⟩
  | (.Z, 0) :: (.O, d1 + 2) :: rest1 => some ⟨.mAL, L, push1010 ((.O, d1) :: rest1)⟩
  | (.Z, 1) :: rest0 => some ⟨.mCR, pushL101 0 L, rest0⟩
  | (.Z, 2) :: rest0 => some ⟨.mAL, pushL101 0 L, pushO 0 rest0⟩
  | (.Z, d0 + 3) :: rest0 => some ⟨.mAL, pushL101 0 L, pushO 0 ((.Z, d0) :: rest0)⟩
  | (.O, _ + 1) :: _ => none
  | (.O, 0) :: [] => some ⟨.mCR, pushL1 3 L, []⟩
  | (.O, 0) :: (.R100, _) :: _ => none
  | (.O, 0) :: (.Z, 0) :: (.R100, 0) :: rest2 =>
      some ⟨.mDR, (.L01, 0) :: pushL1 1 L, pushZ 0 rest2⟩
  | (.O, 0) :: (.Z, 0) :: (.R100, d2 + 1) :: rest2 =>
      some ⟨.mDR, pushL001 d2 ((.L01, 0) :: pushL1 1 L), pushZ 0 rest2⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 0) :: [] =>
      some ⟨.mDR, (.L01, 0) :: pushL1 1 L, []⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 0) :: (.Z, 0) :: rest3 =>
      some ⟨.mDR, (.L01, 0) :: pushL1 1 L, rest3⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 0) :: (.R100, 0) :: rest3 =>
      some ⟨.mAL, pushL1 2 L, push10 (pushZ 1 rest3)⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 0) :: (.R100, d3 + 1) :: rest3 =>
      some ⟨.mAL, pushL1 2 L, push10 (pushZ 1 ((.R100, d3) :: rest3))⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 1) :: rest2 =>
      some ⟨.mAL, pushL1 2 L, push10 rest2⟩
  | (.O, 0) :: (.Z, 0) :: (.O, d2 + 2) :: rest2 =>
      some ⟨.mAL, pushL1 2 L, push10 ((.O, d2) :: rest2)⟩
  | _ => none

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mAL =>
      match s.L with
      | [] => some ⟨.mDR, [(.L1, 0)], s.R⟩
      | (.L1, d) :: Lt => some ⟨.mAL, Lt, pushZ d s.R⟩
      | (.L01, _) :: Lt => some ⟨.mAL, Lt, push10 s.R⟩
      | (.L101, d) :: Lt => some ⟨.mAL, Lt, pushR100 d s.R⟩
      | (.L001, 0) :: Lt => some ⟨.mDR, pushL1 1 Lt, s.R⟩
      | (.L001, d + 1) :: Lt => some ⟨.mDR, (.L1, 1) :: (.L001, d) :: Lt, s.R⟩
  | .mCR =>
      match s.R with
      | [] => some ⟨.mAL, s.L, [(.O, 0)]⟩
      | (.R100, d) :: Rt => some ⟨.mCR, pushL101 d s.L, Rt⟩
      | (.Z, 0) :: Rt => some ⟨.mAL, s.L, pushO 0 Rt⟩
      | (.Z, d + 1) :: Rt => some ⟨.mAL, s.L, pushO 0 ((.Z, d) :: Rt)⟩
      | (.O, 0) :: Rt => some ⟨.mDR, s.L, Rt⟩
      | (.O, 1) :: Rt => stepDR ((.O, 0) :: Rt) s.L
      | (.O, _ + 2) :: _ => none
  | .mDR => stepDR s.R s.L

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L1, 0)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

-- Mode orientation & cushion specs (`modeSpec`-tied `evalCfg`):
def isRightMode : ListCounterMode → Bool
  | .mAL => false
  | .mCR => true
  | .mDR => true

def cushionL : ListCounterMode → ℕ
  | .mAL => 0
  | .mCR => 0
  | .mDR => 1

def cushionR : ListCounterMode → ℕ := fun _ => 0

-- ============================================================================
-- Section 2: Mode Decoding (`evalListCounterCfg`) & Basic Tape Lemmas
-- ============================================================================

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAL => (encCounterHalf specL s.L) <{{2}} (encCounterHalf specR s.R)
  | .mCR => (encCounterHalf specL s.L) {{1}}> (encCounterHalf specR s.R)
  | .mDR => ((1 : Fin 2) >> encCounterHalf specL s.L) {{3}}> (encCounterHalf specR s.R)

private theorem list_pow_zero {α : Type*} (l : List α) : l ^ (0 : ℕ) = [] := rfl

private theorem list_pow_one {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := by
  change l ++ [] = l; exact List.append_nil l

private theorem list_pow_succ_left {α : Type*} (l : List α) (n : ℕ) :
    l ^ (n + 1) = l ++ (l ^ n) := rfl

private theorem list_pow_add {α : Type*} (l : List α) (m n : ℕ) :
    l ^ (m + n) = (l ^ m) ++ (l ^ n) := by
  induction m with
  | zero => change l ^ (0 + n) = [] ++ (l ^ n); simp
  | succ m ih =>
      rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

private theorem append_assoc_lb (a b : List (Fin 2)) (s : ListBlank (Fin 2)) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i; cases i <;> rfl

private theorem zero_pow_default_lb (k : ℕ) :
    (([0] : List (Fin 2)) ^ k) +> (default : ListBlank (Fin 2)) = default := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      simp only [ListBlank.append, ih, zero_cons_default_lb]

private theorem default_head_lb : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail_lb : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem cons_inj_lb {a b : Fin 2} {x y : ListBlank (Fin 2)}
    (h : a >> x = b >> y) : a = b ∧ x = y := by
  constructor
  · have := congrArg ListBlank.head h; simpa [ListBlank.head_cons] using this
  · have := congrArg ListBlank.tail h; simpa [ListBlank.tail_cons] using this

private theorem listblank_cons_head_tail (t : ListBlank (Fin 2)) : t.head >> t.tail = t := by
  apply ListBlank.ext; intro i
  cases i with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons]
  | succ i => simp [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem evalRecR_R100 (d : ℕ) : evalCounterRecord specR (.R100, d) = ([1, 0, 0] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
private theorem evalRecR_Z (d : ℕ) : evalCounterRecord specR (.Z, d) = ([0] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
private theorem evalRecR_O (d : ℕ) : evalCounterRecord specR (.O, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]

private theorem evalRecL_L101 (d : ℕ) : evalCounterRecord specL (.L101, d) = ([1, 0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
private theorem evalRecL_L1 (d : ℕ) : evalCounterRecord specL (.L1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
private theorem evalRecL_L001 (d : ℕ) : evalCounterRecord specL (.L001, d) = ([0, 0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
private theorem evalRecL_L01 (d : ℕ) : evalCounterRecord specL (.L01, d) = [0, 1] := by
  simp [evalCounterRecord, specL, list_pow_one]

private theorem encR_nil : encCounterHalf specR [] = default := rfl
private theorem encR_R100 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R100, d) :: R) = (([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalRecR_R100]
private theorem encR_Z (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.Z, d) :: R) = (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalRecR_Z]
private theorem encR_O (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.O, d) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalRecR_O]

private theorem encL_nil : encCounterHalf specL [] = default := rfl
private theorem encL_L101 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L101, d) :: L) = (([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalRecL_L101]
private theorem encL_L1 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: L) = (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalRecL_L1]
private theorem encL_L001 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L001, d) :: L) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalRecL_L001]
private theorem encL_L01 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L01, d) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  simp [encCounterHalf, evalRecL_L01, ListBlank.append]

private theorem len_pow {α : Type*} (l : List α) (n : ℕ) : (l ^ n).length = n * l.length := by
  induction n with
  | zero => simp [HPow.hPow, List.replicate]
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem recLenR_R100 (d : ℕ) : recordBitLen specR (.R100, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecR_R100, len_pow]; omega
private theorem recLenR_Z (d : ℕ) : recordBitLen specR (.Z, d) = d + 1 := by
  simp [recordBitLen, evalRecR_Z, len_pow]
private theorem recLenR_O (d : ℕ) : recordBitLen specR (.O, d) = d + 1 := by
  simp [recordBitLen, evalRecR_O, len_pow]
private theorem recLenL_L101 (d : ℕ) : recordBitLen specL (.L101, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecL_L101, len_pow]; omega
private theorem recLenL_L1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  simp [recordBitLen, evalRecL_L1, len_pow]
private theorem recLenL_L001 (d : ℕ) : recordBitLen specL (.L001, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecL_L001, len_pow]; omega
private theorem recLenL_L01 (d : ℕ) : recordBitLen specL (.L01, d) = 2 := by
  simp [recordBitLen, evalRecL_L01]

private theorem strideR_R100 : specR.stride .R100 = 1 := rfl
private theorem strideR_Z : specR.stride .Z = 1 := rfl
private theorem strideR_O : specR.stride .O = 1 := rfl
private theorem bodyLenR_R100 : (specR.body .R100).length = 3 := rfl
private theorem bodyLenR_Z : (specR.body .Z).length = 1 := rfl
private theorem bodyLenR_O : (specR.body .O).length = 1 := rfl
private theorem strideL_L101 : specL.stride .L101 = 1 := rfl
private theorem strideL_L1 : specL.stride .L1 = 1 := rfl
private theorem strideL_L001 : specL.stride .L001 = 1 := rfl
private theorem bodyLenL_L101 : (specL.body .L101).length = 3 := rfl
private theorem bodyLenL_L1 : (specL.body .L1).length = 1 := rfl
private theorem bodyLenL_L001 : (specL.body .L001).length = 3 := rfl

private theorem stackLen_append {Tok : Type} (spec : CounterRecordSpec (Fin 2) Tok)
    (a b : List (Tok × ℕ)) :
    stackRecordBitLen spec (a ++ b) = stackRecordBitLen spec a + stackRecordBitLen spec b := by
  induction a with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

-- ============================================================================
-- Section 3: Stack Validity, Encoding, Push Closure & `NoAdjStride0`
-- ============================================================================

private theorem validR_tail {r : TokR × ℕ} {R : List (TokR × ℕ)} (h : validR (r :: R) = true) :
    validR R = true := by
  cases R with
  | nil => rfl
  | cons r2 rest =>
      rcases r with ⟨t1, d1⟩
      rcases r2 with ⟨t2, d2⟩
      cases t1 with
      | R100 => cases t2 <;> simp [validR] at h <;> exact h
      | Z => cases t2 <;> simp [validR] at h <;> exact h
      | O =>
          cases t2 with
          | R100 => simp [validR] at h; exact h
          | O => simp [validR] at h
          | Z => cases d2 <;> simp [validR] at h <;> exact h

private theorem validR_pushZ (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushZ k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
          cases rest with
          | nil => simp [validR] at h
          | cons r2 rs =>
              rcases r2 with ⟨t2, d2⟩
              cases t2 <;> simp [pushZ, validR] at h ⊢ <;> exact h
      | R100 | O => simp [pushZ, validR, h]

private theorem validR_pushR100 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR100 k R) = true := by
  cases R with
  | nil => cases k <;> rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 =>
          cases rest with
          | nil => simp [validR] at h
          | cons r2 rs =>
              rcases r2 with ⟨t2, d2⟩
              cases t2 <;> simp [pushR100, validR] at h ⊢ <;> exact h
      | Z | O => simp [pushR100, validR, h]

private theorem validR_pushO (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushO k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 => simp [pushO, validR, h]
      | O =>
          cases rest with
          | nil => rfl
          | cons r2 rs =>
              rcases r2 with ⟨t2, d2⟩
              cases t2 with
              | O => simp [validR] at h
              | R100 => simp [pushO, validR] at h ⊢; exact h
              | Z => cases d2 <;> simp [pushO, validR] at h ⊢ <;> exact h
      | Z =>
          cases d with
          | zero => simp [pushO, validR, h]
          | succ d' =>
              have hrest := validR_tail h
              cases d' with
              | zero =>
                  cases k with
                  | zero => exact validR_pushR100 0 hrest
                  | succ k' =>
                      cases rest with
                      | nil => simp [validR] at h
                      | cons r2 rs =>
                          have hp := validR_pushR100 0 hrest
                          rcases r2 with ⟨t2, d2⟩
                          cases t2 <;> simp [pushO, pushR100, validR] at hp ⊢ <;> exact hp
              | succ d2 =>
                  have hvz : validR ((.Z, d2) :: rest) = true := by
                    cases rest with
                    | nil => simp [validR] at h
                    | cons r2 rs =>
                        rcases r2 with ⟨t2, dt2⟩
                        cases t2 <;> simp [validR] at h ⊢ <;> exact h
                  cases k with
                  | zero => simp [pushO, validR, hvz]
                  | succ k' => simp [pushO, validR, hvz]

private theorem validR_push10 {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (push10 R) = true :=
  validR_pushO 0 (validR_pushZ 0 h)

private theorem validR_push1010 {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (push1010 R) = true :=
  validR_push10 (validR_push10 h)

private theorem encR_pushZ (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushZ k R) = (([0] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushZ, encR_nil, zero_pow_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
          simp only [pushZ, encR_Z, ← append_assoc_lb]
          rw [show ([0] : List (Fin 2)) ^ (d + k + 1 + 1) = ([0] ^ (k + 1)) ++ ([0] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | R100 | O => simp [pushZ, encR_Z]

private theorem encR_pushR100 (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR100 k R) =
      (([1, 0, 0] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil =>
      cases k with
      | zero =>
          simp [pushR100, encR_O, encR_nil, Nat.zero_add, list_pow_one, ListBlank.append, zero_cons_default_lb]
      | succ k' =>
          simp only [pushR100, encR_R100, encR_O, encR_nil, Nat.zero_add, list_pow_one, ListBlank.append]
          rw [show ([1, 0, 0] : List (Fin 2)) ^ (k' + 1 + 1) =
                (([1, 0, 0] : List (Fin 2)) ^ (k' + 1)) ++ [1, 0, 0] by
              have := list_pow_add ([1, 0, 0] : List (Fin 2)) (k' + 1) 1
              simpa [list_pow_one] using this, append_assoc_lb]
          simp [ListBlank.append, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 =>
          simp only [pushR100, encR_R100, ← append_assoc_lb]
          rw [show ([1, 0, 0] : List (Fin 2)) ^ (d + k + 1 + 1) =
            ([1, 0, 0] ^ (k + 1)) ++ ([1, 0, 0] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | Z | O => simp [pushR100, encR_R100]

private theorem encR_pushO (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushO k R) =
      (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushO, encR_O]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 => simp [pushO, encR_O]
      | O =>
          simp only [pushO, encR_O, ← append_assoc_lb]
          rw [show ([1] : List (Fin 2)) ^ (d + k + 1 + 1) = ([1] ^ (k + 1)) ++ ([1] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | Z =>
          cases d with
          | zero => simp [pushO, encR_O]
          | succ d' =>
              cases d' with
              | zero =>
                  cases k with
                  | zero =>
                      simp [pushO, encR_pushR100, encR_Z, Nat.zero_add, list_pow_one, list_pow_succ_left, list_pow_zero, ListBlank.append]
                  | succ k' =>
                      simp only [pushO, encR_O, encR_pushR100, encR_Z]
                      rw [show ([1] : List (Fin 2)) ^ (k' + 1 + 1) = ([1] ^ (k' + 1)) ++ [1] by
                        have := list_pow_add ([1] : List (Fin 2)) (k' + 1) 1; simpa [Nat.zero_add, list_pow_one] using this]
                      simp [list_pow_one, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
              | succ d2 =>
                  cases k with
                  | zero =>
                      simp [pushO, encR_R100, encR_Z, Nat.zero_add, list_pow_one, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
                  | succ k' =>
                      simp only [pushO, encR_O, encR_R100, encR_Z]
                      rw [show ([1] : List (Fin 2)) ^ (k' + 1 + 1) = ([1] ^ (k' + 1)) ++ [1] by
                        have := list_pow_add ([1] : List (Fin 2)) (k' + 1) 1; simpa [Nat.zero_add, list_pow_one] using this]
                      simp [list_pow_one, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]

private theorem encR_push10 (R : List (TokR × ℕ)) :
    encCounterHalf specR (push10 R) = (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  simp [push10, encR_pushO, encR_pushZ, Nat.zero_add, list_pow_one, ListBlank.append]

private theorem encR_push1010 (R : List (TokR × ℕ)) :
    encCounterHalf specR (push1010 R) =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  simp [push1010, encR_push10]

-- Right stack validity & encoding
private theorem validL_tail {r : TokL × ℕ} {L : List (TokL × ℕ)} (h : validL (r :: L) = true) :
    validL L = true := by
  cases L with
  | nil => rfl
  | cons r2 rest =>
      rcases r with ⟨t1, d1⟩
      rcases r2 with ⟨t2, d2⟩
      cases t1 <;> cases t2 <;> simp [validL, Bool.and_eq_true] at h
      all_goals first | exact h | exact h.2

private theorem validL_L01_zero {d : ℕ} {L : List (TokL × ℕ)} (h : validL ((.L01, d) :: L) = true) :
    d = 0 := by
  cases L with
  | nil => simpa [validL] using h
  | cons r2 rest =>
      rcases r2 with ⟨t2, d2⟩
      cases t2 <;> simp [validL, Bool.and_eq_true] at h
      all_goals exact h.1

private theorem validL_pushL101 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL101 k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L101 =>
          cases rest with
          | nil => rfl
          | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushL101, validL] at h ⊢ <;> exact h
      | L1 | L001 | L01 => simp [pushL101, validL, h]

private theorem validL_pushL001 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL001 k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 =>
          cases rest with
          | nil => rfl
          | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushL001, validL] at h ⊢ <;> exact h
      | L101 | L1 | L01 => simp [pushL001, validL, h]

private theorem validL_pushL1 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL1 k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          cases rest with
          | nil => rfl
          | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushL1, validL] at h ⊢ <;> exact h
      | L01 =>
          have hrest := validL_tail h
          have hp := validL_pushL101 0 hrest
          cases k with
          | zero => exact hp
          | succ k' =>
              cases rest with
              | nil => rfl
              | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushL1, pushL101, validL] at hp ⊢ <;> exact hp
      | L101 | L001 => simp [pushL1, validL, h]

private theorem validR_cons_R01_pushR1 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL ((.L01, 0) :: pushL1 k L) = true := by
  have hp := validL_pushL1 k h
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => simpa [pushL1, validL] using hp
      | L101 => simpa [pushL1, validL] using hp
      | L001 => simpa [pushL1, validL] using hp
      | L01 =>
          cases k with
          | zero =>
              cases rest with
              | nil => rfl
              | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushL1, pushL101, validL] at hp ⊢ <;> exact hp
          | succ k' => simpa [pushL1, validL] using hp

private theorem encL_pushL101 (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL101 k L) =
      (([1, 0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushL101, encL_L101]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L101 =>
          simp only [pushL101, encL_L101, ← append_assoc_lb]
          rw [show ([1, 0, 1] : List (Fin 2)) ^ (d + k + 1 + 1) =
            ([1, 0, 1] ^ (k + 1)) ++ ([1, 0, 1] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | L1 | L001 | L01 => simp [pushL101, encL_L101]

private theorem encL_pushL001 (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL001 k L) =
      (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushL001, encL_L001]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 =>
          simp only [pushL001, encL_L001, ← append_assoc_lb]
          rw [show ([0, 0, 1] : List (Fin 2)) ^ (d + k + 1 + 1) =
            ([0, 0, 1] ^ (k + 1)) ++ ([0, 0, 1] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | L101 | L1 | L01 => simp [pushL001, encL_L001]

private theorem encL_pushL1 (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 k L) =
      (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushL1, encL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          simp only [pushL1, encL_L1, ← append_assoc_lb]
          rw [show ([1] : List (Fin 2)) ^ (d + k + 1 + 1) = ([1] ^ (k + 1)) ++ ([1] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | L01 =>
          cases k with
          | zero => simp [pushL1, encL_pushL101, encL_L01, Nat.zero_add, list_pow_one, ListBlank.append]
          | succ k' =>
              simp only [pushL1, encL_L1, encL_pushL101, encL_L01]
              rw [show ([1] : List (Fin 2)) ^ (k' + 1 + 1) = ([1] ^ (k' + 1)) ++ [1] by
                have := list_pow_add ([1] : List (Fin 2)) (k' + 1) 1; simpa [Nat.zero_add, list_pow_one] using this]
              simp [list_pow_one, append_assoc_lb, ListBlank.append]
      | L101 | L001 => simp [pushL1, encL_L1]

-- Canonical `MergedCounterSide` (includes `NoAdjStride0` & `NoTripleCommute`!) and `AnchoredCounterSide`:
private theorem mergedR_of_validR : ∀ {R : List (TokR × ℕ)}, validR R = true → MergedCounterSide specR R
  | [], _ => trivial
  | [(t, _)], _ => by intro hs; simp [specR] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      refine ⟨by intro hs; simp [specR] at hs, by intro hs; cases t₁ <;> simp [specR] at hs, ?_, ?_, mergedR_of_validR (validR_tail h)⟩
      · cases t₁ <;> cases t₂ <;> simp [specR, validR] at h ⊢
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            intro ⟨_, _, _, _, _, _, hc12, _⟩
            cases t₁ <;> cases t₂ <;> simp [specR, validR] at h hc12

private theorem mergedL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true → MergedCounterSide specL L
  | [], _ => trivial
  | [(t, d)], h => by
      cases t with
      | L01 => intro _; exact validL_L01_zero h
      | L101 | L1 | L001 => intro hs; simp [specL] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      refine ⟨?_, ?_, ?_, ?_, mergedL_of_validL (validL_tail h)⟩
      · cases t₁ with
        | L01 => intro _; exact validL_L01_zero h
        | L101 | L1 | L001 => intro hs; simp [specL] at hs
      · cases t₁ <;> cases t₂ <;> simp [specL, validL] at h ⊢
      · cases t₁ <;> cases t₂ <;> simp [specL, validL] at h ⊢
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            intro ⟨_, _, _, _, _, _, hc12, _⟩
            cases t₁ <;> cases t₂ <;> simp [specL, validL] at h hc12

private theorem anchoredR_of_validR : ∀ {R : List (TokR × ℕ)}, validR R = true → AnchoredCounterSide specR R
  | [], _ => trivial
  | [(t, d)], h => by
      cases t <;> simp [validR] at h
      refine ⟨1, ?_, by decide⟩
      rw [evalRecR_O, list_pow_succ_left]; simp
  | _ :: r₂ :: rest, h => by
      change AnchoredCounterSide specR (r₂ :: rest)
      exact anchoredR_of_validR (validR_tail h)

private theorem anchoredL_all : ∀ L : List (TokL × ℕ), AnchoredCounterSide specL L
  | [] => trivial
  | [(t, d)] => by
      cases t with
      | L101 => refine ⟨1, ?_, by decide⟩; rw [evalRecL_L101, list_pow_succ_left]; simp
      | L1 => refine ⟨1, ?_, by decide⟩; rw [evalRecL_L1, list_pow_succ_left]; simp
      | L001 => refine ⟨1, ?_, by decide⟩; rw [evalRecL_L001, list_pow_succ_left]; simp
      | L01 => exact ⟨1, by simp [evalRecL_L01], by decide⟩
  | _ :: r₂ :: rest => anchoredL_all (r₂ :: rest)

-- ============================================================================
-- Section 4: Global Injectivity (`evalListCounterCfg_inj`) & Cantor Nowhere-Density
-- ============================================================================

private theorem nth_append_default {a : List (Fin 2)} {i : ℕ} (hi : i < a.length) :
    (a +> (default : ListBlank (Fin 2))).nth i = a[i] := by
  induction a generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero => simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons]
      | succ j =>
          simp only [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons, List.getElem_cons_succ]
          exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem eq_of_append_default_eq_end1 :
    ∀ {a b : List (Fin 2)},
      (a = [] ∨ a.getLast? = some 1) →
      (b = [] ∨ b.getLast? = some 1) →
      a +> (default : ListBlank (Fin 2)) = b +> (default : ListBlank (Fin 2)) →
      a = b
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hb, heq => by
      exfalso
      rcases hb with hnil | hlast
      · cases hnil
      · have hlen : (y :: ys).length - 1 < (y :: ys).length := by simp
        have hget : (y :: ys)[(y :: ys).length - 1] = 1 := by
          rw [List.getLast?_eq_some_iff] at hlast
          rcases hlast with ⟨xs, hxs⟩
          have hsz : (y :: ys).length - 1 = xs.length := by
            have h1 := congrArg List.length hxs
            simp only [List.length_cons, List.length_append, List.length_nil] at h1 ⊢
            omega
          simp [hxs, hsz]
        have hnth := congrArg (fun t : ListBlank (Fin 2) => t.nth ((y :: ys).length - 1)) heq
        rw [show ([] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = default from rfl,
            nth_append_default hlen, hget] at hnth
        have h0 : (default : ListBlank (Fin 2)).nth ((y :: ys).length - 1) = 0 := rfl
        rw [h0] at hnth; cases hnth
  | x :: xs, [], ha, _, heq => (eq_of_append_default_eq_end1 (Or.inl rfl) ha heq.symm).symm
  | x :: xs, y :: ys, ha, hb, heq => by
      simp only [ListBlank.append] at heq
      obtain ⟨rfl, htail⟩ := cons_inj_lb heq
      have ha' : xs = [] ∨ xs.getLast? = some 1 := by
        cases xs with
        | nil => exact Or.inl rfl
        | cons u us =>
            rcases ha with hnil | hlast
            · cases hnil
            · exact Or.inr (by simpa [List.getLast?_cons_cons] using hlast)
      have hb' : ys = [] ∨ ys.getLast? = some 1 := by
        cases ys with
        | nil => exact Or.inl rfl
        | cons v vs =>
            rcases hb with hnil | hlast
            · cases hnil
            · exact Or.inr (by simpa [List.getLast?_cons_cons] using hlast)
      rw [eq_of_append_default_eq_end1 ha' hb' htail]

private def flatBits {Tok : Type} (spec : CounterRecordSpec (Fin 2) Tok) :
    List (Tok × ℕ) → List (Fin 2)
  | [] => []
  | r :: rs => evalCounterRecord spec r ++ flatBits spec rs

private theorem encCounterHalf_eq_flatBits {Tok : Type} (spec : CounterRecordSpec (Fin 2) Tok) :
    ∀ xs : List (Tok × ℕ), encCounterHalf spec xs = flatBits spec xs +> default
  | [] => rfl
  | r :: rs => by
      simp only [encCounterHalf, flatBits, encCounterHalf_eq_flatBits spec rs, append_assoc_lb]

private theorem getLast?_append_of_ne_nil {α : Type*} (a b : List α) (hb : b ≠ []) :
    (a ++ b).getLast? = b.getLast? := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      rw [List.cons_append, List.getLast?_cons, ih]
      cases h : b.getLast? with
      | none => exfalso; exact hb (List.getLast?_eq_none_iff.mp h)
      | some _ => rfl

private theorem pow_last_one (w : List (Fin 2)) (hw : w.getLast? = some 1) (d : ℕ) :
    (w ^ (d + 1)).getLast? = some 1 := by
  induction d with
  | zero => rw [list_pow_one]; exact hw
  | succ d ih =>
      rw [list_pow_succ_left]
      have hne : w ^ (d + 1) ≠ [] := by intro h; rw [h] at ih; cases ih
      rw [getLast?_append_of_ne_nil _ _ hne, ih]

private theorem flatBitsR_last : ∀ {R : List (TokR × ℕ)}, validR R = true →
    flatBits specR R = [] ∨ (flatBits specR R).getLast? = some 1
  | [], _ => Or.inl rfl
  | [(t, d)], h => by
      cases t <;> simp [validR] at h
      exact Or.inr (by simp only [flatBits, List.append_nil, evalRecR_O]; exact pow_last_one [1] rfl d)
  | r :: r₂ :: rest, h => by
      have htail := validR_tail h
      rcases flatBitsR_last htail with hnil | hlast
      · exfalso; rcases r₂ with ⟨t₂, d₂⟩
        cases t₂ <;> simp [flatBits, evalRecR_R100, evalRecR_Z, evalRecR_O, list_pow_succ_left] at hnil
      · have hne : flatBits specR (r₂ :: rest) ≠ [] := by intro hn; rw [hn] at hlast; cases hlast
        exact Or.inr (by rw [flatBits, getLast?_append_of_ne_nil _ _ hne, hlast])

private theorem flatBitsL_last : ∀ {L : List (TokL × ℕ)}, validL L = true →
    flatBits specL L = [] ∨ (flatBits specL L).getLast? = some 1
  | [], _ => Or.inl rfl
  | [(t, d)], h => by
      cases t with
      | L101 => exact Or.inr (by simp only [flatBits, List.append_nil, evalRecL_L101]; exact pow_last_one [1,0,1] rfl d)
      | L1 => exact Or.inr (by simp only [flatBits, List.append_nil, evalRecL_L1]; exact pow_last_one [1] rfl d)
      | L001 => exact Or.inr (by simp only [flatBits, List.append_nil, evalRecL_L001]; exact pow_last_one [0,0,1] rfl d)
      | L01 => exact Or.inr (by simp [flatBits, evalRecL_L01])
  | r :: r₂ :: rest, h => by
      have htail := validL_tail h
      rcases flatBitsL_last htail with hnil | hlast
      · exfalso; rcases r₂ with ⟨t₂, d₂⟩
        cases t₂ <;> simp [flatBits, evalRecL_L101, evalRecL_L1, evalRecL_L001, evalRecL_L01, list_pow_succ_left] at hnil
      · have hne : flatBits specL (r₂ :: rest) ≠ [] := by intro hn; rw [hn] at hlast; cases hlast
        exact Or.inr (by rw [flatBits, getLast?_append_of_ne_nil _ _ hne, hlast])

private theorem pow_eq_of_not_pfx {w : List (Fin 2)} (hw : w ≠ [])
    {a b : List (Fin 2)} (ha : ∀ tl, a ≠ w ++ tl) (hb : ∀ tl, b ≠ w ++ tl) :
    ∀ {d₁ d₂ : ℕ}, (w ^ (d₁ + 1)) ++ a = (w ^ (d₂ + 1)) ++ b → d₁ = d₂ ∧ a = b
  | 0, 0, heq => by rw [list_pow_one] at heq; exact ⟨rfl, List.append_cancel_left heq⟩
  | 0, d₂ + 1, heq => by
      exfalso
      rw [list_pow_one, list_pow_succ_left, List.append_assoc] at heq
      have ht := List.append_cancel_left heq
      rw [list_pow_succ_left, List.append_assoc] at ht
      exact ha _ ht
  | d₁ + 1, 0, heq => by
      exfalso
      rw [list_pow_one, list_pow_succ_left, List.append_assoc] at heq
      have ht := (List.append_cancel_left heq).symm
      rw [list_pow_succ_left, List.append_assoc] at ht
      exact hb _ ht
  | d₁ + 1, d₂ + 1, heq => by
      rw [list_pow_succ_left w (d₁ + 1), list_pow_succ_left w (d₂ + 1),
          List.append_assoc, List.append_assoc] at heq
      obtain ⟨hd, hr⟩ := pow_eq_of_not_pfx hw ha hb (List.append_cancel_left heq)
      exact ⟨congrArg Nat.succ hd, hr⟩

-- Left stack injectivity (`countLeadingO`: stops right before `1 :: 0 :: 0`!)
private def countLeadingO : List (Fin 2) → ℕ
  | 1 :: 0 :: 0 :: _ => 0
  | 1 :: xs => 1 + countLeadingO xs
  | _ => 0

private theorem countLeadingO_not_00 {xs : List (Fin 2)} (h : ∀ tl, xs ≠ 0 :: 0 :: tl) :
    countLeadingO (1 :: xs) = 1 + countLeadingO xs := by
  cases xs with
  | nil => rfl
  | cons a ys =>
      match a with
      | 0 =>
          cases ys with
          | nil => rfl
          | cons b zs =>
              match b with
              | 0 => exact False.elim (h zs rfl)
              | 1 => rfl
      | 1 => rfl

private theorem countLeadingO_pow1 (d : ℕ) {xs : List (Fin 2)} (h : ∀ tl, xs ≠ 0 :: 0 :: tl) :
    countLeadingO (([1] : List (Fin 2)) ^ (d + 1) ++ xs) = (d + 1) + countLeadingO xs := by
  induction d with
  | zero => rw [list_pow_one]; exact countLeadingO_not_00 h
  | succ d ih =>
      rw [list_pow_succ_left, List.append_assoc]
      have hne : ∀ tl, ([1] : List (Fin 2)) ^ (d + 1) ++ xs ≠ 0 :: 0 :: tl := by
        intro tl heq; rw [list_pow_succ_left] at heq; simp at heq
      change countLeadingO (1 :: (([1] : List (Fin 2)) ^ (d + 1) ++ xs)) = _
      rw [countLeadingO_not_00 hne, ih]; omega

private theorem flatBitsR_not_0 {R : List (TokR × ℕ)} (hne : ∀ d rest, R ≠ (.Z, d) :: rest) :
    ∀ tl, flatBits specR R ≠ [0] ++ tl := by
  intro tl heq
  cases R with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z => exact hne d rest rfl
      | R100 => simp [flatBits, evalRecR_R100, list_pow_succ_left] at heq
      | O => simp [flatBits, evalRecR_O, list_pow_succ_left] at heq

private theorem flatBitsR_not_00_of_after_O {R : List (TokR × ℕ)}
    (h : validR ((.O, 0) :: R) = true) :
    ∀ tl, flatBits specR R ≠ 0 :: 0 :: tl := by
  intro tl heq
  cases R with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O => simp [validR] at h
      | R100 => simp [flatBits, evalRecR_R100, list_pow_succ_left] at heq
      | Z =>
          cases d with
          | succ d' => simp [validR] at h
          | zero =>
              have htail := validR_tail (validR_tail h)
              simp only [flatBits, evalRecR_Z, Nat.zero_add, list_pow_one, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at heq
              cases rest with
              | nil => simp [validR] at h
              | cons r2 rs =>
                  rcases r2 with ⟨t2, d2⟩
                  cases t2 with
                  | Z => simp [validR] at h
                  | R100 => simp [flatBits, evalRecR_R100, list_pow_succ_left, list_pow_zero] at heq
                  | O => simp [flatBits, evalRecR_O, list_pow_succ_left, list_pow_zero] at heq

private theorem flatBitsR_not_100 {R : List (TokR × ℕ)} (h : validR R = true)
    (hne : ∀ d rest, R ≠ (.R100, d) :: rest) :
    ∀ tl, flatBits specR R ≠ [1, 0, 0] ++ tl := by
  intro tl heq
  cases R with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 => exact hne d rest rfl
      | Z => simp [flatBits, evalRecR_Z, list_pow_succ_left] at heq
      | O =>
          cases d with
          | succ d' => simp [flatBits, evalRecR_O, list_pow_succ_left] at heq
          | zero =>
              simp only [flatBits, evalRecR_O, Nat.zero_add, list_pow_one, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at heq
              exact flatBitsR_not_00_of_after_O h tl heq

private theorem countLeadingO_eq_zero_after_O {R : List (TokR × ℕ)}
    (h : validR ((.O, 0) :: R) = true) : countLeadingO (flatBits specR R) = 0 := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O => simp [validR] at h
      | Z =>
          rw [flatBits, evalRecR_Z, list_pow_succ_left]; rfl
      | R100 =>
          rw [flatBits, evalRecR_R100, list_pow_succ_left]; rfl

private theorem flatBitsR_inj :
    ∀ {R₁ R₂ : List (TokR × ℕ)},
      validR R₁ = true → validR R₂ = true →
      flatBits specR R₁ = flatBits specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], (t₂, d₂) :: rest₂, _, _, heq => by
      cases t₂ <;> simp [flatBits, evalRecR_R100, evalRecR_Z, evalRecR_O, list_pow_succ_left] at heq
  | (t₁, d₁) :: rest₁, [], _, _, heq => by
      cases t₁ <;> simp [flatBits, evalRecR_R100, evalRecR_Z, evalRecR_O, list_pow_succ_left] at heq
  | (t₁, d₁) :: rest₁, (t₂, d₂) :: rest₂, h1, h2, heq => by
      have ht1 := validR_tail h1
      have ht2 := validR_tail h2
      cases t₁ with
      | Z =>
          have hne1 : ∀ d rs, rest₁ ≠ (.Z, d) :: rs := by intro d rs hr; subst hr; simp [validR] at h1
          cases t₂ with
          | Z =>
              have hne2 : ∀ d rs, rest₂ ≠ (.Z, d) :: rs := by intro d rs hr; subst hr; simp [validR] at h2
              simp only [flatBits, evalRecR_Z] at heq
              obtain ⟨rfl, htail⟩ := pow_eq_of_not_pfx (by decide)
                (flatBitsR_not_0 hne1) (flatBitsR_not_0 hne2) heq
              rw [flatBitsR_inj ht1 ht2 htail]
          | R100 => simp [flatBits, evalRecR_Z, evalRecR_R100, list_pow_succ_left] at heq
          | O => simp [flatBits, evalRecR_Z, evalRecR_O, list_pow_succ_left] at heq
      | R100 =>
          have hne1 : ∀ d rs, rest₁ ≠ (.R100, d) :: rs := by intro d rs hr; subst hr; simp [validR] at h1
          cases t₂ with
          | Z => simp [flatBits, evalRecR_R100, evalRecR_Z, list_pow_succ_left] at heq
          | R100 =>
              have hne2 : ∀ d rs, rest₂ ≠ (.R100, d) :: rs := by intro d rs hr; subst hr; simp [validR] at h2
              simp only [flatBits, evalRecR_R100] at heq
              obtain ⟨rfl, htail⟩ := pow_eq_of_not_pfx (by decide)
                (flatBitsR_not_100 ht1 hne1) (flatBitsR_not_100 ht2 hne2) heq
              rw [flatBitsR_inj ht1 ht2 htail]
          | O =>
              have h00 : validR ((.O, 0) :: rest₂) = true := by
                cases rest₂ with
                | nil => rfl
                | cons r2 rs =>
                    rcases r2 with ⟨t, d⟩
                    cases t with
                    | R100 => simpa [validR] using h2
                    | O => simp [validR] at h2
                    | Z => cases d with | zero => simpa [validR] using h2 | succ _ => simp [validR] at h2
              have hcnt := congrArg countLeadingO heq
              have hl : countLeadingO (flatBits specR ((.R100, d₁) :: rest₁)) = 0 := by
                rw [flatBits, evalRecR_R100, list_pow_succ_left]; rfl
              have hr : countLeadingO (flatBits specR ((.O, d₂) :: rest₂)) = d₂ + 1 := by
                rw [flatBits, evalRecR_O,
                    countLeadingO_pow1 d₂ (flatBitsR_not_00_of_after_O h00),
                    countLeadingO_eq_zero_after_O h00]
              rw [hl, hr] at hcnt; omega
      | O =>
          have h01 : validR ((.O, 0) :: rest₁) = true := by
            cases rest₁ with
            | nil => rfl
            | cons r2 rs =>
                rcases r2 with ⟨t, d⟩
                cases t with
                | R100 => simpa [validR] using h1
                | O => simp [validR] at h1
                | Z => cases d with | zero => simpa [validR] using h1 | succ _ => simp [validR] at h1
          cases t₂ with
          | Z => simp [flatBits, evalRecR_O, evalRecR_Z, list_pow_succ_left] at heq
          | R100 =>
              have hcnt := congrArg countLeadingO heq
              have hl : countLeadingO (flatBits specR ((.O, d₁) :: rest₁)) = d₁ + 1 := by
                rw [flatBits, evalRecR_O,
                    countLeadingO_pow1 d₁ (flatBitsR_not_00_of_after_O h01),
                    countLeadingO_eq_zero_after_O h01]
              have hr : countLeadingO (flatBits specR ((.R100, d₂) :: rest₂)) = 0 := by
                rw [flatBits, evalRecR_R100, list_pow_succ_left]; rfl
              rw [hl, hr] at hcnt; omega
          | O =>
              have h02 : validR ((.O, 0) :: rest₂) = true := by
                cases rest₂ with
                | nil => rfl
                | cons r2 rs =>
                    rcases r2 with ⟨t, d⟩
                    cases t with
                    | R100 => simpa [validR] using h2
                    | O => simp [validR] at h2
                    | Z => cases d with | zero => simpa [validR] using h2 | succ _ => simp [validR] at h2
              have hcnt := congrArg countLeadingO heq
              have hl : countLeadingO (flatBits specR ((.O, d₁) :: rest₁)) = d₁ + 1 := by
                rw [flatBits, evalRecR_O,
                    countLeadingO_pow1 d₁ (flatBitsR_not_00_of_after_O h01),
                    countLeadingO_eq_zero_after_O h01]
              have hr : countLeadingO (flatBits specR ((.O, d₂) :: rest₂)) = d₂ + 1 := by
                rw [flatBits, evalRecR_O,
                    countLeadingO_pow1 d₂ (flatBitsR_not_00_of_after_O h02),
                    countLeadingO_eq_zero_after_O h02]
              rw [hl, hr] at hcnt
              have hd : d₁ = d₂ := by omega
              subst hd
              simp only [flatBits, evalRecR_O] at heq
              rw [flatBitsR_inj ht1 ht2 (List.append_cancel_left heq)]

private theorem encR_inj {R₁ R₂ : List (TokR × ℕ)}
    (h1 : validR R₁ = true) (h2 : validR R₂ = true)
    (heq : encCounterHalf specR R₁ = encCounterHalf specR R₂) : R₁ = R₂ := by
  rw [encCounterHalf_eq_flatBits, encCounterHalf_eq_flatBits] at heq
  exact flatBitsR_inj h1 h2 (eq_of_append_default_eq_end1 (flatBitsR_last h1) (flatBitsR_last h2) heq)

-- Right stack injectivity (`countLeadingL1`: stops right before `1 :: 0 :: 1`!)
private def countLeadingL1 : List (Fin 2) → ℕ
  | 1 :: 0 :: 1 :: _ => 0
  | 1 :: xs => 1 + countLeadingL1 xs
  | _ => 0

private theorem countLeadingL1_not_01 {xs : List (Fin 2)} (h : ∀ tl, xs ≠ 0 :: 1 :: tl) :
    countLeadingL1 (1 :: xs) = 1 + countLeadingL1 xs := by
  cases xs with
  | nil => rfl
  | cons a ys =>
      match a with
      | 0 =>
          cases ys with
          | nil => rfl
          | cons b zs =>
              match b with
              | 0 => rfl
              | 1 => exact False.elim (h zs rfl)
      | 1 => rfl

private theorem countLeadingL1_pow1 (d : ℕ) {xs : List (Fin 2)} (h : ∀ tl, xs ≠ 0 :: 1 :: tl) :
    countLeadingL1 (([1] : List (Fin 2)) ^ (d + 1) ++ xs) = (d + 1) + countLeadingL1 xs := by
  induction d with
  | zero => rw [list_pow_one]; exact countLeadingL1_not_01 h
  | succ d ih =>
      rw [list_pow_succ_left, List.append_assoc]
      have hne : ∀ tl, ([1] : List (Fin 2)) ^ (d + 1) ++ xs ≠ 0 :: 1 :: tl := by
        intro tl heq; rw [list_pow_succ_left] at heq; simp at heq
      change countLeadingL1 (1 :: (([1] : List (Fin 2)) ^ (d + 1) ++ xs)) = _
      rw [countLeadingL1_not_01 hne, ih]; omega

private theorem flatBitsL_not_01_after_L1 {L : List (TokL × ℕ)} (h : validL ((.L1, 0) :: L) = true) :
    ∀ tl, flatBits specL L ≠ 0 :: 1 :: tl := by
  intro tl heq
  cases L with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 => simp [validL] at h
      | L1 => simp [validL] at h
      | L101 => simp [flatBits, evalRecL_L101, list_pow_succ_left] at heq
      | L001 => simp [flatBits, evalRecL_L001, list_pow_succ_left] at heq

private theorem countLeadingL1_eq_zero_after_L1 {L : List (TokL × ℕ)}
    (h : validL ((.L1, 0) :: L) = true) : countLeadingL1 (flatBits specL L) = 0 := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => simp [validL] at h
      | L01 => simp [validL] at h
      | L101 => rw [flatBits, evalRecL_L101, list_pow_succ_left]; rfl
      | L001 => rw [flatBits, evalRecL_L001, list_pow_succ_left]; rfl

private theorem flatBitsL_not_101 {L : List (TokL × ℕ)} (h : validL L = true)
    (hne : ∀ d rest, L ≠ (.L101, d) :: rest) :
    ∀ tl, flatBits specL L ≠ [1, 0, 1] ++ tl := by
  intro tl heq
  cases L with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L101 => exact hne d rest rfl
      | L01 => simp [flatBits, evalRecL_L01] at heq
      | L001 => simp [flatBits, evalRecL_L001, list_pow_succ_left] at heq
      | L1 =>
          cases d with
          | succ d' => simp [flatBits, evalRecL_L1, list_pow_succ_left] at heq
          | zero =>
              simp only [flatBits, evalRecL_L1, Nat.zero_add, list_pow_one, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at heq
              exact flatBitsL_not_01_after_L1 h tl heq

private theorem flatBitsL_not_001 {L : List (TokL × ℕ)}
    (hne : ∀ d rest, L ≠ (.L001, d) :: rest) :
    ∀ tl, flatBits specL L ≠ [0, 0, 1] ++ tl := by
  intro tl heq
  cases L with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 => exact hne d rest rfl
      | L101 => simp [flatBits, evalRecL_L101, list_pow_succ_left] at heq
      | L1 => simp [flatBits, evalRecL_L1, list_pow_succ_left] at heq
      | L01 => simp [flatBits, evalRecL_L01] at heq

private theorem flatBitsL_inj :
    ∀ {L₁ L₂ : List (TokL × ℕ)},
      validL L₁ = true → validL L₂ = true →
      flatBits specL L₁ = flatBits specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], (t₂, d₂) :: rest₂, _, _, heq => by
      cases t₂ <;> simp [flatBits, evalRecL_L101, evalRecL_L1, evalRecL_L001, evalRecL_L01, list_pow_succ_left] at heq
  | (t₁, d₁) :: rest₁, [], _, _, heq => by
      cases t₁ <;> simp [flatBits, evalRecL_L101, evalRecL_L1, evalRecL_L001, evalRecL_L01, list_pow_succ_left] at heq
  | (t₁, d₁) :: rest₁, (t₂, d₂) :: rest₂, h1, h2, heq => by
      have ht1 := validL_tail h1
      have ht2 := validL_tail h2
      cases t₁ with
      | L01 =>
          have hd1 := validL_L01_zero h1; subst hd1
          cases t₂ with
          | L01 =>
              have hd2 := validL_L01_zero h2; subst hd2
              simp [flatBits, evalRecL_L01] at heq
              rw [flatBitsL_inj ht1 ht2 heq]
          | L101 => simp [flatBits, evalRecL_L01, evalRecL_L101, list_pow_succ_left] at heq
          | L1 => simp [flatBits, evalRecL_L01, evalRecL_L1, list_pow_succ_left] at heq
          | L001 => simp [flatBits, evalRecL_L01, evalRecL_L001, list_pow_succ_left] at heq
      | L001 =>
          have hne1 : ∀ d rs, rest₁ ≠ (.L001, d) :: rs := by intro d rs hr; subst hr; simp [validL] at h1
          cases t₂ with
          | L001 =>
              have hne2 : ∀ d rs, rest₂ ≠ (.L001, d) :: rs := by intro d rs hr; subst hr; simp [validL] at h2
              simp only [flatBits, evalRecL_L001] at heq
              obtain ⟨rfl, htail⟩ := pow_eq_of_not_pfx (by decide)
                (flatBitsL_not_001 hne1) (flatBitsL_not_001 hne2) heq
              rw [flatBitsL_inj ht1 ht2 htail]
          | L101 => simp [flatBits, evalRecL_L001, evalRecL_L101, list_pow_succ_left] at heq
          | L1 => simp [flatBits, evalRecL_L001, evalRecL_L1, list_pow_succ_left] at heq
          | L01 => simp [flatBits, evalRecL_L001, evalRecL_L01, list_pow_succ_left] at heq
      | L101 =>
          have hne1 : ∀ d rs, rest₁ ≠ (.L101, d) :: rs := by intro d rs hr; subst hr; simp [validL] at h1
          cases t₂ with
          | L101 =>
              have hne2 : ∀ d rs, rest₂ ≠ (.L101, d) :: rs := by intro d rs hr; subst hr; simp [validL] at h2
              simp only [flatBits, evalRecL_L101] at heq
              obtain ⟨rfl, htail⟩ := pow_eq_of_not_pfx (by decide)
                (flatBitsL_not_101 ht1 hne1) (flatBitsL_not_101 ht2 hne2) heq
              rw [flatBitsL_inj ht1 ht2 htail]
          | L1 =>
              have h02 : validL ((.L1, 0) :: rest₂) = true := by
                cases rest₂ with
                | nil => rfl
                | cons r2 rs => rcases r2 with ⟨t, d⟩; cases t <;> simp [validL] at h2 ⊢ <;> exact h2
              have hcnt := congrArg countLeadingL1 heq
              have hl : countLeadingL1 (flatBits specL ((.L101, d₁) :: rest₁)) = 0 := by
                rw [flatBits, evalRecL_L101, list_pow_succ_left]; rfl
              have hr : countLeadingL1 (flatBits specL ((.L1, d₂) :: rest₂)) = d₂ + 1 := by
                rw [flatBits, evalRecL_L1,
                    countLeadingL1_pow1 d₂ (flatBitsL_not_01_after_L1 h02),
                    countLeadingL1_eq_zero_after_L1 h02]
              rw [hl, hr] at hcnt; omega
          | L001 => simp [flatBits, evalRecL_L101, evalRecL_L001, list_pow_succ_left] at heq
          | L01 => simp [flatBits, evalRecL_L101, evalRecL_L01, list_pow_succ_left] at heq
      | L1 =>
          have h01 : validL ((.L1, 0) :: rest₁) = true := by
            cases rest₁ with
            | nil => rfl
            | cons r2 rs => rcases r2 with ⟨t, d⟩; cases t <;> simp [validL] at h1 ⊢ <;> exact h1
          cases t₂ with
          | L101 =>
              have hcnt := congrArg countLeadingL1 heq
              have hl : countLeadingL1 (flatBits specL ((.L1, d₁) :: rest₁)) = d₁ + 1 := by
                rw [flatBits, evalRecL_L1,
                    countLeadingL1_pow1 d₁ (flatBitsL_not_01_after_L1 h01),
                    countLeadingL1_eq_zero_after_L1 h01]
              have hr : countLeadingL1 (flatBits specL ((.L101, d₂) :: rest₂)) = 0 := by
                rw [flatBits, evalRecL_L101, list_pow_succ_left]; rfl
              rw [hl, hr] at hcnt; omega
          | L1 =>
              have h02 : validL ((.L1, 0) :: rest₂) = true := by
                cases rest₂ with
                | nil => rfl
                | cons r2 rs => rcases r2 with ⟨t, d⟩; cases t <;> simp [validL] at h2 ⊢ <;> exact h2
              have hcnt := congrArg countLeadingL1 heq
              have hl : countLeadingL1 (flatBits specL ((.L1, d₁) :: rest₁)) = d₁ + 1 := by
                rw [flatBits, evalRecL_L1,
                    countLeadingL1_pow1 d₁ (flatBitsL_not_01_after_L1 h01),
                    countLeadingL1_eq_zero_after_L1 h01]
              have hr : countLeadingL1 (flatBits specL ((.L1, d₂) :: rest₂)) = d₂ + 1 := by
                rw [flatBits, evalRecL_L1,
                    countLeadingL1_pow1 d₂ (flatBitsL_not_01_after_L1 h02),
                    countLeadingL1_eq_zero_after_L1 h02]
              rw [hl, hr] at hcnt
              have hd : d₁ = d₂ := by omega
              subst hd
              simp only [flatBits, evalRecL_L1] at heq
              rw [flatBitsL_inj ht1 ht2 (List.append_cancel_left heq)]
          | L001 => simp [flatBits, evalRecL_L1, evalRecL_L001, list_pow_succ_left] at heq
          | L01 => simp [flatBits, evalRecL_L1, evalRecL_L01, list_pow_succ_left] at heq

private theorem encL_inj {L₁ L₂ : List (TokL × ℕ)}
    (h1 : validL L₁ = true) (h2 : validL L₂ = true)
    (heq : encCounterHalf specL L₁ = encCounterHalf specL L₂) : L₁ = L₂ := by
  rw [encCounterHalf_eq_flatBits, encCounterHalf_eq_flatBits] at heq
  exact flatBitsL_inj h1 h2 (eq_of_append_default_eq_end1 (flatBitsL_last h1) (flatBitsL_last h2) heq)


theorem evalListCounterCfg_inj (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (hv₁ : sys.validState s₁ = true) (hv₂ : sys.validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [sys, validState, Bool.and_eq_true] at hv₁ hv₂
  have hq := congrArg Cfg.q heq
  cases m₁ <;> cases m₂ <;> simp [evalListCounterCfg] at hq heq
  · rcases heq with ⟨hhd, htl, hR⟩
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specL L₁),
          ← listblank_cons_head_tail (encCounterHalf specL L₂), hhd, htl]
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · rcases heq with ⟨hhd, hL, htl⟩
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR R₁),
          ← listblank_cons_head_tail (encCounterHalf specR R₂), hhd, htl]
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · rcases heq with ⟨hhd, hL, htl⟩
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR R₁),
          ← listblank_cons_head_tail (encCounterHalf specR R₂), hhd, htl]
    rw [encL_inj hv₁.1 hv₂.1 (cons_inj_lb hL).2, encR_inj hv₁.2 hv₂.2 hR]

-- True Cantor cylinder-exclusion nowhere density (`IsTrulyNowhereDenseFamily`, `GLC-3`) on `L` via `NoFactor [0, 0, 0, 1]`
private theorem nth_cons_add {a : Fin 2} {t : ListBlank (Fin 2)} (p k : ℕ) :
    (a >> t).nth ((p + 1) + k) = t.nth (p + k) := by
  rw [show (p + 1) + k = (p + k) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons]

private theorem no0001_cons1 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 0 ∧ t.nth (pos + 3) = 1)) :
    ∀ pos : ℕ, ¬(((1 : Fin 2) >> t).nth pos = 0 ∧ ((1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((1 : Fin 2) >> t).nth (pos + 2) = 0 ∧ ((1 : Fin 2) >> t).nth (pos + 3) = 1) := by
  intro pos ⟨h0, h1, h2, h3⟩
  cases pos with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons] at h0
  | succ p =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [nth_cons_add p 1] at h1; rw [nth_cons_add p 2] at h2; rw [nth_cons_add p 3] at h3
      exact ht p ⟨h0, h1, h2, h3⟩

private theorem no0001_cons01 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 0 ∧ t.nth (pos + 3) = 1)) :
    ∀ pos : ℕ, ¬(((0 : Fin 2) >> (1 : Fin 2) >> t).nth pos = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 2) = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 3) = 1) := by
  intro pos ⟨h0, h1, h2, h3⟩
  cases pos with
  | zero => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h1
  | succ p =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [nth_cons_add p 1] at h1; rw [nth_cons_add p 2] at h2; rw [nth_cons_add p 3] at h3
      exact no0001_cons1 ht p ⟨h0, h1, h2, h3⟩

private theorem no0001_cons001 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 0 ∧ t.nth (pos + 3) = 1)) :
    ∀ pos : ℕ, ¬(((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t).nth pos = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 2) = 0 ∧
      ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 3) = 1) := by
  intro pos ⟨h0, h1, h2, h3⟩
  cases pos with
  | zero => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h2
  | succ p =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [nth_cons_add p 1] at h1; rw [nth_cons_add p 2] at h2; rw [nth_cons_add p 3] at h3
      exact no0001_cons01 ht p ⟨h0, h1, h2, h3⟩

private theorem no0001_pow101 (d : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 0 ∧ t.nth (pos + 3) = 1)) :
    ∀ pos : ℕ, ¬(((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth pos = 0 ∧
      ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 1) = 0 ∧
      ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 2) = 0 ∧
      ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 3) = 1) := by
  induction d with
  | zero => simpa [list_pow_one, ListBlank.append] using no0001_cons1 (no0001_cons01 ht)
  | succ d ih =>
      rw [list_pow_succ_left ([1, 0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      simpa [ListBlank.append] using no0001_cons1 (no0001_cons01 ih)

private theorem no0001_pow1 (d : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 0 ∧ t.nth (pos + 3) = 1)) :
    ∀ pos : ℕ, ¬(((([1] : List (Fin 2)) ^ (d + 1)) +> t).nth pos = 0 ∧
      ((([1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 1) = 0 ∧
      ((([1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 2) = 0 ∧
      ((([1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 3) = 1) := by
  induction d with
  | zero => simpa [list_pow_one, ListBlank.append] using no0001_cons1 ht
  | succ d ih =>
      rw [list_pow_succ_left ([1] : List (Fin 2)) (d + 1), append_assoc_lb]
      simpa [ListBlank.append] using no0001_cons1 ih

private theorem no0001_pow001 (d : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 0 ∧ t.nth (pos + 3) = 1)) :
    ∀ pos : ℕ, ¬(((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth pos = 0 ∧
      ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 1) = 0 ∧
      ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 2) = 0 ∧
      ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t).nth (pos + 3) = 1) := by
  induction d with
  | zero => simpa [list_pow_one, ListBlank.append] using no0001_cons001 ht
  | succ d ih =>
      rw [list_pow_succ_left ([0, 0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      simpa [ListBlank.append] using no0001_cons001 ih

private theorem no0001_encL : ∀ (L : List (TokL × ℕ)) (pos : ℕ),
    ¬((encCounterHalf specL L).nth pos = 0 ∧
      (encCounterHalf specL L).nth (pos + 1) = 0 ∧
      (encCounterHalf specL L).nth (pos + 2) = 0 ∧
      (encCounterHalf specL L).nth (pos + 3) = 1)
  | [], pos => by
      intro ⟨_, _, _, h3⟩
      have h0 : (default : ListBlank (Fin 2)).nth (pos + 3) = 0 := rfl
      rw [encL_nil, h0] at h3; cases h3
  | (.L101, d) :: Ls, pos => by rw [encL_L101]; exact no0001_pow101 d (no0001_encL Ls) pos
  | (.L1, d) :: Ls, pos => by rw [encL_L1]; exact no0001_pow1 d (no0001_encL Ls) pos
  | (.L001, d) :: Ls, pos => by rw [encL_L001]; exact no0001_pow001 d (no0001_encL Ls) pos
  | (.L01, _) :: Ls, pos => by rw [encL_L01]; exact no0001_cons01 (no0001_encL Ls) pos


theorem left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specL s.L) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  have h3 := hmatch 3 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  exact no0001_encL s.L pos ⟨h0, h1, h2, h3⟩

-- ============================================================================
-- Section 5: 4 Inductive Multi-Step Sweep Theorems & Micro-Step Lemmas
-- ============================================================================

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) : multiStep target_tm cfg 0 = some cfg := rfl

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h1 h2

private theorem step_mAL_nil (r : ListBlank (Fin 2)) :
    multiStep target_tm ((default : ListBlank (Fin 2)) <{{2}} r) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mAL_1 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{2}} r) 1 =
      some (l <{{2}} ((0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mAL_01 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} r) 4 =
      some (l <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mAL_001 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} r) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{3}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mCR_0 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{1}}> ((0 : Fin 2) >> r)) 1 =
      some (l <{{2}} ((1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mCR_1 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{1}}> ((1 : Fin 2) >> r)) 1 =
      some (((1 : Fin 2) >> l) {{3}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDR_00 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> r)) 2 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{1}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDR_010 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{3}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDR_011_fused (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 8 =
      some (l <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  have h1 : multiStep target_tm (((1 : Fin 2) >> l) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 4 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) := by
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  exact ms_add h1 (step_mAL_01 ((1 : Fin 2) >> (0 : Fin 2) >> r) l)

private theorem step_mDR_100 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{1}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDR_1010 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 4 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{3}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDR_1011 (r l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDR_11_halt (r l : ListBlank (Fin 2)) :
    ∃ cfg_h,
      multiStep target_tm (((1 : Fin 2) >> l) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) 1 = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  refine ⟨((1 : Fin 2) >> (1 : Fin 2) >> l) {{5}}> ((1 : Fin 2) >> r), ?_, ?_⟩
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · simp [step, target_tm, ListBlank.head_cons]

/-- Sweep 1: Inductive leftward `mAL` sweep across `[1]^(d+1)` (`d + 1` raw steps). -/
theorem step_mAL_L1 (d : ℕ) (r l : ListBlank (Fin 2)) :
    multiStep target_tm
      ((((([1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{2}} r) (d + 1) =
      some (l <{{2}} ((([0] : List (Fin 2)) ^ (d + 1)) +> r)) := by
  induction d generalizing r with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, ListBlank.append]
      exact step_mAL_1 r l
  | succ d ih =>
      rw [list_pow_succ_left ([1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 := step_mAL_1 r ((([1] : List (Fin 2)) ^ (d + 1)) +> l)
      have h2 := ih ((0 : Fin 2) >> r)
      have hpow : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> r) =
          (([0] : List (Fin 2)) ^ (d + 2)) +> r := by
        rw [show (0 : Fin 2) >> r = [0] +> r from rfl, ← append_assoc_lb,
            show ([0] : List (Fin 2)) ^ (d + 2) = ([0] ^ (d + 1)) ++ [0] by
              have := list_pow_add ([0] : List (Fin 2)) (d + 1) 1; simpa [list_pow_one] using this]
      rw [hpow] at h2
      have hm := ms_add h1 h2
      rwa [show 1 + (d + 1) = d + 1 + 1 by omega] at hm

/-- Sweep 2: Inductive leftward `mAL` sweep across `[1, 0, 1]^(d+1)` (`5 * (d + 1)` raw steps). -/
theorem step_mAL_L101 (d : ℕ) (r l : ListBlank (Fin 2)) :
    multiStep target_tm
      ((((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{2}} r) (5 * (d + 1)) =
      some (l <{{2}} ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r)) := by
  induction d generalizing r with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, ListBlank.append]
      exact ms_add (step_mAL_1 r ((0 : Fin 2) >> (1 : Fin 2) >> l)) (step_mAL_01 ((0 : Fin 2) >> r) l)
  | succ d ih =>
      rw [list_pow_succ_left ([1, 0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          ((([1, 0, 1] : List (Fin 2)) +> ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{2}} r) 5 =
          some ((((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) <{{2}} (([1, 0, 0] : List (Fin 2)) +> r)) := by
        simpa [ListBlank.append] using
          ms_add (step_mAL_1 r ((0 : Fin 2) >> (1 : Fin 2) >> ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l)))
            (step_mAL_01 ((0 : Fin 2) >> r) ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l))
      have h2 := ih (([1, 0, 0] : List (Fin 2)) +> r)
      have hpow : (([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> (([1, 0, 0] : List (Fin 2)) +> r) =
          (([1, 0, 0] : List (Fin 2)) ^ (d + 2)) +> r := by
        rw [← append_assoc_lb, show ([1, 0, 0] : List (Fin 2)) ^ (d + 2) =
          ([1, 0, 0] ^ (d + 1)) ++ [1, 0, 0] by
            have := list_pow_add ([1, 0, 0] : List (Fin 2)) (d + 1) 1; simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 5 * (d + 1 + 1) = 5 + 5 * (d + 1) by omega]
      exact ms_add h1 h2

/-- Sweep 3: Inductive rightward `mCR` sweep across `[1, 0, 0]^(d+1)` (`3 * (d + 1)` raw steps). -/
theorem step_mCR_R100 (d : ℕ) (r l : ListBlank (Fin 2)) :
    multiStep target_tm
      (l {{1}}> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r)) (3 * (d + 1)) =
      some ((((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) {{1}}> r) := by
  induction d generalizing l with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, ListBlank.append]
      exact ms_add (step_mCR_1 ((0 : Fin 2) >> (0 : Fin 2) >> r) l) (step_mDR_00 r l)
  | succ d ih =>
      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          (l {{1}}> (([1, 0, 0] : List (Fin 2)) +> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r))) 3 =
          some ((([1, 0, 1] : List (Fin 2)) +> l) {{1}}> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r)) := by
        simpa [ListBlank.append] using
          ms_add (step_mCR_1 ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r)) l)
            (step_mDR_00 ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r) l)
      have h2 := ih (([1, 0, 1] : List (Fin 2)) +> l)
      have hpow : (([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> (([1, 0, 1] : List (Fin 2)) +> l) =
          (([1, 0, 1] : List (Fin 2)) ^ (d + 2)) +> l := by
        rw [← append_assoc_lb, show ([1, 0, 1] : List (Fin 2)) ^ (d + 2) =
          ([1, 0, 1] ^ (d + 1)) ++ [1, 0, 1] by
            have := list_pow_add ([1, 0, 1] : List (Fin 2)) (d + 1) 1; simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 3 * (d + 1 + 1) = 3 + 3 * (d + 1) by omega]
      exact ms_add h1 h2

/-- Sweep 4: Inductive rightward `mDR` sweep across `0 >> [1, 0, 0]^(d+1)` (`3 * (d + 1)` raw steps). -/
theorem step_mDR_0_R100 (d : ℕ) (r l : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> l) {{3}}> ((0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r))) (3 * (d + 1)) =
      some (((1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l)) {{3}}> ((0 : Fin 2) >> r)) := by
  induction d generalizing l with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, ListBlank.append]
      exact step_mDR_010 ((0 : Fin 2) >> r) l
  | succ d ih =>
      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          (((1 : Fin 2) >> l) {{3}}> ((0 : Fin 2) >> (([1, 0, 0] : List (Fin 2)) +> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r)))) 3 =
          some (((1 : Fin 2) >> (([0, 0, 1] : List (Fin 2)) +> l)) {{3}}>
            ((0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r))) := by
        simpa [ListBlank.append] using
          step_mDR_010 ((0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> r)) l
      have h2 := ih (([0, 0, 1] : List (Fin 2)) +> l)
      have hpow : (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> (([0, 0, 1] : List (Fin 2)) +> l) =
          (([0, 0, 1] : List (Fin 2)) ^ (d + 2)) +> l := by
        rw [← append_assoc_lb, show ([0, 0, 1] : List (Fin 2)) ^ (d + 2) =
          ([0, 0, 1] ^ (d + 1)) ++ [0, 0, 1] by
            have := list_pow_add ([0, 0, 1] : List (Fin 2)) (d + 1) 1; simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 3 * (d + 1 + 1) = 3 + 3 * (d + 1) by omega]
      exact ms_add h1 h2

-- ============================================================================
-- Section 6: Composable `Local_HalfUpdate` & `Local_UnifiedJBLU` Helper Lemmas
-- ============================================================================

private def HalfUpdS {Tok : Type} (spec : CounterRecordSpec (Fin 2) Tok)
    (xs xs' : List (Tok × ℕ)) (rd wr : ℕ) (peel : Bool) (slack : ℕ) : Prop :=
  (∃ u v rest, xs = u ++ rest ∧ xs' = v ++ rest ∧
    v.length ≤ u.length + slack ∧
    rd = stackRecordBitLen spec u ∧ wr = stackRecordBitLen spec v ∧
    peel = false) ∨
  (∃ u v t d d' rest, xs = u ++ (t, d) :: rest ∧ xs' = v ++ (t, d') :: rest ∧
    1 ≤ spec.stride t ∧
    v.length ≤ u.length + slack ∧
    rd = stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length ∧
    wr = stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length ∧
    peel = decide (d' < d ∧ 2 ≤ d))

private theorem halfUpd_of_slack {Tok : Type} {spec : CounterRecordSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr slack : ℕ} {peel : Bool}
    (h : HalfUpdS spec xs xs' rd wr peel slack) (hsl : slack ≤ 4) :
    Local_HalfUpdate spec xs xs' rd wr peel := by
  rcases h with ⟨u, v, rest, h1, h2, hlen, h3, h4, h5⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, hlen, h3, h4, h5⟩
  · exact Or.inl ⟨u, v, rest, h1, h2, by omega, h3, h4, h5⟩
  · exact Or.inr ⟨u, v, t, d, d', rest, h1, h2, hst, by omega, h3, h4, h5⟩

private theorem hu_prepend_src {Tok : Type} {spec : CounterRecordSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr slack : ℕ} {peel : Bool} (pfx : List (Tok × ℕ))
    (h : HalfUpdS spec xs xs' rd wr peel slack) :
    HalfUpdS spec (pfx ++ xs) xs' (stackRecordBitLen spec pfx + rd) wr peel slack := by
  rcases h with ⟨u, v, rest, h1, h2, hlen, h3, h4, h5⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, hlen, h3, h4, h5⟩
  · refine Or.inl ⟨pfx ++ u, v, rest, by rw [h1, List.append_assoc], h2, by simp; omega,
      by rw [stackLen_append, h3], h4, h5⟩
  · refine Or.inr ⟨pfx ++ u, v, t, d, d', rest, by rw [h1, List.append_assoc], h2, hst,
      by simp; omega, by rw [stackLen_append, h3]; omega, h4, h5⟩

private theorem hu_prepend_dst {Tok : Type} {spec : CounterRecordSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr slack : ℕ} {peel : Bool} (pfx : List (Tok × ℕ))
    (h : HalfUpdS spec xs xs' rd wr peel slack) :
    HalfUpdS spec xs (pfx ++ xs') rd (stackRecordBitLen spec pfx + wr) peel (slack + pfx.length) := by
  rcases h with ⟨u, v, rest, h1, h2, hlen, h3, h4, h5⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, hlen, h3, h4, h5⟩
  · refine Or.inl ⟨u, pfx ++ v, rest, h1, by rw [h2, List.append_assoc], by simp; omega,
      h3, by rw [stackLen_append, h4], h5⟩
  · refine Or.inr ⟨u, pfx ++ v, t, d, d', rest, h1, by rw [h2, List.append_assoc], hst,
      by simp; omega, h3, by rw [stackLen_append, h4]; omega, h5⟩

private theorem hu_self {Tok : Type} (spec : CounterRecordSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdS spec xs xs 0 0 false 0 :=
  Or.inl ⟨[], [], xs, rfl, rfl, by simp, rfl, rfl, rfl⟩

private theorem hu_pop_prefix {Tok : Type} (spec : CounterRecordSpec (Fin 2) Tok)
    (u rest : List (Tok × ℕ)) :
    HalfUpdS spec (u ++ rest) rest (stackRecordBitLen spec u) 0 false 0 :=
  Or.inl ⟨u, [], rest, rfl, rfl, by simp, rfl, rfl, rfl⟩

-- Left-side `HalfUpdS` summaries
private theorem hu_pushZ (k : ℕ) (R : List (TokR × ℕ)) :
    ∃ wr, HalfUpdS specR R (pushZ k R) 0 wr false 1 ∧ wr ≤ k + 1 := by
  cases R with
  | nil => exact ⟨0, Or.inl ⟨[], [], [], rfl, rfl, by simp, rfl, rfl, rfl⟩, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
          refine ⟨k + 1, Or.inr ⟨[], [], .Z, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z]; omega,
            by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z]; omega, by simp; omega⟩, le_refl _⟩
      | R100 =>
          refine ⟨k + 1, Or.inl ⟨[], [(.Z, k)], (.R100, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_Z], rfl⟩, le_refl _⟩
      | O =>
          refine ⟨k + 1, Or.inl ⟨[], [(.Z, k)], (.O, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_Z], rfl⟩, le_refl _⟩

private theorem hu_pushR100 (k : ℕ) (R : List (TokR × ℕ)) :
    ∃ wr, HalfUpdS specR R (pushR100 k R) 0 wr false 2 ∧ wr ≤ 3 * (k + 1) := by
  cases R with
  | nil =>
      cases k with
      | zero =>
          exact ⟨1, Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_O], rfl⟩, by omega⟩
      | succ k' =>
          exact ⟨3 * (k' + 1) + 1, Or.inl ⟨[], [(.R100, k'), (.O, 0)], [], rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R100, recLenR_O], rfl⟩, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 =>
          refine ⟨3 * (k + 1), Or.inr ⟨[], [], .R100, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideR_R100, bodyLenR_R100]; omega,
            by simp [stackRecordBitLen, strideR_R100, bodyLenR_R100]; omega, by simp; omega⟩, le_refl _⟩
      | Z =>
          refine ⟨3 * (k + 1), Or.inl ⟨[], [(.R100, k)], (.Z, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R100], rfl⟩, le_refl _⟩
      | O =>
          refine ⟨3 * (k + 1), Or.inl ⟨[], [(.R100, k)], (.O, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R100], rfl⟩, le_refl _⟩

private theorem hu_pushO_zero (R : List (TokR × ℕ)) :
    ∃ rd wr peel, HalfUpdS specR R (pushO 0 R) rd wr peel 2 ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧
      (peel = true → stackRecordBitLen specR (pushO 0 R) = stackRecordBitLen specR R + 1) := by
  cases R with
  | nil => exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenR_O], rfl⟩, by omega, by omega, by intro h; cases h⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 => exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], (.R100, d) :: rest, rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenR_O], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | O =>
          exact ⟨0, 1, false, Or.inr ⟨[], [], .O, d, d + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideR_O, bodyLenR_O],
            by simp [stackRecordBitLen, strideR_O, bodyLenR_O], by simp⟩,
            by omega, by omega, by intro h; cases h⟩
      | Z =>
          cases d with
          | zero => exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], (.Z, 0) :: rest, rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenR_O], rfl⟩, by omega, by omega, by intro h; cases h⟩
          | succ d' =>
              cases d' with
              | zero =>
                  obtain ⟨wr, hup, hwr⟩ := hu_pushR100 0 rest
                  have hup' := hu_prepend_src [(.Z, 1)] hup
                  refine ⟨2 + 0, wr, false, ?_, by omega, by omega, by intro h; cases h⟩
                  simpa [pushO, stackRecordBitLen, recLenR_Z] using hup'
              | succ d2 =>
                  refine ⟨2, 3, true, Or.inr ⟨[], [(.R100, 0)], .Z, d2 + 2, d2, rest, rfl, rfl, by decide, by simp,
                    by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z],
                    by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z, recLenR_R100],
                    by simp⟩, by omega, by omega, ?_⟩
                  intro _; simp [pushO, stackRecordBitLen, recLenR_R100, recLenR_Z]; omega

private theorem hu_push10 (R : List (TokR × ℕ)) :
    ∃ rd wr peel, HalfUpdS specR R (push10 R) rd wr peel 2 ∧
      rd ≤ 1 ∧ wr ≤ 3 ∧
      (peel = true → stackRecordBitLen specR (push10 R) = stackRecordBitLen specR R + 2) := by
  cases R with
  | nil =>
      exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenR_O], rfl⟩,
        by omega, by omega, by intro h; cases h⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 =>
          exact ⟨0, 2, false, Or.inl ⟨[], [(.O, 0), (.Z, 0)], (.R100, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_O, recLenR_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | O =>
          exact ⟨0, 2, false, Or.inl ⟨[], [(.O, 0), (.Z, 0)], (.O, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_O, recLenR_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | Z =>
          cases d with
          | zero =>
              obtain ⟨wr, hup, hwr⟩ := hu_pushR100 0 rest
              have hup' := hu_prepend_src [(.Z, 0)] hup
              refine ⟨1, wr, false, ?_, by omega, by omega, by intro h; cases h⟩
              simpa [push10, pushZ, pushO, stackRecordBitLen, recLenR_Z] using hup'
          | succ d' =>
              refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.R100, 0)], .Z, d' + 1, d', rest, rfl, rfl, by decide, by simp,
                  by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z],
                  by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z, recLenR_R100], rfl⟩,
                by omega, by omega, ?_⟩
              intro _; simp [push10, pushZ, pushO, stackRecordBitLen, recLenR_R100, recLenR_Z]; omega

private theorem hu_push1010 (R : List (TokR × ℕ)) :
    ∃ rd wr peel, HalfUpdS specR R (push1010 R) rd wr peel 4 ∧
      rd ≤ 1 ∧ wr ≤ 5 ∧
      (peel = true → stackRecordBitLen specR (push1010 R) = stackRecordBitLen specR R + 4) := by
  cases R with
  | nil =>
      exact ⟨0, 3, false, Or.inl ⟨[], [(.O, 0), (.Z, 0), (.O, 0)], [], rfl, rfl, by simp, rfl,
        by simp [stackRecordBitLen, recLenR_O, recLenR_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 =>
          exact ⟨0, 4, false, Or.inl ⟨[], [(.O, 0), (.Z, 0), (.O, 0), (.Z, 0)], (.R100, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_O, recLenR_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | O =>
          exact ⟨0, 4, false, Or.inl ⟨[], [(.O, 0), (.Z, 0), (.O, 0), (.Z, 0)], (.O, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_O, recLenR_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | Z =>
          cases d with
          | zero =>
              obtain ⟨wr, hup, hwr⟩ := hu_pushR100 0 rest
              have hup' := hu_prepend_src [(.Z, 0)] hup
              have h10 := hu_prepend_dst [(.O, 0), (.Z, 0)] hup'
              refine ⟨1, 2 + wr, false, ?_, by omega, by omega, by intro h; cases h⟩
              have heq : push1010 ((.Z, 0) :: rest) = [(.O, 0), (.Z, 0)] ++ pushR100 0 rest := by
                cases rest with
                | nil => rfl
                | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> rfl
              rw [heq]; simpa [stackRecordBitLen, recLenR_O, recLenR_Z] using h10
          | succ d' =>
              refine ⟨1, 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.O, 0), (.Z, 0), (.R100, 0)], .Z, d' + 1, d', rest, rfl, rfl, by decide, by simp,
                  by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z],
                  by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z, recLenR_O, recLenR_Z, recLenR_R100], rfl⟩,
                by omega, by omega, ?_⟩
              intro _
              simp [push1010, push10, pushZ, pushO, stackRecordBitLen, recLenR_O, recLenR_Z, recLenR_R100]; omega

-- Right-side `HalfUpdS` summaries
private theorem hu_pushL101 (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdS specL L (pushL101 k L) 0 (3 * (k + 1)) false 1 := by
  cases L with
  | nil => exact Or.inl ⟨[], [(.L101, k)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenL_L101], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L101 =>
          exact Or.inr ⟨[], [], .L101, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideL_L101, bodyLenL_L101]; omega,
            by simp [stackRecordBitLen, strideL_L101, bodyLenL_L101]; omega, by simp; omega⟩
      | L1 =>
          exact Or.inl ⟨[], [(.L101, k)], (.L1, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L101], rfl⟩
      | L001 =>
          exact Or.inl ⟨[], [(.L101, k)], (.L001, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L101], rfl⟩
      | L01 =>
          exact Or.inl ⟨[], [(.L101, k)], (.L01, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L101], rfl⟩

private theorem hu_pushL001 (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdS specL L (pushL001 k L) 0 (3 * (k + 1)) false 1 := by
  cases L with
  | nil => exact Or.inl ⟨[], [(.L001, k)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenL_L001], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L001 =>
          exact Or.inr ⟨[], [], .L001, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideL_L001, bodyLenL_L001]; omega,
            by simp [stackRecordBitLen, strideL_L001, bodyLenL_L001]; omega, by simp; omega⟩
      | L101 =>
          exact Or.inl ⟨[], [(.L001, k)], (.L101, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L001], rfl⟩
      | L1 =>
          exact Or.inl ⟨[], [(.L001, k)], (.L1, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L001], rfl⟩
      | L01 =>
          exact Or.inl ⟨[], [(.L001, k)], (.L01, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L001], rfl⟩

private theorem hu_pushL1 (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr, HalfUpdS specL L (pushL1 k L) rd wr false 1 ∧ rd ≤ 2 ∧ wr ≤ k + 3 ∧
      stackRecordBitLen specL (pushL1 k L) = stackRecordBitLen specL L + (k + 1) := by
  cases L with
  | nil =>
      exact ⟨0, k + 1, Or.inl ⟨[], [(.L1, k)], [], rfl, rfl, by simp, rfl,
        by simp [stackRecordBitLen, recLenL_L1], rfl⟩, by omega, by omega,
        by simp [pushL1, stackRecordBitLen, recLenL_L1]⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          exact ⟨0, k + 1, Or.inr ⟨[], [], .L1, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideL_L1, bodyLenL_L1]; omega,
            by simp [stackRecordBitLen, strideL_L1, bodyLenL_L1]; omega, by simp; omega⟩,
            by omega, by omega, by simp [pushL1, stackRecordBitLen, recLenL_L1]; omega⟩
      | L01 =>
          have h101 := hu_pushL101 0 rest
          have hlen101 : stackRecordBitLen specL (pushL101 0 rest) = stackRecordBitLen specL rest + 3 := by
            cases rest with
            | nil => simp [pushL101, stackRecordBitLen, recLenL_L101]
            | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushL101, stackRecordBitLen, recLenL_L101] <;> omega
          cases k with
          | zero =>
              have hup := hu_prepend_src [(.L01, d)] h101
              exact ⟨2, 3, by simpa [pushL1, stackRecordBitLen, recLenL_L01] using hup,
                by omega, by omega, by simp [pushL1, stackRecordBitLen, recLenL_L01, hlen101]; omega⟩
          | succ k' =>
              have hup := hu_prepend_dst [(.L1, k')] (hu_prepend_src [(.L01, d)] h101)
              -- Notice `u = [(.L01, d)]` (len 1), `v` has len ≤ 2 ≤ 1 + 1! Check slack cleanly:
              cases rest with
              | nil =>
                  exact ⟨2, k' + 4, Or.inl ⟨[(.L01, d)], [(.L1, k'), (.L101, 0)], [], rfl, rfl, by simp,
                    by simp [stackRecordBitLen, recLenL_L01],
                    by simp [stackRecordBitLen, recLenL_L1, recLenL_L101], rfl⟩,
                    by omega, by omega, by simp [pushL1, pushL101, stackRecordBitLen, recLenL_L1, recLenL_L101, recLenL_L01]; omega⟩
              | cons r2 rs =>
                  rcases r2 with ⟨t2, d2⟩
                  cases t2 with
                  | L101 =>
                      exact ⟨2, k' + 4, Or.inr ⟨[(.L01, d)], [(.L1, k')], .L101, d2, d2 + 1, rs, rfl, rfl, by decide, by simp,
                        by simp [stackRecordBitLen, recLenL_L01, strideL_L101, bodyLenL_L101],
                        by simp [stackRecordBitLen, recLenL_L1, strideL_L101, bodyLenL_L101], by simp⟩,
                        by omega, by omega, by simp [pushL1, pushL101, stackRecordBitLen, recLenL_L1, recLenL_L101, recLenL_L01]; omega⟩
                  | L1 =>
                      exact ⟨2, k' + 4, Or.inl ⟨[(.L01, d)], [(.L1, k'), (.L101, 0)], (.L1, d2) :: rs, rfl, rfl, by simp,
                        by simp [stackRecordBitLen, recLenL_L01],
                        by simp [stackRecordBitLen, recLenL_L1, recLenL_L101], rfl⟩,
                        by omega, by omega, by simp [pushL1, pushL101, stackRecordBitLen, recLenL_L1, recLenL_L101, recLenL_L01]; omega⟩
                  | L001 =>
                      exact ⟨2, k' + 4, Or.inl ⟨[(.L01, d)], [(.L1, k'), (.L101, 0)], (.L001, d2) :: rs, rfl, rfl, by simp,
                        by simp [stackRecordBitLen, recLenL_L01],
                        by simp [stackRecordBitLen, recLenL_L1, recLenL_L101], rfl⟩,
                        by omega, by omega, by simp [pushL1, pushL101, stackRecordBitLen, recLenL_L1, recLenL_L101, recLenL_L01]; omega⟩
                  | L01 =>
                      exact ⟨2, k' + 4, Or.inl ⟨[(.L01, d)], [(.L1, k'), (.L101, 0)], (.L01, d2) :: rs, rfl, rfl, by simp,
                        by simp [stackRecordBitLen, recLenL_L01],
                        by simp [stackRecordBitLen, recLenL_L1, recLenL_L101], rfl⟩,
                        by omega, by omega, by simp [pushL1, pushL101, stackRecordBitLen, recLenL_L1, recLenL_L101, recLenL_L01]; omega⟩
      | L101 =>
          exact ⟨0, k + 1, Or.inl ⟨[], [(.L1, k)], (.L101, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L1], rfl⟩, by omega, by omega,
            by simp [pushL1, stackRecordBitLen, recLenL_L1]; omega⟩
      | L001 =>
          exact ⟨0, k + 1, Or.inl ⟨[], [(.L1, k)], (.L001, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L1], rfl⟩, by omega, by omega,
            by simp [pushL1, stackRecordBitLen, recLenL_L1]; omega⟩

private theorem stackLen_pushL101 (k : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL101 k L) = stackRecordBitLen specL L + 3 * (k + 1) := by
  cases L with
  | nil => simp [pushL101, stackRecordBitLen, recLenL_L101]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushL101, stackRecordBitLen, recLenL_L101] <;> omega

-- `pushL101 k (pushL1 3 L)` and `pushL001 k ((.L01, 0) :: pushL1 1 L)` direct `HalfUpdS`:
private theorem pushL101_pushL1_3 (k : ℕ) (L : List (TokL × ℕ)) :
    pushL101 k (pushL1 3 L) = [(.L101, k)] ++ pushL1 3 L := by
  cases L with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem pushL001_L01_pushL1 (k : ℕ) (L : List (TokL × ℕ)) :
    pushL001 k ((.L01, 0) :: pushL1 1 L) = [(.L001, k), (.L01, 0)] ++ pushL1 1 L := rfl


private def UnifiedJBLU_DR {Γ TokL TokR : Type*}
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (isRight isRight' : Bool) (cL cR cL' cR' : ℕ)
    (L L' : List (TokL × ℕ)) (R R' : List (TokR × ℕ)) (n : ℕ) : Prop :=
  1 ≤ n ∧
  ∃ rdL wrL rdR wrR peelR,
    Local_HalfUpdate specL L L' rdL wrL false ∧
    Local_HalfUpdate specR R R' rdR wrR peelR ∧
    rdL + rdR ≤ n + 16 ∧
    wrL + wrR ≤ n + 16 ∧
    (peelR = true →
      isRight = true ∧ isRight' = false ∧
      cL + cR + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
        cL' + cR' + stackRecordBitLen specL L' + stackRecordBitLen specR R')

private theorem jblu_of_dr {Γ TokL TokR : Type*}
    {specL : CounterRecordSpec Γ TokL} {specR : CounterRecordSpec Γ TokR}
    {isRight isRight' : Bool} {cL cR cL' cR' : ℕ}
    {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)} {n : ℕ}
    (h : UnifiedJBLU_DR specL specR isRight isRight' cL cR cL' cR' L L' R R' n) :
    Local_UnifiedJBLU specL specR isRight isRight' cL cR cL' cR' L L' R R' n := by
  rcases h with ⟨hn, rdL, wrL, rdR, wrR, pR, hL, hR, hrd, hwr, hcond⟩
  exact ⟨hn, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, by simp,
    fun h => Bool.noConfusion h, fun hp => Or.inr (hcond hp)⟩

private theorem jblu_dr_no_peel {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdR wrR rdL wrL sR sL : ℕ}
    (hn : 1 ≤ n)
    (hR : HalfUpdS specR R R' rdR wrR false sR) (hsR : sR ≤ 4)
    (hL : HalfUpdS specL L L' rdL wrL false sL) (hsL : sL ≤ 4)
    (hrd : rdR + rdL ≤ n + 16) (hwr : wrR + wrL ≤ n + 16) :
    UnifiedJBLU_DR specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, false,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    by omega, by omega, fun h => Bool.noConfusion h⟩

private theorem jblu_dr_peelR_flip {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdR wrR rdL wrL sR sL : ℕ} {pR : Bool}
    (hn : 1 ≤ n) (hflip : (isRightMode m && !isRightMode m') = true)
    (hR : HalfUpdS specR R R' rdR wrR pR sR) (hsR : sR ≤ 4)
    (hL : HalfUpdS specL L L' rdL wrL false sL) (hsL : sL ≤ 4)
    (hrd : rdR + rdL ≤ n + 16) (hwr : wrR + wrL ≤ n + 16)
    (htot : cushionL m + cushionR m + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
            cushionL m' + cushionR m' + stackRecordBitLen specL L' + stackRecordBitLen specR R') :
    UnifiedJBLU_DR specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, pR,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    by omega, by omega, fun _ =>
      ⟨(by simp at hflip; exact hflip.1), (by simp at hflip; exact hflip.2), htot⟩⟩

private theorem jblu_dr_peelR_flip_cond {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdR wrR rdL wrL sR sL : ℕ} {pR : Bool}
    (hn : 1 ≤ n) (hflip : (isRightMode m && !isRightMode m') = true)
    (hR : HalfUpdS specR R R' rdR wrR pR sR) (hsR : sR ≤ 4)
    (hL : HalfUpdS specL L L' rdL wrL false sL) (hsL : sL ≤ 4)
    (hrd : rdR + rdL ≤ n + 16) (hwr : wrR + wrL ≤ n + 16)
    (htot : pR = true →
            cushionL m + cushionR m + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
            cushionL m' + cushionR m' + stackRecordBitLen specL L' + stackRecordBitLen specR R') :
    UnifiedJBLU_DR specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, pR,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    by omega, by omega, fun hp =>
      ⟨(by simp at hflip; exact hflip.1), (by simp at hflip; exact hflip.2), htot hp⟩⟩

private theorem jblu_no_peel {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdR wrR rdL wrL sR sL : ℕ}
    (hn : 1 ≤ n)
    (hR : HalfUpdS specR R R' rdR wrR false sR) (hsR : sR ≤ 4)
    (hL : HalfUpdS specL L L' rdL wrL false sL) (hsL : sL ≤ 4)
    (hrd : rdR + rdL ≤ n + 16) (hwr : wrR + wrL ≤ n + 16) :
    Local_UnifiedJBLU specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, false, false,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    by omega, by omega, by decide, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

private theorem jblu_peelR_grow {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdR wrR rdL wrL sR sL : ℕ} {pR : Bool}
    (hn : 1 ≤ n)
    (hR : HalfUpdS specR R R' rdR wrR pR sR) (hsR : sR ≤ 4)
    (hL : HalfUpdS specL L L' rdL wrL false sL) (hsL : sL ≤ 4)
    (hrd : rdR + rdL ≤ n + 16) (hwr : wrR + wrL ≤ n + 16)
    (hgrow : pR = true → stackRecordBitLen specR R < stackRecordBitLen specR R') :
    Local_UnifiedJBLU specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, false, pR,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    by omega, by omega, by simp, fun h => Bool.noConfusion h,
    fun hp => Or.inl (by simp [cushionR]; exact hgrow hp)⟩

private theorem jblu_peelR_flip {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdR wrR rdL wrL sR sL : ℕ} {pR : Bool}
    (hn : 1 ≤ n) (hflip : (isRightMode m && !isRightMode m') = true)
    (hR : HalfUpdS specR R R' rdR wrR pR sR) (hsR : sR ≤ 4)
    (hL : HalfUpdS specL L L' rdL wrL false sL) (hsL : sL ≤ 4)
    (hrd : rdR + rdL ≤ n + 16) (hwr : wrR + wrL ≤ n + 16)
    (htot : cushionL m + cushionR m + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
            cushionL m' + cushionR m' + stackRecordBitLen specL L' + stackRecordBitLen specR R') :
    Local_UnifiedJBLU specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, false, pR,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    by omega, by omega, by simp, fun h => Bool.noConfusion h, fun _ =>
      Or.inr ⟨(by simp at hflip; exact hflip.1), (by simp at hflip; exact hflip.2), htot⟩⟩

-- ============================================================================
-- Section 7: Step Soundness (`Local_UnifiedJBLU` + TM `multiStep`) & Halt Fidelity
-- ============================================================================

private theorem step_sound_mAL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hL : validL L = true) (hR : validR R = true)
    (hs : sys.stepMacro ⟨.mAL, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      Local_UnifiedJBLU specL specR (isRightMode .mAL) (isRightMode s'.mode)
        (cushionL .mAL) (cushionR .mAL) (cushionL s'.mode) (cushionR s'.mode)
        L s'.L R s'.R k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mAL, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases L with
  | nil =>
      simp [sys, stepMacro] at hs; subst hs
      refine ⟨by simp [sys, validState, hR, validL], 3,
        jblu_no_peel (by decide) (hu_self specR R) (by decide)
          (show HalfUpdS specL [] [(.L1, 0)] 0 1 false 1 from
            Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenL_L1], rfl⟩)
          (by decide) (by omega) (by omega), ?_⟩
      simpa [evalListCounterCfg, encL_nil, encL_L1, Nat.zero_add, list_pow_one, ListBlank.append] using
        step_mAL_nil (encCounterHalf specR R)
  | cons f Lt =>
      have hLt := validL_tail hL
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          simp [sys, stepMacro] at hs; subst hs
          obtain ⟨wr, hupR, hwrR⟩ := hu_pushZ d R
          refine ⟨by simp [sys, validState, validR_pushZ d hR, hLt], d + 1,
            jblu_no_peel (by omega) hupR (by decide)
              (by simpa [stackRecordBitLen, recLenL_L1] using hu_pop_prefix specL [(.L1, d)] Lt)
              (by decide) (by omega) (by omega), ?_⟩
          simp only [evalListCounterCfg, encL_L1, encR_pushZ]
          exact step_mAL_L1 d (encCounterHalf specR R) (encCounterHalf specL Lt)
      | L01 =>
          simp [sys, stepMacro] at hs; subst hs
          obtain ⟨rdR, wrR, pR, hupR, hrdR, hwrR, hgrow⟩ := hu_push10 R
          refine ⟨by simp [sys, validState, validR_push10 hR, hLt], 4,
            jblu_peelR_grow (by decide) hupR (by decide)
              (by simpa [stackRecordBitLen, recLenL_L01] using hu_pop_prefix specL [(.L01, d)] Lt)
              (by decide) (by omega) (by omega) (fun hp => by dsimp only; have := hgrow hp; omega), ?_⟩
          simp only [evalListCounterCfg, encL_L01, encR_push10]
          exact step_mAL_01 (encCounterHalf specR R) (encCounterHalf specL Lt)
      | L101 =>
          simp [sys, stepMacro] at hs; subst hs
          obtain ⟨wrR, hupR, hwrR⟩ := hu_pushR100 d R
          refine ⟨by simp [sys, validState, validR_pushR100 d hR, hLt], 5 * (d + 1),
            jblu_no_peel (by omega) hupR (by decide)
              (by simpa [stackRecordBitLen, recLenL_L101] using hu_pop_prefix specL [(.L101, d)] Lt)
              (by decide) (by omega) (by omega), ?_⟩
          simp only [evalListCounterCfg, encL_L101, encR_pushR100]
          exact step_mAL_L101 d (encCounterHalf specR R) (encCounterHalf specL Lt)
      | L001 =>
          cases d with
          | zero =>
              simp [sys, stepMacro] at hs; subst hs
              obtain ⟨rdL, wrL, hupL, hrdL, hwrL, _⟩ := hu_pushL1 1 Lt
              have hupL' := hu_prepend_src [(.L001, 0)] hupL
              refine ⟨by simp [sys, validState, hR, validL_pushL1 1 hLt], 3,
                jblu_no_peel (by decide) (hu_self specR R) (by decide)
                  (by simpa [stackRecordBitLen, recLenL_L001] using hupL')
                  (by decide) (by omega) (by omega), ?_⟩
              simp only [evalListCounterCfg, encL_L001, Nat.zero_add, list_pow_one, encL_pushL1, ListBlank.append,
                show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide]
              exact step_mAL_001 (encCounterHalf specR R) (encCounterHalf specL Lt)
          | succ d' =>
              simp [sys, stepMacro] at hs; subst hs
              have hL' : validL ((.L1, 1) :: (.L001, d') :: Lt) = true := by
                have hv : validL ((.L001, d') :: Lt) = true := by
                  cases Lt with
                  | nil => rfl
                  | cons l2 ls => rcases l2 with ⟨t2, d2⟩; cases t2 <;> simp [validL] at hL ⊢ <;> exact hL
                simp [validL, hv]
              refine ⟨by simp [sys, validState, hR, hL'], 3, ?_, ?_⟩
              · refine ⟨by decide, 3, 2, 0, 0, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), false,
                  Or.inr ⟨[], [(.L1, 1)], .L001, d' + 1, d', Lt, rfl, rfl, by decide, by simp,
                    by simp [stackRecordBitLen, strideL_L001, bodyLenL_L001],
                    by simp [stackRecordBitLen, strideL_L001, bodyLenL_L001, recLenL_L1], rfl⟩,
                  halfUpd_of_slack (hu_self specR R) (by decide),
                  by omega, by omega, by simp, ?_, fun h => Bool.noConfusion h⟩
                intro _
                refine Or.inr ⟨rfl, rfl, ?_⟩
                simp only [cushionL, cushionR, stackRecordBitLen, recLenL_L1, recLenL_L001]; omega
              · simp only [evalListCounterCfg, encL_L001, encL_L1]
                rw [list_pow_succ_left ([0, 0, 1] : List (Fin 2)) (d' + 1), append_assoc_lb]
                simp only [show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                exact step_mAL_001 (encCounterHalf specR R) ((([0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specL Lt)

private theorem step_sound_mDR (R : List (TokR × ℕ)) (L : List (TokL × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hR : validR R = true) (hL : validL L = true)
    (hs : stepDR R L = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      UnifiedJBLU_DR specL specR (isRightMode .mDR) (isRightMode s'.mode)
        (cushionL .mDR) (cushionR .mDR) (cushionL s'.mode) (cushionR s'.mode)
        L s'.L R s'.R k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mDR, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp [stepDR] at hs; subst hs
      refine ⟨by simp [sys, validState, validR, validL_pushL101 0 hL], 2,
        jblu_dr_no_peel (by decide) (hu_self specR []) (by decide) (hu_pushL101 0 L) (by decide)
          (by omega) (by omega), ?_⟩
      simp only [evalListCounterCfg, encR_nil, encL_pushL101, Nat.zero_add, list_pow_one, ListBlank.append]
      simpa [zero_cons_default_lb] using step_mDR_00 default (encCounterHalf specL L)
  | cons f0 rest0 =>
      have h0 := validR_tail hR
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | R100 =>
          cases d0 with
          | zero =>
              simp [stepDR] at hs; subst hs
              obtain ⟨rdL, wrL, hupL, hrdL, hwrL, _⟩ := hu_pushL1 3 L
              refine ⟨by simp [sys, validState, h0, validL_pushL1 3 hL], 3,
                jblu_dr_no_peel (by decide)
                  (by simpa [stackRecordBitLen, recLenR_R100] using hu_pop_prefix specR [(.R100, 0)] rest0)
                  (by decide) hupL (by decide) (by omega) (by omega), ?_⟩
              simp only [evalListCounterCfg, encR_R100, Nat.zero_add, list_pow_one, encL_pushL1,
                show ([1] : List (Fin 2)) ^ 4 = [1, 1, 1, 1] by decide, ListBlank.append]
              exact step_mDR_100 (encCounterHalf specR rest0) (encCounterHalf specL L)
          | succ d0' =>
              simp [stepDR] at hs; subst hs
              obtain ⟨rdL, wrL, hupL, hrdL, hwrL, _⟩ := hu_pushL1 3 L
              have hupR' := hu_prepend_dst [(.L101, d0')] hupL
              rw [← pushL101_pushL1_3 d0' L] at hupR'
              refine ⟨by simp [sys, validState, h0, validL_pushL101 d0' (validL_pushL1 3 hL)], 3 * (d0' + 2),
                jblu_dr_no_peel (by omega)
                  (by simpa [stackRecordBitLen, recLenR_R100] using hu_pop_prefix specR [(.R100, d0' + 1)] rest0)
                  (by decide)
                  (by simpa [stackRecordBitLen, recLenL_L101] using hupR')
                  (by decide) (by omega) (by omega), ?_⟩
              simp only [evalListCounterCfg, encR_R100, encL_pushL101, encL_pushL1]
              rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d0' + 1), append_assoc_lb,
                  show 3 * (d0' + 2) = 3 + 3 * (d0' + 1) by omega]
              have h1 := step_mDR_100 ((([1, 0, 0] : List (Fin 2)) ^ (d0' + 1)) +> encCounterHalf specR rest0)
                (encCounterHalf specL L)
              have h2 := step_mCR_R100 d0' (encCounterHalf specR rest0)
                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L)
              simpa [show ([1] : List (Fin 2)) ^ 4 = [1, 1, 1, 1] by decide, ListBlank.append] using ms_add h1 h2
      | Z =>
          cases d0 with
          | zero =>
              cases rest0 with
              | nil => simp [validR] at hR
              | cons f1 rest1 =>
                  have h1 := validR_tail h0
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | Z => simp [validR] at hR
                  | R100 =>
                      simp [stepDR] at hs; subst hs
                      obtain ⟨wrR, hupR, hwrR⟩ := hu_pushZ 0 rest1
                      have hupR' := hu_prepend_src [(.Z, 0), (.R100, d1)] hupR
                      refine ⟨by simp [sys, validState, validR_pushZ 0 h1, validL_pushL001 d1 hL], 3 * (d1 + 1),
                        jblu_dr_no_peel (by omega)
                          (by simpa [stackRecordBitLen, recLenR_Z, recLenR_R100] using hupR')
                          (by decide) (hu_pushL001 d1 L) (by decide) (by omega) (by omega), ?_⟩
                      simp only [evalListCounterCfg, encR_Z, encR_R100, encR_pushZ, encL_pushL001, Nat.zero_add, list_pow_one, ListBlank.append]
                      exact step_mDR_0_R100 d1 (encCounterHalf specR rest1) (encCounterHalf specL L)
                  | O =>
                      cases d1 with
                      | zero =>
                          cases rest1 with
                          | nil =>
                              simp [stepDR] at hs; subst hs
                              refine ⟨by simp [sys, validState, validR, validL_pushL001 0 hL], 3,
                                jblu_dr_no_peel (by decide)
                                  (by simpa [stackRecordBitLen, recLenR_Z, recLenR_O] using
                                    hu_pop_prefix specR [(.Z, 0), (.O, 0)] [])
                                  (by decide) (hu_pushL001 0 L) (by decide) (by omega) (by omega), ?_⟩
                              simp only [evalListCounterCfg, encR_Z, encR_O, encR_nil, encL_pushL001, Nat.zero_add, list_pow_one, ListBlank.append]
                              simpa [zero_cons_default_lb] using step_mDR_010 default (encCounterHalf specL L)
                          | cons f2 rest2 =>
                              have h2 := validR_tail h1
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | O => simp [validR] at h0
                              | Z =>
                                  cases d2 with
                                  | succ d2' => simp [validR] at h0
                                  | zero =>
                                      simp [stepDR] at hs; subst hs
                                      refine ⟨by simp [sys, validState, h2, validL_pushL001 0 hL], 3,
                                        jblu_dr_no_peel (by decide)
                                          (by simpa [stackRecordBitLen, recLenR_Z, recLenR_O] using
                                            hu_pop_prefix specR [(.Z, 0), (.O, 0), (.Z, 0)] rest2)
                                          (by decide) (hu_pushL001 0 L) (by decide) (by omega) (by omega), ?_⟩
                                      simp only [evalListCounterCfg, encR_Z, encR_O, encL_pushL001, Nat.zero_add, list_pow_one, ListBlank.append]
                                      exact step_mDR_010 (encCounterHalf specR rest2) (encCounterHalf specL L)
                              | R100 =>
                                  cases d2 with
                                  | zero =>
                                      simp [stepDR] at hs; subst hs
                                      have hres := validR_pushZ 1 h2
                                      have hupR : ∃ rdR wrR,
                                          HalfUpdS specR ((.Z, 0) :: (.O, 0) :: (.R100, 0) :: rest2)
                                            (push1010 (pushZ 1 rest2)) rdR wrR false 4 ∧
                                          rdR ≤ 6 ∧ wrR ≤ 7 := by
                                        cases rest2 with
                                        | nil =>
                                            refine ⟨5, 3, Or.inl ⟨[(.Z, 0), (.O, 0), (.R100, 0)], [(.O, 0), (.Z, 0), (.O, 0)], [],
                                              rfl, rfl, by simp, by simp [stackRecordBitLen, recLenR_Z, recLenR_O, recLenR_R100],
                                              by simp [stackRecordBitLen, recLenR_Z, recLenR_O], rfl⟩, by omega, by omega⟩
                                        | cons r3 rs3 =>
                                            rcases r3 with ⟨t3, d3⟩
                                            cases t3 with
                                            | Z =>
                                                refine ⟨5, 6,
                                                  Or.inr ⟨[(.Z, 0), (.O, 0), (.R100, 0)], [(.O, 0), (.Z, 0), (.R100, 0)],
                                                    .Z, d3, d3 + 1, rs3, rfl, rfl, by decide, by simp,
                                                    by simp [stackRecordBitLen, recLenR_Z, recLenR_O, recLenR_R100, strideR_Z, bodyLenR_Z],
                                                    by simp [stackRecordBitLen, recLenR_Z, recLenR_O, recLenR_R100, strideR_Z, bodyLenR_Z],
                                                    by simp⟩, by omega, by omega⟩
                                            | R100 =>
                                                refine ⟨5, 6, Or.inl ⟨[(.Z, 0), (.O, 0), (.R100, 0)],
                                                  [(.O, 0), (.Z, 0), (.R100, 0), (.Z, 0)], (.R100, d3) :: rs3, rfl, rfl,
                                                  by simp, by simp [stackRecordBitLen, recLenR_Z, recLenR_O, recLenR_R100],
                                                  by simp [stackRecordBitLen, recLenR_Z, recLenR_O, recLenR_R100], rfl⟩,
                                                  by omega, by omega⟩
                                            | O =>
                                                refine ⟨5, 6, Or.inl ⟨[(.Z, 0), (.O, 0), (.R100, 0)],
                                                  [(.O, 0), (.Z, 0), (.R100, 0), (.Z, 0)], (.O, d3) :: rs3, rfl, rfl,
                                                  by simp, by simp [stackRecordBitLen, recLenR_Z, recLenR_O, recLenR_R100],
                                                  by simp [stackRecordBitLen, recLenR_Z, recLenR_O, recLenR_R100], rfl⟩,
                                                  by omega, by omega⟩
                                      obtain ⟨rdR, wrR, hRupd, hrdR, hwrR⟩ := hupR
                                      refine ⟨by simp [sys, validState, validR_push1010 hres, hL], 8,
                                        jblu_dr_no_peel (by decide) hRupd (by decide) (hu_self specL L) (by decide)
                                          (by omega) (by omega), ?_⟩
                                      simp only [evalListCounterCfg, encR_Z, encR_O, encR_R100, encR_push1010, encR_pushZ,
                                        Nat.zero_add, list_pow_one, show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide, ListBlank.append]
                                      exact step_mDR_011_fused ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest2) (encCounterHalf specL L)
                                  | succ d2' =>
                                      simp [stepDR] at hs; subst hs
                                      have hv_sub : validR ((.R100, d2') :: rest2) = true := by
                                        cases rest2 with
                                        | nil => simp [validR] at h1
                                        | cons r3 rs3 => rcases r3 with ⟨t3, d3⟩; cases t3 <;> simp [validR] at h1 ⊢ <;> exact h1
                                      refine ⟨by simp [sys, validState, validR_push1010 (validR_pushZ 1 hv_sub), hL], 8,
                                        jblu_dr_peelR_flip (by decide) rfl
                                          (show HalfUpdS specR ((.Z, 0) :: (.O, 0) :: (.R100, d2' + 1) :: rest2)
                                            (push1010 (pushZ 1 ((.R100, d2') :: rest2))) 5 6
                                            (decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1)) 2 from
                                            Or.inr ⟨[(.Z, 0), (.O, 0)], [(.O, 0), (.Z, 0), (.R100, 0), (.Z, 0)],
                                              .R100, d2' + 1, d2', rest2, rfl, rfl, by decide, by simp,
                                              by simp [stackRecordBitLen, strideR_R100, bodyLenR_R100, recLenR_Z, recLenR_O],
                                              by simp [stackRecordBitLen, strideR_R100, bodyLenR_R100, recLenR_Z, recLenR_O, recLenR_R100], rfl⟩)
                                          (by decide) (hu_self specL L) (by decide) (by omega) (by omega)
                                          (by simp [cushionL, cushionR, push1010, push10, pushZ, pushO,
                                            stackRecordBitLen, recLenR_Z, recLenR_O, recLenR_R100]; omega), ?_⟩
                                      simp only [evalListCounterCfg, encR_Z, encR_O, encR_R100, encR_push1010, encR_pushZ,
                                        Nat.zero_add, list_pow_one, show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide]
                                      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d2' + 1), append_assoc_lb]
                                      simpa [ListBlank.append] using
                                        step_mDR_011_fused ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specR rest2))
                                          (encCounterHalf specL L)
                      | succ d1' =>
                          cases d1' with
                          | zero =>
                              simp [stepDR] at hs; subst hs
                              obtain ⟨rdR, wrR, pR, hupR, hrdR, hwrR, hgrow⟩ := hu_push1010 rest1
                              have hupR' := hu_prepend_src [(.Z, 0), (.O, 1)] hupR
                              refine ⟨by simp [sys, validState, validR_push1010 h1, hL], 8,
                                jblu_dr_peelR_flip_cond (by decide) rfl
                                  (by simpa [stackRecordBitLen, recLenR_Z, recLenR_O] using hupR')
                                  (by decide) (hu_self specL L) (by decide) (by omega) (by omega)
                                  (fun hp => by have hg := hgrow hp; simp only [cushionL, cushionR, stackRecordBitLen, recLenR_Z, recLenR_O]; omega), ?_⟩
                              · simp only [evalListCounterCfg, encR_Z, encR_O, encR_push1010,
                                  Nat.zero_add, list_pow_one, show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                                exact step_mDR_011_fused (encCounterHalf specR rest1) (encCounterHalf specL L)
                          | succ d1'' =>
                              simp [stepDR] at hs; subst hs
                              have hv_sub : validR ((.O, d1'') :: rest1) = true := by
                                cases rest1 with
                                | nil => rfl
                                | cons r2 rs2 =>
                                    rcases r2 with ⟨t2, d2⟩
                                    cases t2 with
                                    | O => simp [validR] at h0
                                    | R100 => simpa [validR] using h0
                                    | Z => cases d2 with | zero => simpa [validR] using h0 | succ _ => simp [validR] at h0
                              refine ⟨by simp [sys, validState, validR_push1010 hv_sub, hL], 8,
                                jblu_dr_peelR_flip (by decide) rfl
                                  (show HalfUpdS specR ((.Z, 0) :: (.O, d1'' + 2) :: rest1)
                                    (push1010 ((.O, d1'') :: rest1)) 3 4
                                    (decide (d1'' < d1'' + 2 ∧ 2 ≤ d1'' + 2)) 3 from
                                    Or.inr ⟨[(.Z, 0)], [(.O, 0), (.Z, 0), (.O, 0), (.Z, 0)], .O, d1'' + 2, d1'', rest1,
                                      rfl, rfl, by decide, by simp,
                                      by simp [stackRecordBitLen, strideR_O, bodyLenR_O, recLenR_Z],
                                      by simp [stackRecordBitLen, strideR_O, bodyLenR_O, recLenR_Z, recLenR_O], rfl⟩)
                                  (by decide) (hu_self specL L) (by decide) (by omega) (by omega)
                                  (by simp [cushionL, cushionR, push1010, push10, pushZ, pushO,
                                    stackRecordBitLen, recLenR_Z, recLenR_O]; omega), ?_⟩
                              simp only [evalListCounterCfg, encR_Z, encR_O, encR_push1010, Nat.zero_add, list_pow_one]
                              rw [show ([1] : List (Fin 2)) ^ (d1'' + 2 + 1) = [1, 1] ++ ([1] ^ (d1'' + 1)) by
                                    rw [list_pow_succ_left, list_pow_succ_left]; rfl,
                                  append_assoc_lb]
                              simpa [ListBlank.append] using
                                step_mDR_011_fused ((([1] : List (Fin 2)) ^ (d1'' + 1)) +> encCounterHalf specR rest1) (encCounterHalf specL L)
          | succ d0' =>
              cases d0' with
              | zero =>
                  simp [stepDR] at hs; subst hs
                  refine ⟨by simp [sys, validState, h0, validL_pushL101 0 hL], 2,
                    jblu_dr_no_peel (by decide)
                      (by simpa [stackRecordBitLen, recLenR_Z] using hu_pop_prefix specR [(.Z, 1)] rest0)
                      (by decide) (hu_pushL101 0 L) (by decide) (by omega) (by omega), ?_⟩
                  simp only [evalListCounterCfg, encR_Z, encL_pushL101,
                    show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide, Nat.zero_add, list_pow_one, ListBlank.append]
                  exact step_mDR_00 (encCounterHalf specR rest0) (encCounterHalf specL L)
              | succ d0'' =>
                  cases d0'' with
                  | zero =>
                      simp [stepDR] at hs; subst hs
                      obtain ⟨rdR, wrR, pR, hupR, hrdR, hwrR, hgrow⟩ := hu_pushO_zero rest0
                      have hupR' := hu_prepend_src [(.Z, 2)] hupR
                      refine ⟨by simp [sys, validState, validR_pushO 0 h0, validL_pushL101 0 hL], 3,
                        jblu_dr_peelR_flip (by decide) rfl
                          (by simpa [stackRecordBitLen, recLenR_Z] using hupR')
                          (by decide) (hu_pushL101 0 L) (by decide) (by omega) (by omega) ?_, ?_⟩
                      · simp only [cushionL, cushionR, stackLen_pushL101, stackRecordBitLen, recLenR_Z]
                        cases rest0 with
                        | nil => simp [validR] at hR
                        | cons r1 rs1 =>
                            rcases r1 with ⟨t1, d1⟩
                            cases t1 with
                            | R100 | O => simp [pushO, stackRecordBitLen, recLenR_O]; omega
                            | Z => simp [validR] at hR
                      · simp only [evalListCounterCfg, encR_Z, encR_pushO, encL_pushL101,
                          show ([0] : List (Fin 2)) ^ 3 = [0, 0, 0] by decide, Nat.zero_add, list_pow_one, ListBlank.append]
                        exact ms_add (step_mDR_00 ((0 : Fin 2) >> encCounterHalf specR rest0) (encCounterHalf specL L))
                          (step_mCR_0 (encCounterHalf specR rest0) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L))
                  | succ d0''' =>
                      simp [stepDR] at hs; subst hs
                      have hvz : validR ((.Z, d0''') :: rest0) = true := by
                        cases rest0 with
                        | nil => simp [validR] at hR
                        | cons r1 rs1 => rcases r1 with ⟨t1, d1⟩; cases t1 <;> simp [validR] at hR ⊢ <;> exact hR
                      refine ⟨by simp [sys, validState, validR_pushO 0 hvz, validL_pushL101 0 hL], 3, ?_, ?_⟩
                      · cases d0''' with
                        | zero =>
                            exact jblu_dr_peelR_flip (by decide) rfl
                              (show HalfUpdS specR ((.Z, 3) :: rest0) (pushO 0 ((.Z, 0) :: rest0)) 3 1 true 1 from
                                Or.inr ⟨[], [(.O, 0)], .Z, 3, 0, rest0, rfl, rfl, by decide, by simp,
                                  by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z],
                                  by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z, recLenR_O], rfl⟩)
                              (by decide) (hu_pushL101 0 L) (by decide) (by omega) (by omega)
                              (by simp [cushionL, cushionR, pushO, stackLen_pushL101, stackRecordBitLen, recLenR_Z, recLenR_O]; omega)
                        | succ d' =>
                            cases d' with
                            | zero =>
                                obtain ⟨wrR, hupR, hwrR⟩ := hu_pushR100 0 rest0
                                have hupR' := hu_prepend_src [(.Z, 4)] hupR
                                exact jblu_dr_no_peel (by decide)
                                  (by simpa [pushO, stackRecordBitLen, recLenR_Z] using hupR')
                                  (by decide) (hu_pushL101 0 L) (by decide) (by omega) (by omega)
                            | succ d2 =>
                                exact jblu_dr_peelR_flip (by decide) rfl
                                  (show HalfUpdS specR ((.Z, d2 + 5) :: rest0) (pushO 0 ((.Z, d2 + 2) :: rest0)) 5 3
                                    (decide (d2 < d2 + 5 ∧ 2 ≤ d2 + 5)) 1 from
                                    Or.inr ⟨[], [(.R100, 0)], .Z, d2 + 5, d2, rest0, rfl, rfl, by decide, by simp,
                                      by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z],
                                      by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z, recLenR_R100], rfl⟩)
                                  (by decide) (hu_pushL101 0 L) (by decide) (by omega) (by omega)
                                  (by simp [cushionL, cushionR, pushO, stackLen_pushL101, stackRecordBitLen, recLenR_Z, recLenR_R100]; omega)
                      · simp only [evalListCounterCfg, encR_Z, encR_pushO, encL_pushL101, Nat.zero_add, list_pow_one]
                        rw [show ([0] : List (Fin 2)) ^ (d0''' + 3 + 1) = [0, 0, 0] ++ ([0] ^ (d0''' + 1)) by
                              rw [list_pow_succ_left, list_pow_succ_left, list_pow_succ_left]; rfl,
                            append_assoc_lb]
                        simpa [ListBlank.append] using
                          ms_add (step_mDR_00 ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d0''' + 1)) +> encCounterHalf specR rest0)) (encCounterHalf specL L))
                            (step_mCR_0 ((([0] : List (Fin 2)) ^ (d0''' + 1)) +> encCounterHalf specR rest0)
                              ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L))
      | O =>
          cases d0 with
          | succ _ => simp [stepDR] at hs
          | zero =>
              cases rest0 with
              | nil =>
                  simp [stepDR] at hs; subst hs
                  obtain ⟨rdL, wrL, hupL, hrdL, hwrL, _⟩ := hu_pushL1 3 L
                  refine ⟨by simp [sys, validState, validR, validL_pushL1 3 hL], 3,
                    jblu_dr_no_peel (by decide)
                      (by simpa [stackRecordBitLen, recLenR_O] using hu_pop_prefix specR [(.O, 0)] [])
                      (by decide) hupL (by decide) (by omega) (by omega), ?_⟩
                  simp only [evalListCounterCfg, encR_O, encR_nil, encL_pushL1, Nat.zero_add, list_pow_one,
                    show ([1] : List (Fin 2)) ^ 4 = [1, 1, 1, 1] by decide, ListBlank.append]
                  simpa [zero_cons_default_lb] using step_mDR_100 default (encCounterHalf specL L)
              | cons f1 rest1 =>
                  have h1 := validR_tail h0
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | O => simp [validR] at hR
                  | R100 => simp [stepDR] at hs
                  | Z =>
                      cases d1 with
                      | succ _ => simp [validR] at hR
                      | zero =>
                          cases rest1 with
                          | nil => simp [validR] at h0
                          | cons f2 rest2 =>
                              have h2 := validR_tail h1
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | Z => simp [validR] at h0
                              | R100 =>
                                  cases d2 with
                                  | zero =>
                                      simp [stepDR] at hs; subst hs
                                      obtain ⟨wrR, hupR, hwrR⟩ := hu_pushZ 0 rest2
                                      obtain ⟨rdL, wrL, hupL, hrdL, hwrL, _⟩ := hu_pushL1 1 L
                                      have hupR' := hu_prepend_src [(.O, 0), (.Z, 0), (.R100, 0)] hupR
                                      have hupL' := hu_prepend_dst [(.L01, 0)] hupL
                                      refine ⟨by simp [sys, validState, validR_pushZ 0 h2, validR_cons_R01_pushR1 1 hL], 4,
                                        jblu_dr_no_peel (by decide)
                                          (by simpa [stackRecordBitLen, recLenR_O, recLenR_Z, recLenR_R100] using hupR')
                                          (by decide)
                                          (by simpa [stackRecordBitLen, recLenL_L01] using hupL')
                                          (by decide) (by omega) (by omega), ?_⟩
                                      simp only [evalListCounterCfg, encR_O, encR_Z, encR_R100, encR_pushZ,
                                        encL_L01, encL_pushL1, Nat.zero_add, list_pow_one,
                                        show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                                      exact step_mDR_1010 ((0 : Fin 2) >> encCounterHalf specR rest2) (encCounterHalf specL L)
                                  | succ d2' =>
                                      simp [stepDR] at hs; subst hs
                                      obtain ⟨wrR, hupR, hwrR⟩ := hu_pushZ 0 rest2
                                      obtain ⟨rdL, wrL, hupL, hrdL, hwrL, _⟩ := hu_pushL1 1 L
                                      have hupR' := hu_prepend_src [(.O, 0), (.Z, 0), (.R100, d2' + 1)] hupR
                                      have hupL' := hu_prepend_dst [(.L001, d2'), (.L01, 0)] hupL
                                      rw [← pushL001_L01_pushL1 d2' L] at hupL'
                                      refine ⟨by simp [sys, validState, validR_pushZ 0 h2,
                                        validL_pushL001 d2' (validR_cons_R01_pushR1 1 hL)], 4 + 3 * (d2' + 1),
                                        jblu_dr_no_peel (by omega)
                                          (by simpa [stackRecordBitLen, recLenR_O, recLenR_Z, recLenR_R100] using hupR')
                                          (by decide)
                                          (by simpa [stackRecordBitLen, recLenL_L001, recLenL_L01] using hupL')
                                          (by decide) (by omega) (by omega), ?_⟩
                                      simp only [evalListCounterCfg, encR_O, encR_Z, encR_R100, encR_pushZ,
                                        encL_pushL001, encL_L01, encL_pushL1, Nat.zero_add, list_pow_one,
                                        show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide]
                                      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d2' + 1), append_assoc_lb]
                                      have h1s := step_mDR_1010
                                        ((0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specR rest2))
                                        (encCounterHalf specL L)
                                      have h2s := step_mDR_0_R100 d2' (encCounterHalf specR rest2)
                                        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L)
                                      simpa [ListBlank.append] using ms_add h1s h2s
                              | O =>
                                  cases d2 with
                                  | zero =>
                                      cases rest2 with
                                      | nil =>
                                          simp [stepDR] at hs; subst hs
                                          obtain ⟨rdL, wrL, hupL, hrdL, hwrL, _⟩ := hu_pushL1 1 L
                                          have hupR' := hu_prepend_dst [(.L01, 0)] hupL
                                          refine ⟨by simp [sys, validState, validR, validR_cons_R01_pushR1 1 hL], 4,
                                            jblu_dr_no_peel (by decide)
                                              (by simpa [stackRecordBitLen, recLenR_O, recLenR_Z] using
                                                hu_pop_prefix specR [(.O, 0), (.Z, 0), (.O, 0)] [])
                                              (by decide)
                                              (by simpa [stackRecordBitLen, recLenL_L01] using hupR')
                                              (by decide) (by omega) (by omega), ?_⟩
                                          simp only [evalListCounterCfg, encR_O, encR_Z, encR_nil, encL_L01, encL_pushL1,
                                            Nat.zero_add, list_pow_one, show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                                          simpa [zero_cons_default_lb] using step_mDR_1010 default (encCounterHalf specL L)
                                      | cons f3 rest3 =>
                                          have h3 := validR_tail h2
                                          rcases f3 with ⟨t3, d3⟩
                                          cases t3 with
                                          | O => simp [validR] at h1
                                          | Z =>
                                              cases d3 with
                                              | succ _ => simp [validR] at h1
                                              | zero =>
                                                  simp [stepDR] at hs; subst hs
                                                  obtain ⟨rdL, wrL, hupL, hrdL, hwrL, _⟩ := hu_pushL1 1 L
                                                  have hupR' := hu_prepend_dst [(.L01, 0)] hupL
                                                  refine ⟨by simp [sys, validState, h3, validR_cons_R01_pushR1 1 hL], 4,
                                                    jblu_dr_no_peel (by decide)
                                                      (by simpa [stackRecordBitLen, recLenR_O, recLenR_Z] using
                                                        hu_pop_prefix specR [(.O, 0), (.Z, 0), (.O, 0), (.Z, 0)] rest3)
                                                      (by decide)
                                                      (by simpa [stackRecordBitLen, recLenL_L01] using hupR')
                                                      (by decide) (by omega) (by omega), ?_⟩
                                                  simp only [evalListCounterCfg, encR_O, encR_Z, encL_L01, encL_pushL1,
                                                    Nat.zero_add, list_pow_one, show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                                                  exact step_mDR_1010 (encCounterHalf specR rest3) (encCounterHalf specL L)
                                          | R100 =>
                                              cases d3 with
                                              | zero =>
                                                  simp [stepDR] at hs; subst hs
                                                  obtain ⟨rdL, wrL, hupL, hrdL, hwrL, hlenL⟩ := hu_pushL1 2 L
                                                  have hupR : ∃ rdR wrR,
                                                      HalfUpdS specR ((.O, 0) :: (.Z, 0) :: (.O, 0) :: (.R100, 0) :: rest3)
                                                        (push10 (pushZ 1 rest3)) rdR wrR false 4 ∧
                                                      rdR ≤ 6 ∧ wrR ≤ 4 := by
                                                    cases rest3 with
                                                    | nil =>
                                                        refine ⟨6, 1, Or.inl ⟨[(.O, 0), (.Z, 0), (.O, 0), (.R100, 0)], [(.O, 0)], [],
                                                          rfl, rfl, by simp, by simp [stackRecordBitLen, recLenR_O, recLenR_Z, recLenR_R100],
                                                          by simp [stackRecordBitLen, recLenR_O], rfl⟩, by omega, by omega⟩
                                                    | cons r4 rs4 =>
                                                        rcases r4 with ⟨t4, d4⟩
                                                        cases t4 with
                                                        | Z =>
                                                            refine ⟨6, 4,
                                                              Or.inr ⟨[(.O, 0), (.Z, 0), (.O, 0), (.R100, 0)], [(.R100, 0)],
                                                                .Z, d4, d4 + 1, rs4, rfl, rfl, by decide, by simp,
                                                                by simp [stackRecordBitLen, recLenR_O, recLenR_Z, recLenR_R100, strideR_Z, bodyLenR_Z],
                                                                by simp [stackRecordBitLen, recLenR_R100, strideR_Z, bodyLenR_Z], by simp⟩,
                                                              by omega, by omega⟩
                                                        | R100 =>
                                                            refine ⟨6, 4, Or.inl ⟨[(.O, 0), (.Z, 0), (.O, 0), (.R100, 0)],
                                                              [(.R100, 0), (.Z, 0)], (.R100, d4) :: rs4, rfl, rfl,
                                                              by simp, by simp [stackRecordBitLen, recLenR_O, recLenR_Z, recLenR_R100],
                                                              by simp [stackRecordBitLen, recLenR_R100, recLenR_Z], rfl⟩,
                                                              by omega, by omega⟩
                                                        | O =>
                                                            refine ⟨6, 4, Or.inl ⟨[(.O, 0), (.Z, 0), (.O, 0), (.R100, 0)],
                                                              [(.R100, 0), (.Z, 0)], (.O, d4) :: rs4, rfl, rfl,
                                                              by simp, by simp [stackRecordBitLen, recLenR_O, recLenR_Z, recLenR_R100],
                                                              by simp [stackRecordBitLen, recLenR_R100, recLenR_Z], rfl⟩,
                                                              by omega, by omega⟩
                                                  obtain ⟨rdR, wrR, hRupd, hrdR, hwrR⟩ := hupR
                                                  refine ⟨by simp [sys, validState, validR_push10 (validR_pushZ 1 h3), validL_pushL1 2 hL], 5,
                                                    jblu_dr_no_peel (by decide) hRupd (by decide) hupL (by decide)
                                                      (by omega) (by omega), ?_⟩
                                                  simp only [evalListCounterCfg, encR_O, encR_Z, encR_R100, encR_push10, encR_pushZ,
                                                    encL_pushL1, Nat.zero_add, list_pow_one,
                                                    show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide,
                                                    show ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] by decide, ListBlank.append]
                                                  exact step_mDR_1011 ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest3) (encCounterHalf specL L)
                                              | succ d3' =>
                                                  simp [stepDR] at hs; subst hs
                                                  have hv_sub : validR ((.R100, d3') :: rest3) = true := by
                                                    cases rest3 with
                                                    | nil => simp [validR] at h2
                                                    | cons r4 rs4 => rcases r4 with ⟨t4, d4⟩; cases t4 <;> simp [validR] at h2 ⊢ <;> exact h2
                                                  obtain ⟨rdL, wrL, hupL, hrdL, hwrL, hlenL⟩ := hu_pushL1 2 L
                                                  refine ⟨by simp [sys, validState, validR_push10 (validR_pushZ 1 hv_sub), validL_pushL1 2 hL], 5,
                                                    jblu_dr_peelR_flip (by decide) rfl
                                                      (show HalfUpdS specR ((.O, 0) :: (.Z, 0) :: (.O, 0) :: (.R100, d3' + 1) :: rest3)
                                                        (push10 (pushZ 1 ((.R100, d3') :: rest3))) 6 4
                                                        (decide (d3' < d3' + 1 ∧ 2 ≤ d3' + 1)) 0 from
                                                        Or.inr ⟨[(.O, 0), (.Z, 0), (.O, 0)], [(.R100, 0), (.Z, 0)],
                                                          .R100, d3' + 1, d3', rest3, rfl, rfl, by decide, by simp,
                                                          by simp [stackRecordBitLen, strideR_R100, bodyLenR_R100, recLenR_O, recLenR_Z],
                                                          by simp [stackRecordBitLen, strideR_R100, bodyLenR_R100, recLenR_R100, recLenR_Z], rfl⟩)
                                                      (by decide) hupL (by decide) (by omega) (by omega)
                                                      (by simp [cushionL, cushionR, hlenL, push10, pushZ, pushO,
                                                        stackRecordBitLen, recLenR_O, recLenR_Z, recLenR_R100]; omega), ?_⟩
                                                  simp only [evalListCounterCfg, encR_O, encR_Z, encR_R100, encR_push10, encR_pushZ,
                                                    encL_pushL1, Nat.zero_add, list_pow_one,
                                                    show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide,
                                                    show ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] by decide]
                                                  rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d3' + 1), append_assoc_lb]
                                                  simpa [ListBlank.append] using
                                                    step_mDR_1011 ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d3' + 1)) +> encCounterHalf specR rest3))
                                                      (encCounterHalf specL L)
                                  | succ d2' =>
                                      cases d2' with
                                      | zero =>
                                          simp [stepDR] at hs; subst hs
                                          obtain ⟨rdR, wrR, pR, hupR, hrdR, hwrR, hgrow⟩ := hu_push10 rest2
                                          obtain ⟨rdL, wrL, hupL, hrdL, hwrL, hlenL⟩ := hu_pushL1 2 L
                                          have hupR' := hu_prepend_src [(.O, 0), (.Z, 0), (.O, 1)] hupR
                                          refine ⟨by simp [sys, validState, validR_push10 h2, validL_pushL1 2 hL], 5,
                                            jblu_dr_peelR_flip_cond (by decide) rfl
                                              (by simpa [stackRecordBitLen, recLenR_O, recLenR_Z] using hupR')
                                              (by decide) hupL (by decide) (by omega) (by omega)
                                              (fun hp => by have hg := hgrow hp; simp only [cushionL, cushionR, hlenL, stackRecordBitLen, recLenR_O, recLenR_Z]; omega), ?_⟩
                                          · simp only [evalListCounterCfg, encR_O, encR_Z, encR_push10, encL_pushL1, Nat.zero_add, list_pow_one,
                                              show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide,
                                              show ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] by decide, ListBlank.append]
                                            exact step_mDR_1011 (encCounterHalf specR rest2) (encCounterHalf specL L)
                                      | succ d2'' =>
                                          simp [stepDR] at hs; subst hs
                                          have hv_sub : validR ((.O, d2'') :: rest2) = true := by
                                            cases rest2 with
                                            | nil => rfl
                                            | cons r3 rs3 =>
                                                rcases r3 with ⟨t3, d3⟩
                                                cases t3 with
                                                | O => simp [validR] at h1
                                                | R100 => simpa [validR] using h1
                                                | Z => cases d3 with | zero => simpa [validR] using h1 | succ _ => simp [validR] at h1
                                          obtain ⟨rdL, wrL, hupL, hrdL, hwrL, hlenL⟩ := hu_pushL1 2 L
                                          refine ⟨by simp [sys, validState, validR_push10 hv_sub, validL_pushL1 2 hL], 5,
                                            jblu_dr_peelR_flip (by decide) rfl
                                              (show HalfUpdS specR ((.O, 0) :: (.Z, 0) :: (.O, d2'' + 2) :: rest2)
                                                (push10 ((.O, d2'') :: rest2)) 4 2
                                                (decide (d2'' < d2'' + 2 ∧ 2 ≤ d2'' + 2)) 0 from
                                                Or.inr ⟨[(.O, 0), (.Z, 0)], [(.O, 0), (.Z, 0)], .O, d2'' + 2, d2'', rest2,
                                                  rfl, rfl, by decide, by simp,
                                                  by simp [stackRecordBitLen, strideR_O, bodyLenR_O, recLenR_O, recLenR_Z],
                                                  by simp [stackRecordBitLen, strideR_O, bodyLenR_O, recLenR_O, recLenR_Z], rfl⟩)
                                              (by decide) hupL (by decide) (by omega) (by omega)
                                              (by simp [cushionL, cushionR, hlenL, push10, pushZ, pushO,
                                                stackRecordBitLen, recLenR_O, recLenR_Z]; omega), ?_⟩
                                          simp only [evalListCounterCfg, encR_O, encR_Z, encR_push10, encL_pushL1, Nat.zero_add, list_pow_one,
                                            show ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] by decide]
                                          rw [show ([1] : List (Fin 2)) ^ (d2'' + 2 + 1) = [1, 1] ++ ([1] ^ (d2'' + 1)) by
                                                rw [list_pow_succ_left, list_pow_succ_left]; rfl,
                                              append_assoc_lb]
                                          simpa [ListBlank.append] using
                                            step_mDR_1011 ((([1] : List (Fin 2)) ^ (d2'' + 1)) +> encCounterHalf specR rest2)
                                              (encCounterHalf specL L)


private theorem step_sound_mCR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hL : validL L = true) (hR : validR R = true)
    (hs : sys.stepMacro ⟨.mCR, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      Local_UnifiedJBLU specL specR (isRightMode .mCR) (isRightMode s'.mode)
        (cushionL .mCR) (cushionR .mCR) (cushionL s'.mode) (cushionR s'.mode)
        L s'.L R s'.R k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mCR, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp [sys, stepMacro] at hs; subst hs
      refine ⟨by simp [sys, validState, validR, hL], 1,
        jblu_no_peel (by decide)
          (show HalfUpdS specR [] [(.O, 0)] 0 1 false 1 from
            Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenR_O], rfl⟩)
          (by decide) (hu_self specL L) (by decide) (by omega) (by omega), ?_⟩
      simp only [evalListCounterCfg, encR_nil, encR_O, Nat.zero_add, list_pow_one, ListBlank.append]
      simpa [zero_cons_default_lb] using step_mCR_0 default (encCounterHalf specL L)
  | cons f Rt =>
      have hRt := validR_tail hR
      rcases f with ⟨t, d⟩
      cases t with
      | R100 =>
          simp [sys, stepMacro] at hs; subst hs
          refine ⟨by simp [sys, validState, hRt, validL_pushL101 d hL], 3 * (d + 1),
            jblu_no_peel (by omega)
              (by simpa [stackRecordBitLen, recLenR_R100] using hu_pop_prefix specR [(.R100, d)] Rt)
              (by decide) (hu_pushL101 d L) (by decide) (by omega) (by omega), ?_⟩
          simp only [evalListCounterCfg, encR_R100, encL_pushL101]
          exact step_mCR_R100 d (encCounterHalf specR Rt) (encCounterHalf specL L)
      | Z =>
          cases d with
          | zero =>
              simp [sys, stepMacro] at hs; subst hs
              obtain ⟨rdR, wrR, pR, hupR, hrdR, hwrR, _⟩ := hu_pushO_zero Rt
              have hupR' := hu_prepend_src [(.Z, 0)] hupR
              refine ⟨by simp [sys, validState, validR_pushO 0 hRt, hL], 1,
                jblu_peelR_flip (by decide) rfl
                  (by simpa [stackRecordBitLen, recLenR_Z] using hupR')
                  (by decide) (hu_self specL L) (by decide) (by omega) (by omega) ?_, ?_⟩
              · simp only [cushionL, cushionR, stackRecordBitLen, recLenR_Z]
                cases Rt with
                | nil => simp [validR] at hR
                | cons r1 rs1 =>
                    rcases r1 with ⟨t1, d1⟩
                    cases t1 with
                    | Z => simp [validR] at hR
                    | R100 => simp [pushO, stackRecordBitLen, recLenR_O]
                    | O => simp [pushO, stackRecordBitLen, recLenR_O]; omega
              · simp only [evalListCounterCfg, encR_Z, encR_pushO, Nat.zero_add, list_pow_one, ListBlank.append]
                exact step_mCR_0 (encCounterHalf specR Rt) (encCounterHalf specL L)
          | succ d' =>
              simp [sys, stepMacro] at hs; subst hs
              have hvz : validR ((.Z, d') :: Rt) = true := by
                cases Rt with
                | nil => simp [validR] at hR
                | cons r1 rs1 => rcases r1 with ⟨t1, d1⟩; cases t1 <;> simp [validR] at hR ⊢ <;> exact hR
              refine ⟨by simp [sys, validState, validR_pushO 0 hvz, hL], 1, ?_, ?_⟩
              · cases d' with
                | zero =>
                    exact jblu_peelR_flip (by decide) rfl
                      (show HalfUpdS specR ((.Z, 1) :: Rt) (pushO 0 ((.Z, 0) :: Rt)) 1 1 false 1 from
                        Or.inr ⟨[], [(.O, 0)], .Z, 1, 0, Rt, rfl, rfl, by decide, by simp,
                          by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z],
                          by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z, recLenR_O], rfl⟩)
                      (by decide) (hu_self specL L) (by decide) (by omega) (by omega)
                      (by simp [cushionL, cushionR, pushO, stackRecordBitLen, recLenR_Z, recLenR_O]; omega)
                | succ d'' =>
                    cases d'' with
                    | zero =>
                        obtain ⟨wrR, hupR, hwrR⟩ := hu_pushR100 0 Rt
                        have hupR' := hu_prepend_src [(.Z, 2)] hupR
                        exact jblu_no_peel (by decide)
                          (by simpa [pushO, stackRecordBitLen, recLenR_Z] using hupR')
                          (by decide) (hu_self specL L) (by decide) (by omega) (by omega)
                    | succ d2 =>
                        exact jblu_peelR_flip (by decide) rfl
                          (show HalfUpdS specR ((.Z, d2 + 3) :: Rt) (pushO 0 ((.Z, d2 + 2) :: Rt)) 3 3
                            (decide (d2 < d2 + 3 ∧ 2 ≤ d2 + 3)) 1 from
                            Or.inr ⟨[], [(.R100, 0)], .Z, d2 + 3, d2, Rt, rfl, rfl, by decide, by simp,
                              by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z],
                              by simp [stackRecordBitLen, strideR_Z, bodyLenR_Z, recLenR_R100], rfl⟩)
                          (by decide) (hu_self specL L) (by decide) (by omega) (by omega)
                          (by simp [cushionL, cushionR, pushO, stackRecordBitLen, recLenR_Z, recLenR_R100]; omega)
              · simp only [evalListCounterCfg, encR_Z, encR_pushO, Nat.zero_add, list_pow_one]
                rw [list_pow_succ_left ([0] : List (Fin 2)) (d' + 1), append_assoc_lb]
                simpa [ListBlank.append] using
                  step_mCR_0 ((([0] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR Rt) (encCounterHalf specL L)
      | O =>
          cases d with
          | zero =>
              simp [sys, stepMacro] at hs; subst hs
              refine ⟨by simp [sys, validState, hRt, hL], 1,
                jblu_no_peel (by decide)
                  (by simpa [stackRecordBitLen, recLenR_O] using hu_pop_prefix specR [(.O, 0)] Rt)
                  (by decide) (hu_self specL L) (by decide) (by omega) (by omega), ?_⟩
              simp only [evalListCounterCfg, encR_O, Nat.zero_add, list_pow_one, ListBlank.append]
              exact step_mCR_1 (encCounterHalf specR Rt) (encCounterHalf specL L)
          | succ d' =>
              cases d' with
              | succ _ => simp [sys, stepMacro] at hs
              | zero =>
                  have hsub : validR ((.O, 0) :: Rt) = true := by
                    cases Rt with
                    | nil => rfl
                    | cons r1 rs1 =>
                        rcases r1 with ⟨t1, d1⟩
                        cases t1 with
                        | O => simp [validR] at hR
                        | R100 => simpa [validR] using hR
                        | Z => cases d1 with | zero => simpa [validR] using hR | succ _ => simp [validR] at hR
                  have hs_dr : stepDR ((.O, 0) :: Rt) L = some s' := by simpa [sys, stepMacro] using hs
                  obtain ⟨hv', k_dr, hjblu, hms⟩ := step_sound_mDR ((.O, 0) :: Rt) L s' hsub hL hs_dr
                  refine ⟨hv', k_dr + 1, ?_, ?_⟩
                  · rcases hjblu with ⟨hk1, rdL, wrL, rdR, wrR, pR, hUL, hUR, hrd, hwr, hcondR⟩
                    have hUR' : ∃ rdR' wrR', Local_HalfUpdate specR ((.O, 1) :: Rt) s'.R rdR' wrR' pR ∧ rdR' ≤ rdR + 1 ∧ wrR' ≤ wrR := by
                      rcases hUR with ⟨u, v, rest, hu1, hv1, hlen, hrd_eq, hwr_eq, hp_eq⟩ |
                                      ⟨u, v, t, d, d', rest, hu1, hv1, hst, hlen, hrd_eq, hwr_eq, hp_eq⟩
                      · cases u with
                        | nil =>
                            simp only [List.nil_append] at hu1; subst hu1
                            refine ⟨1, wrR, Or.inr ⟨[], v, .O, 1, 0, Rt, rfl, hv1, by decide, by simp at hlen ⊢; exact hlen,
                              by simp [stackRecordBitLen, strideR_O, bodyLenR_O],
                              by simp [stackRecordBitLen, strideR_O, bodyLenR_O] at hwr_eq ⊢; omega,
                              by subst hp_eq; decide⟩, by omega, by omega⟩
                        | cons u0 us =>
                            injection hu1 with hu0 hrest; subst hu0
                            refine ⟨rdR + 1, wrR, Or.inl ⟨(.O, 1) :: us, v, rest, by simp [hrest], hv1, by simp at hlen ⊢; omega,
                              by simp [stackRecordBitLen, recLenR_O] at hrd_eq ⊢; omega, hwr_eq, hp_eq⟩, by omega, by omega⟩
                      · cases u with
                        | nil =>
                            injection hu1 with htok hrest; injection htok with ht hd; subst ht; subst hd; subst hrest
                            refine ⟨(1 - d') * specR.stride .O * (specR.body .O).length,
                                stackRecordBitLen specR v + (d' - 1) * specR.stride .O * (specR.body .O).length,
                              Or.inr ⟨[], v, .O, 1, d', Rt, rfl, hv1, by decide, hlen,
                                by simp [stackRecordBitLen, strideR_O, bodyLenR_O], by simp [stackRecordBitLen, strideR_O, bodyLenR_O],
                                by rw [hp_eq]; simp⟩,
                              by simp [stackRecordBitLen, strideR_O, bodyLenR_O] at hrd_eq ⊢; omega,
                              by simp [stackRecordBitLen, strideR_O, bodyLenR_O] at hwr_eq ⊢; omega⟩
                        | cons u0 us =>
                            injection hu1 with hu0 hrest; subst hu0
                            refine ⟨rdR + 1, wrR, Or.inr ⟨(.O, 1) :: us, v, t, d, d', rest, by simp [hrest], hv1, hst,
                              by simp at hlen ⊢; omega,
                              by simp [stackRecordBitLen, strideR_R100, strideR_Z, strideR_O, bodyLenR_R100, bodyLenR_Z, bodyLenR_O, recLenR_O] at hrd_eq ⊢; omega,
                              hwr_eq, hp_eq⟩, by omega, by omega⟩
                    obtain ⟨rdR', wrR', hUR_lift, hrdR', hwrR'⟩ := hUR'
                    have htotR : stackRecordBitLen specR ((.O, 0 + 1) :: Rt) =
                        stackRecordBitLen specR ((.O, 0) :: Rt) + 1 := by
                      simp [stackRecordBitLen, recLenR_O]; omega
                    refine ⟨by omega, rdL, wrL, rdR', wrR', false, pR, hUL, hUR_lift,
                      by omega, by omega, by simp, fun h => Bool.noConfusion h, ?_⟩
                    intro hp
                    rcases hcondR hp with ⟨hfl1, hfl2, htot⟩
                    exact Or.inr ⟨rfl, hfl2,
                      by simp only [cushionL, cushionR] at htot ⊢; omega⟩
                  · rw [show k_dr + 1 = 1 + k_dr by omega]
                    have h1 : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.O, 1) :: Rt⟩) 1 =
                        some (evalListCounterCfg ⟨.mDR, L, (.O, 0) :: Rt⟩) := by
                      simp only [evalListCounterCfg, encR_O,
                        show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, Nat.zero_add, list_pow_one, ListBlank.append]
                      exact step_mCR_1 ((1 : Fin 2) >> encCounterHalf specR Rt) (encCounterHalf specL L)
                    exact ms_add h1 hms

private theorem guarded_list_counter_step_sound_aux
    (s s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hs : sys.stepMacro s = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      Local_UnifiedJBLU specL specR (isRightMode s.mode) (isRightMode s'.mode)
        (cushionL s.mode) (cushionR s.mode) (cushionL s'.mode) (cushionR s'.mode)
        s.L s'.L s.R s'.R k_step ∧
      multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  cases m with
  | mAL => exact step_sound_mAL L R s' hv.1 hv.2 hs
  | mCR => exact step_sound_mCR L R s' hv.1 hv.2 hs
  | mDR =>
      obtain ⟨hv', k_step, hj, hms⟩ := step_sound_mDR R L s' hv.2 hv.1 hs
      exact ⟨hv', k_step, jblu_of_dr hj, hms⟩

/-- Bounded halting branch fidelity (`GLC-1`: `k_halt ∈ {1, 2} ≤ 64`). -/
private theorem step_halt_mDR (R : List (TokR × ℕ)) (L : List (TokL × ℕ))
    (hR : validR R = true) (hnone : stepDR R L = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 1 ∧
      multiStep target_tm (evalListCounterCfg ⟨.mDR, L, R⟩) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  cases R with
  | nil => simp [stepDR] at hnone
  | cons f0 rest0 =>
      have h0 := validR_tail hR
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | R100 => cases d0 <;> simp [stepDR] at hnone
      | Z =>
          cases d0 with
          | zero =>
              cases rest0 with
              | nil => simp [validR] at hR
              | cons f1 rest1 =>
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | Z => simp [validR] at hR
                  | R100 => simp [stepDR] at hnone
                  | O =>
                      cases d1 with
                      | zero =>
                          cases rest1 with
                          | nil => simp [stepDR] at hnone
                          | cons f2 rest2 =>
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | O => simp [validR] at h0
                              | Z => cases d2 <;> simp [validR, stepDR] at h0 hnone
                              | R100 => cases d2 <;> simp [stepDR] at hnone
                      | succ d1' => cases d1' <;> simp [stepDR] at hnone
          | succ d0' =>
              cases d0' with
              | zero => simp [stepDR] at hnone
              | succ d0'' => cases d0'' <;> simp [stepDR] at hnone
      | O =>
          cases d0 with
          | succ d0' =>
              obtain ⟨cfg_h, hms, hhalt⟩ := step_mDR_11_halt
                ((([1] : List (Fin 2)) ^ d0') +> encCounterHalf specR rest0) (encCounterHalf specL L)
              refine ⟨1, cfg_h, le_refl 1, ?_, hhalt⟩
              simp only [evalListCounterCfg, encR_O]
              rw [show ([1] : List (Fin 2)) ^ (d0' + 1 + 1) = [1, 1] ++ ([1] ^ d0') by
                rw [list_pow_succ_left, list_pow_succ_left]; rfl, append_assoc_lb]
              simpa [ListBlank.append] using hms
          | zero =>
              cases rest0 with
              | nil => simp [stepDR] at hnone
              | cons f1 rest1 =>
                  have h1 := validR_tail h0
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | O => simp [validR] at hR
                  | R100 =>
                      obtain ⟨cfg_h, hms, hhalt⟩ := step_mDR_11_halt
                        ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ d1) +> encCounterHalf specR rest1))
                        (encCounterHalf specL L)
                      refine ⟨1, cfg_h, le_refl 1, ?_, hhalt⟩
                      simp only [evalListCounterCfg, encR_O, encR_R100, Nat.zero_add, list_pow_one]
                      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) d1, append_assoc_lb]
                      simpa [ListBlank.append] using hms
                  | Z =>
                      cases d1 with
                      | succ _ => simp [validR] at hR
                      | zero =>
                          cases rest1 with
                          | nil => simp [validR] at h0
                          | cons f2 rest2 =>
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | Z => simp [validR] at h0
                              | R100 => cases d2 <;> simp [stepDR] at hnone
                              | O =>
                                  cases d2 with
                                  | zero =>
                                      cases rest2 with
                                      | nil => simp [stepDR] at hnone
                                      | cons f3 rest3 =>
                                          rcases f3 with ⟨t3, d3⟩
                                          cases t3 with
                                          | O => simp [validR] at h1
                                          | Z => cases d3 <;> simp [validR, stepDR] at h1 hnone
                                          | R100 => cases d3 <;> simp [stepDR] at hnone
                                  | succ d2' => cases d2' <;> simp [stepDR] at hnone


theorem guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hnone : sys.stepMacro s = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  cases m with
  | mAL =>
      cases L with
      | nil => simp [sys, stepMacro] at hnone
      | cons f Lt =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 | L01 | L101 => simp [sys, stepMacro] at hnone
          | L001 => cases d <;> simp [sys, stepMacro] at hnone
  | mDR =>
      obtain ⟨k_h, cfg_h, hk, hms, hh⟩ := step_halt_mDR R L hv.2 hnone
      exact ⟨k_h, cfg_h, by omega, hms, hh⟩
  | mCR =>
      cases R with
      | nil => simp [sys, stepMacro] at hnone
      | cons f Rt =>
          rcases f with ⟨t, d⟩
          cases t with
          | R100 => simp [sys, stepMacro] at hnone
          | Z => cases d <;> simp [sys, stepMacro] at hnone
          | O =>
              cases d with
              | zero => simp [sys, stepMacro] at hnone
              | succ d' =>
                  cases d' with
                  | zero =>
                      have hsub : validR ((.O, 0) :: Rt) = true := by
                        cases Rt with
                        | nil => rfl
                        | cons r1 rs1 =>
                            rcases r1 with ⟨t1, d1⟩
                            cases t1 with
                            | O => simp [validR] at hv
                            | R100 => simpa [validR] using hv.2
                            | Z => cases d1 with | zero => simpa [validR] using hv.2 | succ _ => simp [validR] at hv
                      have hn : stepDR ((.O, 0) :: Rt) L = none := by simpa [sys, stepMacro] using hnone
                      obtain ⟨k_h, cfg_h, hk, hms, hh⟩ := step_halt_mDR ((.O, 0) :: Rt) L hsub hn
                      refine ⟨1 + k_h, cfg_h, by omega, ?_, hh⟩
                      have h1 : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.O, 1) :: Rt⟩) 1 =
                          some (evalListCounterCfg ⟨.mDR, L, (.O, 0) :: Rt⟩) := by
                        simp only [evalListCounterCfg, encR_O,
                          show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, Nat.zero_add, list_pow_one, ListBlank.append]
                        exact step_mCR_1 ((1 : Fin 2) >> encCounterHalf specR Rt) (encCounterHalf specL L)
                      exact ms_add h1 hms
                  | succ d'' =>
                      obtain ⟨cfg_h, hms, hh⟩ := step_mDR_11_halt
                        ((([1] : List (Fin 2)) ^ d'') +> encCounterHalf specR Rt) (encCounterHalf specL L)
                      refine ⟨2, cfg_h, by decide, ?_, hh⟩
                      have h1 : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.O, d'' + 2) :: Rt⟩) 1 =
                          some (((1 : Fin 2) >> encCounterHalf specL L) {{3}}>
                            ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d'') +> encCounterHalf specR Rt))) := by
                        simp only [evalListCounterCfg, encR_O]
                        rw [show ([1] : List (Fin 2)) ^ (d'' + 2 + 1) = [1, 1, 1] ++ ([1] ^ d'') by
                              rw [list_pow_succ_left, list_pow_succ_left, list_pow_succ_left]; rfl,
                            append_assoc_lb]
                        simpa [ListBlank.append] using
                          step_mCR_1 ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d'') +> encCounterHalf specR Rt))
                            (encCounterHalf specL L)
                      exact ms_add h1 hms

-- ============================================================================
-- Section 8: Blank-Tape Entry (`t = 1`), Modes Visited (≤ 3), Orbit Checkpoints (≤ 2048),
--            Unbounded Depth & Parametric `∀ n` Sweep
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨1, by decide, ?_⟩
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
      ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
  rw [h_init]
  simp only [sys, startState, evalListCounterCfg, encL_L1, encL_nil, encR_nil,
    Nat.zero_add, list_pow_one, ListBlank.append, ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem iter_add {State : Type*} (f : State → Option State) (a b : ℕ) (s s1 s2 : State)
    (h1 : iterGuardedMacro f a s = some s1) (h2 : iterGuardedMacro f b s1 = some s2) :
    iterGuardedMacro f (a + b) s = some s2 := by
  induction a generalizing s with
  | zero => cases h1; simpa using h2
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [iterGuardedMacro] at h1 ⊢
      cases hf : f s with
      | none => rw [hf] at h1; cases h1
      | some sm => rw [hf] at h1; exact ih sm h1

private def st_1 : GLCState ListCounterMode TokL TokR :=
  ⟨.mAL, [(.L1, 0)], [(.O, 0)]⟩
private def st_3 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDR, [(.L1, 0)], [(.Z, 0), (.O, 0)]⟩
private def st_100 : GLCState ListCounterMode TokL TokR :=
  ⟨.mAL, [(.L1, 1), (.L101, 1), (.L1, 1), (.L001, 0), (.L101, 1), (.L1, 1), (.L001, 0), (.L1, 0)], [(.R100, 1), (.Z, 0), (.R100, 0), (.O, 0)]⟩
private def st_131 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDR, [(.L001, 3), (.L101, 2), (.L01, 0), (.L1, 4)], [(.R100, 1), (.Z, 0), (.R100, 0), (.O, 0)]⟩
private def st_164 : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L101, 0), (.L1, 1), (.L101, 2), (.L01, 0), (.L1, 4)], [(.R100, 3), (.Z, 0), (.O, 0), (.Z, 0), (.R100, 1), (.O, 0)]⟩
private def st_200 : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L1, 5), (.L001, 0), (.L01, 0), (.L1, 1), (.L101, 3), (.L1, 3), (.L001, 2), (.L101, 1), (.L1, 1), (.L001, 0), (.L1, 0)], [(.O, 0)]⟩
private def st_300 : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L101, 0), (.L1, 1), (.L001, 2), (.L101, 1), (.L1, 1), (.L001, 1), (.L101, 2), (.L01, 0), (.L1, 4)], [(.R100, 0), (.O, 0), (.Z, 0), (.O, 0), (.R100, 0), (.Z, 0), (.R100, 0), (.O, 0)]⟩
private def st_400 : GLCState ListCounterMode TokL TokR :=
  ⟨.mAL, [(.L1, 3), (.L101, 7), (.L1, 1), (.L101, 3), (.L1, 1), (.L101, 2), (.L01, 0), (.L1, 4)], [(.R100, 2), (.O, 0)]⟩
private def st_500 : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L101, 6), (.L1, 1), (.L001, 1), (.L101, 1), (.L1, 1), (.L001, 1), (.L101, 1), (.L1, 1), (.L001, 0), (.L101, 1), (.L1, 1), (.L001, 0), (.L1, 0)], [(.Z, 0), (.R100, 4), (.O, 0)]⟩
private def st_600 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDR, [(.L1, 1), (.L001, 0), (.L101, 3), (.L1, 1), (.L101, 1), (.L1, 1), (.L001, 0), (.L101, 1), (.L1, 1), (.L001, 0), (.L1, 0)], [(.Z, 1), (.R100, 9), (.Z, 0), (.R100, 6), (.O, 0)]⟩
private def st_700 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDR, [(.L1, 1), (.L001, 7), (.L101, 1), (.L1, 1), (.L001, 1), (.L101, 1), (.L1, 1), (.L001, 1), (.L101, 2), (.L01, 0), (.L1, 4)], [(.Z, 1), (.R100, 2), (.O, 0), (.R100, 8), (.O, 0)]⟩
private def st_762 : GLCState ListCounterMode TokL TokR :=
  ⟨.mCR, [(.L101, 12), (.L1, 1), (.L001, 0), (.L101, 1), (.L1, 1), (.L001, 1), (.L101, 1), (.L1, 1), (.L001, 1), (.L101, 2), (.L01, 0), (.L1, 4)], [(.Z, 3), (.R100, 8), (.O, 0)]⟩

private theorem ck_1 : iterGuardedMacro stepMacro 1 startState = some st_1 := by decide +kernel
private theorem ck_3 : iterGuardedMacro stepMacro 2 st_1 = some st_3 := by decide +kernel
private theorem ck_100 : iterGuardedMacro stepMacro 97 st_3 = some st_100 := by decide +kernel
private theorem ck_131 : iterGuardedMacro stepMacro 31 st_100 = some st_131 := by decide +kernel
private theorem ck_164 : iterGuardedMacro stepMacro 33 st_131 = some st_164 := by decide +kernel
private theorem ck_200 : iterGuardedMacro stepMacro 36 st_164 = some st_200 := by decide +kernel
private theorem ck_300 : iterGuardedMacro stepMacro 100 st_200 = some st_300 := by decide +kernel
private theorem ck_400 : iterGuardedMacro stepMacro 100 st_300 = some st_400 := by decide +kernel
private theorem ck_500 : iterGuardedMacro stepMacro 100 st_400 = some st_500 := by decide +kernel
private theorem ck_600 : iterGuardedMacro stepMacro 100 st_500 = some st_600 := by decide +kernel
private theorem ck_700 : iterGuardedMacro stepMacro 100 st_600 = some st_700 := by decide +kernel
private theorem ck_762 : iterGuardedMacro stepMacro 62 st_700 = some st_762 := by decide +kernel

private theorem iter_3 : iterGuardedMacro stepMacro 3 startState = some st_3 :=
  iter_add stepMacro 1 2 startState st_1 st_3 ck_1 ck_3

private theorem iter_100 : iterGuardedMacro stepMacro 100 startState = some st_100 :=
  iter_add stepMacro 3 97 startState st_3 st_100 iter_3 ck_100

private theorem iter_131 : iterGuardedMacro stepMacro 131 startState = some st_131 :=
  iter_add stepMacro 100 31 startState st_100 st_131 iter_100 ck_131

private theorem iter_164 : iterGuardedMacro stepMacro 164 startState = some st_164 :=
  iter_add stepMacro 131 33 startState st_131 st_164 iter_131 ck_164

private theorem iter_762 : iterGuardedMacro stepMacro 762 startState = some st_762 := by
  have h200 := iter_add stepMacro 164 36 startState st_164 st_200 iter_164 ck_200
  have h300 := iter_add stepMacro 200 100 startState st_200 st_300 h200 ck_300
  have h400 := iter_add stepMacro 300 100 startState st_300 st_400 h300 ck_400
  have h500 := iter_add stepMacro 400 100 startState st_400 st_500 h400 ck_500
  have h600 := iter_add stepMacro 500 100 startState st_500 st_600 h500 ck_600
  have h700 := iter_add stepMacro 600 100 startState st_600 st_700 h600 ck_700
  exact iter_add stepMacro 700 62 startState st_700 st_762 h700 ck_762

/-- Every mode of `ListCounterMode` is visited on the blank-tape orbit within `3 ≤ 2048` steps! -/
theorem modes_visited_witness :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mCR => exact ⟨0, startState, by decide, rfl, rfl⟩
  | mAL => exact ⟨1, st_1, by decide, ck_1, rfl⟩
  | mDR => exact ⟨3, st_3, by decide, iter_3, rfl⟩

theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r :=
  ⟨131, st_131, by decide, iter_131, by decide, (.L001, 3), by decide, by decide⟩

theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) :=
  ⟨762, st_762, by decide, iter_762, by decide, Or.inl ⟨(.L101, 12), by decide, by decide, by decide⟩⟩

theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  let L0 : List (TokL × ℕ) := st_164.L
  let Rs : List (TokR × ℕ) := [(.Z, 0), (.O, 0), (.Z, 0), (.R100, 1), (.O, 0)]
  let s' : GLCState ListCounterMode TokL TokR := ⟨.mCR, pushL101 3 L0, Rs⟩
  have hs : sys.stepMacro st_164 = some s' := rfl
  refine ⟨164, st_164, s', 12, by decide, iter_164, hs, by decide, ?_, ?_⟩
  · change multiStep target_tm
      ((encCounterHalf specL L0) {{1}}> (encCounterHalf specR ((.R100, 3) :: Rs))) 12 =
      some ((encCounterHalf specL (pushL101 3 L0)) {{1}}> (encCounterHalf specR Rs))
    rw [encR_R100, encL_pushL101]
    exact step_mCR_R100 3 (encCounterHalf specR Rs) (encCounterHalf specL L0)
  · exact Or.inr ⟨⟨(.R100, 3), Rs, rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, by decide⟩

/-- Alternating valid left stack `L1, L001, L1, L001, ...` of length `D` (satisfies `NoAdjStride0`!). -/
private def altL : Bool → ℕ → List (TokL × ℕ)
  | _, 0 => []
  | false, n + 1 => (.L1, 0) :: altL true n
  | true, n + 1 => (.L001, 0) :: altL false n

private theorem altL_len (b : Bool) (n : ℕ) : (altL b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => cases b <;> simp [altL, ih]

private theorem validL_altL (b : Bool) (n : ℕ) : validL (altL b n) = true := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => cases b <;> rfl
      | succ m =>
          cases b with
          | false => simpa [altL, validL] using ih true
          | true => simpa [altL, validL] using ih false

theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length :=
  ⟨⟨.mAL, altL false D, []⟩, by simp [sys, validState, validR, validL_altL], by simp [altL_len]⟩

private def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mAL, [(.L101, n)], []⟩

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
  refine ⟨by simp [sys, validState, s_fam, validL, validR],
    ⟨.mAL, [], pushR100 n []⟩, 5 * (n + 1), rfl, by omega, ?_, ?_⟩
  · simp only [evalListCounterCfg, s_fam, encL_L101, encL_nil, encR_pushR100, encR_nil]
    exact step_mAL_L101 n default default
  · refine Or.inl ⟨⟨(.L101, n), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenL_L101]; omega

-- ============================================================================
-- Section 9: Remaining Audit Obligations (Modes, Tokens, Specs, Canonical, `NoAdjStride0`, `q_elim`)
-- ============================================================================

theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mAL, .mCR, .mDR], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L101, .L1, .L001, .L01], [.R100, .Z, .O],
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> simp,
    fun t => by cases t <;> simp⟩

theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by intro t; cases t <;> decide
theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by intro t; cases t <;> decide

theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨mergedL_of_validL hv.1, mergedR_of_validR hv.2,
    anchoredL_all s.L, anchoredR_of_validR hv.2⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s _ => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg]

-- ============================================================================
-- Section 10: Full `14:18` `HasGuardedListCounterReduction` Assembly
--   (`IsOrientedListCounterModes`, `MergedCounterSideV2`, `GLCFinalStepDir`, `StrictCounterProgress`)
-- ============================================================================

def modePfxL : ListCounterMode → List (Fin 2)
  | .mAL => []
  | .mCR => []
  | .mDR => [1]

def modePfxR : ListCounterMode → List (Fin 2) := fun _ => []

private theorem effCushionL_eq (m : ListCounterMode) (L : List (TokL × ℕ)) :
    glcEffCushionLen (modePfxL m) L = cushionL m := by
  cases m <;> cases L <;> rfl

private theorem effCushionR_eq (m : ListCounterMode) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxR m) R = cushionR m := by
  cases m <;> rfl

theorem audit_oriented_modes :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      isRightMode modePfxL modePfxR := by
  intro m
  cases m with
  | mAL => exact ⟨by decide, by decide, 2, fun _ _ => rfl⟩
  | mCR => exact ⟨by decide, by decide, 1, fun _ _ => rfl⟩
  | mDR => exact ⟨by decide, by decide, 3, fun _ _ => rfl⟩

private theorem counterHalfUpdate_of_halfUpdate {Tok : Type*} {spec : CounterRecordSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : Local_HalfUpdate spec xs xs' rd wr p) :
    CounterHalfUpdate spec xs xs' rd wr p := by
  rcases h with ⟨u, v, rest, h1, h2, _, h3, h4, h5⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, _, h3, h4, h5⟩
  · exact Or.inl ⟨u, v, rest, h1, h2, h3, h4, h5⟩
  · exact Or.inr ⟨u, v, t, d, d', rest, h1, h2, hst, h3, h4, h5⟩

private theorem counterUnifiedJBLU_of_unifiedJBLU {TokL TokR : Type*}
    {specL : CounterRecordSpec (Fin 2) TokL} {specR : CounterRecordSpec (Fin 2) TokR}
    {ir ir' : Bool} {cL cR cL' cR' k : ℕ} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    (h : Local_UnifiedJBLU specL specR ir ir' cL cR cL' cR' L L' R R' k)
    (hsame : ir = ir' →
      if ir then
        (L' = [] ∨ cL + stackRecordBitLen specL L ≤ cL' + stackRecordBitLen specL L') ∧
        cR' + stackRecordBitLen specR R' ≤ cR + stackRecordBitLen specR R
      else
        (R' = [] ∨ cR + stackRecordBitLen specR R ≤ cR' + stackRecordBitLen specR R') ∧
        cL' + stackRecordBitLen specL L' ≤ cL + stackRecordBitLen specL L) :
    CounterUnifiedJBLU specL specR ir ir' cL cR cL' cR' L L' R R' k := by
  rcases h with ⟨hk, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, hnb, h1, h2⟩
  refine ⟨hk, rdL, wrL, rdR, wrR, pL, pR,
    counterHalfUpdate_of_halfUpdate hL, counterHalfUpdate_of_halfUpdate hR,
    hrd, hwr, fun ⟨⟨hpL, _⟩, ⟨hpR, _⟩⟩ => hnb ⟨hpL, hpR⟩, ?_, h1, h2⟩
  intro hir
  have hm := hsame hir
  cases ir with
  | true =>
      simp only [ite_true] at hm ⊢
      refine ⟨hm.1, ?_⟩
      cases hpR : pR with
      | false => rfl
      | true =>
          rcases h2 hpR with hgrow | ⟨_, hf, _⟩
          · omega
          · rw [← hir] at hf; cases hf
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      refine ⟨hm.1, ?_⟩
      cases hpL : pL with
      | false => rfl
      | true =>
          rcases h1 hpL with hgrow | ⟨_, ht, _⟩
          · omega
          · rw [← hir] at ht; cases ht

private theorem stackLen_pushZ_le (k : ℕ) (R : List (TokR × ℕ)) :
    pushZ k R = [] ∨ stackRecordBitLen specR R ≤ stackRecordBitLen specR (pushZ k R) := by
  cases R with
  | nil => exact Or.inl rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (right; simp [pushZ, stackRecordBitLen, recLenR_Z] <;> omega)

private theorem stackLen_pushR100_le (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR R ≤ stackRecordBitLen specR (pushR100 k R) := by
  cases R with
  | nil => cases k <;> simp [pushR100, stackRecordBitLen]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushR100, stackRecordBitLen, recLenR_R100] <;> omega)

private theorem stackLen_push10_le (R : List (TokR × ℕ)) :
    stackRecordBitLen specR R ≤ stackRecordBitLen specR (push10 R) := by
  cases R with
  | nil => simp [push10, pushZ, pushO, stackRecordBitLen]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R100 | O => simp [push10, pushZ, pushO, stackRecordBitLen, recLenR_O, recLenR_Z]; omega
      | Z =>
          cases d with
          | zero =>
              have := stackLen_pushR100_le 0 rest
              cases rest with
              | nil => simp [push10, pushZ, pushO, pushR100, stackRecordBitLen, recLenR_O, recLenR_Z]
              | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> (simp [push10, pushZ, pushO, pushR100, stackRecordBitLen, recLenR_R100, recLenR_Z] <;> omega)
          | succ d' => simp [push10, pushZ, pushO, stackRecordBitLen, recLenR_R100, recLenR_Z]; omega

private theorem stackLen_pushZ_upper (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushZ k R) ≤ stackRecordBitLen specR R + (k + 1) := by
  cases R with
  | nil => simp [pushZ, stackRecordBitLen]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushZ, stackRecordBitLen, recLenR_Z]; omega)

private theorem stackLen_pushL001_eq (k : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL001 k L) = stackRecordBitLen specL L + 3 * (k + 1) := by
  cases L with
  | nil => simp [pushL001, stackRecordBitLen, recLenL_L001]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushL001, stackRecordBitLen, recLenL_L001]; omega)

private theorem stackLen_pushL1_eq (k : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL1 k L) = stackRecordBitLen specL L + (k + 1) :=
  (hu_pushL1 k L).choose_spec.choose_spec.2.2.2

private theorem same_orient_stepDR {R : List (TokR × ℕ)} {L : List (TokL × ℕ)}
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepDR R L = some s') (ht : isRightMode s'.mode = true) :
    1 + stackRecordBitLen specL L ≤ cushionL s'.mode + stackRecordBitLen specL s'.L ∧
    stackRecordBitLen specR s'.R ≤ stackRecordBitLen specR R := by
  cases R with
  | nil =>
      simp [stepDR] at hs; subst hs
      simp [cushionL, stackLen_pushL101]; omega
  | cons f0 rest0 =>
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | R100 =>
          cases d0 with
          | zero =>
              simp [stepDR] at hs; subst hs
              simp [cushionL, stackLen_pushL1_eq, stackRecordBitLen, recLenR_R100]; omega
          | succ d0' =>
              simp [stepDR] at hs; subst hs
              simp [cushionL, stackLen_pushL101, stackLen_pushL1_eq, stackRecordBitLen, recLenR_R100]; omega
      | Z =>
          cases d0 with
          | zero =>
              cases rest0 with
              | nil => simp [stepDR] at hs
              | cons f1 rest1 =>
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | R100 =>
                      simp [stepDR] at hs; subst hs
                      have hzu := stackLen_pushZ_upper 0 rest1
                      simp [cushionL, stackLen_pushL001_eq, stackRecordBitLen, recLenR_Z, recLenR_R100] at hzu ⊢; omega
                  | Z => simp [stepDR] at hs
                  | O =>
                      cases d1 with
                      | zero =>
                          cases rest1 with
                          | nil =>
                              simp [stepDR] at hs; subst hs
                              simp [cushionL, stackLen_pushL001_eq, stackRecordBitLen]
                          | cons f2 rest2 =>
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | Z =>
                                  cases d2 with
                                  | zero =>
                                      simp [stepDR] at hs; subst hs
                                      simp [cushionL, stackLen_pushL001_eq, stackRecordBitLen, recLenR_Z, recLenR_O]; omega
                                  | succ _ => simp [stepDR] at hs
                              | O => simp [stepDR] at hs
                              | R100 =>
                                  cases d2 <;> (simp [stepDR] at hs; subst hs; simp [isRightMode] at ht)
                      | succ d1' =>
                          cases d1' <;> (simp [stepDR] at hs; subst hs; simp [isRightMode] at ht)
          | succ d0' =>
              cases d0' with
              | zero =>
                  simp [stepDR] at hs; subst hs
                  simp [cushionL, stackLen_pushL101, stackRecordBitLen, recLenR_Z]; omega
              | succ d0'' =>
                  cases d0'' <;> (simp [stepDR] at hs; subst hs; simp [isRightMode] at ht)
      | O =>
          cases d0 with
          | succ _ => simp [stepDR] at hs
          | zero =>
              cases rest0 with
              | nil =>
                  simp [stepDR] at hs; subst hs
                  simp [cushionL, stackLen_pushL1_eq, stackRecordBitLen]; omega
              | cons f1 rest1 =>
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | R100 | O => simp [stepDR] at hs
                  | Z =>
                      cases d1 with
                      | succ _ => simp [stepDR] at hs
                      | zero =>
                          cases rest1 with
                          | nil => simp [stepDR] at hs
                          | cons f2 rest2 =>
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | Z => simp [stepDR] at hs
                              | R100 =>
                                  cases d2 with
                                  | zero =>
                                      simp [stepDR] at hs; subst hs
                                      have hzu := stackLen_pushZ_upper 0 rest2
                                      simp [cushionL, stackRecordBitLen, recLenL_L01, stackLen_pushL1_eq, recLenR_O, recLenR_Z, recLenR_R100] at hzu ⊢; omega
                                  | succ d2' =>
                                      simp [stepDR] at hs; subst hs
                                      have hzu := stackLen_pushZ_upper 0 rest2
                                      simp [cushionL, stackLen_pushL001_eq, stackRecordBitLen, recLenL_L01, stackLen_pushL1_eq, recLenR_O, recLenR_Z, recLenR_R100] at hzu ⊢; omega
                              | O =>
                                  cases d2 with
                                  | zero =>
                                      cases rest2 with
                                      | nil =>
                                          simp [stepDR] at hs; subst hs
                                          simp [cushionL, stackRecordBitLen, recLenL_L01, stackLen_pushL1_eq]; omega
                                      | cons f3 rest3 =>
                                          rcases f3 with ⟨t3, d3⟩
                                          cases t3 with
                                          | Z =>
                                              cases d3 with
                                              | zero =>
                                                  simp [stepDR] at hs; subst hs
                                                  simp [cushionL, stackRecordBitLen, recLenL_L01, stackLen_pushL1_eq, recLenR_O, recLenR_Z]; omega
                                              | succ _ => simp [stepDR] at hs
                                          | O => simp [stepDR] at hs
                                          | R100 =>
                                              cases d3 <;> (simp [stepDR] at hs; subst hs; simp [isRightMode] at ht)
                                  | succ d2' =>
                                      cases d2' <;> (simp [stepDR] at hs; subst hs; simp [isRightMode] at ht)

private theorem same_orient_stepMacro (s s' : GLCState ListCounterMode TokL TokR)
    (hs : sys.stepMacro s = some s') (hir : isRightMode s.mode = isRightMode s'.mode) :
    if isRightMode s.mode then
      (s'.L = [] ∨ cushionL s.mode + stackRecordBitLen specL s.L ≤ cushionL s'.mode + stackRecordBitLen specL s'.L) ∧
      cushionR s'.mode + stackRecordBitLen specR s'.R ≤ cushionR s.mode + stackRecordBitLen specR s.R
    else
      (s'.R = [] ∨ cushionR s.mode + stackRecordBitLen specR s.R ≤ cushionR s'.mode + stackRecordBitLen specR s'.R) ∧
      cushionL s'.mode + stackRecordBitLen specL s'.L ≤ cushionL s.mode + stackRecordBitLen specL s.L := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAL =>
      dsimp only [isRightMode] at hir ⊢
      have hm' : s'.mode = .mAL := by cases hm : s'.mode <;> rw [hm] at hir <;> simp [isRightMode] at hir ⊢
      cases L with
      | nil => simp [sys, stepMacro] at hs; subst hs; simp at hm'
      | cons f Lt =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp [sys, stepMacro] at hs; subst hs
              refine ⟨?_, by simp [cushionL, stackRecordBitLen, recLenL_L1]⟩
              rcases stackLen_pushZ_le d R with hnil | hle
              · exact Or.inl hnil
              · exact Or.inr (by simp [cushionR]; exact hle)
          | L01 =>
              simp [sys, stepMacro] at hs; subst hs
              exact ⟨Or.inr (by simp [cushionR]; exact stackLen_push10_le R),
                by simp [cushionL, stackRecordBitLen, recLenL_L01]⟩
          | L101 =>
              simp [sys, stepMacro] at hs; subst hs
              exact ⟨Or.inr (by simp [cushionR]; exact stackLen_pushR100_le d R),
                by simp [cushionL, stackRecordBitLen, recLenL_L101]⟩
          | L001 => cases d <;> (simp [sys, stepMacro] at hs; subst hs; simp at hm')
  | mDR =>
      dsimp only [isRightMode] at hir ⊢
      have hdr := same_orient_stepDR hs hir.symm
      exact ⟨Or.inr (by change 1 + stackRecordBitLen specL L ≤ cushionL s'.mode + stackRecordBitLen specL s'.L; exact hdr.1), by change 0 + stackRecordBitLen specR s'.R ≤ 0 + stackRecordBitLen specR R; simp only [Nat.zero_add]; exact hdr.2⟩
  | mCR =>
      dsimp only [isRightMode] at hir ⊢
      cases R with
      | nil => simp [sys, stepMacro] at hs; subst hs; simp [isRightMode] at hir
      | cons f Rt =>
          rcases f with ⟨t, d⟩
          cases t with
          | R100 =>
              simp [sys, stepMacro] at hs; subst hs
              exact ⟨Or.inr (by simp [cushionL, stackLen_pushL101]),
                by simp [cushionR, stackRecordBitLen, recLenR_R100]⟩
          | Z => cases d <;> (simp [sys, stepMacro] at hs; subst hs; simp [isRightMode] at hir)
          | O =>
              cases d with
              | zero =>
                  simp [sys, stepMacro] at hs; subst hs
                  exact ⟨Or.inr (by simp [cushionL]),
                    by simp [cushionR, stackRecordBitLen, recLenR_O]⟩
              | succ d' =>
                  cases d' with
                  | succ _ => simp [sys, stepMacro] at hs
                  | zero =>
                      have hs_dr : stepDR ((.O, 0) :: Rt) L = some s' := by simpa [sys, stepMacro] using hs
                      have hdr := same_orient_stepDR hs_dr hir.symm
                      refine ⟨Or.inr (by change 0 + stackRecordBitLen specL L ≤ cushionL s'.mode + stackRecordBitLen specL s'.L; have := hdr.1; omega), ?_⟩
                      simp only [cushionR, stackRecordBitLen, recLenR_O] at hdr ⊢; omega

private theorem multiStep_last_step (M : Machine (Fin 2) (Fin 6)) (c c' : Cfg (Fin 2) (Fin 6))
    (k : ℕ) (hk : 1 ≤ k) (h : multiStep M c k = some c') :
    ∃ c_prev, multiStep M c (k - 1) = some c_prev ∧ step M c_prev = some c' := by
  cases k with
  | zero => omega
  | succ k' =>
      simp only [Nat.add_sub_cancel]
      have h' : (multiStep M c k').bind (step M) = some c' := by
        simpa [multiStep, Function.iterate_succ_apply'] using h
      cases hprev : multiStep M c k' with
      | none => rw [hprev] at h'; cases h'
      | some cp => rw [hprev] at h'; exact ⟨cp, rfl, h'⟩

private theorem final_dir_to_C {c c' : Cfg (Fin 2) (Fin 6)}
    (hs : step target_tm c = some c') (hq : c'.q = some 2) :
    glcStepMoveDir target_tm c = some Dir.left := by
  rcases c with ⟨mq, ⟨hd, l, r⟩⟩
  cases mq with
  | none => cases hs
  | some q =>
      match q, hd with
      | 0, 0 | 0, 1 | 1, 1 | 2, 0 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 =>
          simp [step, target_tm] at hs; subst hs; simp at hq
      | 5, 1 => simp [step, target_tm] at hs
      | 1, 0 | 2, 1 =>
          simp [glcStepMoveDir, target_tm]

private theorem final_dir_to_D {c c' : Cfg (Fin 2) (Fin 6)}
    (hs : step target_tm c = some c') (hq : c'.q = some 3) :
    glcStepMoveDir target_tm c = some Dir.right := by
  rcases c with ⟨mq, ⟨hd, l, r⟩⟩
  cases mq with
  | none => cases hs
  | some q =>
      match q, hd with
      | 0, 0 | 0, 1 | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 4, 1 | 5, 0 =>
          simp [step, target_tm] at hs; subst hs; simp at hq
      | 5, 1 => simp [step, target_tm] at hs
      | 1, 1 | 4, 0 =>
          simp [glcStepMoveDir, target_tm]

private theorem mAL_target_ne_mCR {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : sys.stepMacro ⟨.mAL, L, R⟩ = some s') :
    s'.mode = .mAL ∨ s'.mode = .mDR := by
  cases L with
  | nil => simp [sys, stepMacro] at hs; subst hs; exact Or.inr rfl
  | cons f Lt =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => simp [sys, stepMacro] at hs; subst hs; exact Or.inl rfl
      | L01 => simp [sys, stepMacro] at hs; subst hs; exact Or.inl rfl
      | L101 => simp [sys, stepMacro] at hs; subst hs; exact Or.inl rfl
      | L001 => cases d <;> (simp [sys, stepMacro] at hs; subst hs; exact Or.inr rfl)

theorem guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hs : sys.stepMacro s = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
        isRightMode modePfxL modePfxR s s' k_step ∧
      multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  obtain ⟨hv', k_step, hj, hms⟩ := guarded_list_counter_step_sound_aux s s' hv hs
  refine ⟨hv', k_step, ⟨?_, ?_, ?_⟩, hms⟩
  · rw [effCushionL_eq, effCushionR_eq, effCushionL_eq, effCushionR_eq]
    exact counterUnifiedJBLU_of_unifiedJBLU hj (same_orient_stepMacro s s' hs)
  · intro hm1 hm2
    have hmAL' : s'.mode = .mAL := by
      rcases s' with ⟨m', L', R'⟩; cases m' <;> simp [isRightMode] at hm2 ⊢
    obtain ⟨cp, hprev, hstep⟩ := multiStep_last_step target_tm _ _ k_step hj.1 hms
    refine ⟨cp, hprev, final_dir_to_C hstep ?_⟩
    rcases s' with ⟨m', L', R'⟩; simp only at hmAL'; subst hmAL'; rfl
  · intro hm1 hm2
    rcases s with ⟨m, L, R⟩
    have hmAL : m = .mAL := by cases m <;> simp [isRightMode] at hm1 ⊢
    subst hmAL
    have htgt := mAL_target_ne_mCR hs
    have hmDR : s'.mode = .mDR := by
      rcases htgt with h | h
      · rw [h] at hm2; simp [isRightMode] at hm2
      · exact h
    obtain ⟨cp, hprev, hstep⟩ := multiStep_last_step target_tm _ _ k_step hj.1 hms
    refine ⟨cp, hprev, final_dir_to_D hstep ?_⟩
    rcases s' with ⟨m', L', R'⟩; simp only at hmDR; subst hmDR; rfl

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm :=
  ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, isRightMode, modePfxL, modePfxR,
    audit_modes,
    audit_toks,
    audit_specL,
    audit_specR,
    audit_oriented_modes,
    audit_canonical,
    evalListCounterCfg_inj,
    Or.inl ⟨left_truly_nowhere_dense, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    guarded_list_counter_halt_sound,
    by decide,
    by decide,
    init_reaches_guarded_list_counter_system,
    modes_visited_witness,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RAHHH.PriorGuarded
