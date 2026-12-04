/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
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

/-- Three nullary head modes of Holdout this machine (`1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---`).
    Eliminates 3 raw TM states: `B` (`1`), `E` (`4`), and `F` (`5`). -/
inductive ListCounterMode
  | mAR
  | mCL
  | mDL
  deriving DecidableEq, Repr

/-- Left stack record tags (ALL `stride = 1, offset = 1`, ZERO `stride = 0` tokens on `L`):
    - `L100`: `[1, 0, 0] ^ (d + 1)`
    - `Z`:    `[0] ^ (d + 1)`
    - `O`:    `[1] ^ (d + 1)` -/
inductive TokL
  | L100
  | Z
  | O
  deriving DecidableEq, Repr

/-- Right stack record tags (strictly `NoFactor [0, 0, 0, 1]`, ZERO adjacent `stride = 0` tokens):
    - `R101`: `[1, 0, 1] ^ (d + 1)` (`stride = 1, offset = 1`)
    - `R1`:   `[1] ^ (d + 1)` (`stride = 1, offset = 1`)
    - `R001`: `[0, 0, 1] ^ (d + 1)` (`stride = 1, offset = 1`)
    - `R01`:  `[0, 1]` (`stride = 0, offset = 1`, `.R01 :: .R01` forbidden!) -/
inductive TokR
  | R101
  | R1
  | R001
  | R01
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L100 => [1, 0, 0]
    | .Z => [0]
    | .O => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R101 => [1, 0, 1]
    | .R1 => [1]
    | .R001 => [0, 0, 1]
    | .R01 => [0, 1]
  sfx := fun _ => []
  stride
    | .R101 => 1
    | .R1 => 1
    | .R001 => 1
    | .R01 => 0
  offset := fun _ => 1

/-- Canonical left stack: no adjacent identical tags, no `.O :: (.Z, d + 1)` (must bind
    `1 :: 0 :: 0` into `.L100`), and bottom-most (last) tag is `.O` (anchored in `1`). -/
def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.O, _)] => true
  | [(_, _)] => false
  | (.L100, _) :: (.L100, _) :: _ => false
  | (.Z, _) :: (.Z, _) :: _ => false
  | (.O, _) :: (.O, _) :: _ => false
  | (.O, _) :: (.Z, _ + 1) :: _ => false
  | _ :: r₂ :: rest => validL (r₂ :: rest)

/-- Canonical right stack: `.R01` has `d = 0`, no adjacent identical tags (hence no `.R01 :: .R01`,
    giving `NoAdjStride0`), and no `.R1 :: .R01` (must merge `1 :: 0 :: 1` into `.R101`). -/
def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R01, d)] => d == 0
  | [(_, _)] => true
  | (.R101, _) :: (.R101, _) :: _ => false
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R1, _) :: (.R01, _) :: _ => false
  | (.R001, _) :: (.R001, _) :: _ => false
  | (.R01, _) :: (.R01, _) :: _ => false
  | (.R01, d) :: r₂ :: rest => d == 0 && validR (r₂ :: rest)
  | _ :: r₂ :: rest => validR (r₂ :: rest)

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R

def pushZ (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.Z, d) :: rest => (.Z, d + k + 1) :: rest
  | L => (.Z, k) :: L

def pushL100 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => match k with
          | 0 => [(.O, 0)]
          | k' + 1 => [(.L100, k'), (.O, 0)]
  | (.L100, d) :: rest => (.L100, d + k + 1) :: rest
  | L => (.L100, k) :: L

def pushO (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.O, k)]
  | (.O, d) :: rest => (.O, d + k + 1) :: rest
  | (.Z, 1) :: rest =>
      match k with
      | 0 => pushL100 0 rest
      | k' + 1 => (.O, k') :: pushL100 0 rest
  | (.Z, d + 2) :: rest =>
      match k with
      | 0 => (.L100, 0) :: (.Z, d) :: rest
      | k' + 1 => (.O, k') :: (.L100, 0) :: (.Z, d) :: rest
  | L => (.O, k) :: L

def push10 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushO 0 (pushZ 0 L)

def push1010 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  push10 (push10 L)

def pushR101 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R101, d) :: rest => (.R101, d + k + 1) :: rest
  | R => (.R101, k) :: R

def pushR001 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R001, d) :: rest => (.R001, d + k + 1) :: rest
  | R => (.R001, k) :: R

def pushR1 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, k)]
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | (.R01, _) :: rest =>
      match k with
      | 0 => pushR101 0 rest
      | k' + 1 => (.R1, k') :: pushR101 0 rest
  | R => (.R1, k) :: R

def stepDL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match L with
  | [] => some ⟨.mCL, [], pushR101 0 R⟩
  | (.L100, 0) :: rest0 => some ⟨.mCL, rest0, pushR1 3 R⟩
  | (.L100, d0 + 1) :: rest0 => some ⟨.mCL, rest0, pushR101 d0 (pushR1 3 R)⟩
  | (.Z, 0) :: (.L100, d1) :: rest1 => some ⟨.mDL, pushZ 0 rest1, pushR001 d1 R⟩
  | (.Z, 0) :: (.O, 0) :: [] => some ⟨.mDL, [], pushR001 0 R⟩
  | (.Z, 0) :: (.O, 0) :: (.Z, 0) :: rest2 => some ⟨.mDL, rest2, pushR001 0 R⟩
  | (.Z, 0) :: (.O, 0) :: (.L100, 0) :: rest2 =>
      some ⟨.mAR, push1010 (pushZ 1 rest2), R⟩
  | (.Z, 0) :: (.O, 0) :: (.L100, d2 + 1) :: rest2 =>
      some ⟨.mAR, push1010 (pushZ 1 ((.L100, d2) :: rest2)), R⟩
  | (.Z, 0) :: (.O, 1) :: rest1 => some ⟨.mAR, push1010 rest1, R⟩
  | (.Z, 0) :: (.O, d1 + 2) :: rest1 => some ⟨.mAR, push1010 ((.O, d1) :: rest1), R⟩
  | (.Z, 1) :: rest0 => some ⟨.mCL, rest0, pushR101 0 R⟩
  | (.Z, 2) :: rest0 => some ⟨.mAR, pushO 0 rest0, pushR101 0 R⟩
  | (.Z, d0 + 3) :: rest0 => some ⟨.mAR, pushO 0 ((.Z, d0) :: rest0), pushR101 0 R⟩
  | (.O, _ + 1) :: _ => none
  | (.O, 0) :: [] => some ⟨.mCL, [], pushR1 3 R⟩
  | (.O, 0) :: (.L100, _) :: _ => none
  | (.O, 0) :: (.Z, 0) :: (.L100, 0) :: rest2 =>
      some ⟨.mDL, pushZ 0 rest2, (.R01, 0) :: pushR1 1 R⟩
  | (.O, 0) :: (.Z, 0) :: (.L100, d2 + 1) :: rest2 =>
      some ⟨.mDL, pushZ 0 rest2, pushR001 d2 ((.R01, 0) :: pushR1 1 R)⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 0) :: [] =>
      some ⟨.mDL, [], (.R01, 0) :: pushR1 1 R⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 0) :: (.Z, 0) :: rest3 =>
      some ⟨.mDL, rest3, (.R01, 0) :: pushR1 1 R⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 0) :: (.L100, 0) :: rest3 =>
      some ⟨.mAR, push10 (pushZ 1 rest3), pushR1 2 R⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 0) :: (.L100, d3 + 1) :: rest3 =>
      some ⟨.mAR, push10 (pushZ 1 ((.L100, d3) :: rest3)), pushR1 2 R⟩
  | (.O, 0) :: (.Z, 0) :: (.O, 1) :: rest2 =>
      some ⟨.mAR, push10 rest2, pushR1 2 R⟩
  | (.O, 0) :: (.Z, 0) :: (.O, d2 + 2) :: rest2 =>
      some ⟨.mAR, push10 ((.O, d2) :: rest2), pushR1 2 R⟩
  | _ => none

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mAR =>
      match s.R with
      | [] => some ⟨.mDL, s.L, [(.R1, 0)]⟩
      | (.R1, d) :: Rt => some ⟨.mAR, pushZ d s.L, Rt⟩
      | (.R01, _) :: Rt => some ⟨.mAR, push10 s.L, Rt⟩
      | (.R101, d) :: Rt => some ⟨.mAR, pushL100 d s.L, Rt⟩
      | (.R001, 0) :: Rt => some ⟨.mDL, s.L, pushR1 1 Rt⟩
      | (.R001, d + 1) :: Rt => some ⟨.mDL, s.L, (.R1, 1) :: (.R001, d) :: Rt⟩
  | .mCL =>
      match s.L with
      | [] => some ⟨.mAR, [(.O, 0)], s.R⟩
      | (.L100, d) :: Lt => some ⟨.mCL, Lt, pushR101 d s.R⟩
      | (.Z, 0) :: Lt => some ⟨.mAR, pushO 0 Lt, s.R⟩
      | (.Z, d + 1) :: Lt => some ⟨.mAR, pushO 0 ((.Z, d) :: Lt), s.R⟩
      | (.O, 0) :: Lt => some ⟨.mDL, Lt, s.R⟩
      | (.O, 1) :: Lt => stepDL ((.O, 0) :: Lt) s.R
      | (.O, _ + 2) :: _ => none
  | .mDL => stepDL s.L s.R

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mCL, [(.O, 0)], [(.R1, 0)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

-- Mode orientation & cushion specs (`modeSpec`-tied `evalCfg`):
def isRightMode : ListCounterMode → Bool
  | .mAR => true
  | .mCL => false
  | .mDL => false

def cushionL : ListCounterMode → ℕ := fun _ => 0

def cushionR : ListCounterMode → ℕ
  | .mAR => 0
  | .mCL => 0
  | .mDL => 1

-- ============================================================================
-- Section 2: Mode Decoding (`evalListCounterCfg`) & Basic Tape Lemmas
-- ============================================================================

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => (encCounterHalf specL s.L) {{0}}> (encCounterHalf specR s.R)
  | .mCL => (encCounterHalf specL s.L) <{{2}} (encCounterHalf specR s.R)
  | .mDL => (encCounterHalf specL s.L) <{{3}} ((1 : Fin 2) >> encCounterHalf specR s.R)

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

private theorem evalRecL_L100 (d : ℕ) : evalCounterRecord specL (.L100, d) = ([1, 0, 0] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
private theorem evalRecL_Z (d : ℕ) : evalCounterRecord specL (.Z, d) = ([0] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
private theorem evalRecL_O (d : ℕ) : evalCounterRecord specL (.O, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRecR_R101 (d : ℕ) : evalCounterRecord specR (.R101, d) = ([1, 0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
private theorem evalRecR_R1 (d : ℕ) : evalCounterRecord specR (.R1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
private theorem evalRecR_R001 (d : ℕ) : evalCounterRecord specR (.R001, d) = ([0, 0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
private theorem evalRecR_R01 (d : ℕ) : evalCounterRecord specR (.R01, d) = [0, 1] := by
  simp [evalCounterRecord, specR, list_pow_one]

private theorem encL_nil : encCounterHalf specL [] = default := rfl
private theorem encL_L100 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L100, d) :: L) = (([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalRecL_L100]
private theorem encL_Z (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.Z, d) :: L) = (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalRecL_Z]
private theorem encL_O (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.O, d) :: L) = (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalRecL_O]

private theorem encR_nil : encCounterHalf specR [] = default := rfl
private theorem encR_R101 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R101, d) :: R) = (([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalRecR_R101]
private theorem encR_R1 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalRecR_R1]
private theorem encR_R001 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R001, d) :: R) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalRecR_R001]
private theorem encR_R01 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R01, d) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R := by
  simp [encCounterHalf, evalRecR_R01, ListBlank.append]

private theorem len_pow {α : Type*} (l : List α) (n : ℕ) : (l ^ n).length = n * l.length := by
  induction n with
  | zero => simp [HPow.hPow, List.replicate]
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem recLenL_L100 (d : ℕ) : recordBitLen specL (.L100, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecL_L100, len_pow]; omega
private theorem recLenL_Z (d : ℕ) : recordBitLen specL (.Z, d) = d + 1 := by
  simp [recordBitLen, evalRecL_Z, len_pow]
private theorem recLenL_O (d : ℕ) : recordBitLen specL (.O, d) = d + 1 := by
  simp [recordBitLen, evalRecL_O, len_pow]
private theorem recLenR_R101 (d : ℕ) : recordBitLen specR (.R101, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecR_R101, len_pow]; omega
private theorem recLenR_R1 (d : ℕ) : recordBitLen specR (.R1, d) = d + 1 := by
  simp [recordBitLen, evalRecR_R1, len_pow]
private theorem recLenR_R001 (d : ℕ) : recordBitLen specR (.R001, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalRecR_R001, len_pow]; omega
private theorem recLenR_R01 (d : ℕ) : recordBitLen specR (.R01, d) = 2 := by
  simp [recordBitLen, evalRecR_R01]

private theorem strideL_L100 : specL.stride .L100 = 1 := rfl
private theorem strideL_Z : specL.stride .Z = 1 := rfl
private theorem strideL_O : specL.stride .O = 1 := rfl
private theorem bodyLenL_L100 : (specL.body .L100).length = 3 := rfl
private theorem bodyLenL_Z : (specL.body .Z).length = 1 := rfl
private theorem bodyLenL_O : (specL.body .O).length = 1 := rfl
private theorem strideR_R101 : specR.stride .R101 = 1 := rfl
private theorem strideR_R1 : specR.stride .R1 = 1 := rfl
private theorem strideR_R001 : specR.stride .R001 = 1 := rfl
private theorem bodyLenR_R101 : (specR.body .R101).length = 3 := rfl
private theorem bodyLenR_R1 : (specR.body .R1).length = 1 := rfl
private theorem bodyLenR_R001 : (specR.body .R001).length = 3 := rfl

private theorem stackLen_append {Tok : Type} (spec : CounterRecordSpec (Fin 2) Tok)
    (a b : List (Tok × ℕ)) :
    stackRecordBitLen spec (a ++ b) = stackRecordBitLen spec a + stackRecordBitLen spec b := by
  induction a with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

-- ============================================================================
-- Section 3: Stack Validity, Encoding, Push Closure & `NoAdjStride0`
-- ============================================================================

private theorem validL_tail {r : TokL × ℕ} {L : List (TokL × ℕ)} (h : validL (r :: L) = true) :
    validL L = true := by
  cases L with
  | nil => rfl
  | cons r2 rest =>
      rcases r with ⟨t1, d1⟩
      rcases r2 with ⟨t2, d2⟩
      cases t1 with
      | L100 => cases t2 <;> simp [validL] at h <;> exact h
      | Z => cases t2 <;> simp [validL] at h <;> exact h
      | O =>
          cases t2 with
          | L100 => simp [validL] at h; exact h
          | O => simp [validL] at h
          | Z => cases d2 <;> simp [validL] at h <;> exact h

private theorem validL_pushZ (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushZ k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
          cases rest with
          | nil => simp [validL] at h
          | cons r2 rs =>
              rcases r2 with ⟨t2, d2⟩
              cases t2 <;> simp [pushZ, validL] at h ⊢ <;> exact h
      | L100 | O => simp [pushZ, validL, h]

private theorem validL_pushL100 (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL100 k L) = true := by
  cases L with
  | nil => cases k <;> rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 =>
          cases rest with
          | nil => simp [validL] at h
          | cons r2 rs =>
              rcases r2 with ⟨t2, d2⟩
              cases t2 <;> simp [pushL100, validL] at h ⊢ <;> exact h
      | Z | O => simp [pushL100, validL, h]

private theorem validL_pushO (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushO k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 => simp [pushO, validL, h]
      | O =>
          cases rest with
          | nil => rfl
          | cons r2 rs =>
              rcases r2 with ⟨t2, d2⟩
              cases t2 with
              | O => simp [validL] at h
              | L100 => simp [pushO, validL] at h ⊢; exact h
              | Z => cases d2 <;> simp [pushO, validL] at h ⊢ <;> exact h
      | Z =>
          cases d with
          | zero => simp [pushO, validL, h]
          | succ d' =>
              have hrest := validL_tail h
              cases d' with
              | zero =>
                  cases k with
                  | zero => exact validL_pushL100 0 hrest
                  | succ k' =>
                      cases rest with
                      | nil => simp [validL] at h
                      | cons r2 rs =>
                          have hp := validL_pushL100 0 hrest
                          rcases r2 with ⟨t2, d2⟩
                          cases t2 <;> simp [pushO, pushL100, validL] at hp ⊢ <;> exact hp
              | succ d2 =>
                  have hvz : validL ((.Z, d2) :: rest) = true := by
                    cases rest with
                    | nil => simp [validL] at h
                    | cons r2 rs =>
                        rcases r2 with ⟨t2, dt2⟩
                        cases t2 <;> simp [validL] at h ⊢ <;> exact h
                  cases k with
                  | zero => simp [pushO, validL, hvz]
                  | succ k' => simp [pushO, validL, hvz]

private theorem validL_push10 {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (push10 L) = true :=
  validL_pushO 0 (validL_pushZ 0 h)

private theorem validL_push1010 {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (push1010 L) = true :=
  validL_push10 (validL_push10 h)

private theorem encL_pushZ (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushZ k L) = (([0] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushZ, encL_nil, zero_pow_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
          simp only [pushZ, encL_Z, ← append_assoc_lb]
          rw [show ([0] : List (Fin 2)) ^ (d + k + 1 + 1) = ([0] ^ (k + 1)) ++ ([0] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | L100 | O => simp [pushZ, encL_Z]

private theorem encL_pushL100 (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL100 k L) =
      (([1, 0, 0] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil =>
      cases k with
      | zero =>
          simp [pushL100, encL_O, encL_nil, Nat.zero_add, list_pow_one, ListBlank.append, zero_cons_default_lb]
      | succ k' =>
          simp only [pushL100, encL_L100, encL_O, encL_nil, Nat.zero_add, list_pow_one, ListBlank.append]
          rw [show ([1, 0, 0] : List (Fin 2)) ^ (k' + 1 + 1) =
                (([1, 0, 0] : List (Fin 2)) ^ (k' + 1)) ++ [1, 0, 0] by
              have := list_pow_add ([1, 0, 0] : List (Fin 2)) (k' + 1) 1
              simpa [list_pow_one] using this, append_assoc_lb]
          simp [ListBlank.append, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 =>
          simp only [pushL100, encL_L100, ← append_assoc_lb]
          rw [show ([1, 0, 0] : List (Fin 2)) ^ (d + k + 1 + 1) =
            ([1, 0, 0] ^ (k + 1)) ++ ([1, 0, 0] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | Z | O => simp [pushL100, encL_L100]

private theorem encL_pushO (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushO k L) =
      (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushO, encL_O]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 => simp [pushO, encL_O]
      | O =>
          simp only [pushO, encL_O, ← append_assoc_lb]
          rw [show ([1] : List (Fin 2)) ^ (d + k + 1 + 1) = ([1] ^ (k + 1)) ++ ([1] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | Z =>
          cases d with
          | zero => simp [pushO, encL_O]
          | succ d' =>
              cases d' with
              | zero =>
                  cases k with
                  | zero =>
                      simp [pushO, encL_pushL100, encL_Z, Nat.zero_add, list_pow_one, list_pow_succ_left, list_pow_zero, ListBlank.append]
                  | succ k' =>
                      simp only [pushO, encL_O, encL_pushL100, encL_Z]
                      rw [show ([1] : List (Fin 2)) ^ (k' + 1 + 1) = ([1] ^ (k' + 1)) ++ [1] by
                        have := list_pow_add ([1] : List (Fin 2)) (k' + 1) 1; simpa [Nat.zero_add, list_pow_one] using this]
                      simp [list_pow_one, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
              | succ d2 =>
                  cases k with
                  | zero =>
                      simp [pushO, encL_L100, encL_Z, Nat.zero_add, list_pow_one, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]
                  | succ k' =>
                      simp only [pushO, encL_O, encL_L100, encL_Z]
                      rw [show ([1] : List (Fin 2)) ^ (k' + 1 + 1) = ([1] ^ (k' + 1)) ++ [1] by
                        have := list_pow_add ([1] : List (Fin 2)) (k' + 1) 1; simpa [Nat.zero_add, list_pow_one] using this]
                      simp [list_pow_one, list_pow_succ_left, list_pow_zero, append_assoc_lb, ListBlank.append]

private theorem encL_push10 (L : List (TokL × ℕ)) :
    encCounterHalf specL (push10 L) = (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L := by
  simp [push10, encL_pushO, encL_pushZ, Nat.zero_add, list_pow_one, ListBlank.append]

private theorem encL_push1010 (L : List (TokL × ℕ)) :
    encCounterHalf specL (push1010 L) =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L := by
  simp [push1010, encL_push10]

-- Right stack validity & encoding
private theorem validR_tail {r : TokR × ℕ} {R : List (TokR × ℕ)} (h : validR (r :: R) = true) :
    validR R = true := by
  cases R with
  | nil => rfl
  | cons r2 rest =>
      rcases r with ⟨t1, d1⟩
      rcases r2 with ⟨t2, d2⟩
      cases t1 <;> cases t2 <;> simp [validR, Bool.and_eq_true] at h
      all_goals first | exact h | exact h.2

private theorem validR_R01_zero {d : ℕ} {R : List (TokR × ℕ)} (h : validR ((.R01, d) :: R) = true) :
    d = 0 := by
  cases R with
  | nil => simpa [validR] using h
  | cons r2 rest =>
      rcases r2 with ⟨t2, d2⟩
      cases t2 <;> simp [validR, Bool.and_eq_true] at h
      all_goals exact h.1

private theorem validR_pushR101 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR101 k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R101 =>
          cases rest with
          | nil => rfl
          | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushR101, validR] at h ⊢ <;> exact h
      | R1 | R001 | R01 => simp [pushR101, validR, h]

private theorem validR_pushR001 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR001 k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 =>
          cases rest with
          | nil => rfl
          | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushR001, validR] at h ⊢ <;> exact h
      | R101 | R1 | R01 => simp [pushR001, validR, h]

private theorem validR_pushR1 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (pushR1 k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          cases rest with
          | nil => rfl
          | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushR1, validR] at h ⊢ <;> exact h
      | R01 =>
          have hrest := validR_tail h
          have hp := validR_pushR101 0 hrest
          cases k with
          | zero => exact hp
          | succ k' =>
              cases rest with
              | nil => rfl
              | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushR1, pushR101, validR] at hp ⊢ <;> exact hp
      | R101 | R001 => simp [pushR1, validR, h]

private theorem validR_cons_R01_pushR1 (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR ((.R01, 0) :: pushR1 k R) = true := by
  have hp := validR_pushR1 k h
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => simpa [pushR1, validR] using hp
      | R101 => simpa [pushR1, validR] using hp
      | R001 => simpa [pushR1, validR] using hp
      | R01 =>
          cases k with
          | zero =>
              cases rest with
              | nil => rfl
              | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushR1, pushR101, validR] at hp ⊢ <;> exact hp
          | succ k' => simpa [pushR1, validR] using hp

private theorem encR_pushR101 (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR101 k R) =
      (([1, 0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR101, encR_R101]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R101 =>
          simp only [pushR101, encR_R101, ← append_assoc_lb]
          rw [show ([1, 0, 1] : List (Fin 2)) ^ (d + k + 1 + 1) =
            ([1, 0, 1] ^ (k + 1)) ++ ([1, 0, 1] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | R1 | R001 | R01 => simp [pushR101, encR_R101]

private theorem encR_pushR001 (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR001 k R) =
      (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR001, encR_R001]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 =>
          simp only [pushR001, encR_R001, ← append_assoc_lb]
          rw [show ([0, 0, 1] : List (Fin 2)) ^ (d + k + 1 + 1) =
            ([0, 0, 1] ^ (k + 1)) ++ ([0, 0, 1] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | R101 | R1 | R01 => simp [pushR001, encR_R001]

private theorem encR_pushR1 (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR1 k R) =
      (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR1, encR_R1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [pushR1, encR_R1, ← append_assoc_lb]
          rw [show ([1] : List (Fin 2)) ^ (d + k + 1 + 1) = ([1] ^ (k + 1)) ++ ([1] ^ (d + 1)) by
            rw [← list_pow_add]; congr 1; omega]
      | R01 =>
          cases k with
          | zero => simp [pushR1, encR_pushR101, encR_R01, Nat.zero_add, list_pow_one, ListBlank.append]
          | succ k' =>
              simp only [pushR1, encR_R1, encR_pushR101, encR_R01]
              rw [show ([1] : List (Fin 2)) ^ (k' + 1 + 1) = ([1] ^ (k' + 1)) ++ [1] by
                have := list_pow_add ([1] : List (Fin 2)) (k' + 1) 1; simpa [Nat.zero_add, list_pow_one] using this]
              simp [list_pow_one, append_assoc_lb, ListBlank.append]
      | R101 | R001 => simp [pushR1, encR_R1]

-- Canonical `MergedCounterSide` (includes `NoAdjStride0` & `NoTripleCommute`!) and `AnchoredCounterSide`:
private theorem mergedL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true → MergedCounterSide specL L
  | [], _ => trivial
  | [(t, _)], _ => by intro hs; simp [specL] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      refine ⟨by intro hs; simp [specL] at hs, by intro hs; cases t₁ <;> simp [specL] at hs, ?_, ?_, mergedL_of_validL (validL_tail h)⟩
      · cases t₁ <;> cases t₂ <;> simp [specL, validL] at h ⊢
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            intro ⟨_, _, _, _, _, _, hc12, _⟩
            cases t₁ <;> cases t₂ <;> simp [specL, validL] at h hc12

private theorem mergedR_of_validR : ∀ {R : List (TokR × ℕ)}, validR R = true → MergedCounterSide specR R
  | [], _ => trivial
  | [(t, d)], h => by
      cases t with
      | R01 => intro _; exact validR_R01_zero h
      | R101 | R1 | R001 => intro hs; simp [specR] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      refine ⟨?_, ?_, ?_, ?_, mergedR_of_validR (validR_tail h)⟩
      · cases t₁ with
        | R01 => intro _; exact validR_R01_zero h
        | R101 | R1 | R001 => intro hs; simp [specR] at hs
      · cases t₁ <;> cases t₂ <;> simp [specR, validR] at h ⊢
      · cases t₁ <;> cases t₂ <;> simp [specR, validR] at h ⊢
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            intro ⟨_, _, _, _, _, _, hc12, _⟩
            cases t₁ <;> cases t₂ <;> simp [specR, validR] at h hc12

private theorem anchoredL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true → AnchoredCounterSide specL L
  | [], _ => trivial
  | [(t, d)], h => by
      cases t <;> simp [validL] at h
      refine ⟨1, ?_, by decide⟩
      rw [evalRecL_O, list_pow_succ_left]; simp
  | _ :: r₂ :: rest, h => by
      change AnchoredCounterSide specL (r₂ :: rest)
      exact anchoredL_of_validL (validL_tail h)

private theorem anchoredR_all : ∀ R : List (TokR × ℕ), AnchoredCounterSide specR R
  | [] => trivial
  | [(t, d)] => by
      cases t with
      | R101 => refine ⟨1, ?_, by decide⟩; rw [evalRecR_R101, list_pow_succ_left]; simp
      | R1 => refine ⟨1, ?_, by decide⟩; rw [evalRecR_R1, list_pow_succ_left]; simp
      | R001 => refine ⟨1, ?_, by decide⟩; rw [evalRecR_R001, list_pow_succ_left]; simp
      | R01 => exact ⟨1, by simp [evalRecR_R01], by decide⟩
  | _ :: r₂ :: rest => anchoredR_all (r₂ :: rest)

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

private theorem flatBitsL_last : ∀ {L : List (TokL × ℕ)}, validL L = true →
    flatBits specL L = [] ∨ (flatBits specL L).getLast? = some 1
  | [], _ => Or.inl rfl
  | [(t, d)], h => by
      cases t <;> simp [validL] at h
      exact Or.inr (by simp only [flatBits, List.append_nil, evalRecL_O]; exact pow_last_one [1] rfl d)
  | r :: r₂ :: rest, h => by
      have htail := validL_tail h
      rcases flatBitsL_last htail with hnil | hlast
      · exfalso; rcases r₂ with ⟨t₂, d₂⟩
        cases t₂ <;> simp [flatBits, evalRecL_L100, evalRecL_Z, evalRecL_O, list_pow_succ_left] at hnil
      · have hne : flatBits specL (r₂ :: rest) ≠ [] := by intro hn; rw [hn] at hlast; cases hlast
        exact Or.inr (by rw [flatBits, getLast?_append_of_ne_nil _ _ hne, hlast])

private theorem flatBitsR_last : ∀ {R : List (TokR × ℕ)}, validR R = true →
    flatBits specR R = [] ∨ (flatBits specR R).getLast? = some 1
  | [], _ => Or.inl rfl
  | [(t, d)], h => by
      cases t with
      | R101 => exact Or.inr (by simp only [flatBits, List.append_nil, evalRecR_R101]; exact pow_last_one [1,0,1] rfl d)
      | R1 => exact Or.inr (by simp only [flatBits, List.append_nil, evalRecR_R1]; exact pow_last_one [1] rfl d)
      | R001 => exact Or.inr (by simp only [flatBits, List.append_nil, evalRecR_R001]; exact pow_last_one [0,0,1] rfl d)
      | R01 => exact Or.inr (by simp [flatBits, evalRecR_R01])
  | r :: r₂ :: rest, h => by
      have htail := validR_tail h
      rcases flatBitsR_last htail with hnil | hlast
      · exfalso; rcases r₂ with ⟨t₂, d₂⟩
        cases t₂ <;> simp [flatBits, evalRecR_R101, evalRecR_R1, evalRecR_R001, evalRecR_R01, list_pow_succ_left] at hnil
      · have hne : flatBits specR (r₂ :: rest) ≠ [] := by intro hn; rw [hn] at hlast; cases hlast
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

private theorem flatBitsL_not_0 {L : List (TokL × ℕ)} (hne : ∀ d rest, L ≠ (.Z, d) :: rest) :
    ∀ tl, flatBits specL L ≠ [0] ++ tl := by
  intro tl heq
  cases L with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z => exact hne d rest rfl
      | L100 => simp [flatBits, evalRecL_L100, list_pow_succ_left] at heq
      | O => simp [flatBits, evalRecL_O, list_pow_succ_left] at heq

private theorem flatBitsL_not_00_of_after_O {L : List (TokL × ℕ)}
    (h : validL ((.O, 0) :: L) = true) :
    ∀ tl, flatBits specL L ≠ 0 :: 0 :: tl := by
  intro tl heq
  cases L with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O => simp [validL] at h
      | L100 => simp [flatBits, evalRecL_L100, list_pow_succ_left] at heq
      | Z =>
          cases d with
          | succ d' => simp [validL] at h
          | zero =>
              have htail := validL_tail (validL_tail h)
              simp only [flatBits, evalRecL_Z, Nat.zero_add, list_pow_one, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at heq
              cases rest with
              | nil => simp [validL] at h
              | cons r2 rs =>
                  rcases r2 with ⟨t2, d2⟩
                  cases t2 with
                  | Z => simp [validL] at h
                  | L100 => simp [flatBits, evalRecL_L100, list_pow_succ_left, list_pow_zero] at heq
                  | O => simp [flatBits, evalRecL_O, list_pow_succ_left, list_pow_zero] at heq

private theorem flatBitsL_not_100 {L : List (TokL × ℕ)} (h : validL L = true)
    (hne : ∀ d rest, L ≠ (.L100, d) :: rest) :
    ∀ tl, flatBits specL L ≠ [1, 0, 0] ++ tl := by
  intro tl heq
  cases L with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 => exact hne d rest rfl
      | Z => simp [flatBits, evalRecL_Z, list_pow_succ_left] at heq
      | O =>
          cases d with
          | succ d' => simp [flatBits, evalRecL_O, list_pow_succ_left] at heq
          | zero =>
              simp only [flatBits, evalRecL_O, Nat.zero_add, list_pow_one, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at heq
              exact flatBitsL_not_00_of_after_O h tl heq

private theorem countLeadingO_eq_zero_after_O {L : List (TokL × ℕ)}
    (h : validL ((.O, 0) :: L) = true) : countLeadingO (flatBits specL L) = 0 := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | O => simp [validL] at h
      | Z =>
          rw [flatBits, evalRecL_Z, list_pow_succ_left]; rfl
      | L100 =>
          rw [flatBits, evalRecL_L100, list_pow_succ_left]; rfl

private theorem flatBitsL_inj :
    ∀ {L₁ L₂ : List (TokL × ℕ)},
      validL L₁ = true → validL L₂ = true →
      flatBits specL L₁ = flatBits specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], (t₂, d₂) :: rest₂, _, _, heq => by
      cases t₂ <;> simp [flatBits, evalRecL_L100, evalRecL_Z, evalRecL_O, list_pow_succ_left] at heq
  | (t₁, d₁) :: rest₁, [], _, _, heq => by
      cases t₁ <;> simp [flatBits, evalRecL_L100, evalRecL_Z, evalRecL_O, list_pow_succ_left] at heq
  | (t₁, d₁) :: rest₁, (t₂, d₂) :: rest₂, h1, h2, heq => by
      have ht1 := validL_tail h1
      have ht2 := validL_tail h2
      cases t₁ with
      | Z =>
          have hne1 : ∀ d rs, rest₁ ≠ (.Z, d) :: rs := by intro d rs hr; subst hr; simp [validL] at h1
          cases t₂ with
          | Z =>
              have hne2 : ∀ d rs, rest₂ ≠ (.Z, d) :: rs := by intro d rs hr; subst hr; simp [validL] at h2
              simp only [flatBits, evalRecL_Z] at heq
              obtain ⟨rfl, htail⟩ := pow_eq_of_not_pfx (by decide)
                (flatBitsL_not_0 hne1) (flatBitsL_not_0 hne2) heq
              rw [flatBitsL_inj ht1 ht2 htail]
          | L100 => simp [flatBits, evalRecL_Z, evalRecL_L100, list_pow_succ_left] at heq
          | O => simp [flatBits, evalRecL_Z, evalRecL_O, list_pow_succ_left] at heq
      | L100 =>
          have hne1 : ∀ d rs, rest₁ ≠ (.L100, d) :: rs := by intro d rs hr; subst hr; simp [validL] at h1
          cases t₂ with
          | Z => simp [flatBits, evalRecL_L100, evalRecL_Z, list_pow_succ_left] at heq
          | L100 =>
              have hne2 : ∀ d rs, rest₂ ≠ (.L100, d) :: rs := by intro d rs hr; subst hr; simp [validL] at h2
              simp only [flatBits, evalRecL_L100] at heq
              obtain ⟨rfl, htail⟩ := pow_eq_of_not_pfx (by decide)
                (flatBitsL_not_100 ht1 hne1) (flatBitsL_not_100 ht2 hne2) heq
              rw [flatBitsL_inj ht1 ht2 htail]
          | O =>
              have h00 : validL ((.O, 0) :: rest₂) = true := by
                cases rest₂ with
                | nil => rfl
                | cons r2 rs =>
                    rcases r2 with ⟨t, d⟩
                    cases t with
                    | L100 => simpa [validL] using h2
                    | O => simp [validL] at h2
                    | Z => cases d with | zero => simpa [validL] using h2 | succ _ => simp [validL] at h2
              have hcnt := congrArg countLeadingO heq
              have hl : countLeadingO (flatBits specL ((.L100, d₁) :: rest₁)) = 0 := by
                rw [flatBits, evalRecL_L100, list_pow_succ_left]; rfl
              have hr : countLeadingO (flatBits specL ((.O, d₂) :: rest₂)) = d₂ + 1 := by
                rw [flatBits, evalRecL_O,
                    countLeadingO_pow1 d₂ (flatBitsL_not_00_of_after_O h00),
                    countLeadingO_eq_zero_after_O h00]
              rw [hl, hr] at hcnt; omega
      | O =>
          have h01 : validL ((.O, 0) :: rest₁) = true := by
            cases rest₁ with
            | nil => rfl
            | cons r2 rs =>
                rcases r2 with ⟨t, d⟩
                cases t with
                | L100 => simpa [validL] using h1
                | O => simp [validL] at h1
                | Z => cases d with | zero => simpa [validL] using h1 | succ _ => simp [validL] at h1
          cases t₂ with
          | Z => simp [flatBits, evalRecL_O, evalRecL_Z, list_pow_succ_left] at heq
          | L100 =>
              have hcnt := congrArg countLeadingO heq
              have hl : countLeadingO (flatBits specL ((.O, d₁) :: rest₁)) = d₁ + 1 := by
                rw [flatBits, evalRecL_O,
                    countLeadingO_pow1 d₁ (flatBitsL_not_00_of_after_O h01),
                    countLeadingO_eq_zero_after_O h01]
              have hr : countLeadingO (flatBits specL ((.L100, d₂) :: rest₂)) = 0 := by
                rw [flatBits, evalRecL_L100, list_pow_succ_left]; rfl
              rw [hl, hr] at hcnt; omega
          | O =>
              have h02 : validL ((.O, 0) :: rest₂) = true := by
                cases rest₂ with
                | nil => rfl
                | cons r2 rs =>
                    rcases r2 with ⟨t, d⟩
                    cases t with
                    | L100 => simpa [validL] using h2
                    | O => simp [validL] at h2
                    | Z => cases d with | zero => simpa [validL] using h2 | succ _ => simp [validL] at h2
              have hcnt := congrArg countLeadingO heq
              have hl : countLeadingO (flatBits specL ((.O, d₁) :: rest₁)) = d₁ + 1 := by
                rw [flatBits, evalRecL_O,
                    countLeadingO_pow1 d₁ (flatBitsL_not_00_of_after_O h01),
                    countLeadingO_eq_zero_after_O h01]
              have hr : countLeadingO (flatBits specL ((.O, d₂) :: rest₂)) = d₂ + 1 := by
                rw [flatBits, evalRecL_O,
                    countLeadingO_pow1 d₂ (flatBitsL_not_00_of_after_O h02),
                    countLeadingO_eq_zero_after_O h02]
              rw [hl, hr] at hcnt
              have hd : d₁ = d₂ := by omega
              subst hd
              simp only [flatBits, evalRecL_O] at heq
              rw [flatBitsL_inj ht1 ht2 (List.append_cancel_left heq)]

private theorem encL_inj {L₁ L₂ : List (TokL × ℕ)}
    (h1 : validL L₁ = true) (h2 : validL L₂ = true)
    (heq : encCounterHalf specL L₁ = encCounterHalf specL L₂) : L₁ = L₂ := by
  rw [encCounterHalf_eq_flatBits, encCounterHalf_eq_flatBits] at heq
  exact flatBitsL_inj h1 h2 (eq_of_append_default_eq_end1 (flatBitsL_last h1) (flatBitsL_last h2) heq)

-- Right stack injectivity (`countLeadingR1`: stops right before `1 :: 0 :: 1`!)
private def countLeadingR1 : List (Fin 2) → ℕ
  | 1 :: 0 :: 1 :: _ => 0
  | 1 :: xs => 1 + countLeadingR1 xs
  | _ => 0

private theorem countLeadingR1_not_01 {xs : List (Fin 2)} (h : ∀ tl, xs ≠ 0 :: 1 :: tl) :
    countLeadingR1 (1 :: xs) = 1 + countLeadingR1 xs := by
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

private theorem countLeadingR1_pow1 (d : ℕ) {xs : List (Fin 2)} (h : ∀ tl, xs ≠ 0 :: 1 :: tl) :
    countLeadingR1 (([1] : List (Fin 2)) ^ (d + 1) ++ xs) = (d + 1) + countLeadingR1 xs := by
  induction d with
  | zero => rw [list_pow_one]; exact countLeadingR1_not_01 h
  | succ d ih =>
      rw [list_pow_succ_left, List.append_assoc]
      have hne : ∀ tl, ([1] : List (Fin 2)) ^ (d + 1) ++ xs ≠ 0 :: 1 :: tl := by
        intro tl heq; rw [list_pow_succ_left] at heq; simp at heq
      change countLeadingR1 (1 :: (([1] : List (Fin 2)) ^ (d + 1) ++ xs)) = _
      rw [countLeadingR1_not_01 hne, ih]; omega

private theorem flatBitsR_not_01_after_R1 {R : List (TokR × ℕ)} (h : validR ((.R1, 0) :: R) = true) :
    ∀ tl, flatBits specR R ≠ 0 :: 1 :: tl := by
  intro tl heq
  cases R with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R01 => simp [validR] at h
      | R1 => simp [validR] at h
      | R101 => simp [flatBits, evalRecR_R101, list_pow_succ_left] at heq
      | R001 => simp [flatBits, evalRecR_R001, list_pow_succ_left] at heq

private theorem countLeadingR1_eq_zero_after_R1 {R : List (TokR × ℕ)}
    (h : validR ((.R1, 0) :: R) = true) : countLeadingR1 (flatBits specR R) = 0 := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at h
      | R01 => simp [validR] at h
      | R101 => rw [flatBits, evalRecR_R101, list_pow_succ_left]; rfl
      | R001 => rw [flatBits, evalRecR_R001, list_pow_succ_left]; rfl

private theorem flatBitsR_not_101 {R : List (TokR × ℕ)} (h : validR R = true)
    (hne : ∀ d rest, R ≠ (.R101, d) :: rest) :
    ∀ tl, flatBits specR R ≠ [1, 0, 1] ++ tl := by
  intro tl heq
  cases R with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R101 => exact hne d rest rfl
      | R01 => simp [flatBits, evalRecR_R01] at heq
      | R001 => simp [flatBits, evalRecR_R001, list_pow_succ_left] at heq
      | R1 =>
          cases d with
          | succ d' => simp [flatBits, evalRecR_R1, list_pow_succ_left] at heq
          | zero =>
              simp only [flatBits, evalRecR_R1, Nat.zero_add, list_pow_one, List.cons_append, List.nil_append,
                List.cons.injEq, true_and] at heq
              exact flatBitsR_not_01_after_R1 h tl heq

private theorem flatBitsR_not_001 {R : List (TokR × ℕ)}
    (hne : ∀ d rest, R ≠ (.R001, d) :: rest) :
    ∀ tl, flatBits specR R ≠ [0, 0, 1] ++ tl := by
  intro tl heq
  cases R with
  | nil => simp [flatBits] at heq
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 => exact hne d rest rfl
      | R101 => simp [flatBits, evalRecR_R101, list_pow_succ_left] at heq
      | R1 => simp [flatBits, evalRecR_R1, list_pow_succ_left] at heq
      | R01 => simp [flatBits, evalRecR_R01] at heq

private theorem flatBitsR_inj :
    ∀ {R₁ R₂ : List (TokR × ℕ)},
      validR R₁ = true → validR R₂ = true →
      flatBits specR R₁ = flatBits specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], (t₂, d₂) :: rest₂, _, _, heq => by
      cases t₂ <;> simp [flatBits, evalRecR_R101, evalRecR_R1, evalRecR_R001, evalRecR_R01, list_pow_succ_left] at heq
  | (t₁, d₁) :: rest₁, [], _, _, heq => by
      cases t₁ <;> simp [flatBits, evalRecR_R101, evalRecR_R1, evalRecR_R001, evalRecR_R01, list_pow_succ_left] at heq
  | (t₁, d₁) :: rest₁, (t₂, d₂) :: rest₂, h1, h2, heq => by
      have ht1 := validR_tail h1
      have ht2 := validR_tail h2
      cases t₁ with
      | R01 =>
          have hd1 := validR_R01_zero h1; subst hd1
          cases t₂ with
          | R01 =>
              have hd2 := validR_R01_zero h2; subst hd2
              simp [flatBits, evalRecR_R01] at heq
              rw [flatBitsR_inj ht1 ht2 heq]
          | R101 => simp [flatBits, evalRecR_R01, evalRecR_R101, list_pow_succ_left] at heq
          | R1 => simp [flatBits, evalRecR_R01, evalRecR_R1, list_pow_succ_left] at heq
          | R001 => simp [flatBits, evalRecR_R01, evalRecR_R001, list_pow_succ_left] at heq
      | R001 =>
          have hne1 : ∀ d rs, rest₁ ≠ (.R001, d) :: rs := by intro d rs hr; subst hr; simp [validR] at h1
          cases t₂ with
          | R001 =>
              have hne2 : ∀ d rs, rest₂ ≠ (.R001, d) :: rs := by intro d rs hr; subst hr; simp [validR] at h2
              simp only [flatBits, evalRecR_R001] at heq
              obtain ⟨rfl, htail⟩ := pow_eq_of_not_pfx (by decide)
                (flatBitsR_not_001 hne1) (flatBitsR_not_001 hne2) heq
              rw [flatBitsR_inj ht1 ht2 htail]
          | R101 => simp [flatBits, evalRecR_R001, evalRecR_R101, list_pow_succ_left] at heq
          | R1 => simp [flatBits, evalRecR_R001, evalRecR_R1, list_pow_succ_left] at heq
          | R01 => simp [flatBits, evalRecR_R001, evalRecR_R01, list_pow_succ_left] at heq
      | R101 =>
          have hne1 : ∀ d rs, rest₁ ≠ (.R101, d) :: rs := by intro d rs hr; subst hr; simp [validR] at h1
          cases t₂ with
          | R101 =>
              have hne2 : ∀ d rs, rest₂ ≠ (.R101, d) :: rs := by intro d rs hr; subst hr; simp [validR] at h2
              simp only [flatBits, evalRecR_R101] at heq
              obtain ⟨rfl, htail⟩ := pow_eq_of_not_pfx (by decide)
                (flatBitsR_not_101 ht1 hne1) (flatBitsR_not_101 ht2 hne2) heq
              rw [flatBitsR_inj ht1 ht2 htail]
          | R1 =>
              have h02 : validR ((.R1, 0) :: rest₂) = true := by
                cases rest₂ with
                | nil => rfl
                | cons r2 rs => rcases r2 with ⟨t, d⟩; cases t <;> simp [validR] at h2 ⊢ <;> exact h2
              have hcnt := congrArg countLeadingR1 heq
              have hl : countLeadingR1 (flatBits specR ((.R101, d₁) :: rest₁)) = 0 := by
                rw [flatBits, evalRecR_R101, list_pow_succ_left]; rfl
              have hr : countLeadingR1 (flatBits specR ((.R1, d₂) :: rest₂)) = d₂ + 1 := by
                rw [flatBits, evalRecR_R1,
                    countLeadingR1_pow1 d₂ (flatBitsR_not_01_after_R1 h02),
                    countLeadingR1_eq_zero_after_R1 h02]
              rw [hl, hr] at hcnt; omega
          | R001 => simp [flatBits, evalRecR_R101, evalRecR_R001, list_pow_succ_left] at heq
          | R01 => simp [flatBits, evalRecR_R101, evalRecR_R01, list_pow_succ_left] at heq
      | R1 =>
          have h01 : validR ((.R1, 0) :: rest₁) = true := by
            cases rest₁ with
            | nil => rfl
            | cons r2 rs => rcases r2 with ⟨t, d⟩; cases t <;> simp [validR] at h1 ⊢ <;> exact h1
          cases t₂ with
          | R101 =>
              have hcnt := congrArg countLeadingR1 heq
              have hl : countLeadingR1 (flatBits specR ((.R1, d₁) :: rest₁)) = d₁ + 1 := by
                rw [flatBits, evalRecR_R1,
                    countLeadingR1_pow1 d₁ (flatBitsR_not_01_after_R1 h01),
                    countLeadingR1_eq_zero_after_R1 h01]
              have hr : countLeadingR1 (flatBits specR ((.R101, d₂) :: rest₂)) = 0 := by
                rw [flatBits, evalRecR_R101, list_pow_succ_left]; rfl
              rw [hl, hr] at hcnt; omega
          | R1 =>
              have h02 : validR ((.R1, 0) :: rest₂) = true := by
                cases rest₂ with
                | nil => rfl
                | cons r2 rs => rcases r2 with ⟨t, d⟩; cases t <;> simp [validR] at h2 ⊢ <;> exact h2
              have hcnt := congrArg countLeadingR1 heq
              have hl : countLeadingR1 (flatBits specR ((.R1, d₁) :: rest₁)) = d₁ + 1 := by
                rw [flatBits, evalRecR_R1,
                    countLeadingR1_pow1 d₁ (flatBitsR_not_01_after_R1 h01),
                    countLeadingR1_eq_zero_after_R1 h01]
              have hr : countLeadingR1 (flatBits specR ((.R1, d₂) :: rest₂)) = d₂ + 1 := by
                rw [flatBits, evalRecR_R1,
                    countLeadingR1_pow1 d₂ (flatBitsR_not_01_after_R1 h02),
                    countLeadingR1_eq_zero_after_R1 h02]
              rw [hl, hr] at hcnt
              have hd : d₁ = d₂ := by omega
              subst hd
              simp only [flatBits, evalRecR_R1] at heq
              rw [flatBitsR_inj ht1 ht2 (List.append_cancel_left heq)]
          | R001 => simp [flatBits, evalRecR_R1, evalRecR_R001, list_pow_succ_left] at heq
          | R01 => simp [flatBits, evalRecR_R1, evalRecR_R01, list_pow_succ_left] at heq

private theorem encR_inj {R₁ R₂ : List (TokR × ℕ)}
    (h1 : validR R₁ = true) (h2 : validR R₂ = true)
    (heq : encCounterHalf specR R₁ = encCounterHalf specR R₂) : R₁ = R₂ := by
  rw [encCounterHalf_eq_flatBits, encCounterHalf_eq_flatBits] at heq
  exact flatBitsR_inj h1 h2 (eq_of_append_default_eq_end1 (flatBitsR_last h1) (flatBitsR_last h2) heq)

theorem evalListCounterCfg_inj (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (hv₁ : sys.validState s₁ = true) (hv₂ : sys.validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [sys, validState, Bool.and_eq_true] at hv₁ hv₂
  have hq := congrArg Cfg.q heq
  cases m₁ <;> cases m₂ <;> simp [evalListCounterCfg] at hq heq
  · rcases heq with ⟨hhd, hL, htl⟩
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR R₁),
          ← listblank_cons_head_tail (encCounterHalf specR R₂), hhd, htl]
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · rcases heq with ⟨hhd, htl, hR⟩
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specL L₁),
          ← listblank_cons_head_tail (encCounterHalf specL L₂), hhd, htl]
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · rcases heq with ⟨hhd, htl, hR⟩
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specL L₁),
          ← listblank_cons_head_tail (encCounterHalf specL L₂), hhd, htl]
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 (cons_inj_lb hR).2]

-- True Cantor cylinder-exclusion nowhere density (`IsTrulyNowhereDenseFamily`, `GLC-3`) on `R` via `NoFactor [0, 0, 0, 1]`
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

private theorem no0001_encR : ∀ (R : List (TokR × ℕ)) (pos : ℕ),
    ¬((encCounterHalf specR R).nth pos = 0 ∧
      (encCounterHalf specR R).nth (pos + 1) = 0 ∧
      (encCounterHalf specR R).nth (pos + 2) = 0 ∧
      (encCounterHalf specR R).nth (pos + 3) = 1)
  | [], pos => by
      intro ⟨_, _, _, h3⟩
      have h0 : (default : ListBlank (Fin 2)).nth (pos + 3) = 0 := rfl
      rw [encR_nil, h0] at h3; cases h3
  | (.R101, d) :: Rs, pos => by rw [encR_R101]; exact no0001_pow101 d (no0001_encR Rs) pos
  | (.R1, d) :: Rs, pos => by rw [encR_R1]; exact no0001_pow1 d (no0001_encR Rs) pos
  | (.R001, d) :: Rs, pos => by rw [encR_R001]; exact no0001_pow001 d (no0001_encR Rs) pos
  | (.R01, _) :: Rs, pos => by rw [encR_R01]; exact no0001_cons01 (no0001_encR Rs) pos

theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specR s.R) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  have h3 := hmatch 3 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  exact no0001_encR s.R pos ⟨h0, h1, h2, h3⟩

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

private theorem step_mAR_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> (default : ListBlank (Fin 2))) 3 =
      some (l <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    default_head_lb, default_tail_lb, zero_cons_default_lb]

private theorem step_mAR_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((1 : Fin 2) >> r)) 1 =
      some (((0 : Fin 2) >> l) {{0}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mAR_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) 4 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> l) {{0}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mAR_001 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 3 =
      some (l <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mCL_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{2}} r) 1 =
      some (((1 : Fin 2) >> l) {{0}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mCL_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{2}} r) 1 =
      some (l <{{3}} ((1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_00 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> r)) 2 =
      some (l <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> r)) 3 =
      some (l <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_011_fused (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> r)) 8 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) {{0}}> r) := by
  have h1 : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> r)) 4 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> l) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) := by
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  exact ms_add h1 (step_mAR_01 ((1 : Fin 2) >> (0 : Fin 2) >> l) r)

private theorem step_mDL_100 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> r)) 3 =
      some (l <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_1010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> r)) 4 =
      some (l <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_1011 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> r)) 5 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> l) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_mDL_11_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h,
      multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> r)) 1 = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  refine ⟨((1 : Fin 2) >> l) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> r), ?_, ?_⟩
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · simp [step, target_tm, ListBlank.head_cons]

/-- Sweep 1: Inductive rightward `mAR` sweep across `[1]^(d+1)` (`d + 1` raw steps). -/
theorem step_mAR_R1 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (l {{0}}> ((([1] : List (Fin 2)) ^ (d + 1)) +> r)) (d + 1) =
      some ((((([0] : List (Fin 2)) ^ (d + 1)) +> l)) {{0}}> r) := by
  induction d generalizing l with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, ListBlank.append]
      exact step_mAR_1 l r
  | succ d ih =>
      rw [list_pow_succ_left ([1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 := step_mAR_1 l ((([1] : List (Fin 2)) ^ (d + 1)) +> r)
      have h2 := ih ((0 : Fin 2) >> l)
      have hpow : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> l) =
          (([0] : List (Fin 2)) ^ (d + 2)) +> l := by
        rw [show (0 : Fin 2) >> l = [0] +> l from rfl, ← append_assoc_lb,
            show ([0] : List (Fin 2)) ^ (d + 2) = ([0] ^ (d + 1)) ++ [0] by
              have := list_pow_add ([0] : List (Fin 2)) (d + 1) 1; simpa [list_pow_one] using this]
      rw [hpow] at h2
      have hm := ms_add h1 h2
      rwa [show 1 + (d + 1) = d + 1 + 1 by omega] at hm

/-- Sweep 2: Inductive rightward `mAR` sweep across `[1, 0, 1]^(d+1)` (`5 * (d + 1)` raw steps). -/
theorem step_mAR_R101 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (l {{0}}> ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) (5 * (d + 1)) =
      some ((((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l)) {{0}}> r) := by
  induction d generalizing l with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, ListBlank.append]
      exact ms_add (step_mAR_1 l ((0 : Fin 2) >> (1 : Fin 2) >> r)) (step_mAR_01 ((0 : Fin 2) >> l) r)
  | succ d ih =>
      rw [list_pow_succ_left ([1, 0, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          (l {{0}}> (([1, 0, 1] : List (Fin 2)) +> ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r))) 5 =
          some ((([1, 0, 0] : List (Fin 2)) +> l) {{0}}> ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) := by
        simpa [ListBlank.append] using
          ms_add (step_mAR_1 l ((0 : Fin 2) >> (1 : Fin 2) >> ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r)))
            (step_mAR_01 ((0 : Fin 2) >> l) ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r))
      have h2 := ih (([1, 0, 0] : List (Fin 2)) +> l)
      have hpow : (([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> (([1, 0, 0] : List (Fin 2)) +> l) =
          (([1, 0, 0] : List (Fin 2)) ^ (d + 2)) +> l := by
        rw [← append_assoc_lb, show ([1, 0, 0] : List (Fin 2)) ^ (d + 2) =
          ([1, 0, 0] ^ (d + 1)) ++ [1, 0, 0] by
            have := list_pow_add ([1, 0, 0] : List (Fin 2)) (d + 1) 1; simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 5 * (d + 1 + 1) = 5 + 5 * (d + 1) by omega]
      exact ms_add h1 h2

/-- Sweep 3: Inductive leftward `mCL` sweep across `[1, 0, 0]^(d+1)` (`3 * (d + 1)` raw steps). -/
theorem step_mCL_L100 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ((((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l)) <{{2}} r) (3 * (d + 1)) =
      some (l <{{2}} ((([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) := by
  induction d generalizing r with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, ListBlank.append]
      exact ms_add (step_mCL_1 ((0 : Fin 2) >> (0 : Fin 2) >> l) r) (step_mDL_00 l r)
  | succ d ih =>
      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          ((([1, 0, 0] : List (Fin 2)) +> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l)) <{{2}} r) 3 =
          some ((((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l)) <{{2}} (([1, 0, 1] : List (Fin 2)) +> r)) := by
        simpa [ListBlank.append] using
          ms_add (step_mCL_1 ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l)) r)
            (step_mDL_00 ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l) r)
      have h2 := ih (([1, 0, 1] : List (Fin 2)) +> r)
      have hpow : (([1, 0, 1] : List (Fin 2)) ^ (d + 1)) +> (([1, 0, 1] : List (Fin 2)) +> r) =
          (([1, 0, 1] : List (Fin 2)) ^ (d + 2)) +> r := by
        rw [← append_assoc_lb, show ([1, 0, 1] : List (Fin 2)) ^ (d + 2) =
          ([1, 0, 1] ^ (d + 1)) ++ [1, 0, 1] by
            have := list_pow_add ([1, 0, 1] : List (Fin 2)) (d + 1) 1; simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 3 * (d + 1 + 1) = 3 + 3 * (d + 1) by omega]
      exact ms_add h1 h2

/-- Sweep 4: Inductive leftward `mDL` sweep across `0 >> [1, 0, 0]^(d+1)` (`3 * (d + 1)` raw steps). -/
theorem step_mDL_0_L100 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l)) <{{3}} ((1 : Fin 2) >> r)) (3 * (d + 1)) =
      some (((0 : Fin 2) >> l) <{{3}} ((1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r))) := by
  induction d generalizing r with
  | zero =>
      simp only [list_pow_one, Nat.zero_add, Nat.mul_one, ListBlank.append]
      exact step_mDL_010 ((0 : Fin 2) >> l) r
  | succ d ih =>
      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 : multiStep target_tm
          (((0 : Fin 2) >> (([1, 0, 0] : List (Fin 2)) +> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l))) <{{3}} ((1 : Fin 2) >> r)) 3 =
          some (((0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l)) <{{3}}
            ((1 : Fin 2) >> (([0, 0, 1] : List (Fin 2)) +> r))) := by
        simpa [ListBlank.append] using
          step_mDL_010 ((0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d + 1)) +> l)) r
      have h2 := ih (([0, 0, 1] : List (Fin 2)) +> r)
      have hpow : (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> (([0, 0, 1] : List (Fin 2)) +> r) =
          (([0, 0, 1] : List (Fin 2)) ^ (d + 2)) +> r := by
        rw [← append_assoc_lb, show ([0, 0, 1] : List (Fin 2)) ^ (d + 2) =
          ([0, 0, 1] ^ (d + 1)) ++ [0, 0, 1] by
            have := list_pow_add ([0, 0, 1] : List (Fin 2)) (d + 1) 1; simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 3 * (d + 1 + 1) = 3 + 3 * (d + 1) by omega]
      exact ms_add h1 h2

-- ============================================================================
-- Section 6: Composable `Local_HalfUpdate` & `Local_UnifiedJBLU` Helper Lemmas
-- ============================================================================

/-- Parameterized `Local_HalfUpdate` carrying exact `v.length ≤ u.length + slack` for easy prefix composition. -/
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
private theorem hu_pushZ (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ wr, HalfUpdS specL L (pushZ k L) 0 wr false 1 ∧ wr ≤ k + 1 := by
  cases L with
  | nil => exact ⟨0, Or.inl ⟨[], [], [], rfl, rfl, by simp, rfl, rfl, rfl⟩, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z =>
          refine ⟨k + 1, Or.inr ⟨[], [], .Z, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z]; omega,
            by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z]; omega, by simp; omega⟩, le_refl _⟩
      | L100 =>
          refine ⟨k + 1, Or.inl ⟨[], [(.Z, k)], (.L100, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_Z], rfl⟩, le_refl _⟩
      | O =>
          refine ⟨k + 1, Or.inl ⟨[], [(.Z, k)], (.O, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_Z], rfl⟩, le_refl _⟩

private theorem hu_pushL100 (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ wr, HalfUpdS specL L (pushL100 k L) 0 wr false 2 ∧ wr ≤ 3 * (k + 1) := by
  cases L with
  | nil =>
      cases k with
      | zero =>
          exact ⟨1, Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_O], rfl⟩, by omega⟩
      | succ k' =>
          exact ⟨3 * (k' + 1) + 1, Or.inl ⟨[], [(.L100, k'), (.O, 0)], [], rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L100, recLenL_O], rfl⟩, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 =>
          refine ⟨3 * (k + 1), Or.inr ⟨[], [], .L100, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideL_L100, bodyLenL_L100]; omega,
            by simp [stackRecordBitLen, strideL_L100, bodyLenL_L100]; omega, by simp; omega⟩, le_refl _⟩
      | Z =>
          refine ⟨3 * (k + 1), Or.inl ⟨[], [(.L100, k)], (.Z, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L100], rfl⟩, le_refl _⟩
      | O =>
          refine ⟨3 * (k + 1), Or.inl ⟨[], [(.L100, k)], (.O, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_L100], rfl⟩, le_refl _⟩

private theorem hu_pushO_zero (L : List (TokL × ℕ)) :
    ∃ rd wr peel, HalfUpdS specL L (pushO 0 L) rd wr peel 2 ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧
      (peel = true → stackRecordBitLen specL (pushO 0 L) = stackRecordBitLen specL L + 1) := by
  cases L with
  | nil => exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenL_O], rfl⟩, by omega, by omega, by intro h; cases h⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 => exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], (.L100, d) :: rest, rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenL_O], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | O =>
          exact ⟨0, 1, false, Or.inr ⟨[], [], .O, d, d + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideL_O, bodyLenL_O],
            by simp [stackRecordBitLen, strideL_O, bodyLenL_O], by simp⟩,
            by omega, by omega, by intro h; cases h⟩
      | Z =>
          cases d with
          | zero => exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], (.Z, 0) :: rest, rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenL_O], rfl⟩, by omega, by omega, by intro h; cases h⟩
          | succ d' =>
              cases d' with
              | zero =>
                  obtain ⟨wr, hup, hwr⟩ := hu_pushL100 0 rest
                  have hup' := hu_prepend_src [(.Z, 1)] hup
                  refine ⟨2 + 0, wr, false, ?_, by omega, by omega, by intro h; cases h⟩
                  simpa [pushO, stackRecordBitLen, recLenL_Z] using hup'
              | succ d2 =>
                  refine ⟨2, 3, true, Or.inr ⟨[], [(.L100, 0)], .Z, d2 + 2, d2, rest, rfl, rfl, by decide, by simp,
                    by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z],
                    by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z, recLenL_L100],
                    by simp⟩, by omega, by omega, ?_⟩
                  intro _; simp [pushO, stackRecordBitLen, recLenL_L100, recLenL_Z]; omega

private theorem hu_push10 (L : List (TokL × ℕ)) :
    ∃ rd wr peel, HalfUpdS specL L (push10 L) rd wr peel 2 ∧
      rd ≤ 1 ∧ wr ≤ 3 ∧
      (peel = true → stackRecordBitLen specL (push10 L) = stackRecordBitLen specL L + 2) := by
  cases L with
  | nil =>
      exact ⟨0, 1, false, Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenL_O], rfl⟩,
        by omega, by omega, by intro h; cases h⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 =>
          exact ⟨0, 2, false, Or.inl ⟨[], [(.O, 0), (.Z, 0)], (.L100, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_O, recLenL_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | O =>
          exact ⟨0, 2, false, Or.inl ⟨[], [(.O, 0), (.Z, 0)], (.O, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_O, recLenL_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | Z =>
          cases d with
          | zero =>
              obtain ⟨wr, hup, hwr⟩ := hu_pushL100 0 rest
              have hup' := hu_prepend_src [(.Z, 0)] hup
              refine ⟨1, wr, false, ?_, by omega, by omega, by intro h; cases h⟩
              simpa [push10, pushZ, pushO, stackRecordBitLen, recLenL_Z] using hup'
          | succ d' =>
              refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.L100, 0)], .Z, d' + 1, d', rest, rfl, rfl, by decide, by simp,
                  by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z],
                  by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z, recLenL_L100], rfl⟩,
                by omega, by omega, ?_⟩
              intro _; simp [push10, pushZ, pushO, stackRecordBitLen, recLenL_L100, recLenL_Z]; omega

private theorem hu_push1010 (L : List (TokL × ℕ)) :
    ∃ rd wr peel, HalfUpdS specL L (push1010 L) rd wr peel 4 ∧
      rd ≤ 1 ∧ wr ≤ 5 ∧
      (peel = true → stackRecordBitLen specL (push1010 L) = stackRecordBitLen specL L + 4) := by
  cases L with
  | nil =>
      exact ⟨0, 3, false, Or.inl ⟨[], [(.O, 0), (.Z, 0), (.O, 0)], [], rfl, rfl, by simp, rfl,
        by simp [stackRecordBitLen, recLenL_O, recLenL_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 =>
          exact ⟨0, 4, false, Or.inl ⟨[], [(.O, 0), (.Z, 0), (.O, 0), (.Z, 0)], (.L100, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_O, recLenL_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | O =>
          exact ⟨0, 4, false, Or.inl ⟨[], [(.O, 0), (.Z, 0), (.O, 0), (.Z, 0)], (.O, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenL_O, recLenL_Z], rfl⟩, by omega, by omega, by intro h; cases h⟩
      | Z =>
          cases d with
          | zero =>
              obtain ⟨wr, hup, hwr⟩ := hu_pushL100 0 rest
              have hup' := hu_prepend_src [(.Z, 0)] hup
              have h10 := hu_prepend_dst [(.O, 0), (.Z, 0)] hup'
              refine ⟨1, 2 + wr, false, ?_, by omega, by omega, by intro h; cases h⟩
              have heq : push1010 ((.Z, 0) :: rest) = [(.O, 0), (.Z, 0)] ++ pushL100 0 rest := by
                cases rest with
                | nil => rfl
                | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> rfl
              rw [heq]; simpa [stackRecordBitLen, recLenL_O, recLenL_Z] using h10
          | succ d' =>
              refine ⟨1, 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.O, 0), (.Z, 0), (.L100, 0)], .Z, d' + 1, d', rest, rfl, rfl, by decide, by simp,
                  by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z],
                  by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z, recLenL_O, recLenL_Z, recLenL_L100], rfl⟩,
                by omega, by omega, ?_⟩
              intro _
              simp [push1010, push10, pushZ, pushO, stackRecordBitLen, recLenL_O, recLenL_Z, recLenL_L100]; omega

-- Right-side `HalfUpdS` summaries
private theorem hu_pushR101 (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdS specR R (pushR101 k R) 0 (3 * (k + 1)) false 1 := by
  cases R with
  | nil => exact Or.inl ⟨[], [(.R101, k)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenR_R101], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R101 =>
          exact Or.inr ⟨[], [], .R101, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideR_R101, bodyLenR_R101]; omega,
            by simp [stackRecordBitLen, strideR_R101, bodyLenR_R101]; omega, by simp; omega⟩
      | R1 =>
          exact Or.inl ⟨[], [(.R101, k)], (.R1, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R101], rfl⟩
      | R001 =>
          exact Or.inl ⟨[], [(.R101, k)], (.R001, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R101], rfl⟩
      | R01 =>
          exact Or.inl ⟨[], [(.R101, k)], (.R01, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R101], rfl⟩

private theorem hu_pushR001 (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdS specR R (pushR001 k R) 0 (3 * (k + 1)) false 1 := by
  cases R with
  | nil => exact Or.inl ⟨[], [(.R001, k)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenR_R001], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 =>
          exact Or.inr ⟨[], [], .R001, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideR_R001, bodyLenR_R001]; omega,
            by simp [stackRecordBitLen, strideR_R001, bodyLenR_R001]; omega, by simp; omega⟩
      | R101 =>
          exact Or.inl ⟨[], [(.R001, k)], (.R101, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R001], rfl⟩
      | R1 =>
          exact Or.inl ⟨[], [(.R001, k)], (.R1, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R001], rfl⟩
      | R01 =>
          exact Or.inl ⟨[], [(.R001, k)], (.R01, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R001], rfl⟩

private theorem hu_pushR1 (k : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr, HalfUpdS specR R (pushR1 k R) rd wr false 1 ∧ rd ≤ 2 ∧ wr ≤ k + 3 ∧
      stackRecordBitLen specR (pushR1 k R) = stackRecordBitLen specR R + (k + 1) := by
  cases R with
  | nil =>
      exact ⟨0, k + 1, Or.inl ⟨[], [(.R1, k)], [], rfl, rfl, by simp, rfl,
        by simp [stackRecordBitLen, recLenR_R1], rfl⟩, by omega, by omega,
        by simp [pushR1, stackRecordBitLen, recLenR_R1]⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          exact ⟨0, k + 1, Or.inr ⟨[], [], .R1, d, d + k + 1, rest, rfl, rfl, by decide, by simp,
            by simp [stackRecordBitLen, strideR_R1, bodyLenR_R1]; omega,
            by simp [stackRecordBitLen, strideR_R1, bodyLenR_R1]; omega, by simp; omega⟩,
            by omega, by omega, by simp [pushR1, stackRecordBitLen, recLenR_R1]; omega⟩
      | R01 =>
          have h101 := hu_pushR101 0 rest
          have hlen101 : stackRecordBitLen specR (pushR101 0 rest) = stackRecordBitLen specR rest + 3 := by
            cases rest with
            | nil => simp [pushR101, stackRecordBitLen, recLenR_R101]
            | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [pushR101, stackRecordBitLen, recLenR_R101] <;> omega
          cases k with
          | zero =>
              have hup := hu_prepend_src [(.R01, d)] h101
              exact ⟨2, 3, by simpa [pushR1, stackRecordBitLen, recLenR_R01] using hup,
                by omega, by omega, by simp [pushR1, stackRecordBitLen, recLenR_R01, hlen101]; omega⟩
          | succ k' =>
              have hup := hu_prepend_dst [(.R1, k')] (hu_prepend_src [(.R01, d)] h101)
              -- Notice `u = [(.R01, d)]` (len 1), `v` has len ≤ 2 ≤ 1 + 1! Check slack cleanly:
              cases rest with
              | nil =>
                  exact ⟨2, k' + 4, Or.inl ⟨[(.R01, d)], [(.R1, k'), (.R101, 0)], [], rfl, rfl, by simp,
                    by simp [stackRecordBitLen, recLenR_R01],
                    by simp [stackRecordBitLen, recLenR_R1, recLenR_R101], rfl⟩,
                    by omega, by omega, by simp [pushR1, pushR101, stackRecordBitLen, recLenR_R1, recLenR_R101, recLenR_R01]; omega⟩
              | cons r2 rs =>
                  rcases r2 with ⟨t2, d2⟩
                  cases t2 with
                  | R101 =>
                      exact ⟨2, k' + 4, Or.inr ⟨[(.R01, d)], [(.R1, k')], .R101, d2, d2 + 1, rs, rfl, rfl, by decide, by simp,
                        by simp [stackRecordBitLen, recLenR_R01, strideR_R101, bodyLenR_R101],
                        by simp [stackRecordBitLen, recLenR_R1, strideR_R101, bodyLenR_R101], by simp⟩,
                        by omega, by omega, by simp [pushR1, pushR101, stackRecordBitLen, recLenR_R1, recLenR_R101, recLenR_R01]; omega⟩
                  | R1 =>
                      exact ⟨2, k' + 4, Or.inl ⟨[(.R01, d)], [(.R1, k'), (.R101, 0)], (.R1, d2) :: rs, rfl, rfl, by simp,
                        by simp [stackRecordBitLen, recLenR_R01],
                        by simp [stackRecordBitLen, recLenR_R1, recLenR_R101], rfl⟩,
                        by omega, by omega, by simp [pushR1, pushR101, stackRecordBitLen, recLenR_R1, recLenR_R101, recLenR_R01]; omega⟩
                  | R001 =>
                      exact ⟨2, k' + 4, Or.inl ⟨[(.R01, d)], [(.R1, k'), (.R101, 0)], (.R001, d2) :: rs, rfl, rfl, by simp,
                        by simp [stackRecordBitLen, recLenR_R01],
                        by simp [stackRecordBitLen, recLenR_R1, recLenR_R101], rfl⟩,
                        by omega, by omega, by simp [pushR1, pushR101, stackRecordBitLen, recLenR_R1, recLenR_R101, recLenR_R01]; omega⟩
                  | R01 =>
                      exact ⟨2, k' + 4, Or.inl ⟨[(.R01, d)], [(.R1, k'), (.R101, 0)], (.R01, d2) :: rs, rfl, rfl, by simp,
                        by simp [stackRecordBitLen, recLenR_R01],
                        by simp [stackRecordBitLen, recLenR_R1, recLenR_R101], rfl⟩,
                        by omega, by omega, by simp [pushR1, pushR101, stackRecordBitLen, recLenR_R1, recLenR_R101, recLenR_R01]; omega⟩
      | R101 =>
          exact ⟨0, k + 1, Or.inl ⟨[], [(.R1, k)], (.R101, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R1], rfl⟩, by omega, by omega,
            by simp [pushR1, stackRecordBitLen, recLenR_R1]; omega⟩
      | R001 =>
          exact ⟨0, k + 1, Or.inl ⟨[], [(.R1, k)], (.R001, d) :: rest, rfl, rfl, by simp, rfl,
            by simp [stackRecordBitLen, recLenR_R1], rfl⟩, by omega, by omega,
            by simp [pushR1, stackRecordBitLen, recLenR_R1]; omega⟩

private theorem stackLen_pushR101 (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushR101 k R) = stackRecordBitLen specR R + 3 * (k + 1) := by
  cases R with
  | nil => simp [pushR101, stackRecordBitLen, recLenR_R101]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushR101, stackRecordBitLen, recLenR_R101] <;> omega

-- `pushR101 k (pushR1 3 R)` and `pushR001 k ((.R01, 0) :: pushR1 1 R)` direct `HalfUpdS`:
private theorem pushR101_pushR1_3 (k : ℕ) (R : List (TokR × ℕ)) :
    pushR101 k (pushR1 3 R) = [(.R101, k)] ++ pushR1 3 R := by
  cases R with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> rfl

private theorem pushR001_R01_pushR1 (k : ℕ) (R : List (TokR × ℕ)) :
    pushR001 k ((.R01, 0) :: pushR1 1 R) = [(.R001, k), (.R01, 0)] ++ pushR1 1 R := rfl

private def UnifiedJBLU_DL {Γ TokL TokR : Type*}
    (specL : CounterRecordSpec Γ TokL) (specR : CounterRecordSpec Γ TokR)
    (isRight isRight' : Bool) (cL cR cL' cR' : ℕ)
    (L L' : List (TokL × ℕ)) (R R' : List (TokR × ℕ)) (n : ℕ) : Prop :=
  1 ≤ n ∧
  ∃ rdL wrL rdR wrR peelL,
    Local_HalfUpdate specL L L' rdL wrL peelL ∧
    Local_HalfUpdate specR R R' rdR wrR false ∧
    rdL + rdR ≤ n + 16 ∧
    wrL + wrR ≤ n + 16 ∧
    (peelL = true →
      isRight = false ∧ isRight' = true ∧
      cL + cR + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
        cL' + cR' + stackRecordBitLen specL L' + stackRecordBitLen specR R')

private theorem jblu_of_dl {Γ TokL TokR : Type*}
    {specL : CounterRecordSpec Γ TokL} {specR : CounterRecordSpec Γ TokR}
    {isRight isRight' : Bool} {cL cR cL' cR' : ℕ}
    {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)} {n : ℕ}
    (h : UnifiedJBLU_DL specL specR isRight isRight' cL cR cL' cR' L L' R R' n) :
    Local_UnifiedJBLU specL specR isRight isRight' cL cR cL' cR' L L' R R' n := by
  rcases h with ⟨hn, rdL, wrL, rdR, wrR, pL, hL, hR, hrd, hwr, hcond⟩
  exact ⟨hn, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, by simp,
    fun hp => Or.inr (hcond hp), fun h => Bool.noConfusion h⟩

private theorem jblu_dl_no_peel {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR sL sR : ℕ}
    (hn : 1 ≤ n)
    (hL : HalfUpdS specL L L' rdL wrL false sL) (hsL : sL ≤ 4)
    (hR : HalfUpdS specR R R' rdR wrR false sR) (hsR : sR ≤ 4)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16) :
    UnifiedJBLU_DL specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, false,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    hrd, hwr, fun h => Bool.noConfusion h⟩

private theorem jblu_dl_peelL_flip {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR sL sR : ℕ} {pL : Bool}
    (hn : 1 ≤ n) (hflip : (!isRightMode m && isRightMode m') = true)
    (hL : HalfUpdS specL L L' rdL wrL pL sL) (hsL : sL ≤ 4)
    (hR : HalfUpdS specR R R' rdR wrR false sR) (hsR : sR ≤ 4)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (htot : cushionL m + cushionR m + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
            cushionL m' + cushionR m' + stackRecordBitLen specL L' + stackRecordBitLen specR R') :
    UnifiedJBLU_DL specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, pL,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    hrd, hwr, fun _ =>
      ⟨(by simp at hflip; exact hflip.1), (by simp at hflip; exact hflip.2), htot⟩⟩

private theorem jblu_dl_peelL_flip_cond {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR sL sR : ℕ} {pL : Bool}
    (hn : 1 ≤ n) (hflip : (!isRightMode m && isRightMode m') = true)
    (hL : HalfUpdS specL L L' rdL wrL pL sL) (hsL : sL ≤ 4)
    (hR : HalfUpdS specR R R' rdR wrR false sR) (hsR : sR ≤ 4)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (htot : pL = true →
            cushionL m + cushionR m + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
            cushionL m' + cushionR m' + stackRecordBitLen specL L' + stackRecordBitLen specR R') :
    UnifiedJBLU_DL specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, pL,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    hrd, hwr, fun hp =>
      ⟨(by simp at hflip; exact hflip.1), (by simp at hflip; exact hflip.2), htot hp⟩⟩

private theorem jblu_no_peel {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR sL sR : ℕ}
    (hn : 1 ≤ n)
    (hL : HalfUpdS specL L L' rdL wrL false sL) (hsL : sL ≤ 4)
    (hR : HalfUpdS specR R R' rdR wrR false sR) (hsR : sR ≤ 4)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16) :
    Local_UnifiedJBLU specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, false, false,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    hrd, hwr, by decide, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

private theorem jblu_peelL_grow {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR sL sR : ℕ} {pL : Bool}
    (hn : 1 ≤ n)
    (hL : HalfUpdS specL L L' rdL wrL pL sL) (hsL : sL ≤ 4)
    (hR : HalfUpdS specR R R' rdR wrR false sR) (hsR : sR ≤ 4)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hgrow : pL = true → stackRecordBitLen specL L < stackRecordBitLen specL L') :
    Local_UnifiedJBLU specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, pL, false,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    hrd, hwr, by simp, fun hp => Or.inl (by simp [cushionL]; exact hgrow hp), fun h => Bool.noConfusion h⟩

private theorem jblu_peelL_flip {m m' : ListCounterMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR sL sR : ℕ} {pL : Bool}
    (hn : 1 ≤ n) (hflip : (!isRightMode m && isRightMode m') = true)
    (hL : HalfUpdS specL L L' rdL wrL pL sL) (hsL : sL ≤ 4)
    (hR : HalfUpdS specR R R' rdR wrR false sR) (hsR : sR ≤ 4)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (htot : cushionL m + cushionR m + stackRecordBitLen specL L + stackRecordBitLen specR R ≤
            cushionL m' + cushionR m' + stackRecordBitLen specL L' + stackRecordBitLen specR R') :
    Local_UnifiedJBLU specL specR (isRightMode m) (isRightMode m')
      (cushionL m) (cushionR m) (cushionL m') (cushionR m') L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, pL, false,
    halfUpd_of_slack hL hsL, halfUpd_of_slack hR hsR,
    hrd, hwr, by simp, fun _ =>
      Or.inr ⟨(by simp at hflip; exact hflip.1), (by simp at hflip; exact hflip.2), htot⟩, fun h => Bool.noConfusion h⟩

-- ============================================================================
-- Section 7: Step Soundness (`Local_UnifiedJBLU` + TM `multiStep`) & Halt Fidelity
-- ============================================================================

private theorem step_sound_mAR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hL : validL L = true) (hR : validR R = true)
    (hs : sys.stepMacro ⟨.mAR, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      Local_UnifiedJBLU specL specR (isRightMode .mAR) (isRightMode s'.mode)
        (cushionL .mAR) (cushionR .mAR) (cushionL s'.mode) (cushionR s'.mode)
        L s'.L R s'.R k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mAR, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp [sys, stepMacro] at hs; subst hs
      refine ⟨by simp [sys, validState, hL, validR], 3,
        jblu_no_peel (by decide) (hu_self specL L) (by decide)
          (show HalfUpdS specR [] [(.R1, 0)] 0 1 false 1 from
            Or.inl ⟨[], [(.R1, 0)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenR_R1], rfl⟩)
          (by decide) (by omega) (by omega), ?_⟩
      simpa [evalListCounterCfg, encR_nil, encR_R1, Nat.zero_add, list_pow_one, ListBlank.append] using
        step_mAR_nil (encCounterHalf specL L)
  | cons f Rt =>
      have hRt := validR_tail hR
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          simp [sys, stepMacro] at hs; subst hs
          obtain ⟨wr, hupL, hwrL⟩ := hu_pushZ d L
          refine ⟨by simp [sys, validState, validL_pushZ d hL, hRt], d + 1,
            jblu_no_peel (by omega) hupL (by decide)
              (by simpa [stackRecordBitLen, recLenR_R1] using hu_pop_prefix specR [(.R1, d)] Rt)
              (by decide) (by omega) (by omega), ?_⟩
          simp only [evalListCounterCfg, encR_R1, encL_pushZ]
          exact step_mAR_R1 d (encCounterHalf specL L) (encCounterHalf specR Rt)
      | R01 =>
          simp [sys, stepMacro] at hs; subst hs
          obtain ⟨rdL, wrL, pL, hupL, hrdL, hwrL, hgrow⟩ := hu_push10 L
          refine ⟨by simp [sys, validState, validL_push10 hL, hRt], 4,
            jblu_peelL_grow (by decide) hupL (by decide)
              (by simpa [stackRecordBitLen, recLenR_R01] using hu_pop_prefix specR [(.R01, d)] Rt)
              (by decide) (by omega) (by omega) (fun hp => by dsimp only; have := hgrow hp; omega), ?_⟩
          simp only [evalListCounterCfg, encR_R01, encL_push10]
          exact step_mAR_01 (encCounterHalf specL L) (encCounterHalf specR Rt)
      | R101 =>
          simp [sys, stepMacro] at hs; subst hs
          obtain ⟨wrL, hupL, hwrL⟩ := hu_pushL100 d L
          refine ⟨by simp [sys, validState, validL_pushL100 d hL, hRt], 5 * (d + 1),
            jblu_no_peel (by omega) hupL (by decide)
              (by simpa [stackRecordBitLen, recLenR_R101] using hu_pop_prefix specR [(.R101, d)] Rt)
              (by decide) (by omega) (by omega), ?_⟩
          simp only [evalListCounterCfg, encR_R101, encL_pushL100]
          exact step_mAR_R101 d (encCounterHalf specL L) (encCounterHalf specR Rt)
      | R001 =>
          cases d with
          | zero =>
              simp [sys, stepMacro] at hs; subst hs
              obtain ⟨rdR, wrR, hupR, hrdR, hwrR, _⟩ := hu_pushR1 1 Rt
              have hupR' := hu_prepend_src [(.R001, 0)] hupR
              refine ⟨by simp [sys, validState, hL, validR_pushR1 1 hRt], 3,
                jblu_no_peel (by decide) (hu_self specL L) (by decide)
                  (by simpa [stackRecordBitLen, recLenR_R001] using hupR')
                  (by decide) (by omega) (by omega), ?_⟩
              simp only [evalListCounterCfg, encR_R001, Nat.zero_add, list_pow_one, encR_pushR1, ListBlank.append,
                show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide]
              exact step_mAR_001 (encCounterHalf specL L) (encCounterHalf specR Rt)
          | succ d' =>
              simp [sys, stepMacro] at hs; subst hs
              have hR' : validR ((.R1, 1) :: (.R001, d') :: Rt) = true := by
                have hv : validR ((.R001, d') :: Rt) = true := by
                  cases Rt with
                  | nil => rfl
                  | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> simp [validR] at hR ⊢ <;> exact hR
                simp [validR, hv]
              refine ⟨by simp [sys, validState, hL, hR'], 3, ?_, ?_⟩
              · refine ⟨by decide, 0, 0, 3, 2, false, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                  halfUpd_of_slack (hu_self specL L) (by decide),
                  Or.inr ⟨[], [(.R1, 1)], .R001, d' + 1, d', Rt, rfl, rfl, by decide, by simp,
                    by simp [stackRecordBitLen, strideR_R001, bodyLenR_R001],
                    by simp [stackRecordBitLen, strideR_R001, bodyLenR_R001, recLenR_R1], rfl⟩,
                  by omega, by omega, by simp, fun h => Bool.noConfusion h, ?_⟩
                intro _
                refine Or.inr ⟨rfl, rfl, ?_⟩
                simp only [cushionL, cushionR, stackRecordBitLen, recLenR_R1, recLenR_R001]; omega
              · simp only [evalListCounterCfg, encR_R001, encR_R1]
                rw [list_pow_succ_left ([0, 0, 1] : List (Fin 2)) (d' + 1), append_assoc_lb]
                simp only [show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                exact step_mAR_001 (encCounterHalf specL L) ((([0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR Rt)

private theorem step_sound_mDL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hL : validL L = true) (hR : validR R = true)
    (hs : stepDL L R = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      UnifiedJBLU_DL specL specR (isRightMode .mDL) (isRightMode s'.mode)
        (cushionL .mDL) (cushionR .mDL) (cushionL s'.mode) (cushionR s'.mode)
        L s'.L R s'.R k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mDL, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases L with
  | nil =>
      simp [stepDL] at hs; subst hs
      refine ⟨by simp [sys, validState, validL, validR_pushR101 0 hR], 2,
        jblu_dl_no_peel (by decide) (hu_self specL []) (by decide) (hu_pushR101 0 R) (by decide)
          (by omega) (by omega), ?_⟩
      simp only [evalListCounterCfg, encL_nil, encR_pushR101, Nat.zero_add, list_pow_one, ListBlank.append]
      simpa [zero_cons_default_lb] using step_mDL_00 default (encCounterHalf specR R)
  | cons f0 rest0 =>
      have h0 := validL_tail hL
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | L100 =>
          cases d0 with
          | zero =>
              simp [stepDL] at hs; subst hs
              obtain ⟨rdR, wrR, hupR, hrdR, hwrR, _⟩ := hu_pushR1 3 R
              refine ⟨by simp [sys, validState, h0, validR_pushR1 3 hR], 3,
                jblu_dl_no_peel (by decide)
                  (by simpa [stackRecordBitLen, recLenL_L100] using hu_pop_prefix specL [(.L100, 0)] rest0)
                  (by decide) hupR (by decide) (by omega) (by omega), ?_⟩
              simp only [evalListCounterCfg, encL_L100, Nat.zero_add, list_pow_one, encR_pushR1,
                show ([1] : List (Fin 2)) ^ 4 = [1, 1, 1, 1] by decide, ListBlank.append]
              exact step_mDL_100 (encCounterHalf specL rest0) (encCounterHalf specR R)
          | succ d0' =>
              simp [stepDL] at hs; subst hs
              obtain ⟨rdR, wrR, hupR, hrdR, hwrR, _⟩ := hu_pushR1 3 R
              have hupR' := hu_prepend_dst [(.R101, d0')] hupR
              rw [← pushR101_pushR1_3 d0' R] at hupR'
              refine ⟨by simp [sys, validState, h0, validR_pushR101 d0' (validR_pushR1 3 hR)], 3 * (d0' + 2),
                jblu_dl_no_peel (by omega)
                  (by simpa [stackRecordBitLen, recLenL_L100] using hu_pop_prefix specL [(.L100, d0' + 1)] rest0)
                  (by decide)
                  (by simpa [stackRecordBitLen, recLenR_R101] using hupR')
                  (by decide) (by omega) (by omega), ?_⟩
              simp only [evalListCounterCfg, encL_L100, encR_pushR101, encR_pushR1]
              rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d0' + 1), append_assoc_lb,
                  show 3 * (d0' + 2) = 3 + 3 * (d0' + 1) by omega]
              have h1 := step_mDL_100 ((([1, 0, 0] : List (Fin 2)) ^ (d0' + 1)) +> encCounterHalf specL rest0)
                (encCounterHalf specR R)
              have h2 := step_mCL_L100 d0' (encCounterHalf specL rest0)
                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)
              simpa [show ([1] : List (Fin 2)) ^ 4 = [1, 1, 1, 1] by decide, ListBlank.append] using ms_add h1 h2
      | Z =>
          cases d0 with
          | zero =>
              cases rest0 with
              | nil => simp [validL] at hL
              | cons f1 rest1 =>
                  have h1 := validL_tail h0
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | Z => simp [validL] at hL
                  | L100 =>
                      simp [stepDL] at hs; subst hs
                      obtain ⟨wrL, hupL, hwrL⟩ := hu_pushZ 0 rest1
                      have hupL' := hu_prepend_src [(.Z, 0), (.L100, d1)] hupL
                      refine ⟨by simp [sys, validState, validL_pushZ 0 h1, validR_pushR001 d1 hR], 3 * (d1 + 1),
                        jblu_dl_no_peel (by omega)
                          (by simpa [stackRecordBitLen, recLenL_Z, recLenL_L100] using hupL')
                          (by decide) (hu_pushR001 d1 R) (by decide) (by omega) (by omega), ?_⟩
                      simp only [evalListCounterCfg, encL_Z, encL_L100, encL_pushZ, encR_pushR001, Nat.zero_add, list_pow_one, ListBlank.append]
                      exact step_mDL_0_L100 d1 (encCounterHalf specL rest1) (encCounterHalf specR R)
                  | O =>
                      cases d1 with
                      | zero =>
                          cases rest1 with
                          | nil =>
                              simp [stepDL] at hs; subst hs
                              refine ⟨by simp [sys, validState, validL, validR_pushR001 0 hR], 3,
                                jblu_dl_no_peel (by decide)
                                  (by simpa [stackRecordBitLen, recLenL_Z, recLenL_O] using
                                    hu_pop_prefix specL [(.Z, 0), (.O, 0)] [])
                                  (by decide) (hu_pushR001 0 R) (by decide) (by omega) (by omega), ?_⟩
                              simp only [evalListCounterCfg, encL_Z, encL_O, encL_nil, encR_pushR001, Nat.zero_add, list_pow_one, ListBlank.append]
                              simpa [zero_cons_default_lb] using step_mDL_010 default (encCounterHalf specR R)
                          | cons f2 rest2 =>
                              have h2 := validL_tail h1
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | O => simp [validL] at h0
                              | Z =>
                                  cases d2 with
                                  | succ d2' => simp [validL] at h0
                                  | zero =>
                                      simp [stepDL] at hs; subst hs
                                      refine ⟨by simp [sys, validState, h2, validR_pushR001 0 hR], 3,
                                        jblu_dl_no_peel (by decide)
                                          (by simpa [stackRecordBitLen, recLenL_Z, recLenL_O] using
                                            hu_pop_prefix specL [(.Z, 0), (.O, 0), (.Z, 0)] rest2)
                                          (by decide) (hu_pushR001 0 R) (by decide) (by omega) (by omega), ?_⟩
                                      simp only [evalListCounterCfg, encL_Z, encL_O, encR_pushR001, Nat.zero_add, list_pow_one, ListBlank.append]
                                      exact step_mDL_010 (encCounterHalf specL rest2) (encCounterHalf specR R)
                              | L100 =>
                                  cases d2 with
                                  | zero =>
                                      simp [stepDL] at hs; subst hs
                                      have hres := validL_pushZ 1 h2
                                      have hupL : ∃ rdL wrL,
                                          HalfUpdS specL ((.Z, 0) :: (.O, 0) :: (.L100, 0) :: rest2)
                                            (push1010 (pushZ 1 rest2)) rdL wrL false 4 ∧
                                          rdL ≤ 6 ∧ wrL ≤ 7 := by
                                        cases rest2 with
                                        | nil =>
                                            refine ⟨5, 3, Or.inl ⟨[(.Z, 0), (.O, 0), (.L100, 0)], [(.O, 0), (.Z, 0), (.O, 0)], [],
                                              rfl, rfl, by simp, by simp [stackRecordBitLen, recLenL_Z, recLenL_O, recLenL_L100],
                                              by simp [stackRecordBitLen, recLenL_Z, recLenL_O], rfl⟩, by omega, by omega⟩
                                        | cons r3 rs3 =>
                                            rcases r3 with ⟨t3, d3⟩
                                            cases t3 with
                                            | Z =>
                                                refine ⟨5, 6,
                                                  Or.inr ⟨[(.Z, 0), (.O, 0), (.L100, 0)], [(.O, 0), (.Z, 0), (.L100, 0)],
                                                    .Z, d3, d3 + 1, rs3, rfl, rfl, by decide, by simp,
                                                    by simp [stackRecordBitLen, recLenL_Z, recLenL_O, recLenL_L100, strideL_Z, bodyLenL_Z],
                                                    by simp [stackRecordBitLen, recLenL_Z, recLenL_O, recLenL_L100, strideL_Z, bodyLenL_Z],
                                                    by simp⟩, by omega, by omega⟩
                                            | L100 =>
                                                refine ⟨5, 6, Or.inl ⟨[(.Z, 0), (.O, 0), (.L100, 0)],
                                                  [(.O, 0), (.Z, 0), (.L100, 0), (.Z, 0)], (.L100, d3) :: rs3, rfl, rfl,
                                                  by simp, by simp [stackRecordBitLen, recLenL_Z, recLenL_O, recLenL_L100],
                                                  by simp [stackRecordBitLen, recLenL_Z, recLenL_O, recLenL_L100], rfl⟩,
                                                  by omega, by omega⟩
                                            | O =>
                                                refine ⟨5, 6, Or.inl ⟨[(.Z, 0), (.O, 0), (.L100, 0)],
                                                  [(.O, 0), (.Z, 0), (.L100, 0), (.Z, 0)], (.O, d3) :: rs3, rfl, rfl,
                                                  by simp, by simp [stackRecordBitLen, recLenL_Z, recLenL_O, recLenL_L100],
                                                  by simp [stackRecordBitLen, recLenL_Z, recLenL_O, recLenL_L100], rfl⟩,
                                                  by omega, by omega⟩
                                      obtain ⟨rdL, wrL, hLupd, hrdL, hwrL⟩ := hupL
                                      refine ⟨by simp [sys, validState, validL_push1010 hres, hR], 8,
                                        jblu_dl_no_peel (by decide) hLupd (by decide) (hu_self specR R) (by decide)
                                          (by omega) (by omega), ?_⟩
                                      simp only [evalListCounterCfg, encL_Z, encL_O, encL_L100, encL_push1010, encL_pushZ,
                                        Nat.zero_add, list_pow_one, show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide, ListBlank.append]
                                      exact step_mDL_011_fused ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL rest2) (encCounterHalf specR R)
                                  | succ d2' =>
                                      simp [stepDL] at hs; subst hs
                                      have hv_sub : validL ((.L100, d2') :: rest2) = true := by
                                        cases rest2 with
                                        | nil => simp [validL] at h1
                                        | cons r3 rs3 => rcases r3 with ⟨t3, d3⟩; cases t3 <;> simp [validL] at h1 ⊢ <;> exact h1
                                      refine ⟨by simp [sys, validState, validL_push1010 (validL_pushZ 1 hv_sub), hR], 8,
                                        jblu_dl_peelL_flip (by decide) rfl
                                          (show HalfUpdS specL ((.Z, 0) :: (.O, 0) :: (.L100, d2' + 1) :: rest2)
                                            (push1010 (pushZ 1 ((.L100, d2') :: rest2))) 5 6
                                            (decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1)) 2 from
                                            Or.inr ⟨[(.Z, 0), (.O, 0)], [(.O, 0), (.Z, 0), (.L100, 0), (.Z, 0)],
                                              .L100, d2' + 1, d2', rest2, rfl, rfl, by decide, by simp,
                                              by simp [stackRecordBitLen, strideL_L100, bodyLenL_L100, recLenL_Z, recLenL_O],
                                              by simp [stackRecordBitLen, strideL_L100, bodyLenL_L100, recLenL_Z, recLenL_O, recLenL_L100], rfl⟩)
                                          (by decide) (hu_self specR R) (by decide) (by omega) (by omega)
                                          (by simp [cushionL, cushionR, push1010, push10, pushZ, pushO,
                                            stackRecordBitLen, recLenL_Z, recLenL_O, recLenL_L100]; omega), ?_⟩
                                      simp only [evalListCounterCfg, encL_Z, encL_O, encL_L100, encL_push1010, encL_pushZ,
                                        Nat.zero_add, list_pow_one, show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide]
                                      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d2' + 1), append_assoc_lb]
                                      simpa [ListBlank.append] using
                                        step_mDL_011_fused ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specL rest2))
                                          (encCounterHalf specR R)
                      | succ d1' =>
                          cases d1' with
                          | zero =>
                              simp [stepDL] at hs; subst hs
                              obtain ⟨rdL, wrL, pL, hupL, hrdL, hwrL, hgrow⟩ := hu_push1010 rest1
                              have hupL' := hu_prepend_src [(.Z, 0), (.O, 1)] hupL
                              refine ⟨by simp [sys, validState, validL_push1010 h1, hR], 8,
                                jblu_dl_peelL_flip_cond (by decide) rfl
                                  (by simpa [stackRecordBitLen, recLenL_Z, recLenL_O] using hupL')
                                  (by decide) (hu_self specR R) (by decide) (by omega) (by omega)
                                  (fun hp => by have hg := hgrow hp; simp only [cushionL, cushionR, stackRecordBitLen, recLenL_Z, recLenL_O]; omega), ?_⟩
                              · simp only [evalListCounterCfg, encL_Z, encL_O, encL_push1010,
                                  Nat.zero_add, list_pow_one, show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                                exact step_mDL_011_fused (encCounterHalf specL rest1) (encCounterHalf specR R)
                          | succ d1'' =>
                              simp [stepDL] at hs; subst hs
                              have hv_sub : validL ((.O, d1'') :: rest1) = true := by
                                cases rest1 with
                                | nil => rfl
                                | cons r2 rs2 =>
                                    rcases r2 with ⟨t2, d2⟩
                                    cases t2 with
                                    | O => simp [validL] at h0
                                    | L100 => simpa [validL] using h0
                                    | Z => cases d2 with | zero => simpa [validL] using h0 | succ _ => simp [validL] at h0
                              refine ⟨by simp [sys, validState, validL_push1010 hv_sub, hR], 8,
                                jblu_dl_peelL_flip (by decide) rfl
                                  (show HalfUpdS specL ((.Z, 0) :: (.O, d1'' + 2) :: rest1)
                                    (push1010 ((.O, d1'') :: rest1)) 3 4
                                    (decide (d1'' < d1'' + 2 ∧ 2 ≤ d1'' + 2)) 3 from
                                    Or.inr ⟨[(.Z, 0)], [(.O, 0), (.Z, 0), (.O, 0), (.Z, 0)], .O, d1'' + 2, d1'', rest1,
                                      rfl, rfl, by decide, by simp,
                                      by simp [stackRecordBitLen, strideL_O, bodyLenL_O, recLenL_Z],
                                      by simp [stackRecordBitLen, strideL_O, bodyLenL_O, recLenL_Z, recLenL_O], rfl⟩)
                                  (by decide) (hu_self specR R) (by decide) (by omega) (by omega)
                                  (by simp [cushionL, cushionR, push1010, push10, pushZ, pushO,
                                    stackRecordBitLen, recLenL_Z, recLenL_O]; omega), ?_⟩
                              simp only [evalListCounterCfg, encL_Z, encL_O, encL_push1010, Nat.zero_add, list_pow_one]
                              rw [show ([1] : List (Fin 2)) ^ (d1'' + 2 + 1) = [1, 1] ++ ([1] ^ (d1'' + 1)) by
                                    rw [list_pow_succ_left, list_pow_succ_left]; rfl,
                                  append_assoc_lb]
                              simpa [ListBlank.append] using
                                step_mDL_011_fused ((([1] : List (Fin 2)) ^ (d1'' + 1)) +> encCounterHalf specL rest1) (encCounterHalf specR R)
          | succ d0' =>
              cases d0' with
              | zero =>
                  simp [stepDL] at hs; subst hs
                  refine ⟨by simp [sys, validState, h0, validR_pushR101 0 hR], 2,
                    jblu_dl_no_peel (by decide)
                      (by simpa [stackRecordBitLen, recLenL_Z] using hu_pop_prefix specL [(.Z, 1)] rest0)
                      (by decide) (hu_pushR101 0 R) (by decide) (by omega) (by omega), ?_⟩
                  simp only [evalListCounterCfg, encL_Z, encR_pushR101,
                    show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide, Nat.zero_add, list_pow_one, ListBlank.append]
                  exact step_mDL_00 (encCounterHalf specL rest0) (encCounterHalf specR R)
              | succ d0'' =>
                  cases d0'' with
                  | zero =>
                      simp [stepDL] at hs; subst hs
                      obtain ⟨rdL, wrL, pL, hupL, hrdL, hwrL, hgrow⟩ := hu_pushO_zero rest0
                      have hupL' := hu_prepend_src [(.Z, 2)] hupL
                      refine ⟨by simp [sys, validState, validL_pushO 0 h0, validR_pushR101 0 hR], 3,
                        jblu_dl_peelL_flip (by decide) rfl
                          (by simpa [stackRecordBitLen, recLenL_Z] using hupL')
                          (by decide) (hu_pushR101 0 R) (by decide) (by omega) (by omega) ?_, ?_⟩
                      · simp only [cushionL, cushionR, stackLen_pushR101, stackRecordBitLen, recLenL_Z]
                        cases rest0 with
                        | nil => simp [validL] at hL
                        | cons r1 rs1 =>
                            rcases r1 with ⟨t1, d1⟩
                            cases t1 with
                            | L100 | O => simp [pushO, stackRecordBitLen, recLenL_O]; omega
                            | Z => simp [validL] at hL
                      · simp only [evalListCounterCfg, encL_Z, encL_pushO, encR_pushR101,
                          show ([0] : List (Fin 2)) ^ 3 = [0, 0, 0] by decide, Nat.zero_add, list_pow_one, ListBlank.append]
                        exact ms_add (step_mDL_00 ((0 : Fin 2) >> encCounterHalf specL rest0) (encCounterHalf specR R))
                          (step_mCL_0 (encCounterHalf specL rest0) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
                  | succ d0''' =>
                      simp [stepDL] at hs; subst hs
                      have hvz : validL ((.Z, d0''') :: rest0) = true := by
                        cases rest0 with
                        | nil => simp [validL] at hL
                        | cons r1 rs1 => rcases r1 with ⟨t1, d1⟩; cases t1 <;> simp [validL] at hL ⊢ <;> exact hL
                      refine ⟨by simp [sys, validState, validL_pushO 0 hvz, validR_pushR101 0 hR], 3, ?_, ?_⟩
                      · cases d0''' with
                        | zero =>
                            exact jblu_dl_peelL_flip (by decide) rfl
                              (show HalfUpdS specL ((.Z, 3) :: rest0) (pushO 0 ((.Z, 0) :: rest0)) 3 1 true 1 from
                                Or.inr ⟨[], [(.O, 0)], .Z, 3, 0, rest0, rfl, rfl, by decide, by simp,
                                  by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z],
                                  by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z, recLenL_O], rfl⟩)
                              (by decide) (hu_pushR101 0 R) (by decide) (by omega) (by omega)
                              (by simp [cushionL, cushionR, pushO, stackLen_pushR101, stackRecordBitLen, recLenL_Z, recLenL_O]; omega)
                        | succ d' =>
                            cases d' with
                            | zero =>
                                obtain ⟨wrL, hupL, hwrL⟩ := hu_pushL100 0 rest0
                                have hupL' := hu_prepend_src [(.Z, 4)] hupL
                                exact jblu_dl_no_peel (by decide)
                                  (by simpa [pushO, stackRecordBitLen, recLenL_Z] using hupL')
                                  (by decide) (hu_pushR101 0 R) (by decide) (by omega) (by omega)
                            | succ d2 =>
                                exact jblu_dl_peelL_flip (by decide) rfl
                                  (show HalfUpdS specL ((.Z, d2 + 5) :: rest0) (pushO 0 ((.Z, d2 + 2) :: rest0)) 5 3
                                    (decide (d2 < d2 + 5 ∧ 2 ≤ d2 + 5)) 1 from
                                    Or.inr ⟨[], [(.L100, 0)], .Z, d2 + 5, d2, rest0, rfl, rfl, by decide, by simp,
                                      by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z],
                                      by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z, recLenL_L100], rfl⟩)
                                  (by decide) (hu_pushR101 0 R) (by decide) (by omega) (by omega)
                                  (by simp [cushionL, cushionR, pushO, stackLen_pushR101, stackRecordBitLen, recLenL_Z, recLenL_L100]; omega)
                      · simp only [evalListCounterCfg, encL_Z, encL_pushO, encR_pushR101, Nat.zero_add, list_pow_one]
                        rw [show ([0] : List (Fin 2)) ^ (d0''' + 3 + 1) = [0, 0, 0] ++ ([0] ^ (d0''' + 1)) by
                              rw [list_pow_succ_left, list_pow_succ_left, list_pow_succ_left]; rfl,
                            append_assoc_lb]
                        simpa [ListBlank.append] using
                          ms_add (step_mDL_00 ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d0''' + 1)) +> encCounterHalf specL rest0)) (encCounterHalf specR R))
                            (step_mCL_0 ((([0] : List (Fin 2)) ^ (d0''' + 1)) +> encCounterHalf specL rest0)
                              ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
      | O =>
          cases d0 with
          | succ _ => simp [stepDL] at hs
          | zero =>
              cases rest0 with
              | nil =>
                  simp [stepDL] at hs; subst hs
                  obtain ⟨rdR, wrR, hupR, hrdR, hwrR, _⟩ := hu_pushR1 3 R
                  refine ⟨by simp [sys, validState, validL, validR_pushR1 3 hR], 3,
                    jblu_dl_no_peel (by decide)
                      (by simpa [stackRecordBitLen, recLenL_O] using hu_pop_prefix specL [(.O, 0)] [])
                      (by decide) hupR (by decide) (by omega) (by omega), ?_⟩
                  simp only [evalListCounterCfg, encL_O, encL_nil, encR_pushR1, Nat.zero_add, list_pow_one,
                    show ([1] : List (Fin 2)) ^ 4 = [1, 1, 1, 1] by decide, ListBlank.append]
                  simpa [zero_cons_default_lb] using step_mDL_100 default (encCounterHalf specR R)
              | cons f1 rest1 =>
                  have h1 := validL_tail h0
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | O => simp [validL] at hL
                  | L100 => simp [stepDL] at hs
                  | Z =>
                      cases d1 with
                      | succ _ => simp [validL] at hL
                      | zero =>
                          cases rest1 with
                          | nil => simp [validL] at h0
                          | cons f2 rest2 =>
                              have h2 := validL_tail h1
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | Z => simp [validL] at h0
                              | L100 =>
                                  cases d2 with
                                  | zero =>
                                      simp [stepDL] at hs; subst hs
                                      obtain ⟨wrL, hupL, hwrL⟩ := hu_pushZ 0 rest2
                                      obtain ⟨rdR, wrR, hupR, hrdR, hwrR, _⟩ := hu_pushR1 1 R
                                      have hupL' := hu_prepend_src [(.O, 0), (.Z, 0), (.L100, 0)] hupL
                                      have hupR' := hu_prepend_dst [(.R01, 0)] hupR
                                      refine ⟨by simp [sys, validState, validL_pushZ 0 h2, validR_cons_R01_pushR1 1 hR], 4,
                                        jblu_dl_no_peel (by decide)
                                          (by simpa [stackRecordBitLen, recLenL_O, recLenL_Z, recLenL_L100] using hupL')
                                          (by decide)
                                          (by simpa [stackRecordBitLen, recLenR_R01] using hupR')
                                          (by decide) (by omega) (by omega), ?_⟩
                                      simp only [evalListCounterCfg, encL_O, encL_Z, encL_L100, encL_pushZ,
                                        encR_R01, encR_pushR1, Nat.zero_add, list_pow_one,
                                        show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                                      exact step_mDL_1010 ((0 : Fin 2) >> encCounterHalf specL rest2) (encCounterHalf specR R)
                                  | succ d2' =>
                                      simp [stepDL] at hs; subst hs
                                      obtain ⟨wrL, hupL, hwrL⟩ := hu_pushZ 0 rest2
                                      obtain ⟨rdR, wrR, hupR, hrdR, hwrR, _⟩ := hu_pushR1 1 R
                                      have hupL' := hu_prepend_src [(.O, 0), (.Z, 0), (.L100, d2' + 1)] hupL
                                      have hupR' := hu_prepend_dst [(.R001, d2'), (.R01, 0)] hupR
                                      rw [← pushR001_R01_pushR1 d2' R] at hupR'
                                      refine ⟨by simp [sys, validState, validL_pushZ 0 h2,
                                        validR_pushR001 d2' (validR_cons_R01_pushR1 1 hR)], 4 + 3 * (d2' + 1),
                                        jblu_dl_no_peel (by omega)
                                          (by simpa [stackRecordBitLen, recLenL_O, recLenL_Z, recLenL_L100] using hupL')
                                          (by decide)
                                          (by simpa [stackRecordBitLen, recLenR_R001, recLenR_R01] using hupR')
                                          (by decide) (by omega) (by omega), ?_⟩
                                      simp only [evalListCounterCfg, encL_O, encL_Z, encL_L100, encL_pushZ,
                                        encR_pushR001, encR_R01, encR_pushR1, Nat.zero_add, list_pow_one,
                                        show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide]
                                      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d2' + 1), append_assoc_lb]
                                      have h1s := step_mDL_1010
                                        ((0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specL rest2))
                                        (encCounterHalf specR R)
                                      have h2s := step_mDL_0_L100 d2' (encCounterHalf specL rest2)
                                        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)
                                      simpa [ListBlank.append] using ms_add h1s h2s
                              | O =>
                                  cases d2 with
                                  | zero =>
                                      cases rest2 with
                                      | nil =>
                                          simp [stepDL] at hs; subst hs
                                          obtain ⟨rdR, wrR, hupR, hrdR, hwrR, _⟩ := hu_pushR1 1 R
                                          have hupR' := hu_prepend_dst [(.R01, 0)] hupR
                                          refine ⟨by simp [sys, validState, validL, validR_cons_R01_pushR1 1 hR], 4,
                                            jblu_dl_no_peel (by decide)
                                              (by simpa [stackRecordBitLen, recLenL_O, recLenL_Z] using
                                                hu_pop_prefix specL [(.O, 0), (.Z, 0), (.O, 0)] [])
                                              (by decide)
                                              (by simpa [stackRecordBitLen, recLenR_R01] using hupR')
                                              (by decide) (by omega) (by omega), ?_⟩
                                          simp only [evalListCounterCfg, encL_O, encL_Z, encL_nil, encR_R01, encR_pushR1,
                                            Nat.zero_add, list_pow_one, show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                                          simpa [zero_cons_default_lb] using step_mDL_1010 default (encCounterHalf specR R)
                                      | cons f3 rest3 =>
                                          have h3 := validL_tail h2
                                          rcases f3 with ⟨t3, d3⟩
                                          cases t3 with
                                          | O => simp [validL] at h1
                                          | Z =>
                                              cases d3 with
                                              | succ _ => simp [validL] at h1
                                              | zero =>
                                                  simp [stepDL] at hs; subst hs
                                                  obtain ⟨rdR, wrR, hupR, hrdR, hwrR, _⟩ := hu_pushR1 1 R
                                                  have hupR' := hu_prepend_dst [(.R01, 0)] hupR
                                                  refine ⟨by simp [sys, validState, h3, validR_cons_R01_pushR1 1 hR], 4,
                                                    jblu_dl_no_peel (by decide)
                                                      (by simpa [stackRecordBitLen, recLenL_O, recLenL_Z] using
                                                        hu_pop_prefix specL [(.O, 0), (.Z, 0), (.O, 0), (.Z, 0)] rest3)
                                                      (by decide)
                                                      (by simpa [stackRecordBitLen, recLenR_R01] using hupR')
                                                      (by decide) (by omega) (by omega), ?_⟩
                                                  simp only [evalListCounterCfg, encL_O, encL_Z, encR_R01, encR_pushR1,
                                                    Nat.zero_add, list_pow_one, show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, ListBlank.append]
                                                  exact step_mDL_1010 (encCounterHalf specL rest3) (encCounterHalf specR R)
                                          | L100 =>
                                              cases d3 with
                                              | zero =>
                                                  simp [stepDL] at hs; subst hs
                                                  obtain ⟨rdR, wrR, hupR, hrdR, hwrR, hlenR⟩ := hu_pushR1 2 R
                                                  have hupL : ∃ rdL wrL,
                                                      HalfUpdS specL ((.O, 0) :: (.Z, 0) :: (.O, 0) :: (.L100, 0) :: rest3)
                                                        (push10 (pushZ 1 rest3)) rdL wrL false 4 ∧
                                                      rdL ≤ 6 ∧ wrL ≤ 4 := by
                                                    cases rest3 with
                                                    | nil =>
                                                        refine ⟨6, 1, Or.inl ⟨[(.O, 0), (.Z, 0), (.O, 0), (.L100, 0)], [(.O, 0)], [],
                                                          rfl, rfl, by simp, by simp [stackRecordBitLen, recLenL_O, recLenL_Z, recLenL_L100],
                                                          by simp [stackRecordBitLen, recLenL_O], rfl⟩, by omega, by omega⟩
                                                    | cons r4 rs4 =>
                                                        rcases r4 with ⟨t4, d4⟩
                                                        cases t4 with
                                                        | Z =>
                                                            refine ⟨6, 4,
                                                              Or.inr ⟨[(.O, 0), (.Z, 0), (.O, 0), (.L100, 0)], [(.L100, 0)],
                                                                .Z, d4, d4 + 1, rs4, rfl, rfl, by decide, by simp,
                                                                by simp [stackRecordBitLen, recLenL_O, recLenL_Z, recLenL_L100, strideL_Z, bodyLenL_Z],
                                                                by simp [stackRecordBitLen, recLenL_L100, strideL_Z, bodyLenL_Z], by simp⟩,
                                                              by omega, by omega⟩
                                                        | L100 =>
                                                            refine ⟨6, 4, Or.inl ⟨[(.O, 0), (.Z, 0), (.O, 0), (.L100, 0)],
                                                              [(.L100, 0), (.Z, 0)], (.L100, d4) :: rs4, rfl, rfl,
                                                              by simp, by simp [stackRecordBitLen, recLenL_O, recLenL_Z, recLenL_L100],
                                                              by simp [stackRecordBitLen, recLenL_L100, recLenL_Z], rfl⟩,
                                                              by omega, by omega⟩
                                                        | O =>
                                                            refine ⟨6, 4, Or.inl ⟨[(.O, 0), (.Z, 0), (.O, 0), (.L100, 0)],
                                                              [(.L100, 0), (.Z, 0)], (.O, d4) :: rs4, rfl, rfl,
                                                              by simp, by simp [stackRecordBitLen, recLenL_O, recLenL_Z, recLenL_L100],
                                                              by simp [stackRecordBitLen, recLenL_L100, recLenL_Z], rfl⟩,
                                                              by omega, by omega⟩
                                                  obtain ⟨rdL, wrL, hLupd, hrdL, hwrL⟩ := hupL
                                                  refine ⟨by simp [sys, validState, validL_push10 (validL_pushZ 1 h3), validR_pushR1 2 hR], 5,
                                                    jblu_dl_no_peel (by decide) hLupd (by decide) hupR (by decide)
                                                      (by omega) (by omega), ?_⟩
                                                  simp only [evalListCounterCfg, encL_O, encL_Z, encL_L100, encL_push10, encL_pushZ,
                                                    encR_pushR1, Nat.zero_add, list_pow_one,
                                                    show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide,
                                                    show ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] by decide, ListBlank.append]
                                                  exact step_mDL_1011 ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL rest3) (encCounterHalf specR R)
                                              | succ d3' =>
                                                  simp [stepDL] at hs; subst hs
                                                  have hv_sub : validL ((.L100, d3') :: rest3) = true := by
                                                    cases rest3 with
                                                    | nil => simp [validL] at h2
                                                    | cons r4 rs4 => rcases r4 with ⟨t4, d4⟩; cases t4 <;> simp [validL] at h2 ⊢ <;> exact h2
                                                  obtain ⟨rdR, wrR, hupR, hrdR, hwrR, hlenR⟩ := hu_pushR1 2 R
                                                  refine ⟨by simp [sys, validState, validL_push10 (validL_pushZ 1 hv_sub), validR_pushR1 2 hR], 5,
                                                    jblu_dl_peelL_flip (by decide) rfl
                                                      (show HalfUpdS specL ((.O, 0) :: (.Z, 0) :: (.O, 0) :: (.L100, d3' + 1) :: rest3)
                                                        (push10 (pushZ 1 ((.L100, d3') :: rest3))) 6 4
                                                        (decide (d3' < d3' + 1 ∧ 2 ≤ d3' + 1)) 0 from
                                                        Or.inr ⟨[(.O, 0), (.Z, 0), (.O, 0)], [(.L100, 0), (.Z, 0)],
                                                          .L100, d3' + 1, d3', rest3, rfl, rfl, by decide, by simp,
                                                          by simp [stackRecordBitLen, strideL_L100, bodyLenL_L100, recLenL_O, recLenL_Z],
                                                          by simp [stackRecordBitLen, strideL_L100, bodyLenL_L100, recLenL_L100, recLenL_Z], rfl⟩)
                                                      (by decide) hupR (by decide) (by omega) (by omega)
                                                      (by simp [cushionL, cushionR, hlenR, push10, pushZ, pushO,
                                                        stackRecordBitLen, recLenL_O, recLenL_Z, recLenL_L100]; omega), ?_⟩
                                                  simp only [evalListCounterCfg, encL_O, encL_Z, encL_L100, encL_push10, encL_pushZ,
                                                    encR_pushR1, Nat.zero_add, list_pow_one,
                                                    show ([0] : List (Fin 2)) ^ 2 = [0, 0] by decide,
                                                    show ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] by decide]
                                                  rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) (d3' + 1), append_assoc_lb]
                                                  simpa [ListBlank.append] using
                                                    step_mDL_1011 ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (d3' + 1)) +> encCounterHalf specL rest3))
                                                      (encCounterHalf specR R)
                                  | succ d2' =>
                                      cases d2' with
                                      | zero =>
                                          simp [stepDL] at hs; subst hs
                                          obtain ⟨rdL, wrL, pL, hupL, hrdL, hwrL, hgrow⟩ := hu_push10 rest2
                                          obtain ⟨rdR, wrR, hupR, hrdR, hwrR, hlenR⟩ := hu_pushR1 2 R
                                          have hupL' := hu_prepend_src [(.O, 0), (.Z, 0), (.O, 1)] hupL
                                          refine ⟨by simp [sys, validState, validL_push10 h2, validR_pushR1 2 hR], 5,
                                            jblu_dl_peelL_flip_cond (by decide) rfl
                                              (by simpa [stackRecordBitLen, recLenL_O, recLenL_Z] using hupL')
                                              (by decide) hupR (by decide) (by omega) (by omega)
                                              (fun hp => by have hg := hgrow hp; simp only [cushionL, cushionR, hlenR, stackRecordBitLen, recLenL_O, recLenL_Z]; omega), ?_⟩
                                          · simp only [evalListCounterCfg, encL_O, encL_Z, encL_push10, encR_pushR1, Nat.zero_add, list_pow_one,
                                              show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide,
                                              show ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] by decide, ListBlank.append]
                                            exact step_mDL_1011 (encCounterHalf specL rest2) (encCounterHalf specR R)
                                      | succ d2'' =>
                                          simp [stepDL] at hs; subst hs
                                          have hv_sub : validL ((.O, d2'') :: rest2) = true := by
                                            cases rest2 with
                                            | nil => rfl
                                            | cons r3 rs3 =>
                                                rcases r3 with ⟨t3, d3⟩
                                                cases t3 with
                                                | O => simp [validL] at h1
                                                | L100 => simpa [validL] using h1
                                                | Z => cases d3 with | zero => simpa [validL] using h1 | succ _ => simp [validL] at h1
                                          obtain ⟨rdR, wrR, hupR, hrdR, hwrR, hlenR⟩ := hu_pushR1 2 R
                                          refine ⟨by simp [sys, validState, validL_push10 hv_sub, validR_pushR1 2 hR], 5,
                                            jblu_dl_peelL_flip (by decide) rfl
                                              (show HalfUpdS specL ((.O, 0) :: (.Z, 0) :: (.O, d2'' + 2) :: rest2)
                                                (push10 ((.O, d2'') :: rest2)) 4 2
                                                (decide (d2'' < d2'' + 2 ∧ 2 ≤ d2'' + 2)) 0 from
                                                Or.inr ⟨[(.O, 0), (.Z, 0)], [(.O, 0), (.Z, 0)], .O, d2'' + 2, d2'', rest2,
                                                  rfl, rfl, by decide, by simp,
                                                  by simp [stackRecordBitLen, strideL_O, bodyLenL_O, recLenL_O, recLenL_Z],
                                                  by simp [stackRecordBitLen, strideL_O, bodyLenL_O, recLenL_O, recLenL_Z], rfl⟩)
                                              (by decide) hupR (by decide) (by omega) (by omega)
                                              (by simp [cushionL, cushionR, hlenR, push10, pushZ, pushO,
                                                stackRecordBitLen, recLenL_O, recLenL_Z]; omega), ?_⟩
                                          simp only [evalListCounterCfg, encL_O, encL_Z, encL_push10, encR_pushR1, Nat.zero_add, list_pow_one,
                                            show ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] by decide]
                                          rw [show ([1] : List (Fin 2)) ^ (d2'' + 2 + 1) = [1, 1] ++ ([1] ^ (d2'' + 1)) by
                                                rw [list_pow_succ_left, list_pow_succ_left]; rfl,
                                              append_assoc_lb]
                                          simpa [ListBlank.append] using
                                            step_mDL_1011 ((([1] : List (Fin 2)) ^ (d2'' + 1)) +> encCounterHalf specL rest2)
                                              (encCounterHalf specR R)

private theorem step_sound_mCL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hL : validL L = true) (hR : validR R = true)
    (hs : sys.stepMacro ⟨.mCL, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      Local_UnifiedJBLU specL specR (isRightMode .mCL) (isRightMode s'.mode)
        (cushionL .mCL) (cushionR .mCL) (cushionL s'.mode) (cushionR s'.mode)
        L s'.L R s'.R k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mCL, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases L with
  | nil =>
      simp [sys, stepMacro] at hs; subst hs
      refine ⟨by simp [sys, validState, validL, hR], 1,
        jblu_no_peel (by decide)
          (show HalfUpdS specL [] [(.O, 0)] 0 1 false 1 from
            Or.inl ⟨[], [(.O, 0)], [], rfl, rfl, by simp, rfl, by simp [stackRecordBitLen, recLenL_O], rfl⟩)
          (by decide) (hu_self specR R) (by decide) (by omega) (by omega), ?_⟩
      simp only [evalListCounterCfg, encL_nil, encL_O, Nat.zero_add, list_pow_one, ListBlank.append]
      simpa [zero_cons_default_lb] using step_mCL_0 default (encCounterHalf specR R)
  | cons f Lt =>
      have hLt := validL_tail hL
      rcases f with ⟨t, d⟩
      cases t with
      | L100 =>
          simp [sys, stepMacro] at hs; subst hs
          refine ⟨by simp [sys, validState, hLt, validR_pushR101 d hR], 3 * (d + 1),
            jblu_no_peel (by omega)
              (by simpa [stackRecordBitLen, recLenL_L100] using hu_pop_prefix specL [(.L100, d)] Lt)
              (by decide) (hu_pushR101 d R) (by decide) (by omega) (by omega), ?_⟩
          simp only [evalListCounterCfg, encL_L100, encR_pushR101]
          exact step_mCL_L100 d (encCounterHalf specL Lt) (encCounterHalf specR R)
      | Z =>
          cases d with
          | zero =>
              simp [sys, stepMacro] at hs; subst hs
              obtain ⟨rdL, wrL, pL, hupL, hrdL, hwrL, _⟩ := hu_pushO_zero Lt
              have hupL' := hu_prepend_src [(.Z, 0)] hupL
              refine ⟨by simp [sys, validState, validL_pushO 0 hLt, hR], 1,
                jblu_peelL_flip (by decide) rfl
                  (by simpa [stackRecordBitLen, recLenL_Z] using hupL')
                  (by decide) (hu_self specR R) (by decide) (by omega) (by omega) ?_, ?_⟩
              · simp only [cushionL, cushionR, stackRecordBitLen, recLenL_Z]
                cases Lt with
                | nil => simp [validL] at hL
                | cons r1 rs1 =>
                    rcases r1 with ⟨t1, d1⟩
                    cases t1 with
                    | Z => simp [validL] at hL
                    | L100 => simp [pushO, stackRecordBitLen, recLenL_O]
                    | O => simp [pushO, stackRecordBitLen, recLenL_O]; omega
              · simp only [evalListCounterCfg, encL_Z, encL_pushO, Nat.zero_add, list_pow_one, ListBlank.append]
                exact step_mCL_0 (encCounterHalf specL Lt) (encCounterHalf specR R)
          | succ d' =>
              simp [sys, stepMacro] at hs; subst hs
              have hvz : validL ((.Z, d') :: Lt) = true := by
                cases Lt with
                | nil => simp [validL] at hL
                | cons r1 rs1 => rcases r1 with ⟨t1, d1⟩; cases t1 <;> simp [validL] at hL ⊢ <;> exact hL
              refine ⟨by simp [sys, validState, validL_pushO 0 hvz, hR], 1, ?_, ?_⟩
              · cases d' with
                | zero =>
                    exact jblu_peelL_flip (by decide) rfl
                      (show HalfUpdS specL ((.Z, 1) :: Lt) (pushO 0 ((.Z, 0) :: Lt)) 1 1 false 1 from
                        Or.inr ⟨[], [(.O, 0)], .Z, 1, 0, Lt, rfl, rfl, by decide, by simp,
                          by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z],
                          by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z, recLenL_O], rfl⟩)
                      (by decide) (hu_self specR R) (by decide) (by omega) (by omega)
                      (by simp [cushionL, cushionR, pushO, stackRecordBitLen, recLenL_Z, recLenL_O]; omega)
                | succ d'' =>
                    cases d'' with
                    | zero =>
                        obtain ⟨wrL, hupL, hwrL⟩ := hu_pushL100 0 Lt
                        have hupL' := hu_prepend_src [(.Z, 2)] hupL
                        exact jblu_no_peel (by decide)
                          (by simpa [pushO, stackRecordBitLen, recLenL_Z] using hupL')
                          (by decide) (hu_self specR R) (by decide) (by omega) (by omega)
                    | succ d2 =>
                        exact jblu_peelL_flip (by decide) rfl
                          (show HalfUpdS specL ((.Z, d2 + 3) :: Lt) (pushO 0 ((.Z, d2 + 2) :: Lt)) 3 3
                            (decide (d2 < d2 + 3 ∧ 2 ≤ d2 + 3)) 1 from
                            Or.inr ⟨[], [(.L100, 0)], .Z, d2 + 3, d2, Lt, rfl, rfl, by decide, by simp,
                              by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z],
                              by simp [stackRecordBitLen, strideL_Z, bodyLenL_Z, recLenL_L100], rfl⟩)
                          (by decide) (hu_self specR R) (by decide) (by omega) (by omega)
                          (by simp [cushionL, cushionR, pushO, stackRecordBitLen, recLenL_Z, recLenL_L100]; omega)
              · simp only [evalListCounterCfg, encL_Z, encL_pushO, Nat.zero_add, list_pow_one]
                rw [list_pow_succ_left ([0] : List (Fin 2)) (d' + 1), append_assoc_lb]
                simpa [ListBlank.append] using
                  step_mCL_0 ((([0] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specL Lt) (encCounterHalf specR R)
      | O =>
          cases d with
          | zero =>
              simp [sys, stepMacro] at hs; subst hs
              refine ⟨by simp [sys, validState, hLt, hR], 1,
                jblu_no_peel (by decide)
                  (by simpa [stackRecordBitLen, recLenL_O] using hu_pop_prefix specL [(.O, 0)] Lt)
                  (by decide) (hu_self specR R) (by decide) (by omega) (by omega), ?_⟩
              simp only [evalListCounterCfg, encL_O, Nat.zero_add, list_pow_one, ListBlank.append]
              exact step_mCL_1 (encCounterHalf specL Lt) (encCounterHalf specR R)
          | succ d' =>
              cases d' with
              | succ _ => simp [sys, stepMacro] at hs
              | zero =>
                  have hsub : validL ((.O, 0) :: Lt) = true := by
                    cases Lt with
                    | nil => rfl
                    | cons r1 rs1 =>
                        rcases r1 with ⟨t1, d1⟩
                        cases t1 with
                        | O => simp [validL] at hL
                        | L100 => simpa [validL] using hL
                        | Z => cases d1 with | zero => simpa [validL] using hL | succ _ => simp [validL] at hL
                  have hs_dl : stepDL ((.O, 0) :: Lt) R = some s' := by simpa [sys, stepMacro] using hs
                  obtain ⟨hv', k_dl, hjblu, hms⟩ := step_sound_mDL ((.O, 0) :: Lt) R s' hsub hR hs_dl
                  refine ⟨hv', k_dl + 1, ?_, ?_⟩
                  · -- Lift `Local_HalfUpdate` from `(.O, 0) :: Lt` to `(.O, 1) :: Lt`: `rdL' ≤ rdL + 1`, `wrL' ≤ wrL`, `n` increases by `1`!
                    rcases hjblu with ⟨hk1, rdL, wrL, rdR, wrR, pL, hUL, hUR, hrd, hwr, hcondL⟩
                    have hUL' : ∃ rdL' wrL', Local_HalfUpdate specL ((.O, 1) :: Lt) s'.L rdL' wrL' pL ∧ rdL' ≤ rdL + 1 ∧ wrL' ≤ wrL := by
                      rcases hUL with ⟨u, v, rest, hu1, hv1, hlen, hrd_eq, hwr_eq, hp_eq⟩ |
                                      ⟨u, v, t, d, d', rest, hu1, hv1, hst, hlen, hrd_eq, hwr_eq, hp_eq⟩
                      · cases u with
                        | nil =>
                            simp only [List.nil_append] at hu1; subst hu1
                            refine ⟨1, wrL, Or.inr ⟨[], v, .O, 1, 0, Lt, rfl, hv1, by decide, by simp at hlen ⊢; exact hlen,
                              by simp [stackRecordBitLen, strideL_O, bodyLenL_O],
                              by simp [stackRecordBitLen, strideL_O, bodyLenL_O] at hwr_eq ⊢; omega,
                              by subst hp_eq; decide⟩, by omega, by omega⟩
                        | cons u0 us =>
                            injection hu1 with hu0 hrest; subst hu0
                            refine ⟨rdL + 1, wrL, Or.inl ⟨(.O, 1) :: us, v, rest, by simp [hrest], hv1, by simp at hlen ⊢; omega,
                              by simp [stackRecordBitLen, recLenL_O] at hrd_eq ⊢; omega, hwr_eq, hp_eq⟩, by omega, by omega⟩
                      · cases u with
                        | nil =>
                            injection hu1 with htok hrest; injection htok with ht hd; subst ht; subst hd; subst hrest
                            refine ⟨(1 - d') * specL.stride .O * (specL.body .O).length,
                                stackRecordBitLen specL v + (d' - 1) * specL.stride .O * (specL.body .O).length,
                              Or.inr ⟨[], v, .O, 1, d', Lt, rfl, hv1, by decide, hlen,
                                by simp [stackRecordBitLen, strideL_O, bodyLenL_O], by simp [stackRecordBitLen, strideL_O, bodyLenL_O],
                                by rw [hp_eq]; simp⟩,
                              by simp [stackRecordBitLen, strideL_O, bodyLenL_O] at hrd_eq ⊢; omega,
                              by simp [stackRecordBitLen, strideL_O, bodyLenL_O] at hwr_eq ⊢; omega⟩
                        | cons u0 us =>
                            injection hu1 with hu0 hrest; subst hu0
                            refine ⟨rdL + 1, wrL, Or.inr ⟨(.O, 1) :: us, v, t, d, d', rest, by simp [hrest], hv1, hst,
                              by simp at hlen ⊢; omega,
                              by simp [stackRecordBitLen, strideL_L100, strideL_Z, strideL_O, bodyLenL_L100, bodyLenL_Z, bodyLenL_O, recLenL_O] at hrd_eq ⊢; omega,
                              hwr_eq, hp_eq⟩, by omega, by omega⟩
                    obtain ⟨rdL', wrL', hUL_lift, hrdL', hwrL'⟩ := hUL'
                    have htotL : stackRecordBitLen specL ((.O, 0 + 1) :: Lt) =
                        stackRecordBitLen specL ((.O, 0) :: Lt) + 1 := by
                      simp [stackRecordBitLen, recLenL_O]; omega
                    -- Note: `cushionR .mCL = 0`, `cushionR .mDL = 1`, so `cR_mCL + |L_mCL| = 0 + (|L_mDL| + 1) = cR_mDL + |L_mDL|`!
                    refine ⟨by omega, rdL', wrL', rdR, wrR, pL, false, hUL_lift, hUR,
                      by omega, by omega, by simp, ?_, fun h => Bool.noConfusion h⟩
                    intro hp
                    rcases hcondL hp with ⟨hfl1, hfl2, htot⟩
                    exact Or.inr ⟨rfl, hfl2,
                      by simp only [cushionL, cushionR] at htot ⊢; omega⟩
                  · rw [show k_dl + 1 = 1 + k_dl by omega]
                    have h1 : multiStep target_tm (evalListCounterCfg ⟨.mCL, (.O, 1) :: Lt, R⟩) 1 =
                        some (evalListCounterCfg ⟨.mDL, (.O, 0) :: Lt, R⟩) := by
                      simp only [evalListCounterCfg, encL_O,
                        show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, Nat.zero_add, list_pow_one, ListBlank.append]
                      exact step_mCL_1 ((1 : Fin 2) >> encCounterHalf specL Lt) (encCounterHalf specR R)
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
  | mAR => exact step_sound_mAR L R s' hv.1 hv.2 hs
  | mCL => exact step_sound_mCL L R s' hv.1 hv.2 hs
  | mDL =>
      obtain ⟨hv', k_step, hj, hms⟩ := step_sound_mDL L R s' hv.1 hv.2 hs
      exact ⟨hv', k_step, jblu_of_dl hj, hms⟩

/-- Bounded halting branch fidelity (`GLC-1`: `k_halt ∈ {1, 2} ≤ 64`). -/
private theorem step_halt_mDL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hL : validL L = true) (hnone : stepDL L R = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 1 ∧
      multiStep target_tm (evalListCounterCfg ⟨.mDL, L, R⟩) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  cases L with
  | nil => simp [stepDL] at hnone
  | cons f0 rest0 =>
      have h0 := validL_tail hL
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | L100 => cases d0 <;> simp [stepDL] at hnone
      | Z =>
          cases d0 with
          | zero =>
              cases rest0 with
              | nil => simp [validL] at hL
              | cons f1 rest1 =>
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | Z => simp [validL] at hL
                  | L100 => simp [stepDL] at hnone
                  | O =>
                      cases d1 with
                      | zero =>
                          cases rest1 with
                          | nil => simp [stepDL] at hnone
                          | cons f2 rest2 =>
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | O => simp [validL] at h0
                              | Z => cases d2 <;> simp [validL, stepDL] at h0 hnone
                              | L100 => cases d2 <;> simp [stepDL] at hnone
                      | succ d1' => cases d1' <;> simp [stepDL] at hnone
          | succ d0' =>
              cases d0' with
              | zero => simp [stepDL] at hnone
              | succ d0'' => cases d0'' <;> simp [stepDL] at hnone
      | O =>
          cases d0 with
          | succ d0' =>
              obtain ⟨cfg_h, hms, hhalt⟩ := step_mDL_11_halt
                ((([1] : List (Fin 2)) ^ d0') +> encCounterHalf specL rest0) (encCounterHalf specR R)
              refine ⟨1, cfg_h, le_refl 1, ?_, hhalt⟩
              simp only [evalListCounterCfg, encL_O]
              rw [show ([1] : List (Fin 2)) ^ (d0' + 1 + 1) = [1, 1] ++ ([1] ^ d0') by
                rw [list_pow_succ_left, list_pow_succ_left]; rfl, append_assoc_lb]
              simpa [ListBlank.append] using hms
          | zero =>
              cases rest0 with
              | nil => simp [stepDL] at hnone
              | cons f1 rest1 =>
                  have h1 := validL_tail h0
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | O => simp [validL] at hL
                  | L100 =>
                      obtain ⟨cfg_h, hms, hhalt⟩ := step_mDL_11_halt
                        ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ d1) +> encCounterHalf specL rest1))
                        (encCounterHalf specR R)
                      refine ⟨1, cfg_h, le_refl 1, ?_, hhalt⟩
                      simp only [evalListCounterCfg, encL_O, encL_L100, Nat.zero_add, list_pow_one]
                      rw [list_pow_succ_left ([1, 0, 0] : List (Fin 2)) d1, append_assoc_lb]
                      simpa [ListBlank.append] using hms
                  | Z =>
                      cases d1 with
                      | succ _ => simp [validL] at hL
                      | zero =>
                          cases rest1 with
                          | nil => simp [validL] at h0
                          | cons f2 rest2 =>
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | Z => simp [validL] at h0
                              | L100 => cases d2 <;> simp [stepDL] at hnone
                              | O =>
                                  cases d2 with
                                  | zero =>
                                      cases rest2 with
                                      | nil => simp [stepDL] at hnone
                                      | cons f3 rest3 =>
                                          rcases f3 with ⟨t3, d3⟩
                                          cases t3 with
                                          | O => simp [validL] at h1
                                          | Z => cases d3 <;> simp [validL, stepDL] at h1 hnone
                                          | L100 => cases d3 <;> simp [stepDL] at hnone
                                  | succ d2' => cases d2' <;> simp [stepDL] at hnone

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
  | mAR =>
      cases R with
      | nil => simp [sys, stepMacro] at hnone
      | cons f Rt =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 | R01 | R101 => simp [sys, stepMacro] at hnone
          | R001 => cases d <;> simp [sys, stepMacro] at hnone
  | mDL =>
      obtain ⟨k_h, cfg_h, hk, hms, hh⟩ := step_halt_mDL L R hv.1 hnone
      exact ⟨k_h, cfg_h, by omega, hms, hh⟩
  | mCL =>
      cases L with
      | nil => simp [sys, stepMacro] at hnone
      | cons f Lt =>
          rcases f with ⟨t, d⟩
          cases t with
          | L100 => simp [sys, stepMacro] at hnone
          | Z => cases d <;> simp [sys, stepMacro] at hnone
          | O =>
              cases d with
              | zero => simp [sys, stepMacro] at hnone
              | succ d' =>
                  cases d' with
                  | zero =>
                      have hsub : validL ((.O, 0) :: Lt) = true := by
                        cases Lt with
                        | nil => rfl
                        | cons r1 rs1 =>
                            rcases r1 with ⟨t1, d1⟩
                            cases t1 with
                            | O => simp [validL] at hv
                            | L100 => simpa [validL] using hv.1
                            | Z => cases d1 <;> simpa [validL] using hv.1
                      have hn : stepDL ((.O, 0) :: Lt) R = none := by simpa [sys, stepMacro] using hnone
                      obtain ⟨k_h, cfg_h, hk, hms, hh⟩ := step_halt_mDL ((.O, 0) :: Lt) R hsub hn
                      refine ⟨1 + k_h, cfg_h, by omega, ?_, hh⟩
                      have h1 : multiStep target_tm (evalListCounterCfg ⟨.mCL, (.O, 1) :: Lt, R⟩) 1 =
                          some (evalListCounterCfg ⟨.mDL, (.O, 0) :: Lt, R⟩) := by
                        simp only [evalListCounterCfg, encL_O,
                          show ([1] : List (Fin 2)) ^ 2 = [1, 1] by decide, Nat.zero_add, list_pow_one, ListBlank.append]
                        exact step_mCL_1 ((1 : Fin 2) >> encCounterHalf specL Lt) (encCounterHalf specR R)
                      exact ms_add h1 hms
                  | succ d'' =>
                      obtain ⟨cfg_h, hms, hh⟩ := step_mDL_11_halt
                        ((([1] : List (Fin 2)) ^ d'') +> encCounterHalf specL Lt) (encCounterHalf specR R)
                      refine ⟨2, cfg_h, by decide, ?_, hh⟩
                      have h1 : multiStep target_tm (evalListCounterCfg ⟨.mCL, (.O, d'' + 2) :: Lt, R⟩) 1 =
                          some (((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d'') +> encCounterHalf specL Lt))
                            <{{3}} ((1 : Fin 2) >> encCounterHalf specR R)) := by
                        simp only [evalListCounterCfg, encL_O]
                        rw [show ([1] : List (Fin 2)) ^ (d'' + 2 + 1) = [1, 1, 1] ++ ([1] ^ d'') by
                              rw [list_pow_succ_left, list_pow_succ_left, list_pow_succ_left]; rfl,
                            append_assoc_lb]
                        simpa [ListBlank.append] using
                          step_mCL_1 ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d'') +> encCounterHalf specL Lt))
                            (encCounterHalf specR R)
                      exact ms_add h1 hms

-- ============================================================================
-- Section 8: Blank-Tape Entry, Modes Visited (≤ 3), Orbit Checkpoints (≤ 2048),
--            Unbounded Depth & Parametric `∀ n` Sweep
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨2, by decide, ?_⟩
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) =
      ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
  rw [h_init]
  simp only [sys, startState, evalListCounterCfg, encL_O, encL_nil, encR_R1, encR_nil,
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
  ⟨.mDL, [], [(.R1, 0)]⟩
private def st_3 : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [(.O, 0)], [(.R101, 0), (.R1, 0)]⟩
private def st_91 : GLCState ListCounterMode TokL TokR :=
  ⟨.mCL, [(.Z, 2), (.L100, 2), (.O, 0)], [(.R101, 3), (.R01, 0), (.R1, 4)]⟩
private def st_92 : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [(.L100, 3), (.O, 0)], [(.R101, 3), (.R01, 0), (.R1, 4)]⟩
private def st_100 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, [(.Z, 0), (.L100, 1), (.O, 0), (.Z, 0), (.L100, 7), (.O, 0)], [(.R1, 0)]⟩
private def st_200 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, [(.Z, 0), (.O, 0), (.L100, 2), (.O, 0), (.Z, 0), (.L100, 10), (.O, 0), (.L100, 0), (.O, 0)], [(.R001, 0), (.R1, 0)]⟩
private def st_300 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, [(.Z, 0), (.L100, 1), (.Z, 1), (.L100, 2), (.O, 0), (.L100, 0), (.O, 0)], [(.R101, 5), (.R1, 1), (.R001, 3), (.R101, 2), (.R01, 0), (.R1, 4)]⟩
private def st_400 : GLCState ListCounterMode TokL TokR :=
  ⟨.mDL, [(.L100, 9), (.Z, 1), (.L100, 1), (.Z, 0), (.L100, 1), (.Z, 0), (.L100, 1), (.Z, 0), (.L100, 0), (.O, 0)], [(.R001, 2), (.R101, 1), (.R1, 1), (.R001, 0), (.R1, 0)]⟩
private def st_500 : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [(.Z, 1), (.L100, 7), (.Z, 7), (.L100, 0), (.O, 0), (.Z, 0), (.L100, 0), (.Z, 3), (.L100, 0), (.O, 0)], [(.R001, 2), (.R101, 1), (.R1, 1), (.R001, 0), (.R101, 1), (.R1, 1), (.R001, 0), (.R1, 0)]⟩
private def st_515 : GLCState ListCounterMode TokL TokR :=
  ⟨.mCL, [(.Z, 1), (.L100, 0), (.O, 0), (.Z, 0), (.L100, 0), (.Z, 3), (.L100, 0), (.O, 0)], [(.R101, 12), (.R1, 1), (.R101, 1), (.R1, 1), (.R001, 0), (.R101, 1), (.R1, 1), (.R001, 0), (.R1, 0)]⟩

private theorem ck_1 : iterGuardedMacro stepMacro 1 startState = some st_1 := by decide +kernel
private theorem ck_3 : iterGuardedMacro stepMacro 2 st_1 = some st_3 := by decide +kernel
private theorem ck_91 : iterGuardedMacro stepMacro 88 st_3 = some st_91 := by decide +kernel
private theorem ck_92 : iterGuardedMacro stepMacro 1 st_91 = some st_92 := by decide +kernel
private theorem ck_100 : iterGuardedMacro stepMacro 8 st_92 = some st_100 := by decide +kernel
private theorem ck_200 : iterGuardedMacro stepMacro 100 st_100 = some st_200 := by decide +kernel
private theorem ck_300 : iterGuardedMacro stepMacro 100 st_200 = some st_300 := by decide +kernel
private theorem ck_400 : iterGuardedMacro stepMacro 100 st_300 = some st_400 := by decide +kernel
private theorem ck_500 : iterGuardedMacro stepMacro 100 st_400 = some st_500 := by decide +kernel
private theorem ck_515 : iterGuardedMacro stepMacro 15 st_500 = some st_515 := by decide +kernel

private theorem iter_3 : iterGuardedMacro stepMacro 3 startState = some st_3 :=
  iter_add stepMacro 1 2 startState st_1 st_3 ck_1 ck_3

private theorem iter_91 : iterGuardedMacro stepMacro 91 startState = some st_91 :=
  iter_add stepMacro 3 88 startState st_3 st_91 iter_3 ck_91

private theorem iter_92 : iterGuardedMacro stepMacro 92 startState = some st_92 :=
  iter_add stepMacro 91 1 startState st_91 st_92 iter_91 ck_92

private theorem iter_515 : iterGuardedMacro stepMacro 515 startState = some st_515 := by
  have h100 := iter_add stepMacro 92 8 startState st_92 st_100 iter_92 ck_100
  have h200 := iter_add stepMacro 100 100 startState st_100 st_200 h100 ck_200
  have h300 := iter_add stepMacro 200 100 startState st_200 st_300 h200 ck_300
  have h400 := iter_add stepMacro 300 100 startState st_300 st_400 h300 ck_400
  have h500 := iter_add stepMacro 400 100 startState st_400 st_500 h400 ck_500
  exact iter_add stepMacro 500 15 startState st_500 st_515 h500 ck_515

/-- Every mode of `ListCounterMode` is visited on the blank-tape orbit within `3 ≤ 2048` steps! -/
theorem modes_visited_witness :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mCL => exact ⟨0, startState, by decide, rfl, rfl⟩
  | mDL => exact ⟨1, st_1, by decide, ck_1, rfl⟩
  | mAR => exact ⟨3, st_3, by decide, iter_3, rfl⟩

theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r :=
  ⟨91, st_91, by decide, iter_91, by decide, (.R101, 3), by decide, by decide⟩

theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) :=
  ⟨515, st_515, by decide, iter_515, by decide, Or.inr ⟨(.R101, 12), by decide, by decide, by decide⟩⟩

theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  let L0 := st_92.L
  let Rs : List (TokR × ℕ) := [(.R01, 0), (.R1, 4)]
  let s' : GLCState ListCounterMode TokL TokR := ⟨.mAR, pushL100 3 L0, Rs⟩
  have hs : sys.stepMacro st_92 = some s' := rfl
  refine ⟨92, st_92, s', 20, by decide, iter_92, hs, by decide, ?_, ?_⟩
  · change multiStep target_tm
      ((encCounterHalf specL L0) {{0}}> (encCounterHalf specR ((.R101, 3) :: Rs))) 20 =
      some ((encCounterHalf specL (pushL100 3 L0)) {{0}}> (encCounterHalf specR Rs))
    rw [encR_R101, encL_pushL100]
    exact step_mAR_R101 3 (encCounterHalf specL L0) (encCounterHalf specR Rs)
  · exact Or.inr ⟨⟨(.R101, 3), Rs, rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, by decide⟩

/-- Alternating valid right stack `R1, R001, R1, R001, ...` of length `D` (satisfies `NoAdjStride0`!). -/
private def altR : Bool → ℕ → List (TokR × ℕ)
  | _, 0 => []
  | false, n + 1 => (.R1, 0) :: altR true n
  | true, n + 1 => (.R001, 0) :: altR false n

private theorem altR_len (b : Bool) (n : ℕ) : (altR b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => cases b <;> simp [altR, ih]

private theorem validR_altR (b : Bool) (n : ℕ) : validR (altR b n) = true := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => cases b <;> rfl
      | succ m =>
          cases b with
          | false => simpa [altR, validR] using ih true
          | true => simpa [altR, validR] using ih false

theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length :=
  ⟨⟨.mAR, [], altR false D⟩, by simp [sys, validState, validL, validR_altR], by simp [altR_len]⟩

private def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [], [(.R101, n)]⟩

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
    ⟨.mAR, pushL100 n [], []⟩, 5 * (n + 1), rfl, by omega, ?_, ?_⟩
  · simp only [evalListCounterCfg, s_fam, encR_R101, encR_nil, encL_pushL100, encL_nil]
    exact step_mAR_R101 n default default
  · refine Or.inr ⟨⟨(.R101, n), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenR_R101]; omega

-- ============================================================================
-- Section 9: Remaining Audit Obligations (Modes, Tokens, Specs, Canonical, `NoAdjStride0`, `q_elim`)
-- ============================================================================

theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mAR, .mCL, .mDL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L100, .Z, .O], [.R101, .R1, .R001, .R01],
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
    anchoredL_of_validL hv.1, anchoredR_all s.R⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s _ => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg]

-- ============================================================================
-- Section 10: Full `14:18` `HasGuardedListCounterReduction` Assembly
--   (`IsOrientedListCounterModes`, `MergedCounterSideV2`, `GLCFinalStepDir`, `StrictCounterProgress`)
-- ============================================================================

def modePfxL : ListCounterMode → List (Fin 2) := fun _ => []

def modePfxR : ListCounterMode → List (Fin 2)
  | .mAR => []
  | .mCL => []
  | .mDL => [1]

private theorem effCushionL_eq (m : ListCounterMode) (L : List (TokL × ℕ)) :
    glcEffCushionLen (modePfxL m) L = cushionL m := by
  cases m <;> rfl

private theorem effCushionR_eq (m : ListCounterMode) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxR m) R = cushionR m := by
  cases m <;> cases R <;> rfl

theorem audit_oriented_modes :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      isRightMode modePfxL modePfxR := by
  intro m
  cases m with
  | mAR => exact ⟨by decide, by decide, 0, fun _ _ => rfl⟩
  | mCL => exact ⟨by decide, by decide, 2, fun _ _ => rfl⟩
  | mDL => exact ⟨by decide, by decide, 3, fun _ _ => rfl⟩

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

private theorem stackLen_pushZ_le (k : ℕ) (L : List (TokL × ℕ)) :
    pushZ k L = [] ∨ stackRecordBitLen specL L ≤ stackRecordBitLen specL (pushZ k L) := by
  cases L with
  | nil => exact Or.inl rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (right; simp [pushZ, stackRecordBitLen, recLenL_Z] <;> omega)

private theorem stackLen_pushL100_le (k : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL L ≤ stackRecordBitLen specL (pushL100 k L) := by
  cases L with
  | nil => cases k <;> simp [pushL100, stackRecordBitLen]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushL100, stackRecordBitLen, recLenL_L100] <;> omega)

private theorem stackLen_push10_le (L : List (TokL × ℕ)) :
    stackRecordBitLen specL L ≤ stackRecordBitLen specL (push10 L) := by
  cases L with
  | nil => simp [push10, pushZ, pushO, stackRecordBitLen]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L100 | O => simp [push10, pushZ, pushO, stackRecordBitLen, recLenL_O, recLenL_Z]; omega
      | Z =>
          cases d with
          | zero =>
              have := stackLen_pushL100_le 0 rest
              cases rest with
              | nil => simp [push10, pushZ, pushO, pushL100, stackRecordBitLen, recLenL_O, recLenL_Z]
              | cons r2 rs => rcases r2 with ⟨t2, d2⟩; cases t2 <;> (simp [push10, pushZ, pushO, pushL100, stackRecordBitLen, recLenL_L100, recLenL_Z] <;> omega)
          | succ d' => simp [push10, pushZ, pushO, stackRecordBitLen, recLenL_L100, recLenL_Z]; omega

private theorem stackLen_pushZ_upper (k : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushZ k L) ≤ stackRecordBitLen specL L + (k + 1) := by
  cases L with
  | nil => simp [pushZ, stackRecordBitLen]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushZ, stackRecordBitLen, recLenL_Z]; omega)

private theorem stackLen_pushR001_eq (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushR001 k R) = stackRecordBitLen specR R + 3 * (k + 1) := by
  cases R with
  | nil => simp [pushR001, stackRecordBitLen, recLenR_R001]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushR001, stackRecordBitLen, recLenR_R001]; omega)

private theorem stackLen_pushR1_eq (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushR1 k R) = stackRecordBitLen specR R + (k + 1) :=
  (hu_pushR1 k R).choose_spec.choose_spec.2.2.2

private theorem same_orient_stepDL {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepDL L R = some s') (hf : isRightMode s'.mode = false) :
    1 + stackRecordBitLen specR R ≤ cushionR s'.mode + stackRecordBitLen specR s'.R ∧
    stackRecordBitLen specL s'.L ≤ stackRecordBitLen specL L := by
  cases L with
  | nil =>
      simp [stepDL] at hs; subst hs
      simp [cushionR, stackLen_pushR101]; omega
  | cons f0 rest0 =>
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | L100 =>
          cases d0 with
          | zero =>
              simp [stepDL] at hs; subst hs
              simp [cushionR, stackLen_pushR1_eq, stackRecordBitLen, recLenL_L100]; omega
          | succ d0' =>
              simp [stepDL] at hs; subst hs
              simp [cushionR, stackLen_pushR101, stackLen_pushR1_eq, stackRecordBitLen, recLenL_L100]; omega
      | Z =>
          cases d0 with
          | zero =>
              cases rest0 with
              | nil => simp [stepDL] at hs
              | cons f1 rest1 =>
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | L100 =>
                      simp [stepDL] at hs; subst hs
                      have hzu := stackLen_pushZ_upper 0 rest1
                      simp [cushionR, stackLen_pushR001_eq, stackRecordBitLen, recLenL_Z, recLenL_L100] at hzu ⊢; omega
                  | Z => simp [stepDL] at hs
                  | O =>
                      cases d1 with
                      | zero =>
                          cases rest1 with
                          | nil =>
                              simp [stepDL] at hs; subst hs
                              simp [cushionR, stackLen_pushR001_eq, stackRecordBitLen]
                          | cons f2 rest2 =>
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | Z =>
                                  cases d2 with
                                  | zero =>
                                      simp [stepDL] at hs; subst hs
                                      simp [cushionR, stackLen_pushR001_eq, stackRecordBitLen, recLenL_Z, recLenL_O]; omega
                                  | succ _ => simp [stepDL] at hs
                              | O => simp [stepDL] at hs
                              | L100 =>
                                  cases d2 <;> (simp [stepDL] at hs; subst hs; simp [isRightMode] at hf)
                      | succ d1' =>
                          cases d1' <;> (simp [stepDL] at hs; subst hs; simp [isRightMode] at hf)
          | succ d0' =>
              cases d0' with
              | zero =>
                  simp [stepDL] at hs; subst hs
                  simp [cushionR, stackLen_pushR101, stackRecordBitLen, recLenL_Z]; omega
              | succ d0'' =>
                  cases d0'' <;> (simp [stepDL] at hs; subst hs; simp [isRightMode] at hf)
      | O =>
          cases d0 with
          | succ _ => simp [stepDL] at hs
          | zero =>
              cases rest0 with
              | nil =>
                  simp [stepDL] at hs; subst hs
                  simp [cushionR, stackLen_pushR1_eq, stackRecordBitLen]; omega
              | cons f1 rest1 =>
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | L100 | O => simp [stepDL] at hs
                  | Z =>
                      cases d1 with
                      | succ _ => simp [stepDL] at hs
                      | zero =>
                          cases rest1 with
                          | nil => simp [stepDL] at hs
                          | cons f2 rest2 =>
                              rcases f2 with ⟨t2, d2⟩
                              cases t2 with
                              | Z => simp [stepDL] at hs
                              | L100 =>
                                  cases d2 with
                                  | zero =>
                                      simp [stepDL] at hs; subst hs
                                      have hzu := stackLen_pushZ_upper 0 rest2
                                      simp [cushionR, stackRecordBitLen, recLenR_R01, stackLen_pushR1_eq, recLenL_O, recLenL_Z, recLenL_L100] at hzu ⊢; omega
                                  | succ d2' =>
                                      simp [stepDL] at hs; subst hs
                                      have hzu := stackLen_pushZ_upper 0 rest2
                                      simp [cushionR, stackLen_pushR001_eq, stackRecordBitLen, recLenR_R01, stackLen_pushR1_eq, recLenL_O, recLenL_Z, recLenL_L100] at hzu ⊢; omega
                              | O =>
                                  cases d2 with
                                  | zero =>
                                      cases rest2 with
                                      | nil =>
                                          simp [stepDL] at hs; subst hs
                                          simp [cushionR, stackRecordBitLen, recLenR_R01, stackLen_pushR1_eq]; omega
                                      | cons f3 rest3 =>
                                          rcases f3 with ⟨t3, d3⟩
                                          cases t3 with
                                          | Z =>
                                              cases d3 with
                                              | zero =>
                                                  simp [stepDL] at hs; subst hs
                                                  simp [cushionR, stackRecordBitLen, recLenR_R01, stackLen_pushR1_eq, recLenL_O, recLenL_Z]; omega
                                              | succ _ => simp [stepDL] at hs
                                          | O => simp [stepDL] at hs
                                          | L100 =>
                                              cases d3 <;> (simp [stepDL] at hs; subst hs; simp [isRightMode] at hf)
                                  | succ d2' =>
                                      cases d2' <;> (simp [stepDL] at hs; subst hs; simp [isRightMode] at hf)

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
  | mAR =>
      dsimp only [isRightMode] at hir ⊢
      have hm' : s'.mode = .mAR := by cases hm : s'.mode <;> rw [hm] at hir <;> simp [isRightMode] at hir ⊢
      cases R with
      | nil => simp [sys, stepMacro] at hs; subst hs; simp at hm'
      | cons f Rt =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              simp [sys, stepMacro] at hs; subst hs
              refine ⟨?_, by simp [cushionR, stackRecordBitLen, recLenR_R1]⟩
              rcases stackLen_pushZ_le d L with hnil | hle
              · exact Or.inl hnil
              · exact Or.inr (by simp [cushionL]; exact hle)
          | R01 =>
              simp [sys, stepMacro] at hs; subst hs
              exact ⟨Or.inr (by simp [cushionL]; exact stackLen_push10_le L),
                by simp [cushionR, stackRecordBitLen, recLenR_R01]⟩
          | R101 =>
              simp [sys, stepMacro] at hs; subst hs
              exact ⟨Or.inr (by simp [cushionL]; exact stackLen_pushL100_le d L),
                by simp [cushionR, stackRecordBitLen, recLenR_R101]⟩
          | R001 => cases d <;> (simp [sys, stepMacro] at hs; subst hs; simp at hm')
  | mDL =>
      dsimp only [isRightMode] at hir ⊢
      have hdl := same_orient_stepDL hs hir.symm
      exact ⟨Or.inr (by change 1 + stackRecordBitLen specR R ≤ cushionR s'.mode + stackRecordBitLen specR s'.R; exact hdl.1), by change 0 + stackRecordBitLen specL s'.L ≤ 0 + stackRecordBitLen specL L; simp only [Nat.zero_add]; exact hdl.2⟩
  | mCL =>
      dsimp only [isRightMode] at hir ⊢
      cases L with
      | nil => simp [sys, stepMacro] at hs; subst hs; simp [isRightMode] at hir
      | cons f Lt =>
          rcases f with ⟨t, d⟩
          cases t with
          | L100 =>
              simp [sys, stepMacro] at hs; subst hs
              exact ⟨Or.inr (by simp [cushionR, stackLen_pushR101]),
                by simp [cushionL, stackRecordBitLen, recLenL_L100]⟩
          | Z => cases d <;> (simp [sys, stepMacro] at hs; subst hs; simp [isRightMode] at hir)
          | O =>
              cases d with
              | zero =>
                  simp [sys, stepMacro] at hs; subst hs
                  exact ⟨Or.inr (by simp [cushionR]),
                    by simp [cushionL, stackRecordBitLen, recLenL_O]⟩
              | succ d' =>
                  cases d' with
                  | succ _ => simp [sys, stepMacro] at hs
                  | zero =>
                      have hs_dl : stepDL ((.O, 0) :: Lt) R = some s' := by simpa [sys, stepMacro] using hs
                      have hdl := same_orient_stepDL hs_dl hir.symm
                      refine ⟨Or.inr (by change 0 + stackRecordBitLen specR R ≤ cushionR s'.mode + stackRecordBitLen specR s'.R; have := hdl.1; omega), ?_⟩
                      simp only [cushionL, stackRecordBitLen, recLenL_O] at hdl ⊢; omega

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

private theorem final_dir_to_A {c c' : Cfg (Fin 2) (Fin 6)}
    (hs : step target_tm c = some c') (hq : c'.q = some 0) :
    glcStepMoveDir target_tm c = some Dir.right := by
  rcases c with ⟨mq, ⟨hd, l, r⟩⟩
  cases mq with
  | none => cases hs
  | some q =>
      match q, hd with
      | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 =>
          simp [step, target_tm] at hs; subst hs; simp at hq
      | 5, 1 => simp [step, target_tm] at hs
      | 0, 1 | 2, 0 =>
          simp [glcStepMoveDir, target_tm]

private theorem final_dir_to_D {c c' : Cfg (Fin 2) (Fin 6)}
    (hs : step target_tm c = some c') (hq : c'.q = some 3) :
    glcStepMoveDir target_tm c = some Dir.left := by
  rcases c with ⟨mq, ⟨hd, l, r⟩⟩
  cases mq with
  | none => cases hs
  | some q =>
      match q, hd with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 3, 0 | 3, 1 | 4, 1 | 5, 0 =>
          simp [step, target_tm] at hs; subst hs; simp at hq
      | 5, 1 => simp [step, target_tm] at hs
      | 2, 1 | 4, 0 =>
          simp [glcStepMoveDir, target_tm]

private theorem mAR_target_ne_mCL {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : sys.stepMacro ⟨.mAR, L, R⟩ = some s') :
    s'.mode = .mAR ∨ s'.mode = .mDL := by
  cases R with
  | nil => simp [sys, stepMacro] at hs; subst hs; exact Or.inr rfl
  | cons f Rt =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => simp [sys, stepMacro] at hs; subst hs; exact Or.inl rfl
      | R01 => simp [sys, stepMacro] at hs; subst hs; exact Or.inl rfl
      | R101 => simp [sys, stepMacro] at hs; subst hs; exact Or.inl rfl
      | R001 => cases d <;> (simp [sys, stepMacro] at hs; subst hs; exact Or.inr rfl)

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
    rcases s with ⟨m, L, R⟩
    have hmAR : m = .mAR := by cases m <;> simp [isRightMode] at hm1 ⊢
    subst hmAR
    have htgt := mAR_target_ne_mCL hs
    have hmDL : s'.mode = .mDL := by
      rcases htgt with h | h
      · rw [h] at hm2; simp [isRightMode] at hm2
      · exact h
    obtain ⟨cp, hprev, hstep⟩ := multiStep_last_step target_tm _ _ k_step hj.1 hms
    refine ⟨cp, hprev, final_dir_to_D hstep ?_⟩
    rcases s' with ⟨m', L', R'⟩; simp only at hmDL; subst hmDL; rfl
  · intro hm1 hm2
    have hmAR' : s'.mode = .mAR := by
      rcases s' with ⟨m', L', R'⟩; cases m' <;> simp [isRightMode] at hm2 ⊢
    obtain ⟨cp, hprev, hstep⟩ := multiStep_last_step target_tm _ _ k_step hj.1 hms
    refine ⟨cp, hprev, final_dir_to_A hstep ?_⟩
    rcases s' with ⟨m', L', R'⟩; simp only at hmAR'; subst hmAR'; rfl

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
    Or.inr ⟨right_truly_nowhere_dense, orbit_nd_witness⟩,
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

end BusyBeaver.M_1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LBHHH.PriorGuarded
