/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

-- ============================================================================
-- Section 1: Purely Symbolic 2-Mode Zero-Cushion Guarded List-Counter System
-- ============================================================================

/-- Two nullary head modes of Holdout this machine (`1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`).
    Both map to distinct raw TM control states `{1 (B), 5 (F)}` with ZERO cushions
    (`modePfxL = modePfxR = []`), eliminating **4 raw TM states** `{0 (A), 2 (C), 3 (D), 4 (E)}` (`GLC-4`). -/
inductive ListCounterMode
  | mBR
  | mFL
  deriving DecidableEq, Repr

/-- Left stack record tags (pure alternating anchored binary RLE, all `stride = 1`):
    - `L0`: `[0]^(z+1)` (`delim = [], body = [0], sfx = []`)
    - `L1`: `[1]^(a+1)` (`delim = [], body = [1], sfx = []`) -/
inductive TokL
  | L0
  | L1
  deriving DecidableEq, Repr

/-- Right stack record tag (active `NoFactor [0, 0, 1]`, `stride = 1`):
    - `RO`: `[1]^(d+1) ++ [0]` (`delim = [], body = [1], sfx = [0]`) -/
inductive TokR
  | RO
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L0 => [0]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body := fun _ => [1]
  sfx := fun _ => [0]
  stride := fun _ => 1
  offset := fun _ => 1

def modeIsRight : ListCounterMode → Bool
  | .mBR => true
  | .mFL => false

def modePfxL (_ : ListCounterMode) : List (Fin 2) := []
def modePfxR (_ : ListCounterMode) : List (Fin 2) := []

/-- Alternating `L0`/`L1` invariant anchored by `L1` at the open blank end. -/
def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L1, _)] => true
  | [(.L0, _)] => false
  | (.L0, _) :: (.L1, d₂) :: rest => validL ((.L1, d₂) :: rest)
  | (.L1, _) :: (.L0, d₂) :: rest => validL ((.L0, d₂) :: rest)
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L

/-- Push `n + 1` ones onto `L`, merging into a leading `L1` if present. -/
def pushL1 (n : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, n)]
  | (.L1, a) :: rest => (.L1, a + n + 1) :: rest
  | (.L0, z) :: rest => (.L1, n) :: (.L0, z) :: rest

/-- Push `n + 1` zeros onto `L`, absorbing into blank `[]` or merging into leading `L0`. -/
def pushL0 (n : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, z) :: rest => (.L0, z + n + 1) :: rest
  | (.L1, a) :: rest => (.L0, n) :: (.L1, a) :: rest

/-- Push `q` copies of `[1, 0, 0]` (`1` closest to head) onto `L`. -/
def pushL100s : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | q + 1, L => pushL1 0 (pushL0 1 (pushL100s q L))

/-- Prepend `k + 1` ones onto `R`, merging into the top `RO` record if present. -/
def bumpR (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.RO, k)]
  | (.RO, d) :: rest => (.RO, d + k + 1) :: rest

/-- Exact constructive 2-mode macro transition function (`0` cushions, `max k_halt = 3`). -/
def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mBR =>
      match s.R with
      | (.RO, d) :: restR =>
          let q := d / 3
          let L_mid := pushL100s q s.L
          match d % 3 with
          | 0 => some ⟨.mBR, pushL1 0 (pushL0 0 L_mid), restR⟩
          | 1 => some ⟨.mFL, pushL0 0 L_mid, bumpR 1 restR⟩
          | _ => some ⟨.mBR, pushL1 0 (pushL0 0 L_mid), bumpR 1 restR⟩
      | [] =>
          match s.L with
          | [] => none
          | (.L0, _) :: _ => none
          | (.L1, 0) :: [] => some ⟨.mBR, [(.L1, 0)], [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, 0) :: rest2 =>
              some ⟨.mFL, pushL0 0 (pushL1 0 rest2), [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, 1) :: rest2 =>
              some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: rest2, [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, 2) :: rest2 =>
              some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest2, [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, 3) :: rest2 =>
              some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 2) :: rest2, [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, z + 4) :: rest2 =>
              some ⟨.mBR, (.L1, 0) :: (.L0, 1) :: (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: (.L0, z) :: rest2, [(.RO, 0)]⟩
          | (.L1, 0) :: (.L1, _) :: _ => none -- unreachable under validL
          | (.L1, 1) :: [] => some ⟨.mBR, [(.L1, 0), (.L0, 0), (.L1, 0)], []⟩
          | (.L1, 1) :: rest => some ⟨.mBR, pushL1 0 (pushL0 0 rest), [(.RO, 0)]⟩
          | (.L1, a + 2) :: rest =>
              some ⟨.mBR, (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: (.L1, a) :: rest, []⟩
  | .mFL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], bumpR 1 s.R⟩
      | (.L0, 0) :: (.L1, 0) :: rest2 => some ⟨.mFL, rest2, (.RO, 0) :: s.R⟩
      | (.L0, 0) :: (.L1, 1) :: rest2 => some ⟨.mFL, (.L1, 0) :: rest2, (.RO, 0) :: s.R⟩
      | (.L0, 0) :: (.L1, 2) :: rest2 => some ⟨.mFL, (.L1, 1) :: rest2, (.RO, 0) :: s.R⟩
      | (.L0, 0) :: (.L1, a + 3) :: rest2 =>
          some ⟨.mBR, (.L1, a) :: rest2, (.RO, 2) :: s.R⟩
      | (.L0, 0) :: _ => some ⟨.mFL, [], (.RO, 0) :: s.R⟩ -- unreachable under validL
      | (.L0, 1) :: (.L1, 0) :: rest2 => some ⟨.mBR, pushL1 0 (pushL0 0 rest2), bumpR 0 s.R⟩
      | (.L0, 1) :: (.L1, a + 1) :: rest2 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, 0) :: (.L1, a) :: rest2, bumpR 0 s.R⟩
      | (.L0, 1) :: _ => some ⟨.mBR, [(.L1, 0)], bumpR 0 s.R⟩ -- unreachable under validL
      | (.L0, 2) :: rest => some ⟨.mBR, pushL1 0 rest, bumpR 1 s.R⟩
      | (.L0, z + 3) :: rest => some ⟨.mBR, (.L1, 0) :: (.L0, z) :: rest, bumpR 1 s.R⟩
      | (.L1, 0) :: [] => some ⟨.mBR, [(.L1, 0)], (.RO, 0) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: rest3 => some ⟨.mFL, rest3, (.RO, 1) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, 1) :: rest3 => some ⟨.mFL, (.L1, 0) :: rest3, (.RO, 1) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, 2) :: rest3 => some ⟨.mFL, (.L1, 1) :: rest3, (.RO, 1) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, a + 3) :: rest3 =>
          some ⟨.mBR, (.L1, a) :: rest3, (.RO, 3) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: _ => some ⟨.mFL, [], (.RO, 1) :: s.R⟩ -- unreachable under validL
      | (.L1, 0) :: (.L0, 1) :: rest2 => some ⟨.mBR, pushL1 0 rest2, (.RO, 0) :: s.R⟩
      | (.L1, 0) :: (.L0, z + 2) :: rest2 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, z) :: rest2, (.RO, 0) :: s.R⟩
      | (.L1, 0) :: (.L1, _) :: _ => some ⟨.mBR, [(.L1, 0)], (.RO, 0) :: s.R⟩ -- unreachable
      | (.L1, 1) :: [] => none
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: [] =>
          some ⟨.mFL, [(.L0, 0), (.L1, 0)], (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: rest4 =>
          some ⟨.mFL, pushL0 0 (pushL1 0 rest4), (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest4 =>
          some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: rest4, (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 2) :: rest4 =>
          some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest4, (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 3) :: rest4 =>
          some ⟨.mBR, pushL1 0 rest4, (.RO, 2) :: (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, z + 4) :: rest4 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, z) :: rest4, (.RO, 2) :: (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L1, _) :: _ => none -- unreachable
      | (.L1, 1) :: (.L0, 0) :: (.L1, 1) :: rest3 =>
          some ⟨.mBR, pushL1 1 (pushL0 0 rest3), bumpR 1 s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, a + 2) :: rest3 =>
          some ⟨.mBR, (.L1, 1) :: (.L0, 0) :: (.L1, a) :: rest3, bumpR 1 s.R⟩
      | (.L1, 1) :: (.L0, 0) :: _ => none -- unreachable
      | (.L1, 1) :: (.L0, _ + 1) :: _ => none
      | (.L1, 1) :: (.L1, _) :: _ => none -- unreachable
      | (.L1, a + 2) :: rest => some ⟨.mBR, (.L1, a) :: rest, bumpR 1 s.R⟩

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mBR, [(.L1, 0)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mBR => (encCounterHalf specL s.L) {{1}}> (encCounterHalf specR s.R)
  | .mFL => (encCounterHalf specL s.L) <{{5}} (encCounterHalf specR s.R)

-- ============================================================================
-- Section 2: Bit-Length, `validL`, and Tape-Encoding Primitives
-- ============================================================================

abbrev zB := ListBlank (Fin 2)

@[simp] private lemma list_pow_zero_lb (w : List (Fin 2)) : (w ^ 0 : List (Fin 2)) = [] := rfl
@[simp] private lemma list_pow_one_lb (w : List (Fin 2)) : (w ^ 1 : List (Fin 2)) = w := List.append_nil w
@[simp] private lemma list_pow_two_lb (b : Fin 2) (t : zB) : (([b] : List (Fin 2)) ^ 2) +> t = b >> b >> t := rfl
@[simp] private lemma list_pow_three_lb (b : Fin 2) (t : zB) : (([b] : List (Fin 2)) ^ 3) +> t = b >> b >> b >> t := rfl
@[simp] private lemma list_pow_four_lb (b : Fin 2) (t : zB) : (([b] : List (Fin 2)) ^ 4) +> t = b >> b >> b >> b >> t := rfl
@[simp] private lemma list_pow_five_lb (b : Fin 2) (t : zB) : (([b] : List (Fin 2)) ^ 5) +> t = b >> b >> b >> b >> b >> t := rfl
private theorem list_pow_succ_left (w : List (Fin 2)) (n : ℕ) :
    (w ^ (n + 1) : List (Fin 2)) = w ++ (w ^ n : List (Fin 2)) := rfl

@[simp] private lemma cons_append_lb (a : Fin 2) (t : zB) : [a] +> t = a >> t := rfl

private theorem append_assoc_lb (a b : List (Fin 2)) (t : zB) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem length_pow_list (w : List (Fin 2)) (n : ℕ) :
    (w ^ n : List (Fin 2)).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero_lb]
  | succ k ih =>
      rw [list_pow_succ_left, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem pow_add_list (w : List (Fin 2)) (a b : ℕ) :
    (w ^ (a + b) : List (Fin 2)) = (w ^ a : List (Fin 2)) ++ (w ^ b : List (Fin 2)) := by
  induction a with
  | zero => simp [list_pow_zero_lb]
  | succ k ih =>
      rw [show k + 1 + b = (k + b) + 1 by omega, list_pow_succ_left, list_pow_succ_left, ih,
        List.append_assoc]

private theorem ones_3q_eq (q : ℕ) :
    ([(1 : Fin 2)] ^ (3 * q) : List (Fin 2)) = ([(1 : Fin 2), 1, 1] ^ q : List (Fin 2)) := by
  induction q with
  | zero => rfl
  | succ k ih =>
      rw [show 3 * (k + 1) = 3 + 3 * k by omega, pow_add_list, ih, list_pow_succ_left]
      rfl

private theorem zeros_pow_default : ∀ n : ℕ, ([(0 : Fin 2)] ^ n) +> (default : zB) = default
  | 0 => rfl
  | n + 1 => by
      rw [list_pow_succ_left, append_assoc_lb, zeros_pow_default n]
      exact zero_cons_default

@[simp] private lemma evalRecL_L0 (d : ℕ) :
    evalCounterRecord specL (.L0, d) = ([(0 : Fin 2)] ^ (d + 1)) := by
  simp [evalCounterRecord, specL]

@[simp] private lemma evalRecL_L1 (d : ℕ) :
    evalCounterRecord specL (.L1, d) = ([(1 : Fin 2)] ^ (d + 1)) := by
  simp [evalCounterRecord, specL]

@[simp] private lemma evalRecR_RO (d : ℕ) :
    evalCounterRecord specR (.RO, d) = ([(1 : Fin 2)] ^ (d + 1)) ++ [0] := by
  simp [evalCounterRecord, specR]

@[simp] private lemma recLenL_eq (t : TokL) (d : ℕ) :
    recordBitLen specL (t, d) = d + 1 := by
  cases t <;> simp [recordBitLen, length_pow_list]

@[simp] private lemma recLenR_eq (d : ℕ) :
    recordBitLen specR (.RO, d) = d + 2 := by
  simp [recordBitLen, length_pow_list]

@[simp] private lemma stackLen_nil {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) :
    stackRecordBitLen spec [] = 0 := rfl

@[simp] private lemma stackLen_append {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (a b : List (Tok × ℕ)) :
    stackRecordBitLen spec (a ++ b) = stackRecordBitLen spec a + stackRecordBitLen spec b := by
  induction a with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

private theorem encL_nil : encCounterHalf specL [] = default := rfl
private theorem encR_nil : encCounterHalf specR [] = default := rfl

private theorem encL_L0 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: Ls) = ([(0 : Fin 2)] ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L0]

private theorem encL_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: Ls) = ([(1 : Fin 2)] ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L1]

private theorem encR_RO (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.RO, d) :: Rs) =
      ([(1 : Fin 2)] ^ (d + 1)) +> ((0 : Fin 2) >> encCounterHalf specR Rs) := by
  simp [encCounterHalf, evalRecR_RO, append_assoc_lb, ListBlank.append]

private theorem encL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 n L) = ([(1 : Fin 2)] ^ (n + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushL1, encL_L1, encL_nil]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L0 => simp [pushL1, encL_L1]
      | L1 =>
          simp only [pushL1, encL_L1]
          rw [show a + n + 1 + 1 = (n + 1) + (a + 1) by omega, pow_add_list, append_assoc_lb]

private theorem encL_pushL0 (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL0 n L) = ([(0 : Fin 2)] ^ (n + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushL0, encL_nil, zeros_pow_default]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L1 => simp [pushL0, encL_L0]
      | L0 =>
          simp only [pushL0, encL_L0]
          rw [show a + n + 1 + 1 = (n + 1) + (a + 1) by omega, pow_add_list, append_assoc_lb]

private theorem encL_pushL100s (q : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL100s q L) =
      ([(1 : Fin 2), 0, 0] ^ q) +> encCounterHalf specL L := by
  induction q with
  | zero => rfl
  | succ k ih =>
      simp only [pushL100s, encL_pushL1, encL_pushL0, ih]
      rw [list_pow_succ_left, append_assoc_lb]
      rfl

private theorem encR_bumpR (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (bumpR k R) = ([(1 : Fin 2)] ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil =>
      simp only [bumpR, encR_RO, encR_nil, zero_cons_default]
  | cons hd tl =>
      rcases hd with ⟨t, d⟩
      cases t
      simp only [bumpR, encR_RO]
      rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_list, append_assoc_lb]

private theorem validL_pushL1 (n : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL1 n L) = true := by
  cases L with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L0 =>
          cases tl with
          | nil => simp [validL] at h
          | cons hd2 tl2 =>
              rcases hd2 with ⟨t2, b⟩
              cases t2 with
              | L0 => simp [validL] at h
              | L1 => simpa [pushL1, validL] using h
      | L1 =>
          cases tl with
          | nil => rfl
          | cons hd2 tl2 =>
              rcases hd2 with ⟨t2, b⟩
              cases t2 with
              | L1 => simp [validL] at h
              | L0 => simpa [pushL1, validL] using h

private theorem validL_pushL0 (n : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL0 n L) = true := by
  cases L with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L1 =>
          cases tl with
          | nil => rfl
          | cons hd2 tl2 =>
              rcases hd2 with ⟨t2, b⟩
              cases t2 with
              | L1 => simp [validL] at h
              | L0 => simpa [pushL0, validL] using h
      | L0 =>
          cases tl with
          | nil => simp [validL] at h
          | cons hd2 tl2 =>
              rcases hd2 with ⟨t2, b⟩
              cases t2 with
              | L0 => simp [validL] at h
              | L1 => simpa [pushL0, validL] using h

private theorem validL_pushL100s (q : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (pushL100s q L) = true := by
  induction q with
  | zero => exact h
  | succ k ih => exact validL_pushL1 0 (validL_pushL0 1 ih)

private theorem validL_tail_L0 {a : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L0, a) :: rest) = true) : validL rest = true := by
  cases rest with
  | nil => simp [validL] at h
  | cons hd tl =>
      rcases hd with ⟨t, b⟩
      cases t with
      | L0 => simp [validL] at h
      | L1 => simpa [validL] using h

private theorem validL_tail_L1 {a : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L1, a) :: rest) = true) : validL rest = true := by
  cases rest with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, b⟩
      cases t with
      | L1 => simp [validL] at h
      | L0 => simpa [validL] using h

private theorem validL_L0_head {a : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L0, a) :: rest) = true) :
    ∃ b rest2, rest = (.L1, b) :: rest2 ∧ validL ((.L1, b) :: rest2) = true := by
  cases rest with
  | nil => simp [validL] at h
  | cons hd tl =>
      rcases hd with ⟨t, b⟩
      cases t with
      | L0 => simp [validL] at h
      | L1 => exact ⟨b, tl, rfl, by simpa [validL] using h⟩

private theorem validL_L0_change {a a' : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L0, a) :: rest) = true) : validL ((.L0, a') :: rest) = true := by
  rcases validL_L0_head h with ⟨b, rest2, rfl, hv⟩
  simpa [validL] using hv

private theorem validL_L1_change {a a' : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L1, a) :: rest) = true) : validL ((.L1, a') :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, b⟩
      cases t with
      | L1 => simp [validL] at h
      | L0 => simpa [validL] using h

private theorem validL_L1_tail_cases {a : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L1, a) :: rest) = true) :
    rest = [] ∨ ∃ z rest2, rest = (.L0, z) :: rest2 ∧ validL ((.L0, z) :: rest2) = true := by
  cases rest with
  | nil => exact Or.inl rfl
  | cons hd tl =>
      rcases hd with ⟨t, z⟩
      cases t with
      | L1 => simp [validL] at h
      | L0 => exact Or.inr ⟨z, tl, rfl, by simpa [validL] using h⟩

private theorem stackLen_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL1 n L) = stackRecordBitLen specL L + (n + 1) := by
  cases L with
  | nil => simp [pushL1, stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t <;> simp [pushL1, stackRecordBitLen] <;> omega

private theorem stackLen_pushL0_ge (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL L ≤ stackRecordBitLen specL (pushL0 n L) := by
  cases L with
  | nil => simp [pushL0, stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t <;> simp [pushL0, stackRecordBitLen] <;> omega

private theorem stackLen_pushL100s_ge (q : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL L ≤ stackRecordBitLen specL (pushL100s q L) := by
  induction q with
  | zero => exact le_rfl
  | succ k ih =>
      simp only [pushL100s, stackLen_pushL1]
      have h0 := stackLen_pushL0_ge 1 (pushL100s k L)
      omega

private theorem stackLen_bumpR_ge (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR R + (k + 1) ≤ stackRecordBitLen specR (bumpR k R) := by
  cases R with
  | nil => simp [bumpR, stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, d⟩
      cases t
      simp [bumpR, stackRecordBitLen]; omega

-- ============================================================================
-- Section 3: Canonical `Merged`/`Anchored`, Injectivity, and `NoFactor [0,0,1]`
-- ============================================================================

private theorem mergedL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true →
    MergedCounterSide specL L
  | [], _ => trivial
  | [(.L1, _)], _ => by simp [MergedCounterSide, specL]
  | [(.L0, _)], h => by simp [validL] at h
  | (.L0, _) :: (.L1, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by simp [specL], ?_,
        mergedL_of_validL (by simpa [validL] using h)⟩
      cases rest with
      | nil => trivial
      | cons r3 _ => simp [specL]
  | (.L1, _) :: (.L0, d₂) :: rest, h => by
      refine ⟨by simp [specL], by simp [specL], by simp [specL], ?_,
        mergedL_of_validL (by simpa [validL] using h)⟩
      cases rest with
      | nil => trivial
      | cons r3 _ => simp [specL]
  | (.L0, _) :: (.L0, _) :: _, h => by simp [validL] at h
  | (.L1, _) :: (.L1, _) :: _, h => by simp [validL] at h

private theorem anchoredL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true →
    AnchoredCounterSide specL L
  | [], _ => trivial
  | [(.L1, d)], _ => ⟨1, by rw [evalRecL_L1, list_pow_succ_left]; simp, by decide⟩
  | [(.L0, _)], h => by simp [validL] at h
  | (.L0, _) :: (.L1, d₂) :: rest, h => anchoredL_of_validL (L := (.L1, d₂) :: rest) h
  | (.L1, _) :: (.L0, d₂) :: rest, h => anchoredL_of_validL (L := (.L0, d₂) :: rest) h
  | (.L0, _) :: (.L0, _) :: _, h => by simp [validL] at h
  | (.L1, _) :: (.L1, _) :: _, h => by simp [validL] at h

private theorem mergedR_all : ∀ R : List (TokR × ℕ), MergedCounterSide specR R
  | [] => trivial
  | [(.RO, _)] => by simp [MergedCounterSide, specR]
  | (.RO, _) :: r₂ :: rest =>
      ⟨by simp [specR], by simp [specR], by simp [specR],
        by cases rest with | nil => trivial | cons _ _ => simp [specR],
        mergedR_all (r₂ :: rest)⟩

private theorem anchoredR_all : ∀ R : List (TokR × ℕ), AnchoredCounterSide specR R
  | [] => trivial
  | [(.RO, d)] => ⟨1, by rw [evalRecR_RO, list_pow_succ_left]; simp, by decide⟩
  | _ :: r₂ :: rest => anchoredR_all (r₂ :: rest)

private theorem cons_pow_head_one (d : ℕ) (t : zB) :
    (([(1 : Fin 2)] ^ (d + 1)) +> t).head = 1 := by
  rw [list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private theorem cons_pow_head_zero (d : ℕ) (t : zB) :
    (([(0 : Fin 2)] ^ (d + 1)) +> t).head = 0 := by
  rw [list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private theorem ones_drop_inj : ∀ {d₁ d₂ : ℕ} {t₁ t₂ : zB},
    t₁.head = 0 → t₂.head = 0 →
    ([(1 : Fin 2)] ^ d₁) +> t₁ = ([(1 : Fin 2)] ^ d₂) +> t₂ →
    d₁ = d₂ ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, d₂ + 1, t₁, t₂, ht₁, _, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [show ([(1 : Fin 2)] ^ 0) +> t₁ = t₁ from rfl, ht₁, cons_pow_head_one] at hh
      exact absurd hh (by decide)
  | d₁ + 1, 0, t₁, t₂, _, ht₂, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [show ([(1 : Fin 2)] ^ 0) +> t₂ = t₂ from rfl, ht₂, cons_pow_head_one] at hh
      exact absurd hh (by decide)
  | d₁ + 1, d₂ + 1, t₁, t₂, ht₁, ht₂, heq => by
      rw [list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb] at heq
      have htl := congrArg Turing.ListBlank.tail heq
      simp only [ListBlank.append, Turing.ListBlank.tail_cons] at htl
      obtain ⟨hd, ht⟩ := ones_drop_inj ht₁ ht₂ htl
      exact ⟨congrArg Nat.succ hd, ht⟩

private theorem zeros_drop_inj : ∀ {d₁ d₂ : ℕ} {t₁ t₂ : zB},
    t₁.head = 1 → t₂.head = 1 →
    ([(0 : Fin 2)] ^ d₁) +> t₁ = ([(0 : Fin 2)] ^ d₂) +> t₂ →
    d₁ = d₂ ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, d₂ + 1, t₁, t₂, ht₁, _, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [show ([(0 : Fin 2)] ^ 0) +> t₁ = t₁ from rfl, ht₁, cons_pow_head_zero] at hh
      exact absurd hh (by decide)
  | d₁ + 1, 0, t₁, t₂, _, ht₂, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [show ([(0 : Fin 2)] ^ 0) +> t₂ = t₂ from rfl, ht₂, cons_pow_head_zero] at hh
      exact absurd hh (by decide)
  | d₁ + 1, d₂ + 1, t₁, t₂, ht₁, ht₂, heq => by
      rw [list_pow_succ_left, append_assoc_lb, list_pow_succ_left, append_assoc_lb] at heq
      have htl := congrArg Turing.ListBlank.tail heq
      simp only [ListBlank.append, Turing.ListBlank.tail_cons] at htl
      obtain ⟨hd, ht⟩ := zeros_drop_inj ht₁ ht₂ htl
      exact ⟨congrArg Nat.succ hd, ht⟩

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    encCounterHalf specR R₁ = encCounterHalf specR R₂ → R₁ = R₂
  | [], [], _ => rfl
  | [], (.RO, d) :: Rs, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encR_nil, encR_RO, default_head, cons_pow_head_one] at hh
      exact absurd hh (by decide)
  | (.RO, d) :: Rs, [], heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encR_nil, encR_RO, default_head, cons_pow_head_one] at hh
      exact absurd hh (by decide)
  | (.RO, d₁) :: Rs₁, (.RO, d₂) :: Rs₂, heq => by
      rw [encR_RO, encR_RO] at heq
      obtain ⟨hd, htl⟩ := ones_drop_inj (Turing.ListBlank.head_cons _ _)
        (Turing.ListBlank.head_cons _ _) heq
      have htail := congrArg Turing.ListBlank.tail htl
      simp only [Turing.ListBlank.tail_cons] at htail
      have hRs := encR_inj htail
      have : d₁ = d₂ := by omega
      rw [this, hRs]

private theorem encL_ne_default : ∀ {L : List (TokL × ℕ)},
    validL L = true → L ≠ [] → encCounterHalf specL L ≠ default
  | [], _, hne => absurd rfl hne
  | (.L1, d) :: Ls, _, _ => fun heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encL_L1, cons_pow_head_one, default_head] at hh
      exact absurd hh (by decide)
  | (.L0, d) :: Ls, hv, _ => fun heq => by
      rcases validL_L0_head hv with ⟨b, rest2, rfl, hv'⟩
      rw [encL_L0] at heq
      have hne : encCounterHalf specL ((.L1, b) :: rest2) ≠ default :=
        encL_ne_default hv' (List.cons_ne_nil _ _)
      have heq2 : ∀ (k : ℕ) (t : zB), ([(0 : Fin 2)] ^ k) +> t = default → t = default := by
        intro k
        induction k with
        | zero => intro t h; exact h
        | succ k ih =>
            intro t h
            rw [list_pow_succ_left, append_assoc_lb] at h
            have htl := congrArg Turing.ListBlank.tail h
            simp only [ListBlank.append, Turing.ListBlank.tail_cons, default_tail] at htl
            exact ih t htl
      exact hne (heq2 (d + 1) _ heq)

private theorem encL_head_zero_of_L1_tail {a : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L1, a) :: rest) = true) : (encCounterHalf specL rest).head = 0 := by
  rcases validL_L1_tail_cases hv with rfl | ⟨z, rest2, rfl, _⟩
  · exact default_head
  · rw [encL_L0]; exact cons_pow_head_zero z _

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv₂, heq => absurd heq.symm (encL_ne_default hv₂ (List.cons_ne_nil _ _))
  | _ :: _, [], hv₁, _, heq => absurd heq (encL_ne_default hv₁ (List.cons_ne_nil _ _))
  | (.L0, d₁) :: Ls₁, (.L1, d₂) :: Ls₂, _, _, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encL_L0, encL_L1, cons_pow_head_zero, cons_pow_head_one] at hh
      exact absurd hh (by decide)
  | (.L1, d₁) :: Ls₁, (.L0, d₂) :: Ls₂, _, _, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encL_L1, encL_L0, cons_pow_head_one, cons_pow_head_zero] at hh
      exact absurd hh (by decide)
  | (.L0, d₁) :: Ls₁, (.L0, d₂) :: Ls₂, hv₁, hv₂, heq => by
      rcases validL_L0_head hv₁ with ⟨b₁, r₁, rfl, h1⟩
      rcases validL_L0_head hv₂ with ⟨b₂, r₂, rfl, h2⟩
      rw [encL_L0, encL_L0] at heq
      have hh1 : (encCounterHalf specL ((.L1, b₁) :: r₁)).head = 1 := by
        rw [encL_L1]; exact cons_pow_head_one b₁ _
      have hh2 : (encCounterHalf specL ((.L1, b₂) :: r₂)).head = 1 := by
        rw [encL_L1]; exact cons_pow_head_one b₂ _
      obtain ⟨hd, htl⟩ := zeros_drop_inj hh1 hh2 heq
      have hLs := encL_inj h1 h2 htl
      have : d₁ = d₂ := by omega
      rw [this, hLs]
  | (.L1, d₁) :: Ls₁, (.L1, d₂) :: Ls₂, hv₁, hv₂, heq => by
      rw [encL_L1, encL_L1] at heq
      obtain ⟨hd, htl⟩ := ones_drop_inj (encL_head_zero_of_L1_tail hv₁)
        (encL_head_zero_of_L1_tail hv₂) heq
      have hLs := encL_inj (validL_tail_L1 hv₁) (validL_tail_L1 hv₂) htl
      have : d₁ = d₂ := by omega
      rw [this, hLs]

private theorem right_move_eq_parts {q : Fin 6} {l₁ r₁ l₂ r₂ : zB}
    (h : (l₁ {{q}}> r₁) = (l₂ {{q}}> r₂)) : l₁ = l₂ ∧ r₁ = r₂ := by
  simp only [Cfg.mk.injEq, Turing.Tape.mk.injEq] at h
  rcases h with ⟨_, hhd, hl, htl⟩
  refine ⟨hl, Turing.ListBlank.ext_iff.mpr fun i => ?_⟩
  cases i with
  | zero => simpa [Turing.ListBlank.nth_zero] using hhd
  | succ k =>
      have := congrArg (fun t : zB => t.nth k) htl
      simpa [Turing.ListBlank.nth_succ] using this

private theorem left_move_eq_parts {q : Fin 6} {l₁ r₁ l₂ r₂ : zB}
    (h : (l₁ <{{q}} r₁) = (l₂ <{{q}} r₂)) : l₁ = l₂ ∧ r₁ = r₂ := by
  simp only [Cfg.mk.injEq, Turing.Tape.mk.injEq] at h
  rcases h with ⟨_, hhd, htl, hr⟩
  refine ⟨Turing.ListBlank.ext_iff.mpr fun i => ?_, hr⟩
  cases i with
  | zero => simpa [Turing.ListBlank.nth_zero] using hhd
  | succ k =>
      have := congrArg (fun t : zB => t.nth k) htl
      simpa [Turing.ListBlank.nth_succ] using this

theorem evalListCounterCfg_inj (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (hv₁ : sys.validState s₁ = true) (hv₂ : sys.validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [sys, validState] at hv₁ hv₂
  have hq : (evalListCounterCfg ⟨m₁, L₁, R₁⟩).q = (evalListCounterCfg ⟨m₂, L₂, R₂⟩).q :=
    congrArg Cfg.q heq
  cases m₁ <;> cases m₂ <;> simp only [evalListCounterCfg] at hq heq <;>
    try (cases hq)
  · obtain ⟨hL, hR⟩ := right_move_eq_parts heq
    rw [encL_inj hv₁ hv₂ hL, encR_inj hR]
  · obtain ⟨hL, hR⟩ := left_move_eq_parts heq
    rw [encL_inj hv₁ hv₂ hL, encR_inj hR]

private theorem no001_cons_one {t : zB}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((1 : Fin 2) >> t).nth pos = 0 ∧ ((1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((1 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero => simp [Turing.ListBlank.nth_zero, Turing.ListBlank.head_cons] at h0
  | succ p =>
      exact ht p ⟨by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h0,
        by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h1,
        by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h2⟩

private theorem no001_pow_one (d : ℕ) {t : zB}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬((([(1 : Fin 2)] ^ d) +> t).nth pos = 0 ∧
      (([(1 : Fin 2)] ^ d) +> t).nth (pos + 1) = 0 ∧
      (([(1 : Fin 2)] ^ d) +> t).nth (pos + 2) = 1) := by
  induction d with
  | zero => exact ht
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      simpa [ListBlank.append] using no001_cons_one ih

private theorem no001_encR : ∀ (R : List (TokR × ℕ)) (pos : ℕ),
    ¬((encCounterHalf specR R).nth pos = 0 ∧
      (encCounterHalf specR R).nth (pos + 1) = 0 ∧
      (encCounterHalf specR R).nth (pos + 2) = 1)
  | [], pos => fun ⟨_, _, h2⟩ => by
      have : (default : zB).nth (pos + 2) = 0 := rfl
      rw [encR_nil, this] at h2
      cases h2
  | (.RO, d) :: Rs, pos => by
      rw [encR_RO]
      refine no001_pow_one (d + 1) ?_ pos
      intro p ⟨h0, h1, h2⟩
      cases p with
      | zero =>
          cases Rs with
          | nil =>
              rw [encR_nil] at h2
              have : ((0 : Fin 2) >> (default : zB)).nth 2 = 0 := by decide
              rw [this] at h2; cases h2
          | cons hd tl =>
              rcases hd with ⟨t, d2⟩
              cases t
              rw [encR_RO] at h1
              simp only [Nat.zero_add, Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons,
                Turing.ListBlank.nth_zero, cons_pow_head_one] at h1
              exact absurd h1 (by decide)
      | succ p' =>
          exact no001_encR Rs p'
            ⟨by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h0,
             by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h1,
             by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h2⟩

theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specR s.R) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no001_encR s.R pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 4: `multiStep`, `GLCFinalStepDir`, Elementary Steps & `sweep_B_triples`
-- ============================================================================

private theorem ms_zero (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c :=
  multiStep_zero target_tm c

private theorem ms_succ {c c₁ c₂ : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (h1 : step target_tm c = some c₁) (h2 : multiStep target_tm c₁ k = some c₂) :
    multiStep target_tm c (k + 1) = some c₂ := by
  rw [multiStep_succ, h1, Option.bind_some]; exact h2

private theorem ms_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {k₁ k₂ : ℕ}
    (h1 : multiStep target_tm c₁ k₁ = some c₂)
    (h2 : multiStep target_tm c₂ k₂ = some c₃) :
    multiStep target_tm c₁ (k₁ + k₂) = some c₃ :=
  multiStep_trans h1 h2

private theorem final_dir_of_trans {c c_prev : Cfg (Fin 2) (Fin 6)} {k_pre : ℕ} {d : Dir}
    (hpre : multiStep target_tm c k_pre = some c_prev)
    (hdir : glcStepMoveDir target_tm c_prev = some d) :
    GLCFinalStepDir target_tm c (k_pre + 1) d :=
  ⟨c_prev, hpre, hdir⟩

-- Elementary single-step transitions for this machine (`1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`)
private theorem step_A0_R (L R : zB) :
    step target_tm (L {{0}}> ((0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_A0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{0}} R) = some (((1 : Fin 2) >> L) {{1}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem dir_A0_L (L R : zB) :
    glcStepMoveDir target_tm (((0 : Fin 2) >> L) <{{0}} R) = some Dir.right := by
  simp [glcStepMoveDir, target_tm, Turing.ListBlank.head_cons]
private theorem step_A1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{0}} R) = some (L <{{5}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem dir_A1_L (L R : zB) :
    glcStepMoveDir target_tm (((1 : Fin 2) >> L) <{{0}} R) = some Dir.left := by
  simp [glcStepMoveDir, target_tm, Turing.ListBlank.head_cons]
private theorem step_B0_R (L R : zB) :
    step target_tm (L {{1}}> ((0 : Fin 2) >> R)) = some (L <{{2}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_B0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{1}} R) = some (L <{{2}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_B1_R (L R : zB) :
    step target_tm (L {{1}}> ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) {{3}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_B1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{1}} R) = some (((0 : Fin 2) >> L) {{3}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_C0_L_halt (L R : zB) :
    (step target_tm (((0 : Fin 2) >> L) <{{2}} R)).isNone = true := by
  simp [step, target_tm, Turing.ListBlank.head_cons]
private theorem step_C1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{2}} R) = some (L <{{3}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_D0_R (L R : zB) :
    step target_tm (L {{3}}> ((0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_D0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{3}} R) = some (((1 : Fin 2) >> L) {{1}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem dir_D0_L (L R : zB) :
    glcStepMoveDir target_tm (((0 : Fin 2) >> L) <{{3}} R) = some Dir.right := by
  simp [glcStepMoveDir, target_tm, Turing.ListBlank.head_cons]
private theorem step_D0_R_dir (L R : zB) :
    glcStepMoveDir target_tm (L {{3}}> ((0 : Fin 2) >> R)) = some Dir.right := by
  simp [glcStepMoveDir, target_tm, Turing.ListBlank.head_cons]
private theorem step_D1_R (L R : zB) :
    step target_tm (L {{3}}> ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{4}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_D1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{3}} R) = some (((1 : Fin 2) >> L) {{4}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_E0_R (L R : zB) :
    step target_tm (L {{4}}> ((0 : Fin 2) >> R)) = some (L <{{0}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_E0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{4}} R) = some (L <{{0}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_E1_R (L R : zB) :
    step target_tm (L {{4}}> ((1 : Fin 2) >> R)) = some (L <{{1}} ((0 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_E1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{4}} R) = some (L <{{1}} ((0 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_F0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{5}} R) = some (L <{{0}} ((0 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_F1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{5}} R) = some (L <{{4}} ((0 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

/-- The single inductive loop of Holdout this machine: `mBR` sweeps `q` triples of `1`s (`3*q` ones)
    in `5*q` raw TM steps, pushing `[1, 0, 0]^q` onto `L`. -/
theorem sweep_B_triples : ∀ (q : ℕ) (L R : zB),
    multiStep target_tm (L {{1}}> (([(1 : Fin 2), 1, 1] ^ q) +> R)) (5 * q) =
      some ((([(1 : Fin 2), 0, 0] ^ q) +> L) {{1}}> R)
  | 0, _, _ => rfl
  | q + 1, L, R => by
      rw [list_pow_succ_left, append_assoc_lb]
      have h5 : multiStep target_tm
          (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (([(1 : Fin 2), 1, 1] ^ q) +> R))) 5 =
          some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> (([(1 : Fin 2), 1, 1] ^ q) +> R)) :=
        ms_succ (step_B1_R L _)
          (ms_succ (step_D1_R _ _)
            (ms_succ (step_E1_R _ _)
              (ms_succ (step_B1_L _ _)
                (ms_succ (step_D0_R _ _) (ms_zero _)))))
      have ih := sweep_B_triples q ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) R
      have hL : ([(1 : Fin 2), 0, 0] ^ q) +> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) =
          ([(1 : Fin 2), 0, 0] ^ (q + 1)) +> L := by
        rw [pow_add_list ([(1 : Fin 2), 0, 0]) q 1, append_assoc_lb]; rfl
      rw [hL] at ih
      have h5q : 5 + 5 * q = 5 * (q + 1) := by omega
      rw [← h5q]
      exact ms_trans h5 ih

-- Bounded raw-TM execution lemmas (exact steps + `GLCFinalStepDir`!)
private theorem ms_mBR_10 (L R : zB) :
    multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) 2 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> R) :=
  ms_succ (step_B1_R L _) (ms_succ (step_D0_R _ _) (ms_zero _))

private theorem ms_mBR_110 (L R : zB) :
    multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 4 =
      some (((0 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 4 Dir.left := by
  have hpre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) :=
    ms_succ (step_B1_R L _) (ms_succ (step_D1_R _ _) (ms_succ (step_E0_R _ _) (ms_zero _)))
  exact ⟨ms_trans hpre (ms_succ (step_A1_L _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_A1_L _ _)⟩

private theorem ms_mBR_1110 (L R : zB) :
    multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 8 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := by
  have h5 := sweep_B_triples 1 L ((0 : Fin 2) >> R)
  have h3 : multiStep target_tm
      (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    ms_succ (step_B0_R _ _) (ms_succ (step_C1_L _ _) (ms_succ (step_D0_L _ _) (ms_zero _)))
  exact ms_trans (by simpa [list_pow_one_lb, ListBlank.append] using h5) h3

private theorem ms_mBR_nil_10 (L : zB) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> default) 3 =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> default)) := by
  have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
  conv_lhs => rw [h0]
  exact ms_succ (step_B0_R _ _) (ms_succ (step_C1_L _ _) (ms_succ (step_D0_L _ _) (ms_zero _)))

private theorem ms_mBR_nil_10_to_mFL (L : zB) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> default) 7 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default)) ∧
    GLCFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> default) 7 Dir.left := by
  have h3 := ms_mBR_nil_10 L
  have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
  have h4 := ms_mBR_110 ((1 : Fin 2) >> L) default
  rw [show ((1 : Fin 2) >> (1 : Fin 2) >> (default : zB)) =
    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : zB)) from by rw [← h0]] at h3
  have hstep3 : multiStep target_tm
      (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default)) 3 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> default)) :=
    ms_succ (step_B1_R _ _) (ms_succ (step_D1_R _ _) (ms_succ (step_E0_R _ _) (ms_zero _)))
  have hpre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> default) 6 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> default)) :=
    ms_trans h3 hstep3
  refine ⟨?_, final_dir_of_trans hpre (dir_A1_L _ _)⟩
  have hfin := ms_trans hpre (ms_succ (step_A1_L _ _) (ms_zero _))
  simpa [zero_cons_default] using hfin

private theorem ms_mBR_nil_11 (L : zB) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> default) 6 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> default)) := by
  have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
  conv_lhs => rw [h0]
  have h6 : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> default)) 6 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> default)) :=
    ms_succ (step_B0_R _ _)
      (ms_succ (step_C1_L _ _)
        (ms_succ (step_D1_L _ _)
          (ms_succ (step_E1_R _ _)
            (ms_succ (step_B1_L _ _)
              (ms_succ (step_D0_R _ _) (ms_zero _))))))
  simpa [zero_cons_default] using h6

private theorem ms_mBR_nil_11_8 (L : zB) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> default) 8 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> default) :=
  ms_trans (ms_mBR_nil_11 L) (ms_mBR_10 _ _)

private theorem ms_mFL_000 (L R : zB) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 5 =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 5 Dir.right := by
  have hpre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 4 =
      some (((0 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    ms_succ (step_F0_L _ _)
      (ms_succ (step_A0_L _ _)
        (ms_succ (step_B0_R _ _)
          (ms_succ (step_C1_L _ _) (ms_zero _))))
  exact ⟨ms_trans hpre (ms_succ (step_D0_L _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_D0_L _ _)⟩

private theorem ms_mFL_001 (L R : zB) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 8 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 8 Dir.right := by
  have hpre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 7 =
      some (((0 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) :=
    ms_succ (step_F0_L _ _)
      (ms_succ (step_A0_L _ _)
        (ms_succ (step_B0_R _ _)
          (ms_succ (step_C1_L _ _)
            (ms_succ (step_D1_L _ _)
              (ms_succ (step_E1_R _ _)
                (ms_succ (step_B1_L _ _) (ms_zero _)))))))
  exact ⟨ms_trans hpre (ms_succ (step_D0_R _ _) (ms_zero _)),
    final_dir_of_trans hpre (step_D0_R_dir _ _)⟩

private theorem ms_mFL_01 (L R : zB) :
    multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 2 =
      some (L <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
  ms_succ (step_F0_L _ _) (ms_succ (step_A1_L _ _) (ms_zero _))

private theorem ms_mFL_100 (L R : zB) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 3 =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 3 Dir.right := by
  have hpre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 2 =
      some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_succ (step_F1_L _ _) (ms_succ (step_E0_L _ _) (ms_zero _))
  exact ⟨ms_trans hpre (ms_succ (step_A0_L _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_A0_L _ _)⟩

private theorem ms_mFL_101 (L R : zB) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 3 =
      some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) :=
  ms_succ (step_F1_L _ _) (ms_succ (step_E0_L _ _) (ms_succ (step_A1_L _ _) (ms_zero _)))

private theorem ms_mFL_1100_halt (L R : zB) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 3 =
      some (((0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) :=
  ms_succ (step_F1_L _ _) (ms_succ (step_E1_L _ _) (ms_succ (step_B0_L _ _) (ms_zero _)))

private theorem ms_mFL_111 (L R : zB) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 7 =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 7 Dir.right := by
  have hpre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 6 =
      some (((0 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    ms_succ (step_F1_L _ _)
      (ms_succ (step_E1_L _ _)
        (ms_succ (step_B1_L _ _)
          (ms_succ (step_D0_R _ _)
            (ms_succ (step_B0_R _ _)
              (ms_succ (step_C1_L _ _) (ms_zero _))))))
  exact ⟨ms_trans hpre (ms_succ (step_D0_L _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_D0_L _ _)⟩

private theorem ms_mFL_11010 (L R : zB) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 9 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have h5 : multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 5 =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_succ (step_F1_L _ _)
      (ms_succ (step_E1_L _ _)
        (ms_succ (step_B0_L _ _)
          (ms_succ (step_C1_L _ _)
            (ms_succ (step_D0_L _ _) (ms_zero _)))))
  exact ms_trans h5 (ms_mBR_110 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)).1

private theorem ms_mFL_11011 (L R : zB) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 13 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 13 Dir.right := by
  have h8 : multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 8 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_succ (step_F1_L _ _)
      (ms_succ (step_E1_L _ _)
        (ms_succ (step_B0_L _ _)
          (ms_succ (step_C1_L _ _)
            (ms_succ (step_D1_L _ _)
              (ms_succ (step_E1_R _ _)
                (ms_succ (step_B1_L _ _)
                  (ms_succ (step_D0_R _ _) (ms_zero _))))))))
  have h10 : multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 10 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) :=
    ms_trans h8 (ms_mBR_10 _ _)
  have hpre : multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) 12 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    ms_trans h10 (ms_succ (step_B0_R _ _) (ms_succ (step_C1_L _ _) (ms_zero _)))
  exact ⟨ms_trans hpre (ms_succ (step_D0_L _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_D0_L _ _)⟩

private theorem ms_mBR_nil_100000 (L : zB) :
    multiStep target_tm
      (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> default) 27 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}>
        ((1 : Fin 2) >> (0 : Fin 2) >> default)) := by
  have h7 := (ms_mBR_nil_10_to_mFL ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L)).1
  have h9 := ms_trans h7 (ms_mFL_01 _ _)
  have h14 := ms_trans h9 (ms_mFL_000 ((0 : Fin 2) >> L) _).1
  have h22 := ms_trans h14 (ms_mBR_1110 _ _)
  have h27 : multiStep target_tm
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default)) 5 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}>
        ((1 : Fin 2) >> (0 : Fin 2) >> default)) := by
    have hsw := sweep_B_triples 1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L)
      ((1 : Fin 2) >> (0 : Fin 2) >> default)
    simpa [list_pow_one_lb, ListBlank.append] using hsw
  exact ms_trans h22 h27

-- ============================================================================
-- Section 5: `CounterHalfUpdate` & `StrictCounterProgress` Helpers
-- ============================================================================

private theorem hu_id {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    CounterHalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseA {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest)
      (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_bumpR (k : ℕ) (R : List (TokR × ℕ)) :
    ∃ wr, wr ≤ k + 2 ∧ CounterHalfUpdate specR R (bumpR k R) 0 wr false := by
  cases R with
  | nil =>
      refine ⟨k + 2, le_rfl, Or.inl ⟨[], [(.RO, k)], [], rfl, rfl, rfl, ?_, rfl⟩⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, d⟩; cases t
      refine ⟨k + 1, by omega, Or.inr ⟨[], [], .RO, d, d + k + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
      · simp only [stackRecordBitLen, recLenR_eq] <;> (dsimp [specR]; omega)
      · simp only [stackRecordBitLen, recLenR_eq] <;> (dsimp [specR]; omega)
      · simp <;> omega

private theorem hu_bumpR_pop (d k : ℕ) (restR : List (TokR × ℕ)) :
    ∃ wr, wr ≤ k + 2 ∧ CounterHalfUpdate specR ((.RO, d) :: restR) (bumpR k restR) (d + 2) wr false := by
  cases restR with
  | nil =>
      refine ⟨k + 2, le_rfl, Or.inl ⟨[(.RO, d)], [(.RO, k)], [], rfl, rfl, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen]
      · simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, e⟩; cases t
      refine ⟨k + 1, by omega, Or.inr ⟨[(.RO, d)], [], .RO, e, e + k + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
      · simp only [stackRecordBitLen, recLenR_eq] <;> (dsimp [specR]; omega)
      · simp only [stackRecordBitLen, recLenR_eq] <;> (dsimp [specR]; omega)
      · simp <;> omega

private theorem hu_drop_pushL1 (n : ℕ) (u rest : List (TokL × ℕ)) :
    CounterHalfUpdate specL (u ++ rest) (pushL1 n rest) (stackRecordBitLen specL u) (n + 1) false := by
  cases rest with
  | nil =>
      refine Or.inl ⟨u, [(.L1, n)], [], by simp, rfl, rfl, ?_, rfl⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L0 =>
          refine Or.inl ⟨u, [(.L1, n)], (.L0, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩
          simp [stackRecordBitLen]
      | L1 =>
          refine Or.inr ⟨u, [], .L1, a, a + n + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [stackRecordBitLen] <;> (dsimp [specL]; omega)
          · simp [stackRecordBitLen] <;> (dsimp [specL]; omega)
          · simp; try omega

private theorem hu_drop_pushL10 (u rest : List (TokL × ℕ)) :
    ∃ wr, wr ≤ 2 ∧
      CounterHalfUpdate specL (u ++ rest) (pushL1 0 (pushL0 0 rest)) (stackRecordBitLen specL u) wr false := by
  cases rest with
  | nil =>
      refine ⟨1, by omega, Or.inl ⟨u, [(.L1, 0)], [], by simp, rfl, rfl, ?_, rfl⟩⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L1 =>
          refine ⟨2, le_rfl, Or.inl ⟨u, [(.L1, 0), (.L0, 0)], (.L1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
          simp [stackRecordBitLen]
      | L0 =>
          refine ⟨2, le_rfl, Or.inr ⟨u, [(.L1, 0)], .L0, a, a + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
          · simp [stackRecordBitLen]
          · simp [stackRecordBitLen] <;> dsimp [specL]
          · simp; try omega

private theorem hu_drop_pushL110 (u rest : List (TokL × ℕ)) :
    ∃ wr, wr ≤ 3 ∧
      CounterHalfUpdate specL (u ++ rest) (pushL1 1 (pushL0 0 rest)) (stackRecordBitLen specL u) wr false := by
  cases rest with
  | nil =>
      refine ⟨2, by omega, Or.inl ⟨u, [(.L1, 1)], [], by simp, rfl, rfl, ?_, rfl⟩⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L1 =>
          refine ⟨3, le_rfl, Or.inl ⟨u, [(.L1, 1), (.L0, 0)], (.L1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
          simp [stackRecordBitLen]
      | L0 =>
          refine ⟨3, le_rfl, Or.inr ⟨u, [(.L1, 1)], .L0, a, a + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
          · simp [stackRecordBitLen]
          · simp [stackRecordBitLen] <;> dsimp [specL]
          · simp; try omega

private theorem hu_drop_pushL01 (u rest : List (TokL × ℕ)) :
    CounterHalfUpdate specL (u ++ rest) (pushL0 0 (pushL1 0 rest)) (stackRecordBitLen specL u) 2 false := by
  cases rest with
  | nil =>
      refine Or.inl ⟨u, [(.L0, 0), (.L1, 0)], [], by simp, rfl, rfl, ?_, rfl⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L0 =>
          refine Or.inl ⟨u, [(.L0, 0), (.L1, 0)], (.L0, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩
          simp [stackRecordBitLen]
      | L1 =>
          refine Or.inr ⟨u, [(.L0, 0)], .L1, a, a + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [stackRecordBitLen]
          · simp [stackRecordBitLen] <;> dsimp [specL]
          · simp; try omega

-- Explicit `rep100` normal form for `pushL100s`
private def rep100 : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L1, 0) :: (.L0, 1) :: rep100 k

@[simp] private lemma stackLen_rep100 (k : ℕ) :
    stackRecordBitLen specL (rep100 k) = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep100, stackRecordBitLen, ih]; omega

private theorem rep100_head_L1 (k : ℕ) (xs : List (TokL × ℕ)) :
    pushL1 0 (pushL0 1 (rep100 k ++ (.L1, 0) :: xs)) =
      rep100 (k + 1) ++ (.L1, 0) :: xs := by
  cases k <;> rfl

private theorem pushL100s_eq_nil : ∀ k : ℕ,
    pushL100s (k + 1) [] = rep100 k ++ [(.L1, 0)]
  | 0 => rfl
  | k + 1 => by
      change pushL1 0 (pushL0 1 (pushL100s (k + 1) [])) = _
      rw [pushL100s_eq_nil k]
      exact rep100_head_L1 k []

private theorem pushL100s_eq_L1 (k a : ℕ) (rest : List (TokL × ℕ)) :
    pushL100s k ((.L1, a) :: rest) = rep100 k ++ (.L1, a) :: rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [pushL100s, ih]
      cases k <;> rfl

private theorem pushL100s_eq_L0 (k z : ℕ) (rest : List (TokL × ℕ)) :
    pushL100s (k + 1) ((.L0, z) :: rest) =
      (rep100 k ++ [(.L1, 0)]) ++ (.L0, z + 2) :: rest := by
  induction k with
  | zero => simp [pushL100s, pushL0, pushL1, rep100]
  | succ k ih =>
      change pushL1 0 (pushL0 1 (pushL100s (k + 1) ((.L0, z) :: rest))) = _
      rw [ih, List.append_assoc, List.singleton_append]
      simpa [List.append_assoc, List.singleton_append] using rep100_head_L1 k ((.L0, z + 2) :: rest)

private theorem hu_pushL100s_0 (q : ℕ) (L : List (TokL × ℕ)) :
    ∃ wr, wr ≤ 3 * q + 1 ∧ CounterHalfUpdate specL L (pushL0 0 (pushL100s q L)) 0 wr false := by
  cases q with
  | zero =>
      cases L with
      | nil => exact ⟨0, by omega, hu_id specL []⟩
      | cons hd tl =>
          rcases hd with ⟨t, a⟩
          cases t with
          | L1 =>
              refine ⟨1, le_rfl, Or.inl ⟨[], [(.L0, 0)], (.L1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
              simp [stackRecordBitLen]
          | L0 =>
              refine ⟨1, le_rfl, Or.inr ⟨[], [], .L0, a, a + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
              · simp [stackRecordBitLen]
              · simp [stackRecordBitLen] <;> dsimp [specL]
              · simp; try omega
  | succ k =>
      cases L with
      | nil =>
          rw [pushL100s_eq_nil]
          have hp : pushL0 0 (rep100 k ++ [(.L1, 0)]) = (.L0, 0) :: (rep100 k ++ [(.L1, 0)]) := by
            cases k <;> rfl
          rw [hp]
          refine ⟨3 * k + 2, by omega, Or.inl ⟨[], (.L0, 0) :: (rep100 k ++ [(.L1, 0)]), [], rfl, by simp, rfl, ?_, rfl⟩⟩
          simp [stackRecordBitLen]; omega
      | cons hd tl =>
          rcases hd with ⟨t, a⟩
          cases t with
          | L1 =>
              rw [pushL100s_eq_L1]
              have hp : pushL0 0 (rep100 (k + 1) ++ (.L1, a) :: tl) =
                  ((.L0, 0) :: rep100 (k + 1)) ++ (.L1, a) :: tl := rfl
              rw [hp]
              refine ⟨3 * (k + 1) + 1, by omega, Or.inl ⟨[], (.L0, 0) :: rep100 (k + 1), (.L1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
              simp [stackRecordBitLen]; omega
          | L0 =>
              rw [pushL100s_eq_L0]
              have hp : pushL0 0 ((rep100 k ++ [(.L1, 0)]) ++ (.L0, a + 2) :: tl) =
                  ((.L0, 0) :: (rep100 k ++ [(.L1, 0)])) ++ (.L0, a + 2) :: tl := by
                cases k <;> rfl
              rw [hp]
              refine ⟨3 * (k + 1) + 1, by omega, Or.inr ⟨[], (.L0, 0) :: (rep100 k ++ [(.L1, 0)]), .L0, a, a + 2, tl,
                rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
              · simp [stackRecordBitLen]
              · simp [stackRecordBitLen] <;> (dsimp [specL]; omega)
              · simp; try omega

private theorem hu_pushL100s_10 (q : ℕ) (L : List (TokL × ℕ)) :
    ∃ wr, wr ≤ 3 * q + 2 ∧
      CounterHalfUpdate specL L (pushL1 0 (pushL0 0 (pushL100s q L))) 0 wr false := by
  cases q with
  | zero => simpa [pushL100s] using hu_drop_pushL10 [] L
  | succ k =>
      cases L with
      | nil =>
          rw [pushL100s_eq_nil]
          have hp : pushL1 0 (pushL0 0 (rep100 k ++ [(.L1, 0)])) =
              (.L1, 0) :: (.L0, 0) :: (rep100 k ++ [(.L1, 0)]) := by cases k <;> rfl
          rw [hp]
          refine ⟨3 * k + 3, by omega, Or.inl ⟨[], (.L1, 0) :: (.L0, 0) :: (rep100 k ++ [(.L1, 0)]), [], rfl, by simp, rfl, ?_, rfl⟩⟩
          simp [stackRecordBitLen]; omega
      | cons hd tl =>
          rcases hd with ⟨t, a⟩
          cases t with
          | L1 =>
              rw [pushL100s_eq_L1]
              have hp : pushL1 0 (pushL0 0 (rep100 (k + 1) ++ (.L1, a) :: tl)) =
                  ((.L1, 0) :: (.L0, 0) :: rep100 (k + 1)) ++ (.L1, a) :: tl := rfl
              rw [hp]
              refine ⟨3 * (k + 1) + 2, by omega,
                Or.inl ⟨[], (.L1, 0) :: (.L0, 0) :: rep100 (k + 1), (.L1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
              simp [stackRecordBitLen]; omega
          | L0 =>
              rw [pushL100s_eq_L0]
              have hp : pushL1 0 (pushL0 0 ((rep100 k ++ [(.L1, 0)]) ++ (.L0, a + 2) :: tl)) =
                  ((.L1, 0) :: (.L0, 0) :: (rep100 k ++ [(.L1, 0)])) ++ (.L0, a + 2) :: tl := by
                cases k <;> rfl
              rw [hp]
              refine ⟨3 * (k + 1) + 2, by omega,
                Or.inr ⟨[], (.L1, 0) :: (.L0, 0) :: (rep100 k ++ [(.L1, 0)]), .L0, a, a + 2, tl,
                  rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
              · simp [stackRecordBitLen]
              · simp [stackRecordBitLen] <;> (dsimp [specL]; omega)
              · simp; try omega

-- Convenience wrappers for `CounterUnifiedJBLU` (`modePfxL = modePfxR = []` => all `glcEffCushionLen = 0`!)
private theorem jblu_nopeel_mBR_mBR {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k rdL wrL rdR wrR : ℕ}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL L L' rdL wrL false)
    (hR : CounterHalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hleL : stackRecordBitLen specL L ≤ stackRecordBitLen specL L') :
    CounterUnifiedJBLU specL specR true true 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, by simp, ?_, by simp, by simp⟩
  intro _
  exact ⟨Or.inr (by omega), rfl⟩

private theorem jblu_peelL_grow_mBR {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL L L' rdL wrL pL)
    (hR : CounterHalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hltL : stackRecordBitLen specL L < stackRecordBitLen specL L') :
    CounterUnifiedJBLU specL specR true true 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, by simp, ?_, ?_, by simp⟩
  · intro _; exact ⟨Or.inr (by omega), rfl⟩
  · intro _; exact Or.inl (by omega)

private theorem jblu_nopeel_mFL_mFL {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k rdL wrL rdR wrR : ℕ}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL L L' rdL wrL false)
    (hR : CounterHalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hleR : stackRecordBitLen specR R ≤ stackRecordBitLen specR R') :
    CounterUnifiedJBLU specL specR false false 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, by simp, ?_, by simp, by simp⟩
  intro _
  exact ⟨Or.inr (by omega), rfl⟩

private theorem jblu_nopeel_flip {b1 b2 : Bool} (hne : b1 ≠ b2)
    {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k rdL wrL rdR wrR : ℕ}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL L L' rdL wrL false)
    (hR : CounterHalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16) :
    CounterUnifiedJBLU specL specR b1 b2 0 0 0 0 L L' R R' k :=
  ⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, by simp,
    fun heq => absurd heq hne, by simp, by simp⟩

private theorem jblu_peelL_bounce {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL L L' rdL wrL pL)
    (hR : CounterHalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (htot : stackRecordBitLen specL L + stackRecordBitLen specR R ≤
      stackRecordBitLen specL L' + stackRecordBitLen specR R') :
    CounterUnifiedJBLU specL specR false true 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, by simp,
    by simp, fun _ => Or.inr ⟨rfl, rfl, by omega⟩, by simp⟩

-- ============================================================================
-- Section 6: Inductive Step Soundness (`guarded_list_counter_step_sound`) &
--            Bounded Halt Fidelity (`guarded_list_counter_halt_sound`)
-- ============================================================================

private theorem step_mBR_RO (L : List (TokL × ℕ)) (d : ℕ) (restR : List (TokR × ℕ))
    (hv : validL L = true) :
    let q := d / 3
    let L_mid := pushL100s q L
    let s' := match d % 3 with
      | 0 => ⟨.mBR, pushL1 0 (pushL0 0 L_mid), restR⟩
      | 1 => ⟨.mFL, pushL0 0 L_mid, bumpR 1 restR⟩
      | _ => ⟨.mBR, pushL1 0 (pushL0 0 L_mid), bumpR 1 restR⟩
    validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mBR, L, (.RO, d) :: restR⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.RO, d) :: restR⟩) k_step =
        some (evalListCounterCfg s') := by
  have hv_mid : validL (pushL100s (d / 3) L) = true := validL_pushL100s (d / 3) hv
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  have hq_def : d = 3 * (d / 3) + d % 3 := (Nat.div_add_mod d 3).symm
  have hL_ge : stackRecordBitLen specL L ≤ stackRecordBitLen specL (pushL100s (d / 3) L) :=
    stackLen_pushL100s_ge (d / 3) L
  rcases hmod with hr0 | hr1 | hr2
  · -- r = 0: k = 5*q + 2 -> mBR
    have hd : d + 1 = 3 * (d / 3) + 1 := by omega
    simp only [hr0, validState]
    refine ⟨validL_pushL1 0 (validL_pushL0 0 hv_mid), 5 * (d / 3) + 2,
      ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
    · obtain ⟨wrL, hwrL, huL⟩ := hu_pushL100s_10 (d / 3) L
      have huR : CounterHalfUpdate specR ((.RO, d) :: restR) restR (d + 2) 0 false := by
        simpa [stackRecordBitLen] using hu_caseA specR [(.RO, d)] [] restR
      have hge1 : stackRecordBitLen specL L ≤
          stackRecordBitLen specL (pushL1 0 (pushL0 0 (pushL100s (d / 3) L))) := by
        rw [stackLen_pushL1]
        have h0 := stackLen_pushL0_ge 0 (pushL100s (d / 3) L)
        omega
      exact jblu_nopeel_mBR_mBR (by omega) huL huR (by omega) (by omega) hge1
    · simp only [evalListCounterCfg, encR_RO, hd, pow_add_list, ones_3q_eq, append_assoc_lb]
      have hsw := sweep_B_triples (d / 3) (encCounterHalf specL L)
        ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR restR)
      have hfin := ms_trans hsw (ms_mBR_10 _ _)
      simpa [encL_pushL1, encL_pushL0, encL_pushL100s, list_pow_one_lb, ListBlank.append] using hfin
  · -- r = 1: k = 5*q + 4 -> mFL (flip Dir.left!)
    have hd : d + 1 = 3 * (d / 3) + 2 := by omega
    simp only [hr1, validState]
    have hsw := sweep_B_triples (d / 3) (encCounterHalf specL L)
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR restR)
    have htail := ms_mBR_110 (([(1 : Fin 2), 0, 0] ^ (d / 3)) +> encCounterHalf specL L)
      (encCounterHalf specR restR)
    have hdir : GLCFinalStepDir target_tm (evalListCounterCfg ⟨.mBR, L, (.RO, d) :: restR⟩)
        (5 * (d / 3) + 4) Dir.left := by
      rcases htail.2 with ⟨c_prev, hpre, hdm⟩
      refine ⟨c_prev, ?_, hdm⟩
      simp only [evalListCounterCfg, encR_RO, hd, pow_add_list, ones_3q_eq, append_assoc_lb]
      have hk : 5 * (d / 3) + 4 - 1 = 5 * (d / 3) + 3 := by omega
      rw [hk]
      exact ms_trans (by simpa [ListBlank.append] using hsw) hpre
    refine ⟨validL_pushL0 0 hv_mid, 5 * (d / 3) + 4,
      ⟨?_, fun _ _ => hdir, by simp [modeIsRight]⟩, ?_⟩
    · obtain ⟨wrL, hwrL, huL⟩ := hu_pushL100s_0 (d / 3) L
      obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR_pop d 1 restR
      exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega) huL huR (by omega) (by omega)
    · simp only [evalListCounterCfg, encR_RO, hd, pow_add_list, ones_3q_eq, append_assoc_lb]
      have hfin := ms_trans (by simpa [ListBlank.append] using hsw) htail.1
      simpa [encL_pushL0, encL_pushL100s, encR_bumpR, ListBlank.append] using hfin
  · -- r = 2: k = 5*q + 8 -> mBR
    have hd : d + 1 = 3 * (d / 3) + 3 := by omega
    simp only [hr2, validState]
    refine ⟨validL_pushL1 0 (validL_pushL0 0 hv_mid), 5 * (d / 3) + 8,
      ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
    · obtain ⟨wrL, hwrL, huL⟩ := hu_pushL100s_10 (d / 3) L
      obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR_pop d 1 restR
      have hge1 : stackRecordBitLen specL L ≤
          stackRecordBitLen specL (pushL1 0 (pushL0 0 (pushL100s (d / 3) L))) := by
        rw [stackLen_pushL1]
        have h0 := stackLen_pushL0_ge 0 (pushL100s (d / 3) L)
        omega
      exact jblu_nopeel_mBR_mBR (by omega) huL huR (by omega) (by omega) hge1
    · simp only [evalListCounterCfg, encR_RO, hd, pow_add_list, ones_3q_eq, append_assoc_lb]
      have hsw := sweep_B_triples (d / 3) (encCounterHalf specL L)
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR restR)
      have hfin := ms_trans (by simpa [ListBlank.append] using hsw) (ms_mBR_1110 _ _)
      simpa [encL_pushL1, encL_pushL0, encL_pushL100s, encR_bumpR, ListBlank.append] using hfin

private theorem step_mBR_nil (L : List (TokL × ℕ)) (s' : GLCState ListCounterMode TokL TokR)
    (hv : validL L = true) (hstep : stepMacro ⟨.mBR, L, []⟩ = some s') :
    validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mBR, L, []⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mBR, L, []⟩) k_step =
        some (evalListCounterCfg s') := by
  cases L with
  | nil => simp [stepMacro] at hstep
  | cons hd rest =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L0 => simp [stepMacro] at hstep
      | L1 =>
          rcases a with _ | _ | a'
          · -- a = 0
            rcases validL_L1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
            · -- L = [(.L1, 0)] -> mBR [(.L1, 0)] [(.RO, 1)], k = 3
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              refine ⟨rfl, 3, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
              · exact jblu_nopeel_mBR_mBR (by omega) (hu_id specL _)
                  (by simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 1)] [])
                  (by omega) (by omega) le_rfl
              · have h := ms_mBR_nil_10 default
                simpa [evalListCounterCfg, encL_L1, encR_RO, encL_nil, encR_nil,
                  zero_cons_default, ListBlank.append] using h
            · -- L = (.L1, 0) :: (.L0, z) :: rest2
              have hv2 : validL rest2 = true := validL_tail_L0 hv0
              rcases z with _ | _ | _ | _ | z'
              · -- z = 0: k = 7 -> mFL (pushL0 0 (pushL1 0 rest2)) [(.RO, 1)]
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hexec := ms_mBR_nil_10_to_mFL (encCounterHalf specL rest2)
                refine ⟨validL_pushL0 0 (validL_pushL1 0 hv2), 7,
                  ⟨?_, fun _ _ => by simpa [evalListCounterCfg, encL_L1, encL_L0, encR_nil, ListBlank.append] using hexec.2,
                    by simp [modeIsRight]⟩, ?_⟩
                · have huL := hu_drop_pushL01 [(.L1, 0), (.L0, 0)] rest2
                  have huR : CounterHalfUpdate specR [] [(.RO, 1)] 0 3 false := by
                    simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 1)] []
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huL) huR (by omega) (by omega)
                · simpa [evalListCounterCfg, encL_L1, encL_L0, encL_pushL0, encL_pushL1,
                    encR_RO, encR_nil, ListBlank.append] using hexec.1
              · -- z = 1: k = 7 -> mFL
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hexec := ms_mBR_nil_10_to_mFL ((0 : Fin 2) >> encCounterHalf specL rest2)
                have hv_res : validL ((.L0, 0) :: (.L1, 0) :: (.L0, 0) :: rest2) = true := by
                  simpa [validL] using validL_L0_change (a' := 0) hv0
                refine ⟨hv_res, 7,
                  ⟨?_, fun _ _ => by simpa [evalListCounterCfg, encL_L1, encL_L0, encR_nil, ListBlank.append] using hexec.2,
                    by simp [modeIsRight]⟩, ?_⟩
                · have huL := hu_caseA specL [(.L1, 0), (.L0, 1)] [(.L0, 0), (.L1, 0), (.L0, 0)] rest2
                  have huR : CounterHalfUpdate specR [] [(.RO, 1)] 0 3 false := by
                    simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 1)] []
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huL) huR (by omega) (by omega)
                · simpa [evalListCounterCfg, encL_L1, encL_L0, encR_RO, encR_nil, ListBlank.append] using hexec.1
              · -- z = 2: k = 7 -> mFL
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hexec := ms_mBR_nil_10_to_mFL ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL rest2)
                have hv_res : validL ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest2) = true := by
                  simpa [validL] using validL_L0_change (a' := 1) hv0
                refine ⟨hv_res, 7,
                  ⟨?_, fun _ _ => by simpa [evalListCounterCfg, encL_L1, encL_L0, encR_nil, ListBlank.append] using hexec.2,
                    by simp [modeIsRight]⟩, ?_⟩
                · have huL := hu_caseA specL [(.L1, 0), (.L0, 2)] [(.L0, 0), (.L1, 0), (.L0, 1)] rest2
                  have huR : CounterHalfUpdate specR [] [(.RO, 1)] 0 3 false := by
                    simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 1)] []
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huL) huR (by omega) (by omega)
                · simpa [evalListCounterCfg, encL_L1, encL_L0, encR_RO, encR_nil, ListBlank.append] using hexec.1
              · -- z = 3: k = 7 -> mFL
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hexec := ms_mBR_nil_10_to_mFL
                  ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL rest2)
                have hv_res : validL ((.L0, 0) :: (.L1, 0) :: (.L0, 2) :: rest2) = true := by
                  simpa [validL] using validL_L0_change (a' := 2) hv0
                refine ⟨hv_res, 7,
                  ⟨?_, fun _ _ => by simpa [evalListCounterCfg, encL_L1, encL_L0, encR_nil, ListBlank.append] using hexec.2,
                    by simp [modeIsRight]⟩, ?_⟩
                · have huL := hu_caseA specL [(.L1, 0), (.L0, 3)] [(.L0, 0), (.L1, 0), (.L0, 2)] rest2
                  have huR : CounterHalfUpdate specR [] [(.RO, 1)] 0 3 false := by
                    simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 1)] []
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huL) huR (by omega) (by omega)
                · simpa [evalListCounterCfg, encL_L1, encL_L0, encR_RO, encR_nil, ListBlank.append] using hexec.1
              · -- z = z' + 4: k = 27 -> mBR (STRICT L growth: +1!)
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hv_res : validL ((.L1, 0) :: (.L0, 1) :: (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: (.L0, z') :: rest2) = true := by
                  simpa [validL] using validL_L0_change (a' := z') hv0
                refine ⟨hv_res, 27, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                · have huL : CounterHalfUpdate specL
                      ((.L1, 0) :: (.L0, z' + 4) :: rest2)
                      ((.L1, 0) :: (.L0, 1) :: (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: (.L0, z') :: rest2)
                      5 6 true := by
                    refine Or.inr ⟨[(.L1, 0)], [(.L1, 0), (.L0, 1), (.L1, 0), (.L0, 0), (.L1, 0)],
                      .L0, z' + 4, z', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen] <;> dsimp [specL]
                    · simp [stackRecordBitLen]
                    · simp
                  have huR : CounterHalfUpdate specR [] [(.RO, 0)] 0 2 false := by
                    simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 0)] []
                  refine jblu_peelL_grow_mBR (by omega) huL huR (by omega) (by omega) ?_
                  simp [stackRecordBitLen]; omega
                · have h27 := ms_mBR_nil_100000 (([(0 : Fin 2)] ^ z') +> encCounterHalf specL rest2)
                  have he : ([(0 : Fin 2)] ^ (z' + 4 + 1)) +> encCounterHalf specL rest2 =
                      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                        (([(0 : Fin 2)] ^ z') +> encCounterHalf specL rest2) := by
                    rw [show z' + 4 + 1 = 5 + z' by omega, pow_add_list, append_assoc_lb]; rfl
                  have he2 : ([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specL rest2 =
                      (0 : Fin 2) >> (([(0 : Fin 2)] ^ z') +> encCounterHalf specL rest2) := by
                    rw [list_pow_succ_left, append_assoc_lb]; rfl
                  simp only [evalListCounterCfg, encL_L1, encL_L0, encR_RO, encR_nil, he, he2]
                  simpa [ListBlank.append] using h27
          · -- a = 1
            cases rest with
            | nil =>
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                refine ⟨rfl, 8, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                · have huL := hu_caseA specL [(.L1, 1)] [(.L1, 0), (.L0, 0), (.L1, 0)] []
                  refine jblu_nopeel_mBR_mBR (by omega)
                    (by simpa [stackRecordBitLen] using huL) (hu_id specR [])
                    (by omega) (by omega) (by simp [stackRecordBitLen])
                · have h8 := ms_mBR_nil_11_8 default
                  simpa [evalListCounterCfg, encL_L1, encL_L0, encL_nil, encR_nil,
                    zero_cons_default, ListBlank.append] using h8
            | cons r2 rest2 =>
                have hv_tail : validL (r2 :: rest2) = true := validL_tail_L1 hv
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                refine ⟨validL_pushL1 0 (validL_pushL0 0 hv_tail), 6,
                  ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                · obtain ⟨wrL, hwrL, huL⟩ := hu_drop_pushL10 [(.L1, 1)] (r2 :: rest2)
                  have huR : CounterHalfUpdate specR [] [(.RO, 0)] 0 2 false := by
                    simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 0)] []
                  have hleL : stackRecordBitLen specL ((.L1, 1) :: r2 :: rest2) ≤
                      stackRecordBitLen specL (pushL1 0 (pushL0 0 (r2 :: rest2))) := by
                    rcases r2 with ⟨t2, d2⟩
                    cases t2 <;> simp [pushL0, pushL1, stackRecordBitLen] <;> omega
                  exact jblu_nopeel_mBR_mBR (by omega) (by simpa [stackRecordBitLen] using huL) huR
                    (by omega) (by omega) hleL
                · have h6 := ms_mBR_nil_11 (encCounterHalf specL (r2 :: rest2))
                  simpa [evalListCounterCfg, encL_L1, encL_pushL1, encL_pushL0,
                    encR_RO, encR_nil, ListBlank.append] using h6
          · -- a = a' + 2: k = 8 -> mBR (STRICT L growth: +2!)
            simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
            have hv_res : validL ((.L1, 0) :: (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: (.L1, a') :: rest) = true := by
              simpa [validL] using validL_L1_change (a' := a') hv
            refine ⟨hv_res, 8, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
            · have huL : CounterHalfUpdate specL ((.L1, a' + 2) :: rest)
                  ((.L1, 0) :: (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: (.L1, a') :: rest)
                  2 4 true := by
                refine Or.inr ⟨[], [(.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0)], .L1, a' + 2, a', rest,
                  rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen] <;> dsimp [specL]
                · simp [stackRecordBitLen]
                · simp
              refine jblu_peelL_grow_mBR (by omega) huL (hu_id specR []) (by omega) (by omega) ?_
              simp [stackRecordBitLen]; omega
            · have h8 := ms_mBR_nil_11_8 (([(1 : Fin 2)] ^ (a' + 1)) +> encCounterHalf specL rest)
              have he : ([(1 : Fin 2)] ^ (a' + 2 + 1)) +> encCounterHalf specL rest =
                  (1 : Fin 2) >> (1 : Fin 2) >> (([(1 : Fin 2)] ^ (a' + 1)) +> encCounterHalf specL rest) := by
                rw [show a' + 2 + 1 = 2 + (a' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
              simp only [evalListCounterCfg, encL_L1, encL_L0, encR_nil, he]
              simpa [ListBlank.append] using h8

private theorem step_mFL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hv : validL L = true) (hstep : stepMacro ⟨.mFL, L, R⟩ = some s') :
    validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mFL, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mFL, L, R⟩) k_step =
        some (evalListCounterCfg s') := by
  cases L with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
      have h0 : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (default : zB) := by
        simp [zero_cons_default]
      have h5 := ms_mFL_000 default (encCounterHalf specR R)
      refine ⟨rfl, 5, ⟨?_, by simp [modeIsRight], fun _ _ => by
        simpa [evalListCounterCfg, encL_nil, ← h0] using h5.2⟩, ?_⟩
      · obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR 1 R
        have huL : CounterHalfUpdate specL [] [(.L1, 0)] 0 1 false := by
          simpa [stackRecordBitLen] using hu_caseA specL [] [(.L1, 0)] []
        exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega) huL huR (by omega) (by omega)
      · rw [evalListCounterCfg, encL_nil, h0]
        simpa [evalListCounterCfg, encL_L1, encL_nil, encR_bumpR, zero_cons_default, ListBlank.append] using h5.1
  | cons hd rest =>
      rcases hd with ⟨t, a⟩
      cases t with
      | L0 =>
          rcases validL_L0_head hv with ⟨b, rest2, rfl, hv1⟩
          have hv2 : validL rest2 = true := validL_tail_L1 hv1
          rcases a with _ | _ | _ | z'
          · -- (.L0, 0) :: (.L1, b) :: rest2
            rcases b with _ | _ | _ | b'
            · -- b = 0: k = 2 -> mFL rest2 ((.RO, 0) :: R)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              refine ⟨hv2, 2, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
              · have huL := hu_caseA specL [(.L0, 0), (.L1, 0)] [] rest2
                have huR := hu_caseA specR [] [(.RO, 0)] R
                exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                  (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                  (by simp [stackRecordBitLen])
              · simpa [evalListCounterCfg, encL_L0, encL_L1, encR_RO, ListBlank.append] using
                  ms_mFL_01 (encCounterHalf specL rest2) (encCounterHalf specR R)
            · -- b = 1: k = 2 -> mFL ((.L1, 0) :: rest2) ((.RO, 0) :: R)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              refine ⟨validL_L1_change (a' := 0) hv1, 2, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
              · have huL := hu_caseA specL [(.L0, 0), (.L1, 1)] [(.L1, 0)] rest2
                have huR := hu_caseA specR [] [(.RO, 0)] R
                exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                  (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                  (by simp [stackRecordBitLen])
              · simpa [evalListCounterCfg, encL_L0, encL_L1, encR_RO, ListBlank.append] using
                  ms_mFL_01 ((1 : Fin 2) >> encCounterHalf specL rest2) (encCounterHalf specR R)
            · -- b = 2: k = 2 -> mFL ((.L1, 1) :: rest2) ((.RO, 0) :: R)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              refine ⟨validL_L1_change (a' := 1) hv1, 2, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
              · have huL := hu_caseA specL [(.L0, 0), (.L1, 2)] [(.L1, 1)] rest2
                have huR := hu_caseA specR [] [(.RO, 0)] R
                exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                  (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                  (by simp [stackRecordBitLen])
              · simpa [evalListCounterCfg, encL_L0, encL_L1, encR_RO, ListBlank.append] using
                  ms_mFL_01 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest2) (encCounterHalf specR R)
            · -- b = b' + 3: k = 9 -> mBR ((.L1, b') :: rest2) ((.RO, 2) :: R)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have he : ([(1 : Fin 2)] ^ (b' + 3 + 1)) +> encCounterHalf specL rest2 =
                  (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    (([(1 : Fin 2)] ^ b') +> encCounterHalf specL rest2) := by
                rw [show b' + 3 + 1 = 4 + b' by omega, pow_add_list, append_assoc_lb]; rfl
              have he2 : ([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specL rest2 =
                  (1 : Fin 2) >> (([(1 : Fin 2)] ^ b') +> encCounterHalf specL rest2) := by
                rw [list_pow_succ_left, append_assoc_lb]; rfl
              have h2 := ms_mFL_01 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                (([(1 : Fin 2)] ^ b') +> encCounterHalf specL rest2)) (encCounterHalf specR R)
              have h7 := ms_mFL_111 (([(1 : Fin 2)] ^ b') +> encCounterHalf specL rest2)
                ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)
              have hdir : GLCFinalStepDir target_tm
                  (evalListCounterCfg ⟨.mFL, (.L0, 0) :: (.L1, b' + 3) :: rest2, R⟩) 9 Dir.right := by
                rcases h7.2 with ⟨cp, hpre, hdm⟩
                refine ⟨cp, ?_, hdm⟩
                simp only [evalListCounterCfg, encL_L0, encL_L1, he, ListBlank.append]
                exact ms_trans h2 hpre
              refine ⟨validL_L1_change (a' := b') hv1, 9, ⟨?_, by simp [modeIsRight], fun _ _ => hdir⟩, ?_⟩
              · have huL : CounterHalfUpdate specL
                    ((.L0, 0) :: (.L1, b' + 3) :: rest2) ((.L1, b') :: rest2) 4 0 true := by
                  refine Or.inr ⟨[(.L0, 0)], [], .L1, b' + 3, b', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                  · simp [stackRecordBitLen] <;> dsimp [specL]
                  · simp [stackRecordBitLen]
                  · simp; try omega
                have huR : CounterHalfUpdate specR R ((.RO, 2) :: R) 0 4 false := by
                  simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 2)] R
                refine jblu_peelL_bounce (by omega) huL huR (by omega) (by omega) ?_
                simp [stackRecordBitLen]; omega
              · simp only [evalListCounterCfg, encL_L0, encL_L1, encR_RO, he, he2]
                simpa [ListBlank.append] using ms_trans h2 h7.1
          · -- (.L0, 1) :: (.L1, b) :: rest2: k = 8 -> mBR
            rcases b with _ | b'
            · simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have h8 := ms_mFL_001 (encCounterHalf specL rest2) (encCounterHalf specR R)
              refine ⟨validL_pushL1 0 (validL_pushL0 0 hv2), 8,
                ⟨?_, by simp [modeIsRight], fun _ _ => by
                  simpa [evalListCounterCfg, encL_L0, encL_L1, ListBlank.append] using h8.2⟩, ?_⟩
              · obtain ⟨wrL, hwrL, huL⟩ := hu_drop_pushL10 [(.L0, 1), (.L1, 0)] rest2
                obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR 0 R
                exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                  (by simpa [stackRecordBitLen] using huL) huR (by omega) (by omega)
              · simpa [evalListCounterCfg, encL_L0, encL_L1, encL_pushL1, encL_pushL0,
                  encR_bumpR, ListBlank.append] using h8.1
            · simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have he : ([(1 : Fin 2)] ^ (b' + 1 + 1)) +> encCounterHalf specL rest2 =
                  (1 : Fin 2) >> (([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specL rest2) := by
                rw [list_pow_succ_left, append_assoc_lb]; rfl
              have h8 := ms_mFL_001 (([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specL rest2)
                (encCounterHalf specR R)
              have hv_res : validL ((.L1, 0) :: (.L0, 0) :: (.L1, b') :: rest2) = true := by
                simpa [validL] using validL_L1_change (a' := b') hv1
              refine ⟨hv_res, 8, ⟨?_, by simp [modeIsRight], fun _ _ => by
                simpa [evalListCounterCfg, encL_L0, encL_L1, he, ListBlank.append] using h8.2⟩, ?_⟩
              · obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR 0 R
                have huL : CounterHalfUpdate specL ((.L0, 1) :: (.L1, b' + 1) :: rest2)
                    ((.L1, 0) :: (.L0, 0) :: (.L1, b') :: rest2) 3 2 (decide (b' < b' + 1 ∧ 2 ≤ b' + 1)) := by
                  refine Or.inr ⟨[(.L0, 1)], [(.L1, 0), (.L0, 0)], .L1, b' + 1, b', rest2, rfl, rfl, by decide, ?_, ?_, rfl⟩
                  · simp [stackRecordBitLen] <;> dsimp [specL]
                  · simp [stackRecordBitLen]
                refine jblu_peelL_bounce (by omega) huL huR (by omega) (by omega) ?_
                have hRge := stackLen_bumpR_ge 0 R
                simp [stackRecordBitLen]; omega
              · simp only [evalListCounterCfg, encL_L0, encL_L1, encR_bumpR, he]
                simpa [ListBlank.append] using h8.1
          · -- (.L0, 2) :: (.L1, b) :: rest2: k = 5 -> mBR (pushL1 0 ((.L1, b) :: rest2)) (bumpR 1 R)
            simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
            have h5 := ms_mFL_000 (encCounterHalf specL ((.L1, b) :: rest2)) (encCounterHalf specR R)
            refine ⟨validL_pushL1 0 hv1, 5, ⟨?_, by simp [modeIsRight], fun _ _ => by
              simpa [evalListCounterCfg, encL_L0, ListBlank.append] using h5.2⟩, ?_⟩
            · have huL := hu_drop_pushL1 0 [(.L0, 2)] ((.L1, b) :: rest2)
              obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR 1 R
              exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                (by simpa [stackRecordBitLen] using huL) huR (by omega) (by omega)
            · simpa [evalListCounterCfg, encL_L0, encL_pushL1, encR_bumpR, ListBlank.append] using h5.1
          · -- (.L0, z' + 3) :: (.L1, b) :: rest2: k = 5 -> mBR ((.L1, 0) :: (.L0, z') :: ...) (bumpR 1 R)
            simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
            have he : ([(0 : Fin 2)] ^ (z' + 3 + 1)) +> encCounterHalf specL ((.L1, b) :: rest2) =
                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                  (([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specL ((.L1, b) :: rest2)) := by
              rw [show z' + 3 + 1 = 3 + (z' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
            have h5 := ms_mFL_000 (([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specL ((.L1, b) :: rest2))
              (encCounterHalf specR R)
            have hv_res : validL ((.L1, 0) :: (.L0, z') :: (.L1, b) :: rest2) = true := by
              simpa [validL] using hv1
            refine ⟨hv_res, 5, ⟨?_, by simp [modeIsRight], fun _ _ => by
              simpa [evalListCounterCfg, encL_L0, he, ListBlank.append] using h5.2⟩, ?_⟩
            · obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR 1 R
              have huL : CounterHalfUpdate specL ((.L0, z' + 3) :: (.L1, b) :: rest2)
                  ((.L1, 0) :: (.L0, z') :: (.L1, b) :: rest2) 3 1 true := by
                refine Or.inr ⟨[], [(.L1, 0)], .L0, z' + 3, z', (.L1, b) :: rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen] <;> dsimp [specL]
                · simp [stackRecordBitLen]
                · simp
              refine jblu_peelL_bounce (by omega) huL huR (by omega) (by omega) ?_
              have hRge := stackLen_bumpR_ge 1 R
              simp [stackRecordBitLen]; omega
            · rw [evalListCounterCfg, evalListCounterCfg, encL_L0, he]
              simpa [encL_L0, encL_L1, encR_bumpR, ListBlank.append] using h5.1
      | L1 =>
          rcases a with _ | _ | a'
          · -- (.L1, 0) :: rest
            rcases validL_L1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
            · -- L = [(.L1, 0)]: k = 3 -> mBR [(.L1, 0)] ((.RO, 0) :: R)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have h0 : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (default : zB) := by
                simp [zero_cons_default]
              have h3 := ms_mFL_100 default (encCounterHalf specR R)
              refine ⟨rfl, 3, ⟨?_, by simp [modeIsRight], fun _ _ => by
                simpa [evalListCounterCfg, encL_L1, encL_nil, ← h0, ListBlank.append] using h3.2⟩, ?_⟩
              · have huR := hu_caseA specR [] [(.RO, 0)] R
                exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega) (hu_id specL _)
                  (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
              · simp only [evalListCounterCfg, encL_L1, encL_nil, encR_RO]
                conv_lhs => rw [h0]
                simpa [ListBlank.append] using h3.1
            · -- (.L1, 0) :: (.L0, z) :: rest2
              rcases z with _ | _ | z'
              · -- z = 0: (.L1, 0) :: (.L0, 0) :: (.L1, b) :: rest3
                rcases validL_L0_head hv0 with ⟨b, rest3, rfl, hv1⟩
                have hv3 : validL rest3 = true := validL_tail_L1 hv1
                rcases b with _ | _ | _ | b'
                · -- b = 0: k = 3 -> mFL rest3 ((.RO, 1) :: R)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  refine ⟨hv3, 3, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                  · have huL := hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 0)] [] rest3
                    have huR := hu_caseA specR [] [(.RO, 1)] R
                    exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                      (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                      (by simp [stackRecordBitLen])
                  · simpa [evalListCounterCfg, encL_L1, encL_L0, encR_RO, ListBlank.append] using
                      ms_mFL_101 (encCounterHalf specL rest3) (encCounterHalf specR R)
                · -- b = 1: k = 3 -> mFL ((.L1, 0) :: rest3) ((.RO, 1) :: R)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  refine ⟨validL_L1_change (a' := 0) hv1, 3, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                  · have huL := hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 1)] [(.L1, 0)] rest3
                    have huR := hu_caseA specR [] [(.RO, 1)] R
                    exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                      (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                      (by simp [stackRecordBitLen])
                  · simpa [evalListCounterCfg, encL_L1, encL_L0, encR_RO, ListBlank.append] using
                      ms_mFL_101 ((1 : Fin 2) >> encCounterHalf specL rest3) (encCounterHalf specR R)
                · -- b = 2: k = 3 -> mFL ((.L1, 1) :: rest3) ((.RO, 1) :: R)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  refine ⟨validL_L1_change (a' := 1) hv1, 3, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                  · have huL := hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 2)] [(.L1, 1)] rest3
                    have huR := hu_caseA specR [] [(.RO, 1)] R
                    exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                      (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                      (by simp [stackRecordBitLen])
                  · simpa [evalListCounterCfg, encL_L1, encL_L0, encR_RO, ListBlank.append] using
                      ms_mFL_101 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest3) (encCounterHalf specR R)
                · -- b = b' + 3: k = 10 -> mBR ((.L1, b') :: rest3) ((.RO, 3) :: R)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have he : ([(1 : Fin 2)] ^ (b' + 3 + 1)) +> encCounterHalf specL rest3 =
                      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                        (([(1 : Fin 2)] ^ b') +> encCounterHalf specL rest3) := by
                    rw [show b' + 3 + 1 = 4 + b' by omega, pow_add_list, append_assoc_lb]; rfl
                  have he2 : ([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specL rest3 =
                      (1 : Fin 2) >> (([(1 : Fin 2)] ^ b') +> encCounterHalf specL rest3) := by
                    rw [list_pow_succ_left, append_assoc_lb]; rfl
                  have h3 := ms_mFL_101 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    (([(1 : Fin 2)] ^ b') +> encCounterHalf specL rest3)) (encCounterHalf specR R)
                  have h7 := ms_mFL_111 (([(1 : Fin 2)] ^ b') +> encCounterHalf specL rest3)
                    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)
                  have hdir : GLCFinalStepDir target_tm
                      (evalListCounterCfg ⟨.mFL, (.L1, 0) :: (.L0, 0) :: (.L1, b' + 3) :: rest3, R⟩) 10 Dir.right := by
                    rcases h7.2 with ⟨cp, hpre, hdm⟩
                    refine ⟨cp, ?_, hdm⟩
                    simp only [evalListCounterCfg, encL_L1, encL_L0, he, ListBlank.append]
                    exact ms_trans h3 hpre
                  refine ⟨validL_L1_change (a' := b') hv1, 10, ⟨?_, by simp [modeIsRight], fun _ _ => hdir⟩, ?_⟩
                  · have huL : CounterHalfUpdate specL
                        ((.L1, 0) :: (.L0, 0) :: (.L1, b' + 3) :: rest3) ((.L1, b') :: rest3) 5 0 true := by
                      refine Or.inr ⟨[(.L1, 0), (.L0, 0)], [], .L1, b' + 3, b', rest3, rfl, rfl, by decide, ?_, ?_, ?_⟩
                      · simp [stackRecordBitLen] <;> dsimp [specL]
                      · simp [stackRecordBitLen]
                      · simp
                    have huR : CounterHalfUpdate specR R ((.RO, 3) :: R) 0 5 false := by
                      simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 3)] R
                    refine jblu_peelL_bounce (by omega) huL huR (by omega) (by omega) ?_
                    simp [stackRecordBitLen]; omega
                  · simp only [evalListCounterCfg, encL_L1, encL_L0, encR_RO, he, he2]
                    simpa [ListBlank.append] using ms_trans h3 h7.1
              · -- z = 1: k = 3 -> mBR (pushL1 0 rest2) ((.RO, 0) :: R)
                have hv2 : validL rest2 = true := validL_tail_L0 hv0
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have h3 := ms_mFL_100 (encCounterHalf specL rest2) (encCounterHalf specR R)
                refine ⟨validL_pushL1 0 hv2, 3, ⟨?_, by simp [modeIsRight], fun _ _ => by
                  simpa [evalListCounterCfg, encL_L1, encL_L0, ListBlank.append] using h3.2⟩, ?_⟩
                · have huL := hu_drop_pushL1 0 [(.L1, 0), (.L0, 1)] rest2
                  have huR := hu_caseA specR [] [(.RO, 0)] R
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huL)
                    (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                · simpa [evalListCounterCfg, encL_L1, encL_L0, encL_pushL1, encR_RO, ListBlank.append] using h3.1
              · -- z = z' + 2: k = 3 -> mBR ((.L1, 0) :: (.L0, z') :: rest2) ((.RO, 0) :: R)
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have he : ([(0 : Fin 2)] ^ (z' + 2 + 1)) +> encCounterHalf specL rest2 =
                    (0 : Fin 2) >> (0 : Fin 2) >> (([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specL rest2) := by
                  rw [show z' + 2 + 1 = 2 + (z' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
                have h3 := ms_mFL_100 (([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specL rest2)
                  (encCounterHalf specR R)
                have hv_res : validL ((.L1, 0) :: (.L0, z') :: rest2) = true := by
                  simpa [validL] using validL_L0_change (a' := z') hv0
                refine ⟨hv_res, 3, ⟨?_, by simp [modeIsRight], fun _ _ => by
                  simpa [evalListCounterCfg, encL_L1, encL_L0, he, ListBlank.append] using h3.2⟩, ?_⟩
                · have huL : CounterHalfUpdate specL ((.L1, 0) :: (.L0, z' + 2) :: rest2)
                      ((.L1, 0) :: (.L0, z') :: rest2) 3 1 true := by
                    refine Or.inr ⟨[(.L1, 0)], [(.L1, 0)], .L0, z' + 2, z', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen] <;> dsimp [specL]
                    · simp [stackRecordBitLen]
                    · simp
                  have huR : CounterHalfUpdate specR R ((.RO, 0) :: R) 0 2 false := by
                    simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 0)] R
                  refine jblu_peelL_bounce (by omega) huL huR (by omega) (by omega) ?_
                  simp [stackRecordBitLen]; omega
                · simp only [evalListCounterCfg, encL_L1, encL_L0, encR_RO, he]
                  simpa [ListBlank.append] using h3.1
          · -- (.L1, 1) :: rest
            rcases validL_L1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
            · simp [stepMacro] at hstep
            · rcases z with _ | z'
              · -- z = 0: (.L1, 1) :: (.L0, 0) :: (.L1, b) :: rest3
                rcases validL_L0_head hv0 with ⟨b, rest3, rfl, hv1⟩
                rcases b with _ | _ | b'
                · -- b = 0: (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: rest3
                  rcases validL_L1_tail_cases hv1 with rfl | ⟨z2, rest4, rfl, hv2⟩
                  · -- rest3 = []: k = 9 -> mFL [(.L0, 0), (.L1, 0)] ((.RO, 1) :: R)
                    simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                    refine ⟨rfl, 9, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                    · have huL := hu_caseA specL [(.L1, 1), (.L0, 0), (.L1, 0)] [(.L0, 0), (.L1, 0)] []
                      have huR := hu_caseA specR [] [(.RO, 1)] R
                      exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                        (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                        (by simp [stackRecordBitLen])
                    · have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
                      have h9 := ms_mFL_11010 default (encCounterHalf specR R)
                      simp only [evalListCounterCfg, encL_L1, encL_L0, encL_nil, encR_RO]
                      conv_lhs => rw [h0]
                      simpa [ListBlank.append] using h9
                  · -- rest3 = (.L0, z2) :: rest4
                    have hv4 : validL rest4 = true := validL_tail_L0 hv2
                    rcases z2 with _ | _ | _ | _ | z2'
                    · -- z2 = 0: k = 9 -> mFL (pushL0 0 (pushL1 0 rest4)) ((.RO, 1) :: R)
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      refine ⟨validL_pushL0 0 (validL_pushL1 0 hv4), 9,
                        ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                      · have huL := hu_drop_pushL01 [(.L1, 1), (.L0, 0), (.L1, 0), (.L0, 0)] rest4
                        have huR := hu_caseA specR [] [(.RO, 1)] R
                        exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                          (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                          (by simp [stackRecordBitLen])
                      · simpa [evalListCounterCfg, encL_L1, encL_L0, encL_pushL0, encL_pushL1,
                          encR_RO, ListBlank.append] using
                          ms_mFL_11010 (encCounterHalf specL rest4) (encCounterHalf specR R)
                    · -- z2 = 1: k = 9 -> mFL
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hv_res : validL ((.L0, 0) :: (.L1, 0) :: (.L0, 0) :: rest4) = true := by
                        simpa [validL] using validL_L0_change (a' := 0) hv2
                      refine ⟨hv_res, 9, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                      · have huL := hu_caseA specL [(.L1, 1), (.L0, 0), (.L1, 0), (.L0, 1)]
                          [(.L0, 0), (.L1, 0), (.L0, 0)] rest4
                        have huR := hu_caseA specR [] [(.RO, 1)] R
                        exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                          (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                          (by simp [stackRecordBitLen])
                      · simpa [evalListCounterCfg, encL_L1, encL_L0, encR_RO, ListBlank.append] using
                          ms_mFL_11010 ((0 : Fin 2) >> encCounterHalf specL rest4) (encCounterHalf specR R)
                    · -- z2 = 2: k = 9 -> mFL
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hv_res : validL ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest4) = true := by
                        simpa [validL] using validL_L0_change (a' := 1) hv2
                      refine ⟨hv_res, 9, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                      · have huL := hu_caseA specL [(.L1, 1), (.L0, 0), (.L1, 0), (.L0, 2)]
                          [(.L0, 0), (.L1, 0), (.L0, 1)] rest4
                        have huR := hu_caseA specR [] [(.RO, 1)] R
                        exact jblu_nopeel_mFL_mFL (by omega) (by simpa [stackRecordBitLen] using huL)
                          (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                          (by simp [stackRecordBitLen])
                      · simpa [evalListCounterCfg, encL_L1, encL_L0, encR_RO, ListBlank.append] using
                          ms_mFL_11010 ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL rest4) (encCounterHalf specR R)
                    · -- z2 = 3: k = 16 -> mBR (pushL1 0 rest4) ((.RO, 2) :: (.RO, 1) :: R)
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have h9 := ms_mFL_11010
                        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL rest4)
                        (encCounterHalf specR R)
                      have h11 := ms_trans h9 (ms_mFL_01 _ _)
                      have h5 := ms_mFL_000 (encCounterHalf specL rest4)
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)
                      have hdir : GLCFinalStepDir target_tm
                          (evalListCounterCfg ⟨.mFL, (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 3) :: rest4, R⟩)
                          16 Dir.right := by
                        rcases h5.2 with ⟨cp, hpre, hdm⟩
                        refine ⟨cp, ?_, hdm⟩
                        simp only [evalListCounterCfg, encL_L1, encL_L0, ListBlank.append]
                        exact ms_trans h11 hpre
                      refine ⟨validL_pushL1 0 hv4, 16, ⟨?_, by simp [modeIsRight], fun _ _ => hdir⟩, ?_⟩
                      · have huL := hu_drop_pushL1 0 [(.L1, 1), (.L0, 0), (.L1, 0), (.L0, 3)] rest4
                        have huR := hu_caseA specR [] [(.RO, 2), (.RO, 1)] R
                        exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                          (by simpa [stackRecordBitLen] using huL)
                          (by simpa [stackRecordBitLen] using huR) (by omega) (by omega)
                      · simpa [evalListCounterCfg, encL_L1, encL_L0, encL_pushL1, encR_RO, ListBlank.append] using
                          ms_trans h11 h5.1
                    · -- z2 = z2' + 4: k = 16 -> mBR ((.L1, 0) :: (.L0, z2') :: rest4) ((.RO, 2) :: (.RO, 1) :: R)
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have he : ([(0 : Fin 2)] ^ (z2' + 4 + 1)) +> encCounterHalf specL rest4 =
                          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                            (([(0 : Fin 2)] ^ (z2' + 1)) +> encCounterHalf specL rest4) := by
                        rw [show z2' + 4 + 1 = 4 + (z2' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
                      have h9 := ms_mFL_11010
                        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                          (([(0 : Fin 2)] ^ (z2' + 1)) +> encCounterHalf specL rest4))
                        (encCounterHalf specR R)
                      have h11 := ms_trans h9 (ms_mFL_01 _ _)
                      have h5 := ms_mFL_000 (([(0 : Fin 2)] ^ (z2' + 1)) +> encCounterHalf specL rest4)
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)
                      have hdir : GLCFinalStepDir target_tm
                          (evalListCounterCfg ⟨.mFL, (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, z2' + 4) :: rest4, R⟩)
                          16 Dir.right := by
                        rcases h5.2 with ⟨cp, hpre, hdm⟩
                        refine ⟨cp, ?_, hdm⟩
                        simp only [evalListCounterCfg, encL_L1, encL_L0, he, ListBlank.append]
                        exact ms_trans h11 hpre
                      have hv_res : validL ((.L1, 0) :: (.L0, z2') :: rest4) = true := by
                        simpa [validL] using validL_L0_change (a' := z2') hv2
                      refine ⟨hv_res, 16, ⟨?_, by simp [modeIsRight], fun _ _ => hdir⟩, ?_⟩
                      · have huL : CounterHalfUpdate specL
                            ((.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, z2' + 4) :: rest4)
                            ((.L1, 0) :: (.L0, z2') :: rest4) 8 1 true := by
                          refine Or.inr ⟨[(.L1, 1), (.L0, 0), (.L1, 0)], [(.L1, 0)], .L0, z2' + 4, z2', rest4,
                            rfl, rfl, by decide, ?_, ?_, ?_⟩
                          · simp [stackRecordBitLen] <;> dsimp [specL]
                          · simp [stackRecordBitLen]
                          · simp
                        have huR : CounterHalfUpdate specR R ((.RO, 2) :: (.RO, 1) :: R) 0 7 false := by
                          simpa [stackRecordBitLen] using hu_caseA specR [] [(.RO, 2), (.RO, 1)] R
                        refine jblu_peelL_bounce (by omega) huL huR (by omega) (by omega) ?_
                        simp [stackRecordBitLen]; omega
                      · simp only [evalListCounterCfg, encL_L1, encL_L0, encR_RO, he]
                        simpa [ListBlank.append] using ms_trans h11 h5.1
                · -- b = 1: k = 13 -> mBR (pushL1 1 (pushL0 0 rest3)) (bumpR 1 R)
                  have hv3 : validL rest3 = true := validL_tail_L1 hv1
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have h13 := ms_mFL_11011 (encCounterHalf specL rest3) (encCounterHalf specR R)
                  refine ⟨validL_pushL1 1 (validL_pushL0 0 hv3), 13,
                    ⟨?_, by simp [modeIsRight], fun _ _ => by
                      simpa [evalListCounterCfg, encL_L1, encL_L0, ListBlank.append] using h13.2⟩, ?_⟩
                  · obtain ⟨wrL, hwrL, huL⟩ := hu_drop_pushL110 [(.L1, 1), (.L0, 0), (.L1, 1)] rest3
                    obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR 1 R
                    exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                      (by simpa [stackRecordBitLen] using huL) huR (by omega) (by omega)
                  · simpa [evalListCounterCfg, encL_L1, encL_L0, encL_pushL1, encL_pushL0,
                      encR_bumpR, ListBlank.append] using h13.1
                · -- b = b' + 2: k = 13 -> mBR ((.L1, 1) :: (.L0, 0) :: (.L1, b') :: rest3) (bumpR 1 R)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have he : ([(1 : Fin 2)] ^ (b' + 2 + 1)) +> encCounterHalf specL rest3 =
                      (1 : Fin 2) >> (1 : Fin 2) >> (([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specL rest3) := by
                    rw [show b' + 2 + 1 = 2 + (b' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
                  have h13 := ms_mFL_11011 (([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specL rest3)
                    (encCounterHalf specR R)
                  have hv_res : validL ((.L1, 1) :: (.L0, 0) :: (.L1, b') :: rest3) = true := by
                    simpa [validL] using validL_L1_change (a' := b') hv1
                  refine ⟨hv_res, 13, ⟨?_, by simp [modeIsRight], fun _ _ => by
                    simpa [evalListCounterCfg, encL_L1, encL_L0, he, ListBlank.append] using h13.2⟩, ?_⟩
                  · obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR 1 R
                    have huL : CounterHalfUpdate specL ((.L1, 1) :: (.L0, 0) :: (.L1, b' + 2) :: rest3)
                        ((.L1, 1) :: (.L0, 0) :: (.L1, b') :: rest3) 5 3 true := by
                      refine Or.inr ⟨[(.L1, 1), (.L0, 0)], [(.L1, 1), (.L0, 0)], .L1, b' + 2, b', rest3,
                        rfl, rfl, by decide, ?_, ?_, ?_⟩
                      · simp [stackRecordBitLen] <;> dsimp [specL]
                      · simp [stackRecordBitLen]
                      · simp
                    refine jblu_peelL_bounce (by omega) huL huR (by omega) (by omega) ?_
                    have hRge := stackLen_bumpR_ge 1 R
                    simp [stackRecordBitLen]; omega
                  · simp only [evalListCounterCfg, encL_L1, encL_L0, encR_bumpR, he]
                    simpa [ListBlank.append] using h13.1
              · simp [stepMacro] at hstep
          · -- (.L1, a' + 2) :: rest: k = 7 -> mBR ((.L1, a') :: rest) (bumpR 1 R)
            simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
            have he : ([(1 : Fin 2)] ^ (a' + 2 + 1)) +> encCounterHalf specL rest =
                (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (([(1 : Fin 2)] ^ a') +> encCounterHalf specL rest) := by
              rw [show a' + 2 + 1 = 3 + a' by omega, pow_add_list, append_assoc_lb]; rfl
            have he2 : ([(1 : Fin 2)] ^ (a' + 1)) +> encCounterHalf specL rest =
                (1 : Fin 2) >> (([(1 : Fin 2)] ^ a') +> encCounterHalf specL rest) := by
              rw [list_pow_succ_left, append_assoc_lb]; rfl
            have h7 := ms_mFL_111 (([(1 : Fin 2)] ^ a') +> encCounterHalf specL rest)
              (encCounterHalf specR R)
            refine ⟨validL_L1_change (a' := a') hv, 7, ⟨?_, by simp [modeIsRight], fun _ _ => by
              simpa [evalListCounterCfg, encL_L1, he, ListBlank.append] using h7.2⟩, ?_⟩
            · obtain ⟨wrR, hwrR, huR⟩ := hu_bumpR 1 R
              have huL : CounterHalfUpdate specL ((.L1, a' + 2) :: rest) ((.L1, a') :: rest) 2 0 true := by
                refine Or.inr ⟨[], [], .L1, a' + 2, a', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen] <;> dsimp [specL]
                · simp [stackRecordBitLen]
                · simp
              refine jblu_peelL_bounce (by omega) huL huR (by omega) (by omega) ?_
              have hRge := stackLen_bumpR_ge 1 R
              simp [stackRecordBitLen]; omega
            · simp only [evalListCounterCfg, encL_L1, encR_bumpR, he, he2]
              simpa [ListBlank.append] using h7.1

theorem guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true)
    (hstep : sys.stepMacro s = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
        modeIsRight modePfxL modePfxR s s' k_step ∧
      multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mBR =>
      cases R with
      | nil => exact step_mBR_nil L s' hv hstep
      | cons hd restR =>
          rcases hd with ⟨t, d⟩; cases t
          have h := step_mBR_RO L d restR hv
          have hs : s' = (match d % 3 with
            | 0 => ⟨.mBR, pushL1 0 (pushL0 0 (pushL100s (d / 3) L)), restR⟩
            | 1 => ⟨.mFL, pushL0 0 (pushL100s (d / 3) L), bumpR 1 restR⟩
            | _ => ⟨.mBR, pushL1 0 (pushL0 0 (pushL100s (d / 3) L)), bumpR 1 restR⟩) := by
            have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
            rcases hmod with h0 | h1 | h2
            · simp [sys, stepMacro, h0] at hstep; simp [h0]; exact hstep.symm
            · simp [sys, stepMacro, h1] at hstep; simp [h1]; exact hstep.symm
            · simp [sys, stepMacro, h2] at hstep; simp [h2]; exact hstep.symm
          subst hs
          exact h
  | mFL => exact step_mFL L R s' hv hstep

theorem guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true)
    (hnone : sys.stepMacro s = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone = true := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mBR =>
      cases R with
      | cons hd _ =>
          rcases hd with ⟨t, d⟩; cases t
          have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · simp [sys, stepMacro, h0] at hnone
          · simp [sys, stepMacro, h1] at hnone
          · simp [sys, stepMacro, h2] at hnone
      | nil =>
          cases L with
          | nil =>
              refine ⟨1, default <{{2}} ((1 : Fin 2) >> default), by decide, ?_, ?_⟩
              · have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
                simp only [evalListCounterCfg, encL_nil, encR_nil]
                conv_lhs => rw [h0]
                exact ms_succ (step_B0_R default default) (ms_zero _)
              · conv_lhs => rw [show (default : zB) = (0 : Fin 2) >> (default : zB) from zero_cons_default.symm]
                exact step_C0_L_halt default ((1 : Fin 2) >> default)
          | cons hd rest =>
              rcases hd with ⟨t, a⟩
              cases t with
              | L0 =>
                  refine ⟨1, (encCounterHalf specL ((.L0, a) :: rest)) <{{2}} ((1 : Fin 2) >> default),
                    by decide, ?_, ?_⟩
                  · have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
                    simp only [evalListCounterCfg, encR_nil]
                    conv_lhs => rw [h0]
                    exact ms_succ (step_B0_R _ default) (ms_zero _)
                  · simp only [encL_L0, list_pow_succ_left, append_assoc_lb, ListBlank.append]
                    exact step_C0_L_halt _ _
              | L1 =>
                  rcases a with _ | _ | _
                  · rcases validL_L1_tail_cases hv with rfl | ⟨z, rest2, rfl, _⟩
                    · simp [sys, stepMacro] at hnone
                    · rcases z with _ | _ | _ | _ | _ <;> simp [sys, stepMacro] at hnone
                  · cases rest <;> simp [sys, stepMacro] at hnone
                  · simp [sys, stepMacro] at hnone
  | mFL =>
      cases L with
      | nil => simp [sys, stepMacro] at hnone
      | cons hd rest =>
          rcases hd with ⟨t, a⟩
          cases t with
          | L0 =>
              rcases validL_L0_head hv with ⟨b, rest2, rfl, _⟩
              rcases a with _ | _ | _ | _
              · rcases b with _ | _ | _ | _ <;> simp [sys, stepMacro] at hnone
              · rcases b with _ | _ <;> simp [sys, stepMacro] at hnone
              · simp [sys, stepMacro] at hnone
              · simp [sys, stepMacro] at hnone
          | L1 =>
              rcases a with _ | _ | _
              · rcases validL_L1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
                · simp [sys, stepMacro] at hnone
                · rcases z with _ | _ | _
                  · rcases validL_L0_head hv0 with ⟨b, _, rfl, _⟩
                    rcases b with _ | _ | _ | _ <;> simp [sys, stepMacro] at hnone
                  · simp [sys, stepMacro] at hnone
                  · simp [sys, stepMacro] at hnone
              · rcases validL_L1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
                · -- [(.L1, 1)]: k_halt = 3!
                  refine ⟨3, default <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R),
                    by decide, ?_, ?_⟩
                  · have h0 : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (default : zB) := by
                      simp [zero_cons_default]
                    have h3 := ms_mFL_1100_halt default (encCounterHalf specR R)
                    simp only [evalListCounterCfg, encL_L1, encL_nil]
                    conv_lhs => rw [h0]
                    simpa [zero_cons_default, ListBlank.append] using h3
                  · conv_lhs => rw [show (default : zB) = (0 : Fin 2) >> (default : zB) from zero_cons_default.symm]
                    exact step_C0_L_halt _ _
                · rcases z with _ | z'
                  · rcases validL_L0_head hv0 with ⟨b, rest3, rfl, hv1⟩
                    rcases b with _ | _ | _
                    · rcases validL_L1_tail_cases hv1 with rfl | ⟨z2, _, rfl, _⟩
                      · simp [sys, stepMacro] at hnone
                      · rcases z2 with _ | _ | _ | _ | _ <;> simp [sys, stepMacro] at hnone
                    · simp [sys, stepMacro] at hnone
                    · simp [sys, stepMacro] at hnone
                  · -- (.L1, 1) :: (.L0, z' + 1) :: rest2: k_halt = 3!
                    have he : ([(0 : Fin 2)] ^ (z' + 1 + 1)) +> encCounterHalf specL rest2 =
                        (0 : Fin 2) >> (0 : Fin 2) >> (([(0 : Fin 2)] ^ z') +> encCounterHalf specL rest2) := by
                      rw [show z' + 1 + 1 = 2 + z' by omega, pow_add_list, append_assoc_lb]; rfl
                    refine ⟨3, ((0 : Fin 2) >> (([(0 : Fin 2)] ^ z') +> encCounterHalf specL rest2)) <{{2}}
                      ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R),
                      by decide, ?_, step_C0_L_halt _ _⟩
                    have h3 := ms_mFL_1100_halt (([(0 : Fin 2)] ^ z') +> encCounterHalf specL rest2)
                      (encCounterHalf specR R)
                    simp only [evalListCounterCfg, encL_L1, encL_L0, he]
                    simpa [ListBlank.append] using h3
              · simp [sys, stepMacro] at hnone

-- ============================================================================
-- Section 7: Blank-Tape Entry, Orbit Checkpoints (≤ 2048), Depth & `∀ n` Sweep
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨1, by decide, ?_⟩
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
  rw [h_init]
  have hstep : multiStep target_tm ((default : zB) {{0}}> ((0 : Fin 2) >> (default : zB))) 1 =
      some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) :=
    ms_succ (step_A0_R default default) (ms_zero _)
  rw [← h0] at hstep
  simpa [sys, startState, evalListCounterCfg, encL_L1, encL_nil, encR_nil, ListBlank.append] using hstep

private theorem mode_hit_check :
    (match iterGuardedMacro stepMacro 0 startState with | some s => s.mode == .mBR | none => false) = true ∧
    (match iterGuardedMacro stepMacro 2 startState with | some s => s.mode == .mFL | none => false) = true := by
  decide +kernel

private theorem orbit_modes_visited :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  have ⟨h0, h2⟩ := mode_hit_check
  intro m
  cases m with
  | mBR =>
      cases hi : iterGuardedMacro stepMacro 0 startState with
      | none => rw [hi] at h0; cases h0
      | some s => rw [hi] at h0; exact ⟨0, s, by decide, hi, eq_of_beq h0⟩
  | mFL =>
      cases hi : iterGuardedMacro stepMacro 2 startState with
      | none => rw [hi] at h2; cases h2
      | some s => rw [hi] at h2; exact ⟨2, s, by decide, hi, eq_of_beq h2⟩

private def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (2 ≤ s.R.length) && s.R.any (fun r => 12 ≤ recordBitLen specR r)

private theorem orbit_nd_check :
    (match iterGuardedMacro stepMacro 115 startState with
     | some s => pred_nd s
     | none => false) = true := by
  decide +kernel

private theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro stepMacro 115 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_nd, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hrb⟩⟩
      exact ⟨115, s, by decide, hiter, hlen, r, hmem, hrb⟩

private def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (3 ≤ s.L.length + s.R.length) && s.R.any (fun r => 12 ≤ r.2)

private theorem orbit_grow_check :
    (match iterGuardedMacro stepMacro 122 startState with
     | some s => pred_grow s
     | none => false) = true := by
  decide +kernel

private theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧ 12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧ 12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) := by
  have h := orbit_grow_check
  cases hiter : iterGuardedMacro stepMacro 122 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_grow, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hr2⟩⟩
      refine ⟨122, s, by decide, hiter, hlen, Or.inr ⟨r, hmem, by omega, ?_⟩⟩
      simp [sys, specR]; omega

private def is_sw_115 (s : GLCState ListCounterMode TokL TokR) : Bool :=
  match s.mode, s.R with
  | .mBR, (.RO, d) :: (.RO, _) :: _ => decide (d = 10) && validL s.L
  | _, _ => false

private theorem orbit_sw_check :
    (match iterGuardedMacro stepMacro 115 startState with
     | some s => is_sw_115 s
     | none => false) = true := by
  decide +kernel

private theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  have h := orbit_sw_check
  cases hiter : iterGuardedMacro stepMacro 115 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      rcases s with ⟨m, L, R⟩
      cases m <;> simp [is_sw_115] at h
      rcases R with _ | ⟨⟨⟨⟩, d⟩, _ | ⟨⟨⟨⟩, d₂⟩, rest2⟩⟩ <;> simp [is_sw_115] at h
      rcases h with ⟨rfl, _⟩
      let s' : GLCState ListCounterMode TokL TokR :=
        ⟨.mFL, pushL0 0 (pushL100s 3 L), (.RO, d₂ + 2) :: rest2⟩
      have hs : sys.stepMacro ⟨.mBR, L, (.RO, 10) :: (.RO, d₂) :: rest2⟩ = some s' := rfl
      refine ⟨115, ⟨.mBR, L, (.RO, 10) :: (.RO, d₂) :: rest2⟩, s', 19,
        by decide, hiter, hs, by decide, ?_, ?_⟩
      · have hsw := sweep_B_triples 3 (encCounterHalf specL L)
          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.RO, d₂) :: rest2))
        have htail := ms_mBR_110 (([(1 : Fin 2), 0, 0] ^ 3) +> encCounterHalf specL L)
          (encCounterHalf specR ((.RO, d₂) :: rest2))
        have hfin := ms_trans hsw htail.1
        have h11 : ([(1 : Fin 2)] ^ (10 + 1) : List (Fin 2)) =
            ([(1 : Fin 2), 1, 1] ^ 3 : List (Fin 2)) ++ [1, 1] := by decide
        have hr : ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR ((.RO, d₂) :: rest2)) =
            encCounterHalf specR ((.RO, d₂ + 2) :: rest2) := by
          have := encR_bumpR 1 ((.RO, d₂) :: rest2)
          simpa [bumpR, ListBlank.append] using this.symm
        rw [evalListCounterCfg, evalListCounterCfg, encR_RO, h11, append_assoc_lb]
        simpa [s', encL_pushL0, encL_pushL100s, ← hr, ListBlank.append] using hfin
      · refine Or.inr ⟨⟨(.RO, 10), (.RO, d₂) :: rest2, rfl, Or.inr ⟨.RO, d₂, d₂ + 2, rest2, rfl, rfl, ?_⟩⟩, ?_⟩
        · simp only [sys, recLenR_eq]; omega
        · simp only [sys, topRecordBitLen, recLenR_eq]; omega

private def s_depth (D : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mBR, [], List.replicate D (.RO, 0)⟩

private theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length :=
  ⟨s_depth D, rfl, by simp [s_depth]⟩

private def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mBR, [], [(.RO, 3 * n)]⟩

private theorem parametric_sweep_family :
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (sf n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (sf n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨
           (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R)) := by
  refine ⟨s_fam, fun n => ?_⟩
  let s' : GLCState ListCounterMode TokL TokR :=
    ⟨.mBR, pushL1 0 (pushL0 0 (pushL100s n [])), []⟩
  have hmod : (3 * n) % 3 = 0 := Nat.mul_mod_right 3 n
  have hdiv : (3 * n) / 3 = n := Nat.mul_div_cancel_left n (by decide)
  have hs : sys.stepMacro (s_fam n) = some s' := by
    simp [sys, stepMacro, s_fam, hmod, hdiv, s']
  refine ⟨rfl, s', 5 * n + 2, hs, by omega, ?_, ?_⟩
  · have hsw := sweep_B_triples n default ((1 : Fin 2) >> (0 : Fin 2) >> default)
    have hfin := ms_trans hsw (ms_mBR_10 _ default)
    have hd : 3 * n + 1 = 3 * n + 1 := rfl
    simp only [evalListCounterCfg, s_fam, s', encL_nil, encR_nil, encR_RO,
      pow_add_list, ones_3q_eq, append_assoc_lb]
    simpa [encL_pushL1, encL_pushL0, encL_pushL100s, encL_nil, list_pow_one_lb, ListBlank.append] using hfin
  · refine Or.inr ⟨⟨(.RO, 3 * n), [], rfl, Or.inl ⟨[], by decide, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenR_eq]; omega

-- ============================================================================
-- Section 8: Remaining Audit Obligations & Goal Theorem
-- ============================================================================

private theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mBR, .mFL], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L0, .L1], [.RO],
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> simp,
    fun t => by cases t <;> simp⟩

private theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

private theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

private theorem audit_modes_view :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mBR => exact ⟨by decide, by decide, 1, fun _ _ => rfl⟩
  | mFL => exact ⟨by decide, by decide, 5, fun _ _ => rfl⟩

private theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := fun s hv =>
  ⟨mergedL_of_validL hv, mergedR_all s.R, anchoredL_of_validL hv, anchoredR_all s.R⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨0, fun s _ => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm :=
  ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes, audit_toks, audit_specL, audit_specR,
    audit_modes_view, audit_canonical, evalListCounterCfg_inj,
    Or.inr ⟨right_truly_nowhere_dense, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    guarded_list_counter_halt_sound,
    rfl, by decide,
    init_reaches_guarded_list_counter_system,
    orbit_modes_visited,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE.PriorGuarded

