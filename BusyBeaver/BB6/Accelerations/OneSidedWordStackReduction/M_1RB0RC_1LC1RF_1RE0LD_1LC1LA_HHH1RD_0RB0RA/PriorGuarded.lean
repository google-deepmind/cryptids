/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

-- ============================================================================
-- Section 1: Purely Symbolic 2-Mode Zero-Cushion Guarded List-Counter System
--            (Exact Mirror of this machine: `L ↔ R`, `p(177→615) = (1,2,4,3,0,5)`)
-- ============================================================================

/-- Two nullary head modes of Holdout this machine (`1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`).
    Both map to distinct raw TM control states `{2 (C), 5 (F)}` with ZERO cushions
    (`modePfxL = modePfxR = []`), eliminating **4 raw TM states** `{0 (A), 1 (B), 3 (D), 4 (E)}` (`GLC-4`). -/
inductive ListCounterMode
  | mCL
  | mFR
  deriving DecidableEq, Repr

/-- Left stack record tag (active `NoFactor [0, 0, 1]`, `stride = 1`):
    - `LO`: `[1]^(d+1) ++ [0]` (`delim = [], body = [1], sfx = [0]`) -/
inductive TokL
  | LO
  deriving DecidableEq, Repr

/-- Right stack record tags (pure alternating anchored binary RLE, all `stride = 1`):
    - `R0`: `[0]^(z+1)` (`delim = [], body = [0], sfx = []`)
    - `R1`: `[1]^(a+1)` (`delim = [], body = [1], sfx = []`) -/
inductive TokR
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body := fun _ => [1]
  sfx := fun _ => [0]
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R0 => [0]
    | .R1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def modeIsRight : ListCounterMode → Bool
  | .mCL => false
  | .mFR => true

def modePfxL (_ : ListCounterMode) : List (Fin 2) := []
def modePfxR (_ : ListCounterMode) : List (Fin 2) := []

/-- Alternating `R0`/`R1` invariant anchored by `R1` at the open blank end. -/
def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R1, _)] => true
  | [(.R0, _)] => false
  | (.R0, _) :: (.R1, d₂) :: rest => validR ((.R1, d₂) :: rest)
  | (.R1, _) :: (.R0, d₂) :: rest => validR ((.R0, d₂) :: rest)
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R1, _) :: (.R1, _) :: _ => false

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validR s.R

/-- Push `n + 1` ones onto `R`, merging into a leading `R1` if present. -/
def pushR1 (n : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, n)]
  | (.R1, a) :: rest => (.R1, a + n + 1) :: rest
  | (.R0, z) :: rest => (.R1, n) :: (.R0, z) :: rest

/-- Push `n + 1` zeros onto `R`, absorbing into blank `[]` or merging into leading `R0`. -/
def pushR0 (n : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, z) :: rest => (.R0, z + n + 1) :: rest
  | (.R1, a) :: rest => (.R0, n) :: (.R1, a) :: rest

/-- Push `q` copies of `[1, 0, 0]` (`1` closest to head) onto `R`. -/
def pushR100s : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => pushR1 0 (pushR0 1 (pushR100s q R))

/-- Prepend `k + 1` ones onto `L`, merging into the top `LO` record if present. -/
def bumpL (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.LO, k)]
  | (.LO, d) :: rest => (.LO, d + k + 1) :: rest

/-- Exact constructive 2-mode macro transition function (`0` cushions, `max k_halt = 3`). -/
def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mCL =>
      match s.L with
      | (.LO, d) :: restL =>
          let q := d / 3
          let R_mid := pushR100s q s.R
          match d % 3 with
          | 0 => some ⟨.mCL, restL, pushR1 0 (pushR0 0 R_mid)⟩
          | 1 => some ⟨.mFR, bumpL 1 restL, pushR0 0 R_mid⟩
          | _ => some ⟨.mCL, bumpL 1 restL, pushR1 0 (pushR0 0 R_mid)⟩
      | [] =>
          match s.R with
          | [] => none
          | (.R0, _) :: _ => none
          | (.R1, 0) :: [] => some ⟨.mCL, [(.LO, 1)], [(.R1, 0)]⟩
          | (.R1, 0) :: (.R0, 0) :: rest2 =>
              some ⟨.mFR, [(.LO, 1)], pushR0 0 (pushR1 0 rest2)⟩
          | (.R1, 0) :: (.R0, 1) :: rest2 =>
              some ⟨.mFR, [(.LO, 1)], (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: rest2⟩
          | (.R1, 0) :: (.R0, 2) :: rest2 =>
              some ⟨.mFR, [(.LO, 1)], (.R0, 0) :: (.R1, 0) :: (.R0, 1) :: rest2⟩
          | (.R1, 0) :: (.R0, 3) :: rest2 =>
              some ⟨.mFR, [(.LO, 1)], (.R0, 0) :: (.R1, 0) :: (.R0, 2) :: rest2⟩
          | (.R1, 0) :: (.R0, z + 4) :: rest2 =>
              some ⟨.mCL, [(.LO, 0)], (.R1, 0) :: (.R0, 1) :: (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R0, z) :: rest2⟩
          | (.R1, 0) :: (.R1, _) :: _ => none
          | (.R1, 1) :: [] => some ⟨.mCL, [], [(.R1, 0), (.R0, 0), (.R1, 0)]⟩
          | (.R1, 1) :: rest => some ⟨.mCL, [(.LO, 0)], pushR1 0 (pushR0 0 rest)⟩
          | (.R1, a + 2) :: rest =>
              some ⟨.mCL, [], (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: (.R1, a) :: rest⟩
  | .mFR =>
      match s.R with
      | [] => some ⟨.mCL, bumpL 1 s.L, [(.R1, 0)]⟩
      | (.R0, 0) :: (.R1, 0) :: rest2 => some ⟨.mFR, (.LO, 0) :: s.L, rest2⟩
      | (.R0, 0) :: (.R1, 1) :: rest2 => some ⟨.mFR, (.LO, 0) :: s.L, (.R1, 0) :: rest2⟩
      | (.R0, 0) :: (.R1, 2) :: rest2 => some ⟨.mFR, (.LO, 0) :: s.L, (.R1, 1) :: rest2⟩
      | (.R0, 0) :: (.R1, a + 3) :: rest2 =>
          some ⟨.mCL, (.LO, 2) :: s.L, (.R1, a) :: rest2⟩
      | (.R0, 0) :: _ => some ⟨.mFR, (.LO, 0) :: s.L, []⟩
      | (.R0, 1) :: (.R1, 0) :: rest2 => some ⟨.mCL, bumpL 0 s.L, pushR1 0 (pushR0 0 rest2)⟩
      | (.R0, 1) :: (.R1, a + 1) :: rest2 =>
          some ⟨.mCL, bumpL 0 s.L, (.R1, 0) :: (.R0, 0) :: (.R1, a) :: rest2⟩
      | (.R0, 1) :: _ => some ⟨.mCL, bumpL 0 s.L, [(.R1, 0)]⟩
      | (.R0, 2) :: rest => some ⟨.mCL, bumpL 1 s.L, pushR1 0 rest⟩
      | (.R0, z + 3) :: rest => some ⟨.mCL, bumpL 1 s.L, (.R1, 0) :: (.R0, z) :: rest⟩
      | (.R1, 0) :: [] => some ⟨.mCL, (.LO, 0) :: s.L, [(.R1, 0)]⟩
      | (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: rest3 => some ⟨.mFR, (.LO, 1) :: s.L, rest3⟩
      | (.R1, 0) :: (.R0, 0) :: (.R1, 1) :: rest3 => some ⟨.mFR, (.LO, 1) :: s.L, (.R1, 0) :: rest3⟩
      | (.R1, 0) :: (.R0, 0) :: (.R1, 2) :: rest3 => some ⟨.mFR, (.LO, 1) :: s.L, (.R1, 1) :: rest3⟩
      | (.R1, 0) :: (.R0, 0) :: (.R1, a + 3) :: rest3 =>
          some ⟨.mCL, (.LO, 3) :: s.L, (.R1, a) :: rest3⟩
      | (.R1, 0) :: (.R0, 0) :: _ => some ⟨.mFR, (.LO, 1) :: s.L, []⟩
      | (.R1, 0) :: (.R0, 1) :: rest2 => some ⟨.mCL, (.LO, 0) :: s.L, pushR1 0 rest2⟩
      | (.R1, 0) :: (.R0, z + 2) :: rest2 =>
          some ⟨.mCL, (.LO, 0) :: s.L, (.R1, 0) :: (.R0, z) :: rest2⟩
      | (.R1, 0) :: (.R1, _) :: _ => some ⟨.mCL, (.LO, 0) :: s.L, [(.R1, 0)]⟩
      | (.R1, 1) :: [] => none
      | (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: [] =>
          some ⟨.mFR, (.LO, 1) :: s.L, [(.R0, 0), (.R1, 0)]⟩
      | (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: rest4 =>
          some ⟨.mFR, (.LO, 1) :: s.L, pushR0 0 (pushR1 0 rest4)⟩
      | (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R0, 1) :: rest4 =>
          some ⟨.mFR, (.LO, 1) :: s.L, (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: rest4⟩
      | (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R0, 2) :: rest4 =>
          some ⟨.mFR, (.LO, 1) :: s.L, (.R0, 0) :: (.R1, 0) :: (.R0, 1) :: rest4⟩
      | (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R0, 3) :: rest4 =>
          some ⟨.mCL, (.LO, 2) :: (.LO, 1) :: s.L, pushR1 0 rest4⟩
      | (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R0, z + 4) :: rest4 =>
          some ⟨.mCL, (.LO, 2) :: (.LO, 1) :: s.L, (.R1, 0) :: (.R0, z) :: rest4⟩
      | (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R1, _) :: _ => none
      | (.R1, 1) :: (.R0, 0) :: (.R1, 1) :: rest3 =>
          some ⟨.mCL, bumpL 1 s.L, pushR1 1 (pushR0 0 rest3)⟩
      | (.R1, 1) :: (.R0, 0) :: (.R1, a + 2) :: rest3 =>
          some ⟨.mCL, bumpL 1 s.L, (.R1, 1) :: (.R0, 0) :: (.R1, a) :: rest3⟩
      | (.R1, 1) :: (.R0, 0) :: _ => none
      | (.R1, 1) :: (.R0, _ + 1) :: _ => none
      | (.R1, 1) :: (.R1, _) :: _ => none
      | (.R1, a + 2) :: rest => some ⟨.mCL, bumpL 1 s.L, (.R1, a) :: rest⟩

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mCL, [(.LO, 0)], [(.R1, 0)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mCL => (encCounterHalf specL s.L) <{{2}} (encCounterHalf specR s.R)
  | .mFR => (encCounterHalf specL s.L) {{5}}> (encCounterHalf specR s.R)

-- ============================================================================
-- Section 2: Bit-Length, `validR`, and Tape-Encoding Primitives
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

@[simp] private lemma evalRecR_R0 (d : ℕ) :
    evalCounterRecord specR (.R0, d) = ([(0 : Fin 2)] ^ (d + 1)) := by
  simp [evalCounterRecord, specR]

@[simp] private lemma evalRecR_R1 (d : ℕ) :
    evalCounterRecord specR (.R1, d) = ([(1 : Fin 2)] ^ (d + 1)) := by
  simp [evalCounterRecord, specR]

@[simp] private lemma evalRecL_LO (d : ℕ) :
    evalCounterRecord specL (.LO, d) = ([(1 : Fin 2)] ^ (d + 1)) ++ [0] := by
  simp [evalCounterRecord, specL]

@[simp] private lemma recLenR_eq (t : TokR) (d : ℕ) :
    recordBitLen specR (t, d) = d + 1 := by
  cases t <;> simp [recordBitLen, length_pow_list]

@[simp] private lemma recLenL_eq (d : ℕ) :
    recordBitLen specL (.LO, d) = d + 2 := by
  simp [recordBitLen, length_pow_list]

@[simp] private lemma stackLen_nil {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) :
    stackRecordBitLen spec [] = 0 := rfl

@[simp] private lemma stackLen_append {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (a b : List (Tok × ℕ)) :
    stackRecordBitLen spec (a ++ b) = stackRecordBitLen spec a + stackRecordBitLen spec b := by
  induction a with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

private theorem encR_nil : encCounterHalf specR [] = default := rfl
private theorem encL_nil : encCounterHalf specL [] = default := rfl

private theorem encR_R0 (d : ℕ) (Ls : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d) :: Ls) = ([(0 : Fin 2)] ^ (d + 1)) +> encCounterHalf specR Ls := by
  simp [encCounterHalf, evalRecR_R0]

private theorem encR_R1 (d : ℕ) (Ls : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: Ls) = ([(1 : Fin 2)] ^ (d + 1)) +> encCounterHalf specR Ls := by
  simp [encCounterHalf, evalRecR_R1]

private theorem encL_LO (d : ℕ) (Rs : List (TokL × ℕ)) :
    encCounterHalf specL ((.LO, d) :: Rs) =
      ([(1 : Fin 2)] ^ (d + 1)) +> ((0 : Fin 2) >> encCounterHalf specL Rs) := by
  simp [encCounterHalf, evalRecL_LO, append_assoc_lb, ListBlank.append]

private theorem encR_pushR1 (n : ℕ) (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushR1 n L) = ([(1 : Fin 2)] ^ (n + 1)) +> encCounterHalf specR L := by
  cases L with
  | nil => simp [pushR1, encR_R1, encR_nil]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R0 => simp [pushR1, encR_R1]
      | R1 =>
          simp only [pushR1, encR_R1]
          rw [show a + n + 1 + 1 = (n + 1) + (a + 1) by omega, pow_add_list, append_assoc_lb]

private theorem encR_pushR0 (n : ℕ) (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushR0 n L) = ([(0 : Fin 2)] ^ (n + 1)) +> encCounterHalf specR L := by
  cases L with
  | nil => simp [pushR0, encR_nil, zeros_pow_default]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R1 => simp [pushR0, encR_R0]
      | R0 =>
          simp only [pushR0, encR_R0]
          rw [show a + n + 1 + 1 = (n + 1) + (a + 1) by omega, pow_add_list, append_assoc_lb]

private theorem encR_pushR100s (q : ℕ) (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushR100s q L) =
      ([(1 : Fin 2), 0, 0] ^ q) +> encCounterHalf specR L := by
  induction q with
  | zero => rfl
  | succ k ih =>
      simp only [pushR100s, encR_pushR1, encR_pushR0, ih]
      rw [list_pow_succ_left, append_assoc_lb]
      rfl

private theorem encL_bumpL (k : ℕ) (R : List (TokL × ℕ)) :
    encCounterHalf specL (bumpL k R) = ([(1 : Fin 2)] ^ (k + 1)) +> encCounterHalf specL R := by
  cases R with
  | nil =>
      simp only [bumpL, encL_LO, encL_nil, zero_cons_default]
  | cons hd tl =>
      rcases hd with ⟨t, d⟩
      cases t
      simp only [bumpL, encL_LO]
      rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_list, append_assoc_lb]

private theorem validR_pushR1 (n : ℕ) {L : List (TokR × ℕ)} (h : validR L = true) :
    validR (pushR1 n L) = true := by
  cases L with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R0 =>
          cases tl with
          | nil => simp [validR] at h
          | cons hd2 tl2 =>
              rcases hd2 with ⟨t2, b⟩
              cases t2 with
              | R0 => simp [validR] at h
              | R1 => simpa [pushR1, validR] using h
      | R1 =>
          cases tl with
          | nil => rfl
          | cons hd2 tl2 =>
              rcases hd2 with ⟨t2, b⟩
              cases t2 with
              | R1 => simp [validR] at h
              | R0 => simpa [pushR1, validR] using h

private theorem validR_pushR0 (n : ℕ) {L : List (TokR × ℕ)} (h : validR L = true) :
    validR (pushR0 n L) = true := by
  cases L with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R1 =>
          cases tl with
          | nil => rfl
          | cons hd2 tl2 =>
              rcases hd2 with ⟨t2, b⟩
              cases t2 with
              | R1 => simp [validR] at h
              | R0 => simpa [pushR0, validR] using h
      | R0 =>
          cases tl with
          | nil => simp [validR] at h
          | cons hd2 tl2 =>
              rcases hd2 with ⟨t2, b⟩
              cases t2 with
              | R0 => simp [validR] at h
              | R1 => simpa [pushR0, validR] using h

private theorem validR_pushR100s (q : ℕ) {L : List (TokR × ℕ)} (h : validR L = true) :
    validR (pushR100s q L) = true := by
  induction q with
  | zero => exact h
  | succ k ih => exact validR_pushR1 0 (validR_pushR0 1 ih)

private theorem validR_tail_R0 {a : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R0, a) :: rest) = true) : validR rest = true := by
  cases rest with
  | nil => simp [validR] at h
  | cons hd tl =>
      rcases hd with ⟨t, b⟩
      cases t with
      | R0 => simp [validR] at h
      | R1 => simpa [validR] using h

private theorem validR_tail_R1 {a : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R1, a) :: rest) = true) : validR rest = true := by
  cases rest with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, b⟩
      cases t with
      | R1 => simp [validR] at h
      | R0 => simpa [validR] using h

private theorem validR_R0_head {a : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R0, a) :: rest) = true) :
    ∃ b rest2, rest = (.R1, b) :: rest2 ∧ validR ((.R1, b) :: rest2) = true := by
  cases rest with
  | nil => simp [validR] at h
  | cons hd tl =>
      rcases hd with ⟨t, b⟩
      cases t with
      | R0 => simp [validR] at h
      | R1 => exact ⟨b, tl, rfl, by simpa [validR] using h⟩

private theorem validR_R0_change {a a' : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R0, a) :: rest) = true) : validR ((.R0, a') :: rest) = true := by
  rcases validR_R0_head h with ⟨b, rest2, rfl, hv⟩
  simpa [validR] using hv

private theorem validR_R1_change {a a' : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R1, a) :: rest) = true) : validR ((.R1, a') :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨t, b⟩
      cases t with
      | R1 => simp [validR] at h
      | R0 => simpa [validR] using h

private theorem validR_R1_tail_cases {a : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R1, a) :: rest) = true) :
    rest = [] ∨ ∃ z rest2, rest = (.R0, z) :: rest2 ∧ validR ((.R0, z) :: rest2) = true := by
  cases rest with
  | nil => exact Or.inl rfl
  | cons hd tl =>
      rcases hd with ⟨t, z⟩
      cases t with
      | R1 => simp [validR] at h
      | R0 => exact Or.inr ⟨z, tl, rfl, by simpa [validR] using h⟩

private theorem stackLen_pushR1 (n : ℕ) (L : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushR1 n L) = stackRecordBitLen specR L + (n + 1) := by
  cases L with
  | nil => simp [pushR1, stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t <;> simp [pushR1, stackRecordBitLen] <;> omega

private theorem stackLen_pushR0_ge (n : ℕ) (L : List (TokR × ℕ)) :
    stackRecordBitLen specR L ≤ stackRecordBitLen specR (pushR0 n L) := by
  cases L with
  | nil => simp [pushR0, stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t <;> simp [pushR0, stackRecordBitLen] <;> omega

private theorem stackLen_pushR100s_ge (q : ℕ) (L : List (TokR × ℕ)) :
    stackRecordBitLen specR L ≤ stackRecordBitLen specR (pushR100s q L) := by
  induction q with
  | zero => exact le_rfl
  | succ k ih =>
      simp only [pushR100s, stackLen_pushR1]
      have h0 := stackLen_pushR0_ge 1 (pushR100s k L)
      omega

private theorem stackLen_bumpR_ge (k : ℕ) (R : List (TokL × ℕ)) :
    stackRecordBitLen specL R + (k + 1) ≤ stackRecordBitLen specL (bumpL k R) := by
  cases R with
  | nil => simp [bumpL, stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, d⟩
      cases t
      simp [bumpL, stackRecordBitLen]; omega

-- ============================================================================
-- Section 3: Canonical `Merged`/`Anchored`, Injectivity, and `NoFactor [0,0,1]`
-- ============================================================================

private theorem mergedR_of_validR : ∀ {L : List (TokR × ℕ)}, validR L = true →
    MergedCounterSide specR L
  | [], _ => trivial
  | [(.R1, _)], _ => by simp [MergedCounterSide, specR]
  | [(.R0, _)], h => by simp [validR] at h
  | (.R0, _) :: (.R1, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by simp [specR], ?_,
        mergedR_of_validR (by simpa [validR] using h)⟩
      cases rest with
      | nil => trivial
      | cons r3 _ => simp [specR]
  | (.R1, _) :: (.R0, d₂) :: rest, h => by
      refine ⟨by simp [specR], by simp [specR], by simp [specR], ?_,
        mergedR_of_validR (by simpa [validR] using h)⟩
      cases rest with
      | nil => trivial
      | cons r3 _ => simp [specR]
  | (.R0, _) :: (.R0, _) :: _, h => by simp [validR] at h
  | (.R1, _) :: (.R1, _) :: _, h => by simp [validR] at h

private theorem anchoredR_of_validR : ∀ {L : List (TokR × ℕ)}, validR L = true →
    AnchoredCounterSide specR L
  | [], _ => trivial
  | [(.R1, d)], _ => ⟨1, by rw [evalRecR_R1, list_pow_succ_left]; simp, by decide⟩
  | [(.R0, _)], h => by simp [validR] at h
  | (.R0, _) :: (.R1, d₂) :: rest, h => anchoredR_of_validR (L := (.R1, d₂) :: rest) h
  | (.R1, _) :: (.R0, d₂) :: rest, h => anchoredR_of_validR (L := (.R0, d₂) :: rest) h
  | (.R0, _) :: (.R0, _) :: _, h => by simp [validR] at h
  | (.R1, _) :: (.R1, _) :: _, h => by simp [validR] at h

private theorem mergedL_all : ∀ R : List (TokL × ℕ), MergedCounterSide specL R
  | [] => trivial
  | [(.LO, _)] => by simp [MergedCounterSide, specL]
  | (.LO, _) :: r₂ :: rest =>
      ⟨by simp [specL], by simp [specL], by simp [specL],
        by cases rest with | nil => trivial | cons _ _ => simp [specL],
        mergedL_all (r₂ :: rest)⟩

private theorem anchoredL_all : ∀ R : List (TokL × ℕ), AnchoredCounterSide specL R
  | [] => trivial
  | [(.LO, d)] => ⟨1, by rw [evalRecL_LO, list_pow_succ_left]; simp, by decide⟩
  | _ :: r₂ :: rest => anchoredL_all (r₂ :: rest)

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

private theorem encL_inj : ∀ {R₁ R₂ : List (TokL × ℕ)},
    encCounterHalf specL R₁ = encCounterHalf specL R₂ → R₁ = R₂
  | [], [], _ => rfl
  | [], (.LO, d) :: Rs, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encL_nil, encL_LO, default_head, cons_pow_head_one] at hh
      exact absurd hh (by decide)
  | (.LO, d) :: Rs, [], heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encL_nil, encL_LO, default_head, cons_pow_head_one] at hh
      exact absurd hh (by decide)
  | (.LO, d₁) :: Rs₁, (.LO, d₂) :: Rs₂, heq => by
      rw [encL_LO, encL_LO] at heq
      obtain ⟨hd, htl⟩ := ones_drop_inj (Turing.ListBlank.head_cons _ _)
        (Turing.ListBlank.head_cons _ _) heq
      have htail := congrArg Turing.ListBlank.tail htl
      simp only [Turing.ListBlank.tail_cons] at htail
      have hRs := encL_inj htail
      have : d₁ = d₂ := by omega
      rw [this, hRs]

private theorem encR_ne_default : ∀ {L : List (TokR × ℕ)},
    validR L = true → L ≠ [] → encCounterHalf specR L ≠ default
  | [], _, hne => absurd rfl hne
  | (.R1, d) :: Ls, _, _ => fun heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encR_R1, cons_pow_head_one, default_head] at hh
      exact absurd hh (by decide)
  | (.R0, d) :: Ls, hv, _ => fun heq => by
      rcases validR_R0_head hv with ⟨b, rest2, rfl, hv'⟩
      rw [encR_R0] at heq
      have hne : encCounterHalf specR ((.R1, b) :: rest2) ≠ default :=
        encR_ne_default hv' (List.cons_ne_nil _ _)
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

private theorem encR_head_zero_of_R1_tail {a : ℕ} {rest : List (TokR × ℕ)}
    (hv : validR ((.R1, a) :: rest) = true) : (encCounterHalf specR rest).head = 0 := by
  rcases validR_R1_tail_cases hv with rfl | ⟨z, rest2, rfl, _⟩
  · exact default_head
  · rw [encR_R0]; exact cons_pow_head_zero z _

private theorem encR_inj : ∀ {L₁ L₂ : List (TokR × ℕ)},
    validR L₁ = true → validR L₂ = true →
    encCounterHalf specR L₁ = encCounterHalf specR L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv₂, heq => absurd heq.symm (encR_ne_default hv₂ (List.cons_ne_nil _ _))
  | _ :: _, [], hv₁, _, heq => absurd heq (encR_ne_default hv₁ (List.cons_ne_nil _ _))
  | (.R0, d₁) :: Ls₁, (.R1, d₂) :: Ls₂, _, _, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encR_R0, encR_R1, cons_pow_head_zero, cons_pow_head_one] at hh
      exact absurd hh (by decide)
  | (.R1, d₁) :: Ls₁, (.R0, d₂) :: Ls₂, _, _, heq => by
      have hh := congrArg Turing.ListBlank.head heq
      rw [encR_R1, encR_R0, cons_pow_head_one, cons_pow_head_zero] at hh
      exact absurd hh (by decide)
  | (.R0, d₁) :: Ls₁, (.R0, d₂) :: Ls₂, hv₁, hv₂, heq => by
      rcases validR_R0_head hv₁ with ⟨b₁, r₁, rfl, h1⟩
      rcases validR_R0_head hv₂ with ⟨b₂, r₂, rfl, h2⟩
      rw [encR_R0, encR_R0] at heq
      have hh1 : (encCounterHalf specR ((.R1, b₁) :: r₁)).head = 1 := by
        rw [encR_R1]; exact cons_pow_head_one b₁ _
      have hh2 : (encCounterHalf specR ((.R1, b₂) :: r₂)).head = 1 := by
        rw [encR_R1]; exact cons_pow_head_one b₂ _
      obtain ⟨hd, htl⟩ := zeros_drop_inj hh1 hh2 heq
      have hLs := encR_inj h1 h2 htl
      have : d₁ = d₂ := by omega
      rw [this, hLs]
  | (.R1, d₁) :: Ls₁, (.R1, d₂) :: Ls₂, hv₁, hv₂, heq => by
      rw [encR_R1, encR_R1] at heq
      obtain ⟨hd, htl⟩ := ones_drop_inj (encR_head_zero_of_R1_tail hv₁)
        (encR_head_zero_of_R1_tail hv₂) heq
      have hLs := encR_inj (validR_tail_R1 hv₁) (validR_tail_R1 hv₂) htl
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
  · obtain ⟨hL, hR⟩ := left_move_eq_parts heq
    rw [encL_inj hL, encR_inj hv₁ hv₂ hR]
  · obtain ⟨hL, hR⟩ := right_move_eq_parts heq
    rw [encL_inj hL, encR_inj hv₁ hv₂ hR]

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

private theorem no001_encL : ∀ (L : List (TokL × ℕ)) (pos : ℕ),
    ¬((encCounterHalf specL L).nth pos = 0 ∧
      (encCounterHalf specL L).nth (pos + 1) = 0 ∧
      (encCounterHalf specL L).nth (pos + 2) = 1)
  | [], pos => fun ⟨_, _, h2⟩ => by
      have : (default : zB).nth (pos + 2) = 0 := rfl
      rw [encL_nil, this] at h2
      cases h2
  | (.LO, d) :: Ls, pos => by
      rw [encL_LO]
      refine no001_pow_one (d + 1) ?_ pos
      intro p ⟨h0, h1, h2⟩
      cases p with
      | zero =>
          cases Ls with
          | nil =>
              rw [encL_nil] at h2
              have : ((0 : Fin 2) >> (default : zB)).nth 2 = 0 := by decide
              rw [this] at h2; cases h2
          | cons hd tl =>
              rcases hd with ⟨t, d2⟩
              cases t
              rw [encL_LO] at h1
              simp only [Nat.zero_add, Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons,
                Turing.ListBlank.nth_zero, cons_pow_head_one] at h1
              exact absurd h1 (by decide)
      | succ p' =>
          exact no001_encL Ls p'
            ⟨by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h0,
             by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h1,
             by simpa [Turing.ListBlank.nth_succ, Turing.ListBlank.tail_cons] using h2⟩

theorem left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specL s.L) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no001_encL s.L pos ⟨h0, h1, h2⟩


-- ============================================================================
-- Section 4: `multiStep`, `GLCFinalStepDir`, Elementary Steps & `sweep_C_triples`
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

-- Elementary single-step transitions for this machine (`1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`)
-- Mirror map from this machine: `A(0)↔B(1), B(1)↔C(2), C(2)↔E(4), D(3)↔D(3), E(4)↔A(0), F(5)↔F(5)`, `L ↔ R`.
private theorem step_A0_R (L R : zB) :
    step target_tm (L {{0}}> ((0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_A0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{0}} R) = some (((1 : Fin 2) >> L) {{1}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_A1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{0}} R) = some (((0 : Fin 2) >> L) {{2}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_A1_R (L R : zB) :
    step target_tm (L {{0}}> ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) {{2}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_B0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{1}} R) = some (L <{{2}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_B0_R (L R : zB) :
    step target_tm (L {{1}}> ((0 : Fin 2) >> R)) = some (L <{{2}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem dir_B0_R (L R : zB) :
    glcStepMoveDir target_tm (L {{1}}> ((0 : Fin 2) >> R)) = some Dir.left := by
  simp [glcStepMoveDir, target_tm, Turing.ListBlank.head_cons]
private theorem step_B1_R (L R : zB) :
    step target_tm (L {{1}}> ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{5}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem dir_B1_R (L R : zB) :
    glcStepMoveDir target_tm (L {{1}}> ((1 : Fin 2) >> R)) = some Dir.right := by
  simp [glcStepMoveDir, target_tm, Turing.ListBlank.head_cons]
private theorem step_C0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{2}} R) = some (((1 : Fin 2) >> L) {{4}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_C0_R (L R : zB) :
    step target_tm (L {{2}}> ((0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{4}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_C1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{2}} R) = some (L <{{3}} ((0 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_C1_R (L R : zB) :
    step target_tm (L {{2}}> ((1 : Fin 2) >> R)) = some (L <{{3}} ((0 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_D0_L (L R : zB) :
    step target_tm (((0 : Fin 2) >> L) <{{3}} R) = some (L <{{2}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem dir_D0_L (L R : zB) :
    glcStepMoveDir target_tm (((0 : Fin 2) >> L) <{{3}} R) = some Dir.left := by
  simp [glcStepMoveDir, target_tm, Turing.ListBlank.head_cons]
private theorem step_D0_R (L R : zB) :
    step target_tm (L {{3}}> ((0 : Fin 2) >> R)) = some (L <{{2}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem dir_D0_R (L R : zB) :
    glcStepMoveDir target_tm (L {{3}}> ((0 : Fin 2) >> R)) = some Dir.left := by
  simp [glcStepMoveDir, target_tm, Turing.ListBlank.head_cons]
private theorem step_D1_L (L R : zB) :
    step target_tm (((1 : Fin 2) >> L) <{{3}} R) = some (L <{{0}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_D1_R (L R : zB) :
    step target_tm (L {{3}}> ((1 : Fin 2) >> R)) = some (L <{{0}} ((1 : Fin 2) >> R)) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_E0_R_halt (L R : zB) :
    (step target_tm (L {{4}}> ((0 : Fin 2) >> R))).isNone = true := by
  simp [step, target_tm, Turing.ListBlank.head_cons]
private theorem step_E1_R (L R : zB) :
    step target_tm (L {{4}}> ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{3}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_F0_R (L R : zB) :
    step target_tm (L {{5}}> ((0 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) {{1}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
private theorem step_F1_R (L R : zB) :
    step target_tm (L {{5}}> ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) {{0}}> R) := by
  simp [step, target_tm, Turing.Tape.move, Tape.write, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]

/-- The single inductive loop of Holdout this machine: `mCL` sweeps `q` triples of `1`s (`3*q` ones)
    in `5*q` raw TM steps, pushing `[1, 0, 0]^q` onto `R`.
    (Parameter order `(R L : zB)` mirrors this machine's `(L R : zB)`: passive side first!) -/
theorem sweep_C_triples : ∀ (q : ℕ) (R L : zB),
    multiStep target_tm ((([(1 : Fin 2), 1, 1] ^ q) +> L) <{{2}} R) (5 * q) =
      some (L <{{2}} (([(1 : Fin 2), 0, 0] ^ q) +> R))
  | 0, _, _ => rfl
  | q + 1, R, L => by
      rw [list_pow_succ_left, append_assoc_lb]
      have h5 : multiStep target_tm
          (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (([(1 : Fin 2), 1, 1] ^ q) +> L)) <{{2}} R) 5 =
          some ((([(1 : Fin 2), 1, 1] ^ q) +> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) :=
        ms_succ (step_C1_L _ R)
          (ms_succ (step_D1_L _ _)
            (ms_succ (step_A1_L _ _)
              (ms_succ (step_C1_R _ _)
                (ms_succ (step_D0_L _ _) (ms_zero _)))))
      have ih := sweep_C_triples q ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R) L
      have hR : ([(1 : Fin 2), 0, 0] ^ q) +> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R) =
          ([(1 : Fin 2), 0, 0] ^ (q + 1)) +> R := by
        rw [pow_add_list ([(1 : Fin 2), 0, 0]) q 1, append_assoc_lb]; rfl
      rw [hR] at ih
      have h5q : 5 + 5 * q = 5 * (q + 1) := by omega
      rw [← h5q]
      exact ms_trans h5 ih

-- Bounded raw-TM execution lemmas (exact mirror of this machine; parameter order: passive `R`, active `L`!)
private theorem ms_mCL_10 (R L : zB) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 2 =
      some (L <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
  ms_succ (step_C1_L _ R) (ms_succ (step_D0_L _ _) (ms_zero _))

private theorem ms_mCL_110 (R L : zB) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 4 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 4 Dir.right := by
  have hpre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 3 =
      some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_succ (step_C1_L _ R) (ms_succ (step_D1_L _ _) (ms_succ (step_A0_L _ _) (ms_zero _)))
  exact ⟨ms_trans hpre (ms_succ (step_B1_R _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_B1_R _ _)⟩

private theorem ms_mCL_1110 (R L : zB) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 8 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have h5 := sweep_C_triples 1 R ((0 : Fin 2) >> L)
  have h3 : multiStep target_tm
      (((0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_succ (step_C0_L _ _) (ms_succ (step_E1_R _ _) (ms_succ (step_D0_R _ _) (ms_zero _)))
  exact ms_trans (by simpa [list_pow_one_lb, ListBlank.append] using h5) h3

private theorem ms_mCL_nil_10 (R : zB) :
    multiStep target_tm (default <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}} ((1 : Fin 2) >> R)) := by
  have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
  conv_lhs => rw [h0]
  exact ms_succ (step_C0_L _ _) (ms_succ (step_E1_R _ _) (ms_succ (step_D0_R _ _) (ms_zero _)))

private theorem ms_mCL_nil_10_to_mFR (R : zB) :
    multiStep target_tm (default <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) 7 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default) {{5}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (default <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) 7 Dir.right := by
  have h3 := ms_mCL_nil_10 R
  have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
  rw [show ((1 : Fin 2) >> (1 : Fin 2) >> (default : zB)) =
    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : zB)) from by rw [← h0]] at h3
  have hstep3 : multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default) <{{2}} ((1 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> default) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) :=
    ms_succ (step_C1_L _ _) (ms_succ (step_D1_L _ _) (ms_succ (step_A0_L _ _) (ms_zero _)))
  have hpre : multiStep target_tm (default <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) 6 =
      some (((1 : Fin 2) >> default) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) :=
    ms_trans h3 hstep3
  refine ⟨?_, final_dir_of_trans hpre (dir_B1_R _ _)⟩
  have hfin := ms_trans hpre (ms_succ (step_B1_R _ _) (ms_zero _))
  simpa [zero_cons_default] using hfin

private theorem ms_mCL_nil_11 (R : zB) :
    multiStep target_tm (default <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) 6 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> default) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
  conv_lhs => rw [h0]
  have h6 : multiStep target_tm (((0 : Fin 2) >> default) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) 6 =
      some (((1 : Fin 2) >> default) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_succ (step_C0_L _ _)
      (ms_succ (step_E1_R _ _)
        (ms_succ (step_D1_R _ _)
          (ms_succ (step_A1_L _ _)
            (ms_succ (step_C1_R _ _)
              (ms_succ (step_D0_L _ _) (ms_zero _))))))
  simpa [zero_cons_default] using h6

private theorem ms_mCL_nil_11_8 (R : zB) :
    multiStep target_tm (default <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) 8 =
      some (default <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) :=
  ms_trans (ms_mCL_nil_11 R) (ms_mCL_10 _ _)

private theorem ms_mFR_000 (R L : zB) :
    multiStep target_tm (L {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (L {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 5 Dir.left := by
  have hpre : multiStep target_tm (L {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 4 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) :=
    ms_succ (step_F0_R _ _)
      (ms_succ (step_B0_R _ _)
        (ms_succ (step_C0_L _ _)
          (ms_succ (step_E1_R _ _) (ms_zero _))))
  exact ⟨ms_trans hpre (ms_succ (step_D0_R _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_D0_R _ _)⟩

private theorem ms_mFR_001 (R L : zB) :
    multiStep target_tm (L {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 8 =
      some (((1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (L {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 8 Dir.left := by
  have hpre : multiStep target_tm (L {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 7 =
      some (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{3}} ((0 : Fin 2) >> R)) :=
    ms_succ (step_F0_R _ _)
      (ms_succ (step_B0_R _ _)
        (ms_succ (step_C0_L _ _)
          (ms_succ (step_E1_R _ _)
            (ms_succ (step_D1_R _ _)
              (ms_succ (step_A1_L _ _)
                (ms_succ (step_C1_R _ _) (ms_zero _)))))))
  exact ⟨ms_trans hpre (ms_succ (step_D0_L _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_D0_L _ _)⟩

private theorem ms_mFR_01 (R L : zB) :
    multiStep target_tm (L {{5}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) 2 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{5}}> R) :=
  ms_succ (step_F0_R _ _) (ms_succ (step_B1_R _ _) (ms_zero _))

private theorem ms_mFR_100 (R L : zB) :
    multiStep target_tm (L {{5}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (L {{5}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 3 Dir.left := by
  have hpre : multiStep target_tm (L {{5}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 2 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) :=
    ms_succ (step_F1_R _ _) (ms_succ (step_A0_R _ _) (ms_zero _))
  exact ⟨ms_trans hpre (ms_succ (step_B0_R _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_B0_R _ _)⟩

private theorem ms_mFR_101 (R L : zB) :
    multiStep target_tm (L {{5}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{5}}> R) :=
  ms_succ (step_F1_R _ _) (ms_succ (step_A0_R _ _) (ms_succ (step_B1_R _ _) (ms_zero _)))

private theorem ms_mFR_1100_halt (R L : zB) :
    multiStep target_tm (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 3 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{4}}> ((0 : Fin 2) >> R)) :=
  ms_succ (step_F1_R _ _) (ms_succ (step_A1_R _ _) (ms_succ (step_C0_R _ _) (ms_zero _)))

private theorem ms_mFR_111 (R L : zB) :
    multiStep target_tm (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 7 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 7 Dir.left := by
  have hpre : multiStep target_tm (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 6 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> R)) :=
    ms_succ (step_F1_R _ _)
      (ms_succ (step_A1_R _ _)
        (ms_succ (step_C1_R _ _)
          (ms_succ (step_D0_L _ _)
            (ms_succ (step_C0_L _ _)
              (ms_succ (step_E1_R _ _) (ms_zero _))))))
  exact ⟨ms_trans hpre (ms_succ (step_D0_R _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_D0_R _ _)⟩

private theorem ms_mFR_11010 (R L : zB) :
    multiStep target_tm
      (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 9 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{5}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) := by
  have h5 : multiStep target_tm
      (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) :=
    ms_succ (step_F1_R _ _)
      (ms_succ (step_A1_R _ _)
        (ms_succ (step_C0_R _ _)
          (ms_succ (step_E1_R _ _)
            (ms_succ (step_D0_R _ _) (ms_zero _)))))
  exact ms_trans h5 (ms_mCL_110 ((1 : Fin 2) >> R) ((0 : Fin 2) >> L)).1

private theorem ms_mFR_11011 (R L : zB) :
    multiStep target_tm
      (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 13 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) ∧
    GLCFinalStepDir target_tm
      (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 13 Dir.left := by
  have h8 : multiStep target_tm
      (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 8 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_succ (step_F1_R _ _)
      (ms_succ (step_A1_R _ _)
        (ms_succ (step_C0_R _ _)
          (ms_succ (step_E1_R _ _)
            (ms_succ (step_D1_R _ _)
              (ms_succ (step_A1_L _ _)
                (ms_succ (step_C1_R _ _)
                  (ms_succ (step_D0_L _ _) (ms_zero _))))))))
  have h10 : multiStep target_tm
      (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 10 =
      some (((0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_trans h8 (ms_mCL_10 _ _)
  have hpre : multiStep target_tm
      (L {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 12 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    ms_trans h10 (ms_succ (step_C0_L _ _) (ms_succ (step_E1_R _ _) (ms_zero _)))
  exact ⟨ms_trans hpre (ms_succ (step_D0_R _ _) (ms_zero _)),
    final_dir_of_trans hpre (dir_D0_R _ _)⟩

private theorem ms_mCL_nil_100000 (R : zB) :
    multiStep target_tm
      (default <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 27 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> default) <{{2}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by
  have h7 := (ms_mCL_nil_10_to_mFR ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)).1
  have h9 := ms_trans h7 (ms_mFR_01 _ _)
  have h14 := ms_trans h9 (ms_mFR_000 ((0 : Fin 2) >> R) _).1
  have h22 := ms_trans h14 (ms_mCL_1110 _ _)
  have h27 : multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default) <{{2}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 5 =
      some (((1 : Fin 2) >> (0 : Fin 2) >> default) <{{2}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    have hsw := sweep_C_triples 1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)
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

private theorem hu_bumpL (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ wr, wr ≤ k + 2 ∧ CounterHalfUpdate specL L (bumpL k L) 0 wr false := by
  cases L with
  | nil =>
      refine ⟨k + 2, le_rfl, Or.inl ⟨[], [(.LO, k)], [], rfl, rfl, rfl, ?_, rfl⟩⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, d⟩; cases t
      refine ⟨k + 1, by omega, Or.inr ⟨[], [], .LO, d, d + k + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
      · simp only [stackRecordBitLen, recLenL_eq] <;> (dsimp [specL]; omega)
      · simp only [stackRecordBitLen, recLenL_eq] <;> (dsimp [specL]; omega)
      · simp <;> omega

private theorem hu_bumpL_pop (d k : ℕ) (restL : List (TokL × ℕ)) :
    ∃ wr, wr ≤ k + 2 ∧ CounterHalfUpdate specL ((.LO, d) :: restL) (bumpL k restL) (d + 2) wr false := by
  cases restL with
  | nil =>
      refine ⟨k + 2, le_rfl, Or.inl ⟨[(.LO, d)], [(.LO, k)], [], rfl, rfl, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen]
      · simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, e⟩; cases t
      refine ⟨k + 1, by omega, Or.inr ⟨[(.LO, d)], [], .LO, e, e + k + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
      · simp only [stackRecordBitLen, recLenL_eq] <;> (dsimp [specL]; omega)
      · simp only [stackRecordBitLen, recLenL_eq] <;> (dsimp [specL]; omega)
      · simp <;> omega

private theorem hu_drop_pushR1 (n : ℕ) (u rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR (u ++ rest) (pushR1 n rest) (stackRecordBitLen specR u) (n + 1) false := by
  cases rest with
  | nil =>
      refine Or.inl ⟨u, [(.R1, n)], [], by simp, rfl, rfl, ?_, rfl⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R0 =>
          refine Or.inl ⟨u, [(.R1, n)], (.R0, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩
          simp [stackRecordBitLen]
      | R1 =>
          refine Or.inr ⟨u, [], .R1, a, a + n + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [stackRecordBitLen] <;> (dsimp [specR]; omega)
          · simp [stackRecordBitLen] <;> (dsimp [specR]; omega)
          · simp; try omega

private theorem hu_drop_pushR10 (u rest : List (TokR × ℕ)) :
    ∃ wr, wr ≤ 2 ∧
      CounterHalfUpdate specR (u ++ rest) (pushR1 0 (pushR0 0 rest)) (stackRecordBitLen specR u) wr false := by
  cases rest with
  | nil =>
      refine ⟨1, by omega, Or.inl ⟨u, [(.R1, 0)], [], by simp, rfl, rfl, ?_, rfl⟩⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R1 =>
          refine ⟨2, le_rfl, Or.inl ⟨u, [(.R1, 0), (.R0, 0)], (.R1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
          simp [stackRecordBitLen]
      | R0 =>
          refine ⟨2, le_rfl, Or.inr ⟨u, [(.R1, 0)], .R0, a, a + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
          · simp [stackRecordBitLen]
          · simp [stackRecordBitLen] <;> dsimp [specR]
          · simp; try omega

private theorem hu_drop_pushR110 (u rest : List (TokR × ℕ)) :
    ∃ wr, wr ≤ 3 ∧
      CounterHalfUpdate specR (u ++ rest) (pushR1 1 (pushR0 0 rest)) (stackRecordBitLen specR u) wr false := by
  cases rest with
  | nil =>
      refine ⟨2, by omega, Or.inl ⟨u, [(.R1, 1)], [], by simp, rfl, rfl, ?_, rfl⟩⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R1 =>
          refine ⟨3, le_rfl, Or.inl ⟨u, [(.R1, 1), (.R0, 0)], (.R1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
          simp [stackRecordBitLen]
      | R0 =>
          refine ⟨3, le_rfl, Or.inr ⟨u, [(.R1, 1)], .R0, a, a + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
          · simp [stackRecordBitLen]
          · simp [stackRecordBitLen] <;> dsimp [specR]
          · simp; try omega

private theorem hu_drop_pushR01 (u rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR (u ++ rest) (pushR0 0 (pushR1 0 rest)) (stackRecordBitLen specR u) 2 false := by
  cases rest with
  | nil =>
      refine Or.inl ⟨u, [(.R0, 0), (.R1, 0)], [], by simp, rfl, rfl, ?_, rfl⟩
      simp [stackRecordBitLen]
  | cons hd tl =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R0 =>
          refine Or.inl ⟨u, [(.R0, 0), (.R1, 0)], (.R0, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩
          simp [stackRecordBitLen]
      | R1 =>
          refine Or.inr ⟨u, [(.R0, 0)], .R1, a, a + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [stackRecordBitLen]
          · simp [stackRecordBitLen] <;> dsimp [specR]
          · simp; try omega

-- Explicit `rep100` normal form for `pushR100s`
private def rep100 : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.R1, 0) :: (.R0, 1) :: rep100 k

@[simp] private lemma stackLen_rep100 (k : ℕ) :
    stackRecordBitLen specR (rep100 k) = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep100, stackRecordBitLen, ih]; omega

private theorem rep100_head_R1 (k : ℕ) (xs : List (TokR × ℕ)) :
    pushR1 0 (pushR0 1 (rep100 k ++ (.R1, 0) :: xs)) =
      rep100 (k + 1) ++ (.R1, 0) :: xs := by
  cases k <;> rfl

private theorem pushR100s_eq_nil : ∀ k : ℕ,
    pushR100s (k + 1) [] = rep100 k ++ [(.R1, 0)]
  | 0 => rfl
  | k + 1 => by
      change pushR1 0 (pushR0 1 (pushR100s (k + 1) [])) = _
      rw [pushR100s_eq_nil k]
      exact rep100_head_R1 k []

private theorem pushR100s_eq_R1 (k a : ℕ) (rest : List (TokR × ℕ)) :
    pushR100s k ((.R1, a) :: rest) = rep100 k ++ (.R1, a) :: rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [pushR100s, ih]
      cases k <;> rfl

private theorem pushR100s_eq_R0 (k z : ℕ) (rest : List (TokR × ℕ)) :
    pushR100s (k + 1) ((.R0, z) :: rest) =
      (rep100 k ++ [(.R1, 0)]) ++ (.R0, z + 2) :: rest := by
  induction k with
  | zero => simp [pushR100s, pushR0, pushR1, rep100]
  | succ k ih =>
      change pushR1 0 (pushR0 1 (pushR100s (k + 1) ((.R0, z) :: rest))) = _
      rw [ih, List.append_assoc, List.singleton_append]
      simpa [List.append_assoc, List.singleton_append] using rep100_head_R1 k ((.R0, z + 2) :: rest)

private theorem hu_pushR100s_0 (q : ℕ) (R : List (TokR × ℕ)) :
    ∃ wr, wr ≤ 3 * q + 1 ∧ CounterHalfUpdate specR R (pushR0 0 (pushR100s q R)) 0 wr false := by
  cases q with
  | zero =>
      cases R with
      | nil => exact ⟨0, by omega, hu_id specR []⟩
      | cons hd tl =>
          rcases hd with ⟨t, a⟩
          cases t with
          | R1 =>
              refine ⟨1, le_rfl, Or.inl ⟨[], [(.R0, 0)], (.R1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
              simp [stackRecordBitLen]
          | R0 =>
              refine ⟨1, le_rfl, Or.inr ⟨[], [], .R0, a, a + 1, tl, rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
              · simp [stackRecordBitLen]
              · simp [stackRecordBitLen] <;> dsimp [specR]
              · simp; try omega
  | succ k =>
      cases R with
      | nil =>
          rw [pushR100s_eq_nil]
          have hp : pushR0 0 (rep100 k ++ [(.R1, 0)]) = (.R0, 0) :: (rep100 k ++ [(.R1, 0)]) := by
            cases k <;> rfl
          rw [hp]
          refine ⟨3 * k + 2, by omega, Or.inl ⟨[], (.R0, 0) :: (rep100 k ++ [(.R1, 0)]), [], rfl, by simp, rfl, ?_, rfl⟩⟩
          simp [stackRecordBitLen]; omega
      | cons hd tl =>
          rcases hd with ⟨t, a⟩
          cases t with
          | R1 =>
              rw [pushR100s_eq_R1]
              have hp : pushR0 0 (rep100 (k + 1) ++ (.R1, a) :: tl) =
                  ((.R0, 0) :: rep100 (k + 1)) ++ (.R1, a) :: tl := rfl
              rw [hp]
              refine ⟨3 * (k + 1) + 1, by omega, Or.inl ⟨[], (.R0, 0) :: rep100 (k + 1), (.R1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
              simp [stackRecordBitLen]; omega
          | R0 =>
              rw [pushR100s_eq_R0]
              have hp : pushR0 0 ((rep100 k ++ [(.R1, 0)]) ++ (.R0, a + 2) :: tl) =
                  ((.R0, 0) :: (rep100 k ++ [(.R1, 0)])) ++ (.R0, a + 2) :: tl := by
                cases k <;> rfl
              rw [hp]
              refine ⟨3 * (k + 1) + 1, by omega, Or.inr ⟨[], (.R0, 0) :: (rep100 k ++ [(.R1, 0)]), .R0, a, a + 2, tl,
                rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
              · simp [stackRecordBitLen]
              · simp [stackRecordBitLen] <;> (dsimp [specR]; omega)
              · simp; try omega

private theorem hu_pushR100s_10 (q : ℕ) (R : List (TokR × ℕ)) :
    ∃ wr, wr ≤ 3 * q + 2 ∧
      CounterHalfUpdate specR R (pushR1 0 (pushR0 0 (pushR100s q R))) 0 wr false := by
  cases q with
  | zero => simpa [pushR100s] using hu_drop_pushR10 [] R
  | succ k =>
      cases R with
      | nil =>
          rw [pushR100s_eq_nil]
          have hp : pushR1 0 (pushR0 0 (rep100 k ++ [(.R1, 0)])) =
              (.R1, 0) :: (.R0, 0) :: (rep100 k ++ [(.R1, 0)]) := by cases k <;> rfl
          rw [hp]
          refine ⟨3 * k + 3, by omega, Or.inl ⟨[], (.R1, 0) :: (.R0, 0) :: (rep100 k ++ [(.R1, 0)]), [], rfl, by simp, rfl, ?_, rfl⟩⟩
          simp [stackRecordBitLen]; omega
      | cons hd tl =>
          rcases hd with ⟨t, a⟩
          cases t with
          | R1 =>
              rw [pushR100s_eq_R1]
              have hp : pushR1 0 (pushR0 0 (rep100 (k + 1) ++ (.R1, a) :: tl)) =
                  ((.R1, 0) :: (.R0, 0) :: rep100 (k + 1)) ++ (.R1, a) :: tl := rfl
              rw [hp]
              refine ⟨3 * (k + 1) + 2, by omega,
                Or.inl ⟨[], (.R1, 0) :: (.R0, 0) :: rep100 (k + 1), (.R1, a) :: tl, rfl, rfl, rfl, ?_, rfl⟩⟩
              simp [stackRecordBitLen]; omega
          | R0 =>
              rw [pushR100s_eq_R0]
              have hp : pushR1 0 (pushR0 0 ((rep100 k ++ [(.R1, 0)]) ++ (.R0, a + 2) :: tl)) =
                  ((.R1, 0) :: (.R0, 0) :: (rep100 k ++ [(.R1, 0)])) ++ (.R0, a + 2) :: tl := by
                cases k <;> rfl
              rw [hp]
              refine ⟨3 * (k + 1) + 2, by omega,
                Or.inr ⟨[], (.R1, 0) :: (.R0, 0) :: (rep100 k ++ [(.R1, 0)]), .R0, a, a + 2, tl,
                  rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
              · simp [stackRecordBitLen]
              · simp [stackRecordBitLen] <;> (dsimp [specR]; omega)
              · simp; try omega

-- Convenience wrappers for `CounterUnifiedJBLU` (`modePfxL = modePfxR = []` => all `glcEffCushionLen = 0`!)

-- Convenience wrappers for `CounterUnifiedJBLU` (`modePfxL = modePfxR = []` => all `glcEffCushionLen = 0`!)
-- Parameter order takes passive `hR` FIRST and active `hL` SECOND (mirroring this machine!).
private theorem jblu_nopeel_mCL_mCL {R R' : List (TokR × ℕ)} {L L' : List (TokL × ℕ)}
    {k rdR wrR rdL wrL : ℕ}
    (hk : 1 ≤ k)
    (hR : CounterHalfUpdate specR R R' rdR wrR false)
    (hL : CounterHalfUpdate specL L L' rdL wrL false)
    (hrd : rdR + rdL ≤ k + 16) (hwr : wrR + wrL ≤ k + 16)
    (hleR : stackRecordBitLen specR R ≤ stackRecordBitLen specR R') :
    CounterUnifiedJBLU specL specR false false 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, by omega, by omega, by simp, ?_, by simp, by simp⟩
  intro _
  exact ⟨Or.inr (by omega), rfl⟩

private theorem jblu_peelR_grow_mCL {R R' : List (TokR × ℕ)} {L L' : List (TokL × ℕ)}
    {k rdR wrR rdL wrL : ℕ} {pR : Bool}
    (hk : 1 ≤ k)
    (hR : CounterHalfUpdate specR R R' rdR wrR pR)
    (hL : CounterHalfUpdate specL L L' rdL wrL false)
    (hrd : rdR + rdL ≤ k + 16) (hwr : wrR + wrL ≤ k + 16)
    (hgrowR : stackRecordBitLen specR R < stackRecordBitLen specR R') :
    CounterUnifiedJBLU specL specR false false 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, false, pR, hL, hR, by omega, by omega, by simp, ?_, by simp, ?_⟩
  · intro _; exact ⟨Or.inr (by omega), rfl⟩
  · intro _; exact Or.inl (by omega)

private theorem jblu_nopeel_mFR_mFR {R R' : List (TokR × ℕ)} {L L' : List (TokL × ℕ)}
    {k rdR wrR rdL wrL : ℕ}
    (hk : 1 ≤ k)
    (hR : CounterHalfUpdate specR R R' rdR wrR false)
    (hL : CounterHalfUpdate specL L L' rdL wrL false)
    (hrd : rdR + rdL ≤ k + 16) (hwr : wrR + wrL ≤ k + 16)
    (hleL : stackRecordBitLen specL L ≤ stackRecordBitLen specL L') :
    CounterUnifiedJBLU specL specR true true 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, by omega, by omega, by simp, ?_, by simp, by simp⟩
  intro _
  exact ⟨Or.inr (by omega), rfl⟩

private theorem jblu_nopeel_flip {b1 b2 : Bool} (hne : b1 ≠ b2)
    {R R' : List (TokR × ℕ)} {L L' : List (TokL × ℕ)}
    {k rdR wrR rdL wrL : ℕ}
    (hk : 1 ≤ k)
    (hR : CounterHalfUpdate specR R R' rdR wrR false)
    (hL : CounterHalfUpdate specL L L' rdL wrL false)
    (hrd : rdR + rdL ≤ k + 16) (hwr : wrR + wrL ≤ k + 16) :
    CounterUnifiedJBLU specL specR b1 b2 0 0 0 0 L L' R R' k :=
  ⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, by omega, by omega, by simp,
    fun heq => absurd heq hne, by simp, by simp⟩

private theorem jblu_peelR_bounce {R R' : List (TokR × ℕ)} {L L' : List (TokL × ℕ)}
    {k rdR wrR rdL wrL : ℕ} {pR : Bool}
    (hk : 1 ≤ k)
    (hR : CounterHalfUpdate specR R R' rdR wrR pR)
    (hL : CounterHalfUpdate specL L L' rdL wrL false)
    (hrd : rdR + rdL ≤ k + 16) (hwr : wrR + wrL ≤ k + 16)
    (htot : stackRecordBitLen specR R + stackRecordBitLen specL L ≤
      stackRecordBitLen specR R' + stackRecordBitLen specL L') :
    CounterUnifiedJBLU specL specR true false 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, false, pR, hL, hR, by omega, by omega, by simp,
    by simp, by simp, fun _ => Or.inr ⟨rfl, rfl, by omega⟩⟩

-- ============================================================================
-- Section 6: Inductive Step Soundness (`guarded_list_counter_step_sound`) &
--            Bounded Halt Fidelity (`guarded_list_counter_halt_sound`)
-- ============================================================================

private theorem step_mCL_LO (R : List (TokR × ℕ)) (d : ℕ) (restL : List (TokL × ℕ))
    (hv : validR R = true) :
    let q := d / 3
    let R_mid := pushR100s q R
    let s' := match d % 3 with
      | 0 => ⟨.mCL, restL, pushR1 0 (pushR0 0 R_mid)⟩
      | 1 => ⟨.mFR, bumpL 1 restL, pushR0 0 R_mid⟩
      | _ => ⟨.mCL, bumpL 1 restL, pushR1 0 (pushR0 0 R_mid)⟩
    validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mCL, (.LO, d) :: restL, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mCL, (.LO, d) :: restL, R⟩) k_step =
        some (evalListCounterCfg s') := by
  have hv_mid : validR (pushR100s (d / 3) R) = true := validR_pushR100s (d / 3) hv
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  have hq_def : d = 3 * (d / 3) + d % 3 := (Nat.div_add_mod d 3).symm
  have hR_ge : stackRecordBitLen specR R ≤ stackRecordBitLen specR (pushR100s (d / 3) R) :=
    stackLen_pushR100s_ge (d / 3) R
  rcases hmod with hr0 | hr1 | hr2
  · -- r = 0: k = 5*q + 2 -> mCL
    have hd : d + 1 = 3 * (d / 3) + 1 := by omega
    simp only [hr0, validState]
    refine ⟨validR_pushR1 0 (validR_pushR0 0 hv_mid), 5 * (d / 3) + 2,
      ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
    · obtain ⟨wrR, hwrR, huR⟩ := hu_pushR100s_10 (d / 3) R
      have huL : CounterHalfUpdate specL ((.LO, d) :: restL) restL (d + 2) 0 false := by
        simpa [stackRecordBitLen] using hu_caseA specL [(.LO, d)] [] restL
      have hge1 : stackRecordBitLen specR R ≤
          stackRecordBitLen specR (pushR1 0 (pushR0 0 (pushR100s (d / 3) R))) := by
        rw [stackLen_pushR1]
        have h0 := stackLen_pushR0_ge 0 (pushR100s (d / 3) R)
        omega
      exact jblu_nopeel_mCL_mCL (by omega) huR huL (by omega) (by omega) hge1
    · simp only [evalListCounterCfg, encL_LO, hd, pow_add_list, ones_3q_eq, append_assoc_lb]
      have hsw := sweep_C_triples (d / 3) (encCounterHalf specR R)
        ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL restL)
      have hfin := ms_trans hsw (ms_mCL_10 _ _)
      simpa [encR_pushR1, encR_pushR0, encR_pushR100s, list_pow_one_lb, ListBlank.append] using hfin
  · -- r = 1: k = 5*q + 4 -> mFR (flip Dir.right!)
    have hd : d + 1 = 3 * (d / 3) + 2 := by omega
    simp only [hr1, validState]
    have hsw := sweep_C_triples (d / 3) (encCounterHalf specR R)
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL restL)
    have htail := ms_mCL_110 (([(1 : Fin 2), 0, 0] ^ (d / 3)) +> encCounterHalf specR R)
      (encCounterHalf specL restL)
    have hdir : GLCFinalStepDir target_tm (evalListCounterCfg ⟨.mCL, (.LO, d) :: restL, R⟩)
        (5 * (d / 3) + 4) Dir.right := by
      rcases htail.2 with ⟨c_prev, hpre, hdm⟩
      refine ⟨c_prev, ?_, hdm⟩
      simp only [evalListCounterCfg, encL_LO, hd, pow_add_list, ones_3q_eq, append_assoc_lb]
      have hk : 5 * (d / 3) + 4 - 1 = 5 * (d / 3) + 3 := by omega
      rw [hk]
      exact ms_trans (by simpa [ListBlank.append] using hsw) hpre
    refine ⟨validR_pushR0 0 hv_mid, 5 * (d / 3) + 4,
      ⟨?_, by simp [modeIsRight], fun _ _ => hdir⟩, ?_⟩
    · obtain ⟨wrR, hwrR, huR⟩ := hu_pushR100s_0 (d / 3) R
      obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL_pop d 1 restL
      exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega) huR huL (by omega) (by omega)
    · simp only [evalListCounterCfg, encL_LO, hd, pow_add_list, ones_3q_eq, append_assoc_lb]
      have hfin := ms_trans (by simpa [ListBlank.append] using hsw) htail.1
      simpa [encR_pushR0, encR_pushR100s, encL_bumpL, ListBlank.append] using hfin
  · -- r = 2: k = 5*q + 8 -> mCL
    have hd : d + 1 = 3 * (d / 3) + 3 := by omega
    simp only [hr2, validState]
    refine ⟨validR_pushR1 0 (validR_pushR0 0 hv_mid), 5 * (d / 3) + 8,
      ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
    · obtain ⟨wrR, hwrR, huR⟩ := hu_pushR100s_10 (d / 3) R
      obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL_pop d 1 restL
      have hge1 : stackRecordBitLen specR R ≤
          stackRecordBitLen specR (pushR1 0 (pushR0 0 (pushR100s (d / 3) R))) := by
        rw [stackLen_pushR1]
        have h0 := stackLen_pushR0_ge 0 (pushR100s (d / 3) R)
        omega
      exact jblu_nopeel_mCL_mCL (by omega) huR huL (by omega) (by omega) hge1
    · simp only [evalListCounterCfg, encL_LO, hd, pow_add_list, ones_3q_eq, append_assoc_lb]
      have hsw := sweep_C_triples (d / 3) (encCounterHalf specR R)
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL restL)
      have hfin := ms_trans (by simpa [ListBlank.append] using hsw) (ms_mCL_1110 _ _)
      simpa [encR_pushR1, encR_pushR0, encR_pushR100s, encL_bumpL, ListBlank.append] using hfin

private theorem step_mCL_nil (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR)
    (hv : validR R = true) (hstep : stepMacro ⟨.mCL, [], R⟩ = some s') :
    validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mCL, [], R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mCL, [], R⟩) k_step =
        some (evalListCounterCfg s') := by
  cases R with
  | nil => simp [stepMacro] at hstep
  | cons hd rest =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R0 => simp [stepMacro] at hstep
      | R1 =>
          rcases a with _ | _ | a'
          · -- a = 0
            rcases validR_R1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
            · -- R = [(.R1, 0)] -> mCL [(.R1, 0)] [(.LO, 1)], k = 3
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              refine ⟨rfl, 3, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
              · exact jblu_nopeel_mCL_mCL (by omega) (hu_id specR _)
                  (by simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 1)] [])
                  (by omega) (by omega) le_rfl
              · have h := ms_mCL_nil_10 default
                simpa [evalListCounterCfg, encR_R1, encL_LO, encR_nil, encL_nil,
                  zero_cons_default, ListBlank.append] using h
            · -- R = (.R1, 0) :: (.R0, z) :: rest2
              have hv2 : validR rest2 = true := validR_tail_R0 hv0
              rcases z with _ | _ | _ | _ | z'
              · -- z = 0: k = 7 -> mFR (pushR0 0 (pushR1 0 rest2)) [(.LO, 1)]
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hexec := ms_mCL_nil_10_to_mFR (encCounterHalf specR rest2)
                refine ⟨validR_pushR0 0 (validR_pushR1 0 hv2), 7,
                  ⟨?_, by simp [modeIsRight], fun _ _ => by simpa [evalListCounterCfg, encR_R1, encR_R0, encL_nil, ListBlank.append] using hexec.2⟩, ?_⟩
                · have huR := hu_drop_pushR01 [(.R1, 0), (.R0, 0)] rest2
                  have huL : CounterHalfUpdate specL [] [(.LO, 1)] 0 3 false := by
                    simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 1)] []
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huR) huL (by omega) (by omega)
                · simpa [evalListCounterCfg, encR_R1, encR_R0, encR_pushR0, encR_pushR1,
                    encL_LO, encL_nil, ListBlank.append] using hexec.1
              · -- z = 1: k = 7 -> mFR
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hexec := ms_mCL_nil_10_to_mFR ((0 : Fin 2) >> encCounterHalf specR rest2)
                have hv_res : validR ((.R0, 0) :: (.R1, 0) :: (.R0, 0) :: rest2) = true := by
                  simpa [validR] using validR_R0_change (a' := 0) hv0
                refine ⟨hv_res, 7,
                  ⟨?_, by simp [modeIsRight], fun _ _ => by simpa [evalListCounterCfg, encR_R1, encR_R0, encL_nil, ListBlank.append] using hexec.2⟩, ?_⟩
                · have huR := hu_caseA specR [(.R1, 0), (.R0, 1)] [(.R0, 0), (.R1, 0), (.R0, 0)] rest2
                  have huL : CounterHalfUpdate specL [] [(.LO, 1)] 0 3 false := by
                    simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 1)] []
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huR) huL (by omega) (by omega)
                · simpa [evalListCounterCfg, encR_R1, encR_R0, encL_LO, encL_nil, ListBlank.append] using hexec.1
              · -- z = 2: k = 7 -> mFR
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hexec := ms_mCL_nil_10_to_mFR ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest2)
                have hv_res : validR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: rest2) = true := by
                  simpa [validR] using validR_R0_change (a' := 1) hv0
                refine ⟨hv_res, 7,
                  ⟨?_, by simp [modeIsRight], fun _ _ => by simpa [evalListCounterCfg, encR_R1, encR_R0, encL_nil, ListBlank.append] using hexec.2⟩, ?_⟩
                · have huR := hu_caseA specR [(.R1, 0), (.R0, 2)] [(.R0, 0), (.R1, 0), (.R0, 1)] rest2
                  have huL : CounterHalfUpdate specL [] [(.LO, 1)] 0 3 false := by
                    simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 1)] []
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huR) huL (by omega) (by omega)
                · simpa [evalListCounterCfg, encR_R1, encR_R0, encL_LO, encL_nil, ListBlank.append] using hexec.1
              · -- z = 3: k = 7 -> mFR
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hexec := ms_mCL_nil_10_to_mFR
                  ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest2)
                have hv_res : validR ((.R0, 0) :: (.R1, 0) :: (.R0, 2) :: rest2) = true := by
                  simpa [validR] using validR_R0_change (a' := 2) hv0
                refine ⟨hv_res, 7,
                  ⟨?_, by simp [modeIsRight], fun _ _ => by simpa [evalListCounterCfg, encR_R1, encR_R0, encL_nil, ListBlank.append] using hexec.2⟩, ?_⟩
                · have huR := hu_caseA specR [(.R1, 0), (.R0, 3)] [(.R0, 0), (.R1, 0), (.R0, 2)] rest2
                  have huL : CounterHalfUpdate specL [] [(.LO, 1)] 0 3 false := by
                    simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 1)] []
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huR) huL (by omega) (by omega)
                · simpa [evalListCounterCfg, encR_R1, encR_R0, encL_LO, encL_nil, ListBlank.append] using hexec.1
              · -- z = z' + 4: k = 27 -> mCL (STRICT R growth: +1!)
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have hv_res : validR ((.R1, 0) :: (.R0, 1) :: (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R0, z') :: rest2) = true := by
                  simpa [validR] using validR_R0_change (a' := z') hv0
                refine ⟨hv_res, 27, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                · have huR : CounterHalfUpdate specR
                      ((.R1, 0) :: (.R0, z' + 4) :: rest2)
                      ((.R1, 0) :: (.R0, 1) :: (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R0, z') :: rest2)
                      5 6 true := by
                    refine Or.inr ⟨[(.R1, 0)], [(.R1, 0), (.R0, 1), (.R1, 0), (.R0, 0), (.R1, 0)],
                      .R0, z' + 4, z', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen] <;> dsimp [specR]
                    · simp [stackRecordBitLen]
                    · simp
                  have huL : CounterHalfUpdate specL [] [(.LO, 0)] 0 2 false := by
                    simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 0)] []
                  refine jblu_peelR_grow_mCL (by omega) huR huL (by omega) (by omega) ?_
                  simp [stackRecordBitLen]; omega
                · have h27 := ms_mCL_nil_100000 (([(0 : Fin 2)] ^ z') +> encCounterHalf specR rest2)
                  have he : ([(0 : Fin 2)] ^ (z' + 4 + 1)) +> encCounterHalf specR rest2 =
                      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                        (([(0 : Fin 2)] ^ z') +> encCounterHalf specR rest2) := by
                    rw [show z' + 4 + 1 = 5 + z' by omega, pow_add_list, append_assoc_lb]; rfl
                  have he2 : ([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specR rest2 =
                      (0 : Fin 2) >> (([(0 : Fin 2)] ^ z') +> encCounterHalf specR rest2) := by
                    rw [list_pow_succ_left, append_assoc_lb]; rfl
                  simp only [evalListCounterCfg, encR_R1, encR_R0, encL_LO, encL_nil, he, he2]
                  simpa [ListBlank.append] using h27
          · -- a = 1
            cases rest with
            | nil =>
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                refine ⟨rfl, 8, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                · have huR := hu_caseA specR [(.R1, 1)] [(.R1, 0), (.R0, 0), (.R1, 0)] []
                  refine jblu_nopeel_mCL_mCL (by omega)
                    (by simpa [stackRecordBitLen] using huR) (hu_id specL [])
                    (by omega) (by omega) (by simp [stackRecordBitLen])
                · have h8 := ms_mCL_nil_11_8 default
                  simpa [evalListCounterCfg, encR_R1, encR_R0, encR_nil, encL_nil,
                    zero_cons_default, ListBlank.append] using h8
            | cons r2 rest2 =>
                have hv_tail : validR (r2 :: rest2) = true := validR_tail_R1 hv
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                refine ⟨validR_pushR1 0 (validR_pushR0 0 hv_tail), 6,
                  ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                · obtain ⟨wrR, hwrR, huR⟩ := hu_drop_pushR10 [(.R1, 1)] (r2 :: rest2)
                  have huL : CounterHalfUpdate specL [] [(.LO, 0)] 0 2 false := by
                    simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 0)] []
                  have hleL : stackRecordBitLen specR ((.R1, 1) :: r2 :: rest2) ≤
                      stackRecordBitLen specR (pushR1 0 (pushR0 0 (r2 :: rest2))) := by
                    rcases r2 with ⟨t2, d2⟩
                    cases t2 <;> simp [pushR0, pushR1, stackRecordBitLen] <;> omega
                  exact jblu_nopeel_mCL_mCL (by omega) (by simpa [stackRecordBitLen] using huR) huL
                    (by omega) (by omega) hleL
                · have h6 := ms_mCL_nil_11 (encCounterHalf specR (r2 :: rest2))
                  simpa [evalListCounterCfg, encR_R1, encR_pushR1, encR_pushR0,
                    encL_LO, encL_nil, ListBlank.append] using h6
          · -- a = a' + 2: k = 8 -> mCL (STRICT R growth: +2!)
            simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
            have hv_res : validR ((.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: (.R1, a') :: rest) = true := by
              simpa [validR] using validR_R1_change (a' := a') hv
            refine ⟨hv_res, 8, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
            · have huR : CounterHalfUpdate specR ((.R1, a' + 2) :: rest)
                  ((.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: (.R1, a') :: rest)
                  2 4 true := by
                refine Or.inr ⟨[], [(.R1, 0), (.R0, 0), (.R1, 0), (.R0, 0)], .R1, a' + 2, a', rest,
                  rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen] <;> dsimp [specR]
                · simp [stackRecordBitLen]
                · simp
              refine jblu_peelR_grow_mCL (by omega) huR (hu_id specL []) (by omega) (by omega) ?_
              simp [stackRecordBitLen]; omega
            · have h8 := ms_mCL_nil_11_8 (([(1 : Fin 2)] ^ (a' + 1)) +> encCounterHalf specR rest)
              have he : ([(1 : Fin 2)] ^ (a' + 2 + 1)) +> encCounterHalf specR rest =
                  (1 : Fin 2) >> (1 : Fin 2) >> (([(1 : Fin 2)] ^ (a' + 1)) +> encCounterHalf specR rest) := by
                rw [show a' + 2 + 1 = 2 + (a' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
              simp only [evalListCounterCfg, encR_R1, encR_R0, encL_nil, he]
              simpa [ListBlank.append] using h8

private theorem step_mFR (R : List (TokR × ℕ)) (L : List (TokL × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hv : validR R = true) (hstep : stepMacro ⟨.mFR, L, R⟩ = some s') :
    validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mFR, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mFR, L, R⟩) k_step =
        some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
      have h0 : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (default : zB) := by
        simp [zero_cons_default]
      have h5 := ms_mFR_000 default (encCounterHalf specL L)
      refine ⟨rfl, 5, ⟨?_, fun _ _ => by
        simpa [evalListCounterCfg, encR_nil, ← h0] using h5.2, by simp [modeIsRight]⟩, ?_⟩
      · obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL 1 L
        have huR : CounterHalfUpdate specR [] [(.R1, 0)] 0 1 false := by
          simpa [stackRecordBitLen] using hu_caseA specR [] [(.R1, 0)] []
        exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega) huR huL (by omega) (by omega)
      · rw [evalListCounterCfg, encR_nil, h0]
        simpa [evalListCounterCfg, encR_R1, encR_nil, encL_bumpL, zero_cons_default, ListBlank.append] using h5.1
  | cons hd rest =>
      rcases hd with ⟨t, a⟩
      cases t with
      | R0 =>
          rcases validR_R0_head hv with ⟨b, rest2, rfl, hv1⟩
          have hv2 : validR rest2 = true := validR_tail_R1 hv1
          rcases a with _ | _ | _ | z'
          · -- (.R0, 0) :: (.R1, b) :: rest2
            rcases b with _ | _ | _ | b'
            · -- b = 0: k = 2 -> mFR rest2 ((.LO, 0) :: L)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              refine ⟨hv2, 2, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
              · have huR := hu_caseA specR [(.R0, 0), (.R1, 0)] [] rest2
                have huL := hu_caseA specL [] [(.LO, 0)] L
                exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                  (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                  (by simp [stackRecordBitLen])
              · simpa [evalListCounterCfg, encR_R0, encR_R1, encL_LO, ListBlank.append] using
                  ms_mFR_01 (encCounterHalf specR rest2) (encCounterHalf specL L)
            · -- b = 1: k = 2 -> mFR ((.R1, 0) :: rest2) ((.LO, 0) :: L)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              refine ⟨validR_R1_change (a' := 0) hv1, 2, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
              · have huR := hu_caseA specR [(.R0, 0), (.R1, 1)] [(.R1, 0)] rest2
                have huL := hu_caseA specL [] [(.LO, 0)] L
                exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                  (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                  (by simp [stackRecordBitLen])
              · simpa [evalListCounterCfg, encR_R0, encR_R1, encL_LO, ListBlank.append] using
                  ms_mFR_01 ((1 : Fin 2) >> encCounterHalf specR rest2) (encCounterHalf specL L)
            · -- b = 2: k = 2 -> mFR ((.R1, 1) :: rest2) ((.LO, 0) :: L)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              refine ⟨validR_R1_change (a' := 1) hv1, 2, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
              · have huR := hu_caseA specR [(.R0, 0), (.R1, 2)] [(.R1, 1)] rest2
                have huL := hu_caseA specL [] [(.LO, 0)] L
                exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                  (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                  (by simp [stackRecordBitLen])
              · simpa [evalListCounterCfg, encR_R0, encR_R1, encL_LO, ListBlank.append] using
                  ms_mFR_01 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest2) (encCounterHalf specL L)
            · -- b = b' + 3: k = 9 -> mCL ((.R1, b') :: rest2) ((.LO, 2) :: L)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have he : ([(1 : Fin 2)] ^ (b' + 3 + 1)) +> encCounterHalf specR rest2 =
                  (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    (([(1 : Fin 2)] ^ b') +> encCounterHalf specR rest2) := by
                rw [show b' + 3 + 1 = 4 + b' by omega, pow_add_list, append_assoc_lb]; rfl
              have he2 : ([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specR rest2 =
                  (1 : Fin 2) >> (([(1 : Fin 2)] ^ b') +> encCounterHalf specR rest2) := by
                rw [list_pow_succ_left, append_assoc_lb]; rfl
              have h2 := ms_mFR_01 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                (([(1 : Fin 2)] ^ b') +> encCounterHalf specR rest2)) (encCounterHalf specL L)
              have h7 := ms_mFR_111 (([(1 : Fin 2)] ^ b') +> encCounterHalf specR rest2)
                ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L)
              have hdir : GLCFinalStepDir target_tm
                  (evalListCounterCfg ⟨.mFR, L, (.R0, 0) :: (.R1, b' + 3) :: rest2⟩) 9 Dir.left := by
                rcases h7.2 with ⟨cp, hpre, hdm⟩
                refine ⟨cp, ?_, hdm⟩
                simp only [evalListCounterCfg, encR_R0, encR_R1, he, ListBlank.append]
                exact ms_trans h2 hpre
              refine ⟨validR_R1_change (a' := b') hv1, 9, ⟨?_, fun _ _ => hdir, by simp [modeIsRight]⟩, ?_⟩
              · have huR : CounterHalfUpdate specR
                    ((.R0, 0) :: (.R1, b' + 3) :: rest2) ((.R1, b') :: rest2) 4 0 true := by
                  refine Or.inr ⟨[(.R0, 0)], [], .R1, b' + 3, b', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                  · simp [stackRecordBitLen] <;> dsimp [specR]
                  · simp [stackRecordBitLen]
                  · simp; try omega
                have huL : CounterHalfUpdate specL L ((.LO, 2) :: L) 0 4 false := by
                  simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 2)] L
                refine jblu_peelR_bounce (by omega) huR huL (by omega) (by omega) ?_
                simp [stackRecordBitLen]; omega
              · simp only [evalListCounterCfg, encR_R0, encR_R1, encL_LO, he, he2]
                simpa [ListBlank.append] using ms_trans h2 h7.1
          · -- (.R0, 1) :: (.R1, b) :: rest2: k = 8 -> mCL
            rcases b with _ | b'
            · simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have h8 := ms_mFR_001 (encCounterHalf specR rest2) (encCounterHalf specL L)
              refine ⟨validR_pushR1 0 (validR_pushR0 0 hv2), 8,
                ⟨?_, fun _ _ => by
                  simpa [evalListCounterCfg, encR_R0, encR_R1, ListBlank.append] using h8.2, by simp [modeIsRight]⟩, ?_⟩
              · obtain ⟨wrR, hwrR, huR⟩ := hu_drop_pushR10 [(.R0, 1), (.R1, 0)] rest2
                obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL 0 L
                exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                  (by simpa [stackRecordBitLen] using huR) huL (by omega) (by omega)
              · simpa [evalListCounterCfg, encR_R0, encR_R1, encR_pushR1, encR_pushR0,
                  encL_bumpL, ListBlank.append] using h8.1
            · simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have he : ([(1 : Fin 2)] ^ (b' + 1 + 1)) +> encCounterHalf specR rest2 =
                  (1 : Fin 2) >> (([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specR rest2) := by
                rw [list_pow_succ_left, append_assoc_lb]; rfl
              have h8 := ms_mFR_001 (([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specR rest2)
                (encCounterHalf specL L)
              have hv_res : validR ((.R1, 0) :: (.R0, 0) :: (.R1, b') :: rest2) = true := by
                simpa [validR] using validR_R1_change (a' := b') hv1
              refine ⟨hv_res, 8, ⟨?_, fun _ _ => by
                simpa [evalListCounterCfg, encR_R0, encR_R1, he, ListBlank.append] using h8.2, by simp [modeIsRight]⟩, ?_⟩
              · obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL 0 L
                have huR : CounterHalfUpdate specR ((.R0, 1) :: (.R1, b' + 1) :: rest2)
                    ((.R1, 0) :: (.R0, 0) :: (.R1, b') :: rest2) 3 2 (decide (b' < b' + 1 ∧ 2 ≤ b' + 1)) := by
                  refine Or.inr ⟨[(.R0, 1)], [(.R1, 0), (.R0, 0)], .R1, b' + 1, b', rest2, rfl, rfl, by decide, ?_, ?_, rfl⟩
                  · simp [stackRecordBitLen] <;> dsimp [specR]
                  · simp [stackRecordBitLen]
                refine jblu_peelR_bounce (by omega) huR huL (by omega) (by omega) ?_
                have hRge := stackLen_bumpR_ge 0 L
                simp [stackRecordBitLen]; omega
              · simp only [evalListCounterCfg, encR_R0, encR_R1, encL_bumpL, he]
                simpa [ListBlank.append] using h8.1
          · -- (.R0, 2) :: (.R1, b) :: rest2: k = 5 -> mCL (pushR1 0 ((.R1, b) :: rest2)) (bumpL 1 L)
            simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
            have h5 := ms_mFR_000 (encCounterHalf specR ((.R1, b) :: rest2)) (encCounterHalf specL L)
            refine ⟨validR_pushR1 0 hv1, 5, ⟨?_, fun _ _ => by
              simpa [evalListCounterCfg, encR_R0, ListBlank.append] using h5.2, by simp [modeIsRight]⟩, ?_⟩
            · have huR := hu_drop_pushR1 0 [(.R0, 2)] ((.R1, b) :: rest2)
              obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL 1 L
              exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                (by simpa [stackRecordBitLen] using huR) huL (by omega) (by omega)
            · simpa [evalListCounterCfg, encR_R0, encR_pushR1, encL_bumpL, ListBlank.append] using h5.1
          · -- (.R0, z' + 3) :: (.R1, b) :: rest2: k = 5 -> mCL ((.R1, 0) :: (.R0, z') :: ...) (bumpL 1 L)
            simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
            have he : ([(0 : Fin 2)] ^ (z' + 3 + 1)) +> encCounterHalf specR ((.R1, b) :: rest2) =
                (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                  (([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specR ((.R1, b) :: rest2)) := by
              rw [show z' + 3 + 1 = 3 + (z' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
            have h5 := ms_mFR_000 (([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specR ((.R1, b) :: rest2))
              (encCounterHalf specL L)
            have hv_res : validR ((.R1, 0) :: (.R0, z') :: (.R1, b) :: rest2) = true := by
              simpa [validR] using hv1
            refine ⟨hv_res, 5, ⟨?_, fun _ _ => by
              simpa [evalListCounterCfg, encR_R0, he, ListBlank.append] using h5.2, by simp [modeIsRight]⟩, ?_⟩
            · obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL 1 L
              have huR : CounterHalfUpdate specR ((.R0, z' + 3) :: (.R1, b) :: rest2)
                  ((.R1, 0) :: (.R0, z') :: (.R1, b) :: rest2) 3 1 true := by
                refine Or.inr ⟨[], [(.R1, 0)], .R0, z' + 3, z', (.R1, b) :: rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen] <;> dsimp [specR]
                · simp [stackRecordBitLen]
                · simp
              refine jblu_peelR_bounce (by omega) huR huL (by omega) (by omega) ?_
              have hRge := stackLen_bumpR_ge 1 L
              simp [stackRecordBitLen]; omega
            · rw [evalListCounterCfg, evalListCounterCfg, encR_R0, he]
              simpa [encR_R0, encR_R1, encL_bumpL, ListBlank.append] using h5.1
      | R1 =>
          rcases a with _ | _ | a'
          · -- (.R1, 0) :: rest
            rcases validR_R1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
            · -- R = [(.R1, 0)]: k = 3 -> mCL [(.R1, 0)] ((.LO, 0) :: L)
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have h0 : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (default : zB) := by
                simp [zero_cons_default]
              have h3 := ms_mFR_100 default (encCounterHalf specL L)
              refine ⟨rfl, 3, ⟨?_, fun _ _ => by
                simpa [evalListCounterCfg, encR_R1, encR_nil, ← h0, ListBlank.append] using h3.2, by simp [modeIsRight]⟩, ?_⟩
              · have huL := hu_caseA specL [] [(.LO, 0)] L
                exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega) (hu_id specR _)
                  (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
              · simp only [evalListCounterCfg, encR_R1, encR_nil, encL_LO]
                conv_lhs => rw [h0]
                simpa [ListBlank.append] using h3.1
            · -- (.R1, 0) :: (.R0, z) :: rest2
              rcases z with _ | _ | z'
              · -- z = 0: (.R1, 0) :: (.R0, 0) :: (.R1, b) :: rest3
                rcases validR_R0_head hv0 with ⟨b, rest3, rfl, hv1⟩
                have hv3 : validR rest3 = true := validR_tail_R1 hv1
                rcases b with _ | _ | _ | b'
                · -- b = 0: k = 3 -> mFR rest3 ((.LO, 1) :: L)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  refine ⟨hv3, 3, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                  · have huR := hu_caseA specR [(.R1, 0), (.R0, 0), (.R1, 0)] [] rest3
                    have huL := hu_caseA specL [] [(.LO, 1)] L
                    exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                      (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                      (by simp [stackRecordBitLen])
                  · simpa [evalListCounterCfg, encR_R1, encR_R0, encL_LO, ListBlank.append] using
                      ms_mFR_101 (encCounterHalf specR rest3) (encCounterHalf specL L)
                · -- b = 1: k = 3 -> mFR ((.R1, 0) :: rest3) ((.LO, 1) :: L)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  refine ⟨validR_R1_change (a' := 0) hv1, 3, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                  · have huR := hu_caseA specR [(.R1, 0), (.R0, 0), (.R1, 1)] [(.R1, 0)] rest3
                    have huL := hu_caseA specL [] [(.LO, 1)] L
                    exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                      (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                      (by simp [stackRecordBitLen])
                  · simpa [evalListCounterCfg, encR_R1, encR_R0, encL_LO, ListBlank.append] using
                      ms_mFR_101 ((1 : Fin 2) >> encCounterHalf specR rest3) (encCounterHalf specL L)
                · -- b = 2: k = 3 -> mFR ((.R1, 1) :: rest3) ((.LO, 1) :: L)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  refine ⟨validR_R1_change (a' := 1) hv1, 3, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                  · have huR := hu_caseA specR [(.R1, 0), (.R0, 0), (.R1, 2)] [(.R1, 1)] rest3
                    have huL := hu_caseA specL [] [(.LO, 1)] L
                    exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                      (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                      (by simp [stackRecordBitLen])
                  · simpa [evalListCounterCfg, encR_R1, encR_R0, encL_LO, ListBlank.append] using
                      ms_mFR_101 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest3) (encCounterHalf specL L)
                · -- b = b' + 3: k = 10 -> mCL ((.R1, b') :: rest3) ((.LO, 3) :: L)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have he : ([(1 : Fin 2)] ^ (b' + 3 + 1)) +> encCounterHalf specR rest3 =
                      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                        (([(1 : Fin 2)] ^ b') +> encCounterHalf specR rest3) := by
                    rw [show b' + 3 + 1 = 4 + b' by omega, pow_add_list, append_assoc_lb]; rfl
                  have he2 : ([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specR rest3 =
                      (1 : Fin 2) >> (([(1 : Fin 2)] ^ b') +> encCounterHalf specR rest3) := by
                    rw [list_pow_succ_left, append_assoc_lb]; rfl
                  have h3 := ms_mFR_101 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    (([(1 : Fin 2)] ^ b') +> encCounterHalf specR rest3)) (encCounterHalf specL L)
                  have h7 := ms_mFR_111 (([(1 : Fin 2)] ^ b') +> encCounterHalf specR rest3)
                    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L)
                  have hdir : GLCFinalStepDir target_tm
                      (evalListCounterCfg ⟨.mFR, L, (.R1, 0) :: (.R0, 0) :: (.R1, b' + 3) :: rest3⟩) 10 Dir.left := by
                    rcases h7.2 with ⟨cp, hpre, hdm⟩
                    refine ⟨cp, ?_, hdm⟩
                    simp only [evalListCounterCfg, encR_R1, encR_R0, he, ListBlank.append]
                    exact ms_trans h3 hpre
                  refine ⟨validR_R1_change (a' := b') hv1, 10, ⟨?_, fun _ _ => hdir, by simp [modeIsRight]⟩, ?_⟩
                  · have huR : CounterHalfUpdate specR
                        ((.R1, 0) :: (.R0, 0) :: (.R1, b' + 3) :: rest3) ((.R1, b') :: rest3) 5 0 true := by
                      refine Or.inr ⟨[(.R1, 0), (.R0, 0)], [], .R1, b' + 3, b', rest3, rfl, rfl, by decide, ?_, ?_, ?_⟩
                      · simp [stackRecordBitLen] <;> dsimp [specR]
                      · simp [stackRecordBitLen]
                      · simp
                    have huL : CounterHalfUpdate specL L ((.LO, 3) :: L) 0 5 false := by
                      simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 3)] L
                    refine jblu_peelR_bounce (by omega) huR huL (by omega) (by omega) ?_
                    simp [stackRecordBitLen]; omega
                  · simp only [evalListCounterCfg, encR_R1, encR_R0, encL_LO, he, he2]
                    simpa [ListBlank.append] using ms_trans h3 h7.1
              · -- z = 1: k = 3 -> mCL (pushR1 0 rest2) ((.LO, 0) :: L)
                have hv2 : validR rest2 = true := validR_tail_R0 hv0
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have h3 := ms_mFR_100 (encCounterHalf specR rest2) (encCounterHalf specL L)
                refine ⟨validR_pushR1 0 hv2, 3, ⟨?_, fun _ _ => by
                  simpa [evalListCounterCfg, encR_R1, encR_R0, ListBlank.append] using h3.2, by simp [modeIsRight]⟩, ?_⟩
                · have huR := hu_drop_pushR1 0 [(.R1, 0), (.R0, 1)] rest2
                  have huL := hu_caseA specL [] [(.LO, 0)] L
                  exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                    (by simpa [stackRecordBitLen] using huR)
                    (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                · simpa [evalListCounterCfg, encR_R1, encR_R0, encR_pushR1, encL_LO, ListBlank.append] using h3.1
              · -- z = z' + 2: k = 3 -> mCL ((.R1, 0) :: (.R0, z') :: rest2) ((.LO, 0) :: L)
                simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                have he : ([(0 : Fin 2)] ^ (z' + 2 + 1)) +> encCounterHalf specR rest2 =
                    (0 : Fin 2) >> (0 : Fin 2) >> (([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specR rest2) := by
                  rw [show z' + 2 + 1 = 2 + (z' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
                have h3 := ms_mFR_100 (([(0 : Fin 2)] ^ (z' + 1)) +> encCounterHalf specR rest2)
                  (encCounterHalf specL L)
                have hv_res : validR ((.R1, 0) :: (.R0, z') :: rest2) = true := by
                  simpa [validR] using validR_R0_change (a' := z') hv0
                refine ⟨hv_res, 3, ⟨?_, fun _ _ => by
                  simpa [evalListCounterCfg, encR_R1, encR_R0, he, ListBlank.append] using h3.2, by simp [modeIsRight]⟩, ?_⟩
                · have huR : CounterHalfUpdate specR ((.R1, 0) :: (.R0, z' + 2) :: rest2)
                      ((.R1, 0) :: (.R0, z') :: rest2) 3 1 true := by
                    refine Or.inr ⟨[(.R1, 0)], [(.R1, 0)], .R0, z' + 2, z', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen] <;> dsimp [specR]
                    · simp [stackRecordBitLen]
                    · simp
                  have huL : CounterHalfUpdate specL L ((.LO, 0) :: L) 0 2 false := by
                    simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 0)] L
                  refine jblu_peelR_bounce (by omega) huR huL (by omega) (by omega) ?_
                  simp [stackRecordBitLen]; omega
                · simp only [evalListCounterCfg, encR_R1, encR_R0, encL_LO, he]
                  simpa [ListBlank.append] using h3.1
          · -- (.R1, 1) :: rest
            rcases validR_R1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
            · simp [stepMacro] at hstep
            · rcases z with _ | z'
              · -- z = 0: (.R1, 1) :: (.R0, 0) :: (.R1, b) :: rest3
                rcases validR_R0_head hv0 with ⟨b, rest3, rfl, hv1⟩
                rcases b with _ | _ | b'
                · -- b = 0: (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: rest3
                  rcases validR_R1_tail_cases hv1 with rfl | ⟨z2, rest4, rfl, hv2⟩
                  · -- rest3 = []: k = 9 -> mFR [(.R0, 0), (.R1, 0)] ((.LO, 1) :: L)
                    simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                    refine ⟨rfl, 9, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                    · have huR := hu_caseA specR [(.R1, 1), (.R0, 0), (.R1, 0)] [(.R0, 0), (.R1, 0)] []
                      have huL := hu_caseA specL [] [(.LO, 1)] L
                      exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                        (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                        (by simp [stackRecordBitLen])
                    · have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
                      have h9 := ms_mFR_11010 default (encCounterHalf specL L)
                      simp only [evalListCounterCfg, encR_R1, encR_R0, encR_nil, encL_LO]
                      conv_lhs => rw [h0]
                      simpa [ListBlank.append] using h9
                  · -- rest3 = (.R0, z2) :: rest4
                    have hv4 : validR rest4 = true := validR_tail_R0 hv2
                    rcases z2 with _ | _ | _ | _ | z2'
                    · -- z2 = 0: k = 9 -> mFR (pushR0 0 (pushR1 0 rest4)) ((.LO, 1) :: L)
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      refine ⟨validR_pushR0 0 (validR_pushR1 0 hv4), 9,
                        ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                      · have huR := hu_drop_pushR01 [(.R1, 1), (.R0, 0), (.R1, 0), (.R0, 0)] rest4
                        have huL := hu_caseA specL [] [(.LO, 1)] L
                        exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                          (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                          (by simp [stackRecordBitLen])
                      · simpa [evalListCounterCfg, encR_R1, encR_R0, encR_pushR0, encR_pushR1,
                          encL_LO, ListBlank.append] using
                          ms_mFR_11010 (encCounterHalf specR rest4) (encCounterHalf specL L)
                    · -- z2 = 1: k = 9 -> mFR
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hv_res : validR ((.R0, 0) :: (.R1, 0) :: (.R0, 0) :: rest4) = true := by
                        simpa [validR] using validR_R0_change (a' := 0) hv2
                      refine ⟨hv_res, 9, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                      · have huR := hu_caseA specR [(.R1, 1), (.R0, 0), (.R1, 0), (.R0, 1)]
                          [(.R0, 0), (.R1, 0), (.R0, 0)] rest4
                        have huL := hu_caseA specL [] [(.LO, 1)] L
                        exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                          (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                          (by simp [stackRecordBitLen])
                      · simpa [evalListCounterCfg, encR_R1, encR_R0, encL_LO, ListBlank.append] using
                          ms_mFR_11010 ((0 : Fin 2) >> encCounterHalf specR rest4) (encCounterHalf specL L)
                    · -- z2 = 2: k = 9 -> mFR
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hv_res : validR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: rest4) = true := by
                        simpa [validR] using validR_R0_change (a' := 1) hv2
                      refine ⟨hv_res, 9, ⟨?_, by simp [modeIsRight], by simp [modeIsRight]⟩, ?_⟩
                      · have huR := hu_caseA specR [(.R1, 1), (.R0, 0), (.R1, 0), (.R0, 2)]
                          [(.R0, 0), (.R1, 0), (.R0, 1)] rest4
                        have huL := hu_caseA specL [] [(.LO, 1)] L
                        exact jblu_nopeel_mFR_mFR (by omega) (by simpa [stackRecordBitLen] using huR)
                          (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                          (by simp [stackRecordBitLen])
                      · simpa [evalListCounterCfg, encR_R1, encR_R0, encL_LO, ListBlank.append] using
                          ms_mFR_11010 ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest4) (encCounterHalf specL L)
                    · -- z2 = 3: k = 16 -> mCL (pushR1 0 rest4) ((.LO, 2) :: (.LO, 1) :: L)
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have h9 := ms_mFR_11010
                        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest4)
                        (encCounterHalf specL L)
                      have h11 := ms_trans h9 (ms_mFR_01 _ _)
                      have h5 := ms_mFR_000 (encCounterHalf specR rest4)
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L)
                      have hdir : GLCFinalStepDir target_tm
                          (evalListCounterCfg ⟨.mFR, L, (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R0, 3) :: rest4⟩)
                          16 Dir.left := by
                        rcases h5.2 with ⟨cp, hpre, hdm⟩
                        refine ⟨cp, ?_, hdm⟩
                        simp only [evalListCounterCfg, encR_R1, encR_R0, ListBlank.append]
                        exact ms_trans h11 hpre
                      refine ⟨validR_pushR1 0 hv4, 16, ⟨?_, fun _ _ => hdir, by simp [modeIsRight]⟩, ?_⟩
                      · have huR := hu_drop_pushR1 0 [(.R1, 1), (.R0, 0), (.R1, 0), (.R0, 3)] rest4
                        have huL := hu_caseA specL [] [(.LO, 2), (.LO, 1)] L
                        exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                          (by simpa [stackRecordBitLen] using huR)
                          (by simpa [stackRecordBitLen] using huL) (by omega) (by omega)
                      · simpa [evalListCounterCfg, encR_R1, encR_R0, encR_pushR1, encL_LO, ListBlank.append] using
                          ms_trans h11 h5.1
                    · -- z2 = z2' + 4: k = 16 -> mCL ((.R1, 0) :: (.R0, z2') :: rest4) ((.LO, 2) :: (.LO, 1) :: L)
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have he : ([(0 : Fin 2)] ^ (z2' + 4 + 1)) +> encCounterHalf specR rest4 =
                          (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                            (([(0 : Fin 2)] ^ (z2' + 1)) +> encCounterHalf specR rest4) := by
                        rw [show z2' + 4 + 1 = 4 + (z2' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
                      have h9 := ms_mFR_11010
                        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                          (([(0 : Fin 2)] ^ (z2' + 1)) +> encCounterHalf specR rest4))
                        (encCounterHalf specL L)
                      have h11 := ms_trans h9 (ms_mFR_01 _ _)
                      have h5 := ms_mFR_000 (([(0 : Fin 2)] ^ (z2' + 1)) +> encCounterHalf specR rest4)
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L)
                      have hdir : GLCFinalStepDir target_tm
                          (evalListCounterCfg ⟨.mFR, L, (.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R0, z2' + 4) :: rest4⟩)
                          16 Dir.left := by
                        rcases h5.2 with ⟨cp, hpre, hdm⟩
                        refine ⟨cp, ?_, hdm⟩
                        simp only [evalListCounterCfg, encR_R1, encR_R0, he, ListBlank.append]
                        exact ms_trans h11 hpre
                      have hv_res : validR ((.R1, 0) :: (.R0, z2') :: rest4) = true := by
                        simpa [validR] using validR_R0_change (a' := z2') hv2
                      refine ⟨hv_res, 16, ⟨?_, fun _ _ => hdir, by simp [modeIsRight]⟩, ?_⟩
                      · have huR : CounterHalfUpdate specR
                            ((.R1, 1) :: (.R0, 0) :: (.R1, 0) :: (.R0, z2' + 4) :: rest4)
                            ((.R1, 0) :: (.R0, z2') :: rest4) 8 1 true := by
                          refine Or.inr ⟨[(.R1, 1), (.R0, 0), (.R1, 0)], [(.R1, 0)], .R0, z2' + 4, z2', rest4,
                            rfl, rfl, by decide, ?_, ?_, ?_⟩
                          · simp [stackRecordBitLen] <;> dsimp [specR]
                          · simp [stackRecordBitLen]
                          · simp
                        have huL : CounterHalfUpdate specL L ((.LO, 2) :: (.LO, 1) :: L) 0 7 false := by
                          simpa [stackRecordBitLen] using hu_caseA specL [] [(.LO, 2), (.LO, 1)] L
                        refine jblu_peelR_bounce (by omega) huR huL (by omega) (by omega) ?_
                        simp [stackRecordBitLen]; omega
                      · simp only [evalListCounterCfg, encR_R1, encR_R0, encL_LO, he]
                        simpa [ListBlank.append] using ms_trans h11 h5.1
                · -- b = 1: k = 13 -> mCL (pushR1 1 (pushR0 0 rest3)) (bumpL 1 L)
                  have hv3 : validR rest3 = true := validR_tail_R1 hv1
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have h13 := ms_mFR_11011 (encCounterHalf specR rest3) (encCounterHalf specL L)
                  refine ⟨validR_pushR1 1 (validR_pushR0 0 hv3), 13,
                    ⟨?_, fun _ _ => by
                      simpa [evalListCounterCfg, encR_R1, encR_R0, ListBlank.append] using h13.2, by simp [modeIsRight]⟩, ?_⟩
                  · obtain ⟨wrR, hwrR, huR⟩ := hu_drop_pushR110 [(.R1, 1), (.R0, 0), (.R1, 1)] rest3
                    obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL 1 L
                    exact jblu_nopeel_flip (by simp [modeIsRight]) (by omega)
                      (by simpa [stackRecordBitLen] using huR) huL (by omega) (by omega)
                  · simpa [evalListCounterCfg, encR_R1, encR_R0, encR_pushR1, encR_pushR0,
                      encL_bumpL, ListBlank.append] using h13.1
                · -- b = b' + 2: k = 13 -> mCL ((.R1, 1) :: (.R0, 0) :: (.R1, b') :: rest3) (bumpL 1 L)
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have he : ([(1 : Fin 2)] ^ (b' + 2 + 1)) +> encCounterHalf specR rest3 =
                      (1 : Fin 2) >> (1 : Fin 2) >> (([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specR rest3) := by
                    rw [show b' + 2 + 1 = 2 + (b' + 1) by omega, pow_add_list, append_assoc_lb]; rfl
                  have h13 := ms_mFR_11011 (([(1 : Fin 2)] ^ (b' + 1)) +> encCounterHalf specR rest3)
                    (encCounterHalf specL L)
                  have hv_res : validR ((.R1, 1) :: (.R0, 0) :: (.R1, b') :: rest3) = true := by
                    simpa [validR] using validR_R1_change (a' := b') hv1
                  refine ⟨hv_res, 13, ⟨?_, fun _ _ => by
                    simpa [evalListCounterCfg, encR_R1, encR_R0, he, ListBlank.append] using h13.2, by simp [modeIsRight]⟩, ?_⟩
                  · obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL 1 L
                    have huR : CounterHalfUpdate specR ((.R1, 1) :: (.R0, 0) :: (.R1, b' + 2) :: rest3)
                        ((.R1, 1) :: (.R0, 0) :: (.R1, b') :: rest3) 5 3 true := by
                      refine Or.inr ⟨[(.R1, 1), (.R0, 0)], [(.R1, 1), (.R0, 0)], .R1, b' + 2, b', rest3,
                        rfl, rfl, by decide, ?_, ?_, ?_⟩
                      · simp [stackRecordBitLen] <;> dsimp [specR]
                      · simp [stackRecordBitLen]
                      · simp
                    refine jblu_peelR_bounce (by omega) huR huL (by omega) (by omega) ?_
                    have hRge := stackLen_bumpR_ge 1 L
                    simp [stackRecordBitLen]; omega
                  · simp only [evalListCounterCfg, encR_R1, encR_R0, encL_bumpL, he]
                    simpa [ListBlank.append] using h13.1
              · simp [stepMacro] at hstep
          · -- (.R1, a' + 2) :: rest: k = 7 -> mCL ((.R1, a') :: rest) (bumpL 1 L)
            simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
            have he : ([(1 : Fin 2)] ^ (a' + 2 + 1)) +> encCounterHalf specR rest =
                (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (([(1 : Fin 2)] ^ a') +> encCounterHalf specR rest) := by
              rw [show a' + 2 + 1 = 3 + a' by omega, pow_add_list, append_assoc_lb]; rfl
            have he2 : ([(1 : Fin 2)] ^ (a' + 1)) +> encCounterHalf specR rest =
                (1 : Fin 2) >> (([(1 : Fin 2)] ^ a') +> encCounterHalf specR rest) := by
              rw [list_pow_succ_left, append_assoc_lb]; rfl
            have h7 := ms_mFR_111 (([(1 : Fin 2)] ^ a') +> encCounterHalf specR rest)
              (encCounterHalf specL L)
            refine ⟨validR_R1_change (a' := a') hv, 7, ⟨?_, fun _ _ => by
              simpa [evalListCounterCfg, encR_R1, he, ListBlank.append] using h7.2, by simp [modeIsRight]⟩, ?_⟩
            · obtain ⟨wrL, hwrL, huL⟩ := hu_bumpL 1 L
              have huR : CounterHalfUpdate specR ((.R1, a' + 2) :: rest) ((.R1, a') :: rest) 2 0 true := by
                refine Or.inr ⟨[], [], .R1, a' + 2, a', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen] <;> dsimp [specR]
                · simp [stackRecordBitLen]
                · simp
              refine jblu_peelR_bounce (by omega) huR huL (by omega) (by omega) ?_
              have hRge := stackLen_bumpR_ge 1 L
              simp [stackRecordBitLen]; omega
            · simp only [evalListCounterCfg, encR_R1, encL_bumpL, he, he2]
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
  | mCL =>
      cases L with
      | nil => exact step_mCL_nil R s' hv hstep
      | cons hd restL =>
          rcases hd with ⟨t, d⟩; cases t
          have h := step_mCL_LO R d restL hv
          have hs : s' = (match d % 3 with
            | 0 => ⟨.mCL, restL, pushR1 0 (pushR0 0 (pushR100s (d / 3) R))⟩
            | 1 => ⟨.mFR, bumpL 1 restL, pushR0 0 (pushR100s (d / 3) R)⟩
            | _ => ⟨.mCL, bumpL 1 restL, pushR1 0 (pushR0 0 (pushR100s (d / 3) R))⟩) := by
            have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
            rcases hmod with h0 | h1 | h2
            · simp [sys, stepMacro, h0] at hstep; simp [h0]; exact hstep.symm
            · simp [sys, stepMacro, h1] at hstep; simp [h1]; exact hstep.symm
            · simp [sys, stepMacro, h2] at hstep; simp [h2]; exact hstep.symm
          subst hs
          exact h
  | mFR => exact step_mFR R L s' hv hstep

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
  | mCL =>
      cases L with
      | cons hd _ =>
          rcases hd with ⟨t, d⟩; cases t
          have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · simp [sys, stepMacro, h0] at hnone
          · simp [sys, stepMacro, h1] at hnone
          · simp [sys, stepMacro, h2] at hnone
      | nil =>
          cases R with
          | nil =>
              refine ⟨1, ((1 : Fin 2) >> default) {{4}}> default, by decide, ?_, ?_⟩
              · have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
                simp only [evalListCounterCfg, encL_nil, encR_nil]
                conv_lhs => rw [h0]
                exact ms_succ (step_C0_L default default) (ms_zero _)
              · conv_lhs => rw [show (default : zB) = (0 : Fin 2) >> (default : zB) from zero_cons_default.symm]
                exact step_E0_R_halt ((1 : Fin 2) >> default) default
          | cons hd rest =>
              rcases hd with ⟨t, a⟩
              cases t with
              | R0 =>
                  refine ⟨1, ((1 : Fin 2) >> default) {{4}}> (encCounterHalf specR ((.R0, a) :: rest)),
                    by decide, ?_, ?_⟩
                  · have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
                    simp only [evalListCounterCfg, encL_nil]
                    conv_lhs => rw [h0]
                    exact ms_succ (step_C0_L default _) (ms_zero _)
                  · simp only [encR_R0, list_pow_succ_left, append_assoc_lb, ListBlank.append]
                    exact step_E0_R_halt _ _
              | R1 =>
                  rcases a with _ | _ | _
                  · rcases validR_R1_tail_cases hv with rfl | ⟨z, rest2, rfl, _⟩
                    · simp [sys, stepMacro] at hnone
                    · rcases z with _ | _ | _ | _ | _ <;> simp [sys, stepMacro] at hnone
                  · cases rest <;> simp [sys, stepMacro] at hnone
                  · simp [sys, stepMacro] at hnone
  | mFR =>
      cases R with
      | nil => simp [sys, stepMacro] at hnone
      | cons hd rest =>
          rcases hd with ⟨t, a⟩
          cases t with
          | R0 =>
              rcases validR_R0_head hv with ⟨b, rest2, rfl, _⟩
              rcases a with _ | _ | _ | _
              · rcases b with _ | _ | _ | _ <;> simp [sys, stepMacro] at hnone
              · rcases b with _ | _ <;> simp [sys, stepMacro] at hnone
              · simp [sys, stepMacro] at hnone
              · simp [sys, stepMacro] at hnone
          | R1 =>
              rcases a with _ | _ | _
              · rcases validR_R1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
                · simp [sys, stepMacro] at hnone
                · rcases z with _ | _ | _
                  · rcases validR_R0_head hv0 with ⟨b, _, rfl, _⟩
                    rcases b with _ | _ | _ | _ <;> simp [sys, stepMacro] at hnone
                  · simp [sys, stepMacro] at hnone
                  · simp [sys, stepMacro] at hnone
              · rcases validR_R1_tail_cases hv with rfl | ⟨z, rest2, rfl, hv0⟩
                · -- [(.R1, 1)]: k_halt = 3!
                  refine ⟨3, ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L) {{4}}> default,
                    by decide, ?_, ?_⟩
                  · have h0 : (default : zB) = (0 : Fin 2) >> (0 : Fin 2) >> (default : zB) := by
                      simp [zero_cons_default]
                    have h3 := ms_mFR_1100_halt default (encCounterHalf specL L)
                    simp only [evalListCounterCfg, encR_R1, encR_nil]
                    conv_lhs => rw [h0]
                    simpa [zero_cons_default, ListBlank.append] using h3
                  · conv_lhs => rw [show (default : zB) = (0 : Fin 2) >> (default : zB) from zero_cons_default.symm]
                    exact step_E0_R_halt _ _
                · rcases z with _ | z'
                  · rcases validR_R0_head hv0 with ⟨b, rest3, rfl, hv1⟩
                    rcases b with _ | _ | _
                    · rcases validR_R1_tail_cases hv1 with rfl | ⟨z2, _, rfl, _⟩
                      · simp [sys, stepMacro] at hnone
                      · rcases z2 with _ | _ | _ | _ | _ <;> simp [sys, stepMacro] at hnone
                    · simp [sys, stepMacro] at hnone
                    · simp [sys, stepMacro] at hnone
                  · -- (.R1, 1) :: (.R0, z' + 1) :: rest2: k_halt = 3!
                    have he : ([(0 : Fin 2)] ^ (z' + 1 + 1)) +> encCounterHalf specR rest2 =
                        (0 : Fin 2) >> (0 : Fin 2) >> (([(0 : Fin 2)] ^ z') +> encCounterHalf specR rest2) := by
                      rw [show z' + 1 + 1 = 2 + z' by omega, pow_add_list, append_assoc_lb]; rfl
                    refine ⟨3, ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L) {{4}}>
                      ((0 : Fin 2) >> (([(0 : Fin 2)] ^ z') +> encCounterHalf specR rest2)),
                      by decide, ?_, step_E0_R_halt _ _⟩
                    have h3 := ms_mFR_1100_halt (([(0 : Fin 2)] ^ z') +> encCounterHalf specR rest2)
                      (encCounterHalf specL L)
                    simp only [evalListCounterCfg, encR_R1, encR_R0, he]
                    simpa [ListBlank.append] using h3
              · simp [sys, stepMacro] at hnone

-- ============================================================================
-- Section 7: Blank-Tape Entry, Orbit Checkpoints (≤ 2048), Depth & `∀ n` Sweep
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨2, by decide, ?_⟩
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  have h0 : (default : zB) = (0 : Fin 2) >> (default : zB) := zero_cons_default.symm
  rw [h_init]
  have hstep1 : step target_tm ((default : zB) {{0}}> ((0 : Fin 2) >> (default : zB))) =
      some (((1 : Fin 2) >> (default : zB)) {{1}}> (default : zB)) :=
    step_A0_R default default
  have hstep2 : step target_tm (((1 : Fin 2) >> (default : zB)) {{1}}> ((0 : Fin 2) >> (default : zB))) =
      some (((1 : Fin 2) >> (default : zB)) <{{2}} ((1 : Fin 2) >> (default : zB))) :=
    step_B0_R ((1 : Fin 2) >> default) default
  rw [← h0] at hstep1 hstep2
  have h2 : multiStep target_tm ((default : zB) {{0}}> (default : zB)) 2 =
      some (((1 : Fin 2) >> (default : zB)) <{{2}} ((1 : Fin 2) >> (default : zB))) :=
    ms_succ hstep1 (ms_succ hstep2 (ms_zero _))
  simpa [sys, startState, evalListCounterCfg, encL_LO, encR_R1, encL_nil, encR_nil,
    zero_cons_default, ListBlank.append] using h2

private theorem mode_hit_check :
    (match iterGuardedMacro stepMacro 0 startState with | some s => s.mode == .mCL | none => false) = true ∧
    (match iterGuardedMacro stepMacro 2 startState with | some s => s.mode == .mFR | none => false) = true := by
  decide +kernel

private theorem orbit_modes_visited :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  have ⟨h0, h2⟩ := mode_hit_check
  intro m
  cases m with
  | mCL =>
      cases hi : iterGuardedMacro stepMacro 0 startState with
      | none => rw [hi] at h0; cases h0
      | some s => rw [hi] at h0; exact ⟨0, s, by decide, hi, eq_of_beq h0⟩
  | mFR =>
      cases hi : iterGuardedMacro stepMacro 2 startState with
      | none => rw [hi] at h2; cases h2
      | some s => rw [hi] at h2; exact ⟨2, s, by decide, hi, eq_of_beq h2⟩

private def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (2 ≤ s.L.length) && s.L.any (fun r => 12 ≤ recordBitLen specL r)

private theorem orbit_nd_check :
    (match iterGuardedMacro stepMacro 315 startState with
     | some s => pred_nd s
     | none => false) = true := by
  decide +kernel

private theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro stepMacro 315 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_nd, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hrb⟩⟩
      exact ⟨315, s, by decide, hiter, hlen, r, hmem, hrb⟩

private def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (3 ≤ s.L.length + s.R.length) && s.L.any (fun r => 12 ≤ r.2)

private theorem orbit_grow_check :
    (match iterGuardedMacro stepMacro 459 startState with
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
  cases hiter : iterGuardedMacro stepMacro 459 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_grow, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hr2⟩⟩
      refine ⟨459, s, by decide, hiter, hlen, Or.inl ⟨r, hmem, by omega, ?_⟩⟩
      simp [sys, specL]; omega

private def is_sw_315 (s : GLCState ListCounterMode TokL TokR) : Bool :=
  match s.mode, s.L with
  | .mCL, (.LO, d) :: (.LO, _) :: _ => decide (d = 10) && validR s.R
  | _, _ => false

private theorem orbit_sw_check :
    (match iterGuardedMacro stepMacro 315 startState with
     | some s => is_sw_315 s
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
  cases hiter : iterGuardedMacro stepMacro 315 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      rcases s with ⟨m, L, R⟩
      cases m <;> simp [is_sw_315] at h
      rcases L with _ | ⟨⟨⟨⟩, d⟩, _ | ⟨⟨⟨⟩, d₂⟩, rest2⟩⟩ <;> simp [is_sw_315] at h
      rcases h with ⟨rfl, _⟩
      let s' : GLCState ListCounterMode TokL TokR :=
        ⟨.mFR, (.LO, d₂ + 2) :: rest2, pushR0 0 (pushR100s 3 R)⟩
      have hs : sys.stepMacro ⟨.mCL, (.LO, 10) :: (.LO, d₂) :: rest2, R⟩ = some s' := rfl
      refine ⟨315, ⟨.mCL, (.LO, 10) :: (.LO, d₂) :: rest2, R⟩, s', 19,
        by decide, hiter, hs, by decide, ?_, ?_⟩
      · have hsw := sweep_C_triples 3 (encCounterHalf specR R)
          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.LO, d₂) :: rest2))
        have htail := ms_mCL_110 (([(1 : Fin 2), 0, 0] ^ 3) +> encCounterHalf specR R)
          (encCounterHalf specL ((.LO, d₂) :: rest2))
        have hfin := ms_trans hsw htail.1
        have h11 : ([(1 : Fin 2)] ^ (10 + 1) : List (Fin 2)) =
            ([(1 : Fin 2), 1, 1] ^ 3 : List (Fin 2)) ++ [1, 1] := by decide
        have hl : ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.LO, d₂) :: rest2)) =
            encCounterHalf specL ((.LO, d₂ + 2) :: rest2) := by
          have := encL_bumpL 1 ((.LO, d₂) :: rest2)
          simpa [bumpL, ListBlank.append] using this.symm
        rw [evalListCounterCfg, evalListCounterCfg, encL_LO, h11, append_assoc_lb]
        simpa [s', encR_pushR0, encR_pushR100s, ← hl, ListBlank.append] using hfin
      · refine Or.inl ⟨⟨(.LO, 10), (.LO, d₂) :: rest2, rfl, Or.inr ⟨.LO, d₂, d₂ + 2, rest2, rfl, rfl, ?_⟩⟩, ?_⟩
        · simp only [sys, recLenL_eq]; omega
        · simp only [sys, topRecordBitLen, recLenL_eq]; omega

private def s_depth (D : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mCL, List.replicate D (.LO, 0), []⟩

private theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length :=
  ⟨s_depth D, rfl, by simp [s_depth]⟩

private def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mCL, [(.LO, 3 * n)], []⟩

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
    ⟨.mCL, [], pushR1 0 (pushR0 0 (pushR100s n []))⟩
  have hmod : (3 * n) % 3 = 0 := Nat.mul_mod_right 3 n
  have hdiv : (3 * n) / 3 = n := Nat.mul_div_cancel_left n (by decide)
  have hs : sys.stepMacro (s_fam n) = some s' := by
    simp [sys, stepMacro, s_fam, hmod, hdiv, s']
  refine ⟨rfl, s', 5 * n + 2, hs, by omega, ?_, ?_⟩
  · have hsw := sweep_C_triples n default ((1 : Fin 2) >> (0 : Fin 2) >> default)
    have hfin := ms_trans hsw (ms_mCL_10 _ default)
    simp only [evalListCounterCfg, s_fam, s', encL_nil, encR_nil, encL_LO,
      pow_add_list, ones_3q_eq, append_assoc_lb]
    simpa [encR_pushR1, encR_pushR0, encR_pushR100s, encR_nil, list_pow_one_lb, ListBlank.append] using hfin
  · refine Or.inl ⟨⟨(.LO, 3 * n), [], rfl, Or.inl ⟨[], by decide, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenL_eq]; omega

-- ============================================================================
-- Section 8: Remaining Audit Obligations & Goal Theorem
-- ============================================================================

private theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mCL, .mFR], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.LO], [.R0, .R1],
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
  | mCL => exact ⟨by decide, by decide, 2, fun _ _ => rfl⟩
  | mFR => exact ⟨by decide, by decide, 5, fun _ _ => rfl⟩

private theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := fun s hv =>
  ⟨mergedL_all s.L, mergedR_of_validR hv, anchoredL_all s.L, anchoredR_of_validR hv⟩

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
    Or.inl ⟨left_truly_nowhere_dense, orbit_nd_witness⟩,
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

end BusyBeaver.M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA.PriorGuarded
