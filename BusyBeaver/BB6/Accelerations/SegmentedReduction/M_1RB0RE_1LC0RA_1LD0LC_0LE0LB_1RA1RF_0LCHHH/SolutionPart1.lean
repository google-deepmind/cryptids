/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.SolutionPart0

/-!
# 5-Layer Finite-Box Lyapunov & Canonical 5-Mode Extremity Closure for `E1=232` (`SolutionPart1`)

Proves:
1. Exact 5-layer lexicographic rank `(z1, z2, z3, z4, z5)` strictly decreasing on all 88
   interior micro-steps (`s.l ≠ [] ∧ s.r ≠ []`), verified via kernel `decide` (`lyap5_all_ok`).
2. Well-founded interior termination (`interior_to_canon`): every interior state with
   `D172 s ≥ 0` reaches either a canonical 5-mode extremity (`IsCanonExt`) with `D172 ≥ 0`
   or a halting configuration.
3. Complete 5-mode canonical extremity closure (`canonical_ext_closed`), invoking the
   `List.rec` multi-step sweep `sweep_C1_Rempty` in the `R_F0` arm.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH

/-! ## 1. 5-Layer Finite-Box Lookup Tables & Recursive Moments -/

def c1 : Q172 → Bool → Bool → Bool → ℕ
  | .qA, false, false, false => 0
  | .qA, false, false, true => 0
  | .qA, false, true, false => 1
  | .qA, false, true, true => 1
  | .qA, true, false, false => 1
  | .qA, true, false, true => 1
  | .qA, true, true, false => 0
  | .qA, true, true, true => 0
  | .qB, false, false, false => 0
  | .qB, false, false, true => 1
  | .qB, false, true, false => 1
  | .qB, false, true, true => 1
  | .qB, true, false, false => 0
  | .qB, true, false, true => 1
  | .qB, true, true, false => 0
  | .qB, true, true, true => 0
  | .qC, false, false, false => 0
  | .qC, false, false, true => 1
  | .qC, false, true, false => 1
  | .qC, false, true, true => 0
  | .qC, true, false, false => 0
  | .qC, true, false, true => 1
  | .qC, true, true, false => 1
  | .qC, true, true, true => 0
  | .qD, false, false, false => 1
  | .qD, false, false, true => 1
  | .qD, false, true, false => 1
  | .qD, false, true, true => 0
  | .qD, true, false, false => 1
  | .qD, true, false, true => 1
  | .qD, true, true, false => 1
  | .qD, true, true, true => 0
  | .qE, false, false, false => 0
  | .qE, false, false, true => 0
  | .qE, false, true, false => 1
  | .qE, false, true, true => 1
  | .qE, true, false, false => 1
  | .qE, true, false, true => 1
  | .qE, true, true, false => 1
  | .qE, true, true, true => 1
  | .qF, false, false, false => 1
  | .qF, false, false, true => 1
  | .qF, false, true, false => 1
  | .qF, false, true, true => 1
  | .qF, true, false, false => 1
  | .qF, true, false, true => 1
  | .qF, true, true, false => 1
  | .qF, true, true, true => 1

def c2 : Q172 → Bool → Bool → Bool → ℕ
  | .qA, false, false, false => 3
  | .qA, false, false, true => 3
  | .qA, false, true, false => 1
  | .qA, false, true, true => 1
  | .qA, true, false, false => 1
  | .qA, true, false, true => 1
  | .qA, true, true, false => 3
  | .qA, true, true, true => 3
  | .qB, false, false, false => 1
  | .qB, false, false, true => 3
  | .qB, false, true, false => 1
  | .qB, false, true, true => 3
  | .qB, true, false, false => 1
  | .qB, true, false, true => 1
  | .qB, true, true, false => 3
  | .qB, true, true, true => 3
  | .qC, false, false, false => 1
  | .qC, false, false, true => 1
  | .qC, false, true, false => 1
  | .qC, false, true, true => 1
  | .qC, true, false, false => 1
  | .qC, true, false, true => 1
  | .qC, true, true, false => 1
  | .qC, true, true, true => 1
  | .qD, false, false, false => 3
  | .qD, false, false, true => 1
  | .qD, false, true, false => 3
  | .qD, false, true, true => 1
  | .qD, true, false, false => 3
  | .qD, true, false, true => 1
  | .qD, true, true, false => 3
  | .qD, true, true, true => 1
  | .qE, false, false, false => 3
  | .qE, false, false, true => 3
  | .qE, false, true, false => 1
  | .qE, false, true, true => 1
  | .qE, true, false, false => 2
  | .qE, true, false, true => 3
  | .qE, true, true, false => 2
  | .qE, true, true, true => 3
  | .qF, false, false, false => 3
  | .qF, false, false, true => 3
  | .qF, false, true, false => 3
  | .qF, false, true, true => 3
  | .qF, true, false, false => 0
  | .qF, true, false, true => 0
  | .qF, true, true, false => 0
  | .qF, true, true, true => 0

def c3 : Q172 → Bool → Bool → Bool → ℕ
  | .qA, false, false, false => 3
  | .qA, false, false, true => 3
  | .qA, false, true, false => 2
  | .qA, false, true, true => 2
  | .qA, true, false, false => 3
  | .qA, true, false, true => 3
  | .qA, true, true, false => 2
  | .qA, true, true, true => 2
  | .qB, false, false, false => 1
  | .qB, false, false, true => 3
  | .qB, false, true, false => 2
  | .qB, false, true, true => 3
  | .qB, true, false, false => 1
  | .qB, true, false, true => 3
  | .qB, true, true, false => 2
  | .qB, true, true, true => 2
  | .qC, false, false, false => 1
  | .qC, false, false, true => 1
  | .qC, false, true, false => 2
  | .qC, false, true, true => 2
  | .qC, true, false, false => 1
  | .qC, true, false, true => 1
  | .qC, true, true, false => 2
  | .qC, true, true, true => 2
  | .qD, false, false, false => 3
  | .qD, false, false, true => 1
  | .qD, false, true, false => 3
  | .qD, false, true, true => 2
  | .qD, true, false, false => 3
  | .qD, true, false, true => 1
  | .qD, true, true, false => 3
  | .qD, true, true, true => 2
  | .qE, false, false, false => 3
  | .qE, false, false, true => 3
  | .qE, false, true, false => 2
  | .qE, false, true, true => 2
  | .qE, true, false, false => 0
  | .qE, true, false, true => 3
  | .qE, true, true, false => 1
  | .qE, true, true, true => 3
  | .qF, false, false, false => 3
  | .qF, false, false, true => 3
  | .qF, false, true, false => 3
  | .qF, false, true, true => 3
  | .qF, true, false, false => 2
  | .qF, true, false, true => 2
  | .qF, true, true, false => 1
  | .qF, true, true, true => 1

def c4 : Q172 → Bool → Bool → Bool → ℕ
  | .qA, false, false, false => 1
  | .qA, false, false, true => 1
  | .qA, false, true, false => 1
  | .qA, false, true, true => 1
  | .qA, true, false, false => 1
  | .qA, true, false, true => 1
  | .qA, true, true, false => 1
  | .qA, true, true, true => 1
  | .qB, false, false, false => 1
  | .qB, false, false, true => 1
  | .qB, false, true, false => 1
  | .qB, false, true, true => 1
  | .qB, true, false, false => 1
  | .qB, true, false, true => 1
  | .qB, true, true, false => 1
  | .qB, true, true, true => 1
  | .qC, false, false, false => 1
  | .qC, false, false, true => 1
  | .qC, false, true, false => 1
  | .qC, false, true, true => 1
  | .qC, true, false, false => 1
  | .qC, true, false, true => 1
  | .qC, true, true, false => 1
  | .qC, true, true, true => 1
  | .qD, false, false, false => 1
  | .qD, false, false, true => 1
  | .qD, false, true, false => 1
  | .qD, false, true, true => 1
  | .qD, true, false, false => 1
  | .qD, true, false, true => 1
  | .qD, true, true, false => 1
  | .qD, true, true, true => 1
  | .qE, false, false, false => 1
  | .qE, false, false, true => 1
  | .qE, false, true, false => 1
  | .qE, false, true, true => 1
  | .qE, true, false, false => 1
  | .qE, true, false, true => 1
  | .qE, true, true, false => 1
  | .qE, true, true, true => 1
  | .qF, false, false, false => 1
  | .qF, false, false, true => 1
  | .qF, false, true, false => 1
  | .qF, false, true, true => 1
  | .qF, true, false, false => 0
  | .qF, true, false, true => 0
  | .qF, true, true, false => 0
  | .qF, true, true, true => 0

def c5 : Q172 → Bool → Bool → Bool → ℕ
  | .qA, false, false, false => 2
  | .qA, false, false, true => 2
  | .qA, false, true, false => 2
  | .qA, false, true, true => 2
  | .qA, true, false, false => 2
  | .qA, true, false, true => 2
  | .qA, true, true, false => 2
  | .qA, true, true, true => 2
  | .qB, false, false, false => 2
  | .qB, false, false, true => 2
  | .qB, false, true, false => 2
  | .qB, false, true, true => 2
  | .qB, true, false, false => 2
  | .qB, true, false, true => 2
  | .qB, true, true, false => 2
  | .qB, true, true, true => 2
  | .qC, false, false, false => 2
  | .qC, false, false, true => 2
  | .qC, false, true, false => 0
  | .qC, false, true, true => 2
  | .qC, true, false, false => 2
  | .qC, true, false, true => 2
  | .qC, true, true, false => 0
  | .qC, true, true, true => 2
  | .qD, false, false, false => 2
  | .qD, false, false, true => 2
  | .qD, false, true, false => 2
  | .qD, false, true, true => 2
  | .qD, true, false, false => 2
  | .qD, true, false, true => 2
  | .qD, true, true, false => 2
  | .qD, true, true, true => 2
  | .qE, false, false, false => 2
  | .qE, false, false, true => 2
  | .qE, false, true, false => 2
  | .qE, false, true, true => 2
  | .qE, true, false, false => 2
  | .qE, true, false, true => 2
  | .qE, true, true, false => 2
  | .qE, true, true, true => 2
  | .qF, false, false, false => 2
  | .qF, false, false, true => 2
  | .qF, false, true, false => 2
  | .qF, false, true, true => 2
  | .qF, true, false, false => 1
  | .qF, true, false, true => 1
  | .qF, true, true, false => 1
  | .qF, true, true, true => 1

/-- First moment of flips on `l` (nearest head at index `l.length`, far left blank at `0`). -/
def mflipsL (prev : Bool) : List Bool → ℕ
  | [] => 0
  | b :: rest => (if prev != b then rest.length + 1 else 0) + mflipsL b rest

/-- First moment of flips on `r` starting at boundary index `idx` (far right blank at `idx + r.length`). -/
def mflipsR (prev : Bool) (idx : ℕ) : List Bool → ℕ
  | [] => if prev then idx else 0
  | b :: rest => (if prev != b then idx else 0) + mflipsR b (idx + 1) rest

/-- First moment of `1`s on `l` (nearest head at index `l.length - 1`, far left at `0`). -/
def mOL : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then rest.length else 0) + mOL rest

/-- First moment of `1`s on `r` starting at index `idx`. -/
def mOR (idx : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then idx else 0) + mOR (idx + 1) rest

/-- Head bit of a list (defaulting to `false` on `[]`). -/
def headB : List Bool → Bool
  | [] => false
  | b :: _ => b

private def boxLen (s : State172) : ℕ := s.l.length + 1 + s.r.length

private def z1 (s : State172) : ℤ :=
  ((boxLen s + 2 : ℕ) : ℤ) - (flipsTot s.l s.hd s.r : ℤ) +
    ((2 * c1 s.q (headB s.l) s.hd (headB s.r) : ℕ) : ℤ)

private def z2 (s : State172) : ℤ :=
  ((2 * (boxLen s + 2) * (boxLen s + 2) : ℕ) : ℤ) -
    ((mflipsL s.hd s.l + mflipsR s.hd (s.l.length + 1) s.r : ℕ) : ℤ) +
    (2 * (c1 s.q (headB s.l) s.hd (headB s.r) : ℤ) - 1) * ((s.l.length + 1 : ℕ) : ℤ) +
    ((c2 s.q (headB s.l) s.hd (headB s.r) : ℕ) : ℤ)

private def z3 (s : State172) : ℤ :=
  ((2 * boxLen s : ℕ) : ℤ) + (ones s.l : ℤ) - (ones s.r : ℤ) - (s.l.length : ℤ) +
    ((c3 s.q (headB s.l) s.hd (headB s.r) : ℕ) : ℤ)

private def z4 (s : State172) : ℤ :=
  ((4 * (boxLen s + 2) * (boxLen s + 2) : ℕ) : ℤ) - 2 * (mOL s.l : ℤ) +
    2 * (mOR (s.l.length + 1) s.r : ℤ) +
    (s.l.length : ℤ) * ((s.l.length : ℤ) - 1) +
    (5 - 2 * (c3 s.q (headB s.l) s.hd (headB s.r) : ℤ)) * (s.l.length : ℤ) +
    ((c4 s.q (headB s.l) s.hd (headB s.r) : ℕ) : ℤ)

private def z5 (s : State172) : ℕ :=
  c5 s.q (headB s.l) s.hd (headB s.r)

/-! ## 2. Nonnegativity Bounds for `z1..z4` -/

private theorem flipsHalf_le_succ (prev : Bool) (xs : List Bool) :
    flipsHalf prev xs ≤ xs.length + 1 := by
  induction xs generalizing prev with
  | nil => cases prev <;> decide
  | cons b rest ih =>
    have hrec := ih b
    cases prev <;> cases b <;> simp [flipsHalf, bitDiff] at hrec ⊢ <;> omega

private theorem mflipsL_le (prev : Bool) (xs : List Bool) :
    mflipsL prev xs ≤ xs.length * (xs.length + 1) := by
  induction xs generalizing prev with
  | nil => simp [mflipsL]
  | cons b rest ih =>
    have hrec := ih b
    simp only [mflipsL, List.length_cons]
    have h1 : (if prev != b then rest.length + 1 else 0) ≤ rest.length + 1 := by
      cases prev <;> cases b <;> simp
    have hmul : rest.length * (rest.length + 1) + (rest.length + 1) =
        (rest.length + 1) * (rest.length + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : (rest.length + 1) * (rest.length + 1) ≤ (rest.length + 1) * (rest.length + 1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

private theorem mflipsR_le (prev : Bool) (idx : ℕ) (xs : List Bool) :
    mflipsR prev idx xs ≤ (idx + xs.length) * (xs.length + 1) := by
  induction xs generalizing prev idx with
  | nil =>
    cases prev <;> simp [mflipsR]
  | cons b rest ih =>
    have hrec := ih b (idx + 1)
    simp only [mflipsR, List.length_cons]
    have h1 : (if prev != b then idx else 0) ≤ idx + (rest.length + 1) := by
      split <;> omega
    have h2 : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
    rw [h2] at hrec
    have hmul : (idx + (rest.length + 1)) * (rest.length + 1) + (idx + (rest.length + 1)) =
        (idx + (rest.length + 1)) * (rest.length + 1 + 1) := by
      rw [← Nat.mul_succ]
    omega

private theorem ones_le_length (xs : List Bool) : ones xs ≤ xs.length := by
  induction xs with
  | nil => simp [ones]
  | cons b rest ih => cases b <;> simp [ones] <;> omega

private theorem mOL_le (xs : List Bool) : mOL xs ≤ xs.length * xs.length := by
  induction xs with
  | nil => simp [mOL]
  | cons b rest ih =>
    simp only [mOL, List.length_cons]
    have h1 : (if b then rest.length else 0) ≤ rest.length := by cases b <;> simp
    have h2 : rest.length * rest.length + rest.length ≤ (rest.length + 1) * (rest.length + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

private theorem c3_le_three (q : Q172) (l1 hd r1 : Bool) : c3 q l1 hd r1 ≤ 3 := by
  have hall :
      ([Q172.qA, .qB, .qC, .qD, .qE, .qF]).all (fun q =>
        ([false, true]).all (fun l1 =>
          ([false, true]).all (fun hd =>
            ([false, true]).all (fun r1 => decide (c3 q l1 hd r1 ≤ 3))))) = true := by
    decide
  have hq : q ∈ [Q172.qA, .qB, .qC, .qD, .qE, .qF] := by cases q <;> decide
  have hl1 : l1 ∈ [false, true] := by cases l1 <;> decide
  have hhd : hd ∈ [false, true] := by cases hd <;> decide
  have hr1 : r1 ∈ [false, true] := by cases r1 <;> decide
  rw [List.all_eq_true] at hall
  have h1 := hall q hq; rw [List.all_eq_true] at h1
  have h2 := h1 l1 hl1; rw [List.all_eq_true] at h2
  have h3 := h2 hd hhd; rw [List.all_eq_true] at h3
  exact of_decide_eq_true (h3 r1 hr1)

private theorem z1_nonneg (s : State172) : 0 ≤ z1 s := by
  unfold z1 boxLen flipsTot
  have h1 := flipsHalf_le_succ s.hd s.l
  have h2 := flipsHalf_le_succ s.hd s.r
  omega

private theorem z2_nonneg (s : State172) : 0 ≤ z2 s := by
  unfold z2 boxLen
  have hL := mflipsL_le s.hd s.l
  have hR := mflipsR_le s.hd (s.l.length + 1) s.r
  have hL2 : s.l.length * (s.l.length + 1) ≤ (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2mul : 2 * (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) =
      (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) +
      (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) := by
    rw [Nat.two_mul, Nat.add_mul]
  have hprod : -((s.l.length + 1 : ℕ) : ℤ) ≤
      (2 * (c1 s.q (headB s.l) s.hd (headB s.r) : ℤ) - 1) * ((s.l.length + 1 : ℕ) : ℤ) := by
    have : (-1 : ℤ) ≤ 2 * (c1 s.q (headB s.l) s.hd (headB s.r) : ℤ) - 1 := by omega
    have hmul := mul_le_mul_of_nonneg_right this (Int.natCast_nonneg (s.l.length + 1))
    simpa using hmul
  have hR_bound : mflipsL s.hd s.l + mflipsR s.hd (s.l.length + 1) s.r + (s.l.length + 1) ≤
      2 * (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) := by
    have h3 : (s.l.length + 1 + s.r.length) * (s.r.length + 1) + (s.l.length + 1) ≤
        (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) := by
      have hA : (s.l.length + 1 + s.r.length) * (s.r.length + 1) ≤
          (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hB : (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 1) +
          (s.l.length + 1 + s.r.length + 2) =
          (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) :=
        (Nat.mul_succ _ _).symm
      omega
    omega
  omega

private theorem z3_nonneg (s : State172) : 0 ≤ z3 s := by
  unfold z3 boxLen
  have h1 := ones_le_length s.r
  omega

private theorem z4_nonneg (s : State172) : 0 ≤ z4 s := by
  unfold z4 boxLen
  have hM := mOL_le s.l
  have hM2 : s.l.length * s.l.length ≤
      (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hc3 := c3_le_three s.q (headB s.l) s.hd (headB s.r)
  have hlin : -((s.l.length : ℕ) : ℤ) ≤
      (5 - 2 * (c3 s.q (headB s.l) s.hd (headB s.r) : ℤ)) * (s.l.length : ℤ) := by
    have : (-1 : ℤ) ≤ 5 - 2 * (c3 s.q (headB s.l) s.hd (headB s.r) : ℤ) := by omega
    have hmul := mul_le_mul_of_nonneg_right this (Int.natCast_nonneg s.l.length)
    simpa using hmul
  have hxx : (0 : ℤ) ≤ (s.l.length : ℤ) * ((s.l.length : ℤ) - 1) := by
    cases hx : s.l.length with
    | zero => simp
    | succ k =>
      have : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1 := by omega
      exact mul_nonneg (Int.natCast_nonneg _) this
  have h4mul : 4 * (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) =
      2 * ((s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2)) +
      2 * ((s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2)) := by
    have h : 4 * (s.l.length + 1 + s.r.length + 2) =
        2 * (s.l.length + 1 + s.r.length + 2) + 2 * (s.l.length + 1 + s.r.length + 2) := by omega
    rw [h, Nat.add_mul, Nat.mul_assoc]
  have hsq : s.l.length ≤ (s.l.length + 1 + s.r.length + 2) * (s.l.length + 1 + s.r.length + 2) := by
    have : 1 ≤ s.l.length + 1 + s.r.length + 2 := by omega
    calc s.l.length ≤ s.l.length + 1 + s.r.length + 2 := by omega
      _ = (s.l.length + 1 + s.r.length + 2) * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ this
  omega

/-! ## 3. Exact 1-Step Interior Algebraic Delta Lemmas & Decidable 5-Layer Check -/

private theorem bitDiff_symm (a b : Bool) : bitDiff a b = bitDiff b a := by
  cases a <;> cases b <;> rfl

private theorem flipsTot_int_R (l1 hd r1 w : Bool) (ls rs : List Bool) :
    (flipsTot (w :: l1 :: ls) r1 rs : ℤ) - (flipsTot (l1 :: ls) hd (r1 :: rs) : ℤ) =
      ((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) - ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ) := by
  simp only [flipsTot, flipsHalf]
  have h1 := bitDiff_symm w l1
  have h2 := bitDiff_symm hd l1
  have h3 := bitDiff_symm r1 w
  omega

private theorem flipsTot_int_L (l1 hd r1 w : Bool) (ls rs : List Bool) :
    (flipsTot ls l1 (w :: r1 :: rs) : ℤ) - (flipsTot (l1 :: ls) hd (r1 :: rs) : ℤ) =
      ((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) - ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ) := by
  simp only [flipsTot, flipsHalf]
  have h1 := bitDiff_symm hd l1
  omega

private theorem mflips_int_R (l1 hd r1 w : Bool) (ls rs : List Bool) :
    ((mflipsL r1 (w :: l1 :: ls) + mflipsR r1 (ls.length + 3) rs : ℕ) : ℤ) -
      ((mflipsL hd (l1 :: ls) + mflipsR hd (ls.length + 2) (r1 :: rs) : ℕ) : ℤ) =
      (((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) - ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) *
        ((ls.length + 2 : ℕ) : ℤ) -
        ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) := by
  simp only [mflipsL, mflipsR, List.length_cons]
  have hidx : ls.length + 2 + 1 = ls.length + 3 := rfl
  rw [hidx]
  cases l1 <;> cases hd <;> cases r1 <;> cases w <;> simp [bitDiff] <;> omega

private theorem mflips_int_L (l1 hd r1 w : Bool) (ls rs : List Bool) :
    ((mflipsL l1 ls + mflipsR l1 (ls.length + 1) (w :: r1 :: rs) : ℕ) : ℤ) -
      ((mflipsL hd (l1 :: ls) + mflipsR hd (ls.length + 2) (r1 :: rs) : ℕ) : ℤ) =
      (((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) - ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) *
        ((ls.length + 2 : ℕ) : ℤ) -
        ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) := by
  simp only [mflipsL, mflipsR]
  have hidx1 : ls.length + 1 + 1 = ls.length + 2 := rfl
  have hidx2 : ls.length + 1 + 1 + 1 = ls.length + 2 + 1 := rfl
  rw [hidx1, hidx2]
  cases l1 <;> cases hd <;> cases r1 <;> cases w <;> simp [bitDiff] <;> omega

private def bNat (b : Bool) : ℤ := if b then 1 else 0

/-- Decidable check of the 5-layer strict lexicographic decrease on ALL 88 interior transitions. -/
private def lyap5_edge_ok (q : Q172) (l1 hd r1 nb : Bool) : Bool :=
  match rule172 q hd with
  | none => true
  | some (w, true, nq) =>
    let dft : ℤ := (bitDiff l1 w + bitDiff w r1 : ℕ) - (bitDiff l1 hd + bitDiff hd r1 : ℕ)
    let dz1 : ℤ := -dft + 2 * ((c1 nq w r1 nb : ℤ) - (c1 q l1 hd r1 : ℤ))
    if dz1 < 0 then true
    else if dz1 > 0 then false
    else
      let dbl : ℤ := (bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)
      let dz2 : ℤ := dbl + (2 * (c1 nq w r1 nb : ℤ) - 1) + ((c2 nq w r1 nb : ℤ) - (c2 q l1 hd r1 : ℤ))
      if dz2 < 0 then true
      else if dz2 > 0 then false
      else
        let dz3 : ℤ := bNat w + bNat r1 - 1 + ((c3 nq w r1 nb : ℤ) - (c3 q l1 hd r1 : ℤ))
        if dz3 < 0 then true
        else if dz3 > 0 then false
        else
          let dz4 : ℤ := -2 * bNat r1 - 2 * (c3 nq w r1 nb : ℤ) + 5 +
            ((c4 nq w r1 nb : ℤ) - (c4 q l1 hd r1 : ℤ))
          if dz4 < 0 then true
          else if dz4 > 0 then false
          else decide (c5 nq w r1 nb < c5 q l1 hd r1)
  | some (w, false, nq) =>
    let dft : ℤ := (bitDiff l1 w + bitDiff w r1 : ℕ) - (bitDiff l1 hd + bitDiff hd r1 : ℕ)
    let dz1 : ℤ := -dft + 2 * ((c1 nq nb l1 w : ℤ) - (c1 q l1 hd r1 : ℤ))
    if dz1 < 0 then true
    else if dz1 > 0 then false
    else
      let dbl : ℤ := (bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)
      let dz2 : ℤ := dbl - (2 * (c1 nq nb l1 w : ℤ) - 1) + ((c2 nq nb l1 w : ℤ) - (c2 q l1 hd r1 : ℤ))
      if dz2 < 0 then true
      else if dz2 > 0 then false
      else
        let dz3 : ℤ := -bNat l1 - bNat w + 1 + ((c3 nq nb l1 w : ℤ) - (c3 q l1 hd r1 : ℤ))
        if dz3 < 0 then true
        else if dz3 > 0 then false
        else
          let dz4 : ℤ := 2 * (1 - bNat l1) + 2 * (c3 nq nb l1 w : ℤ) - 5 +
            ((c4 nq nb l1 w : ℤ) - (c4 q l1 hd r1 : ℤ))
          if dz4 < 0 then true
          else if dz4 > 0 then false
          else decide (c5 nq nb l1 w < c5 q l1 hd r1)

private theorem lyap5_all_ok :
    ([Q172.qA, .qB, .qC, .qD, .qE, .qF]).all (fun q =>
      ([false, true]).all (fun l1 =>
        ([false, true]).all (fun hd =>
          ([false, true]).all (fun r1 =>
            ([false, true]).all (fun nb => lyap5_edge_ok q l1 hd r1 nb))))) = true := by
  decide

private theorem lyap5_edge_holds (q : Q172) (l1 hd r1 nb : Bool) :
    lyap5_edge_ok q l1 hd r1 nb = true := by
  have h := lyap5_all_ok
  have hq : q ∈ [Q172.qA, .qB, .qC, .qD, .qE, .qF] := by cases q <;> decide
  have hl1 : l1 ∈ [false, true] := by cases l1 <;> decide
  have hhd : hd ∈ [false, true] := by cases hd <;> decide
  have hr1 : r1 ∈ [false, true] := by cases r1 <;> decide
  have hnb : nb ∈ [false, true] := by cases nb <;> decide
  rw [List.all_eq_true] at h
  have h1 := h q hq; rw [List.all_eq_true] at h1
  have h2 := h1 l1 hl1; rw [List.all_eq_true] at h2
  have h3 := h2 hd hhd; rw [List.all_eq_true] at h3
  have h4 := h3 r1 hr1; rw [List.all_eq_true] at h4
  exact h4 nb hnb

/-- 5-tuple lexicographic order on `ℕ × (ℕ × (ℕ × (ℕ × ℕ)))`. -/
private abbrev Rank5 := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))

private def rank5Rel : Rank5 → Rank5 → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))

private theorem rank5Rel_wf : WellFounded rank5Rel :=
  WellFounded.prod_lex lt_wfRel.wf
    (WellFounded.prod_lex lt_wfRel.wf
      (WellFounded.prod_lex lt_wfRel.wf
        (WellFounded.prod_lex lt_wfRel.wf lt_wfRel.wf)))

private def rank5 (s : State172) : Rank5 :=
  ((z1 s).toNat, ((z2 s).toNat, ((z3 s).toNat, ((z4 s).toNat, z5 s))))

private theorem int_toNat_lt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) : a.toNat < b.toNat := by
  omega

private theorem rank5_lt_of_int {s' s : State172}
    (h : z1 s' < z1 s ∨
      (z1 s' = z1 s ∧ (z2 s' < z2 s ∨
        (z2 s' = z2 s ∧ (z3 s' < z3 s ∨
          (z3 s' = z3 s ∧ (z4 s' < z4 s ∨
            (z4 s' = z4 s ∧ z5 s' < z5 s)))))))) :
    rank5Rel (rank5 s') (rank5 s) := by
  rcases h with h1 | ⟨e1, h2 | ⟨e2, h3 | ⟨e3, h4 | ⟨e4, h5⟩⟩⟩⟩
  · exact Prod.Lex.left _ _ (int_toNat_lt (z1_nonneg s') h1)
  · rw [rank5, rank5, e1]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ (int_toNat_lt (z2_nonneg s') h2))
  · rw [rank5, rank5, e1, e2]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ (int_toNat_lt (z3_nonneg s') h3)))
  · rw [rank5, rank5, e1, e2, e3]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
      (Prod.Lex.left _ _ (int_toNat_lt (z4_nonneg s') h4))))
  · rw [rank5, rank5, e1, e2, e3, e4]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h5)))

private theorem rank5_step_lt {s s' : State172}
    (hstep : step172 s = some s')
    (hl : s.l ≠ []) (hr : s.r ≠ [])
    (hl' : s'.l ≠ []) (hr' : s'.r ≠ []) :
    rank5Rel (rank5 s') (rank5 s) := by
  rcases s with ⟨q, hd, l, r⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons l1 ls =>
    cases r with
    | nil => exact absurd rfl hr
    | cons r1 rs =>
      unfold step172 at hstep
      cases hrul : rule172 q hd with
      | none => rw [hrul] at hstep; cases hstep
      | some triple =>
        rcases triple with ⟨w, dir, nq⟩
        rw [hrul] at hstep
        cases dir with
        | true =>
          simp only [popB, Option.some.injEq] at hstep
          subst hstep
          cases rs with
          | nil => exact absurd rfl hr'
          | cons r2 rs' =>
            have hpt : pushTrim w (l1 :: ls) = w :: l1 :: ls := by cases w <;> rfl
            have hedge := lyap5_edge_holds q l1 hd r1 r2
            unfold lyap5_edge_ok at hedge
            rw [hrul] at hedge
            dsimp only at hedge
            apply rank5_lt_of_int
            have hbox : boxLen ⟨nq, r1, pushTrim w (l1 :: ls), r2 :: rs'⟩ =
                boxLen ⟨q, hd, l1 :: ls, r1 :: r2 :: rs'⟩ := by
              rw [hpt]; unfold boxLen; simp; omega
            have hfl := flipsTot_int_R l1 hd r1 w ls (r2 :: rs')
            have hmf := mflips_int_R l1 hd r1 w ls (r2 :: rs')
            have hdz1 : z1 ⟨nq, r1, pushTrim w (l1 :: ls), r2 :: rs'⟩ -
                z1 ⟨q, hd, l1 :: ls, r1 :: r2 :: rs'⟩ =
                -(((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) - ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) +
                2 * ((c1 nq w r1 r2 : ℤ) - (c1 q l1 hd r1 : ℤ)) := by
              unfold z1
              rw [hbox, hpt]
              simp only [headB]
              omega
            by_cases h1lt : -(((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) -
                ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) +
                2 * ((c1 nq w r1 r2 : ℤ) - (c1 q l1 hd r1 : ℤ)) < 0
            · exact Or.inl (by omega)
            · by_cases h1gt : -(((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) -
                  ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) +
                  2 * ((c1 nq w r1 r2 : ℤ) - (c1 q l1 hd r1 : ℤ)) > 0
              · rw [if_neg h1lt, if_pos h1gt] at hedge; cases hedge
              · have h1eq : -(((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) -
                    ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) +
                    2 * ((c1 nq w r1 r2 : ℤ) - (c1 q l1 hd r1 : ℤ)) = 0 := by omega
                simp only [h1lt, h1gt, ↓reduceIte] at hedge
                refine Or.inr ⟨by omega, ?_⟩
                have hdz2 : z2 ⟨nq, r1, pushTrim w (l1 :: ls), r2 :: rs'⟩ -
                    z2 ⟨q, hd, l1 :: ls, r1 :: r2 :: rs'⟩ =
                    ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) +
                    (2 * (c1 nq w r1 r2 : ℤ) - 1) +
                    ((c2 nq w r1 r2 : ℤ) - (c2 q l1 hd r1 : ℤ)) := by
                  unfold z2
                  rw [hbox, hpt]
                  simp only [headB, List.length_cons]
                  have hlin : (((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) -
                      ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) =
                      2 * ((c1 nq w r1 r2 : ℤ) - (c1 q l1 hd r1 : ℤ)) := by omega
                  have hmf2 : ((mflipsL r1 (w :: l1 :: ls) + mflipsR r1 (ls.length + 3) (r2 :: rs') : ℕ) : ℤ) -
                      ((mflipsL hd (l1 :: ls) + mflipsR hd (ls.length + 2) (r1 :: r2 :: rs') : ℕ) : ℤ) =
                      2 * ((c1 nq w r1 r2 : ℤ) - (c1 q l1 hd r1 : ℤ)) * ((ls.length + 2 : ℕ) : ℤ) -
                      ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) := by
                    rw [hmf, hlin]
                  have halg : (2 * (c1 nq w r1 r2 : ℤ) - 1) * (((ls.length + 1 + 1 + 1 : ℕ) : ℤ)) -
                      (2 * (c1 q l1 hd r1 : ℤ) - 1) * (((ls.length + 1 + 1 : ℕ) : ℤ)) =
                      2 * ((c1 nq w r1 r2 : ℤ) - (c1 q l1 hd r1 : ℤ)) * ((ls.length + 2 : ℕ) : ℤ) +
                      (2 * (c1 nq w r1 r2 : ℤ) - 1) := by
                    push_cast; ring
                  have hidx1 : ls.length + 1 + 1 + 1 = ls.length + 3 := by omega
                  have hidx2 : ls.length + 1 + 1 = ls.length + 2 := by omega
                  rw [hidx1, hidx2] at *
                  linarith
                by_cases h2lt : ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) +
                    (2 * (c1 nq w r1 r2 : ℤ) - 1) +
                    ((c2 nq w r1 r2 : ℤ) - (c2 q l1 hd r1 : ℤ)) < 0
                · exact Or.inl (by omega)
                · by_cases h2gt : ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) +
                      (2 * (c1 nq w r1 r2 : ℤ) - 1) +
                      ((c2 nq w r1 r2 : ℤ) - (c2 q l1 hd r1 : ℤ)) > 0
                  · rw [if_neg h2lt, if_pos h2gt] at hedge; cases hedge
                  · simp only [h2lt, h2gt, ↓reduceIte] at hedge
                    refine Or.inr ⟨by omega, ?_⟩
                    have hdz3 : z3 ⟨nq, r1, pushTrim w (l1 :: ls), r2 :: rs'⟩ -
                        z3 ⟨q, hd, l1 :: ls, r1 :: r2 :: rs'⟩ =
                        bNat w + bNat r1 - 1 + ((c3 nq w r1 r2 : ℤ) - (c3 q l1 hd r1 : ℤ)) := by
                      unfold z3
                      rw [hbox, hpt]
                      simp only [headB, List.length_cons]
                      cases w <;> cases r1 <;> simp [ones, bNat] <;> omega
                    by_cases h3lt : bNat w + bNat r1 - 1 +
                        ((c3 nq w r1 r2 : ℤ) - (c3 q l1 hd r1 : ℤ)) < 0
                    · exact Or.inl (by omega)
                    · by_cases h3gt : bNat w + bNat r1 - 1 +
                          ((c3 nq w r1 r2 : ℤ) - (c3 q l1 hd r1 : ℤ)) > 0
                      · rw [if_neg h3lt, if_pos h3gt] at hedge; cases hedge
                      · have h3eq : bNat w + bNat r1 - 1 +
                            ((c3 nq w r1 r2 : ℤ) - (c3 q l1 hd r1 : ℤ)) = 0 := by omega
                        simp only [h3lt, h3gt, ↓reduceIte] at hedge
                        refine Or.inr ⟨by omega, ?_⟩
                        have hdz4 : z4 ⟨nq, r1, pushTrim w (l1 :: ls), r2 :: rs'⟩ -
                            z4 ⟨q, hd, l1 :: ls, r1 :: r2 :: rs'⟩ =
                            -2 * bNat r1 - 2 * (c3 nq w r1 r2 : ℤ) + 5 +
                            ((c4 nq w r1 r2 : ℤ) - (c4 q l1 hd r1 : ℤ)) := by
                          unfold z4
                          rw [hbox, hpt]
                          simp only [headB, List.length_cons, mOL, mOR]
                          have hmOL_w : ((if w then ls.length + 1 else 0 : ℕ) : ℤ) =
                              bNat w * ((ls.length : ℤ) + 1) := by
                            cases w <;> simp [bNat]
                          have hmOR_r1 : ((if r1 then ls.length + 1 + 1 else 0 : ℕ) : ℤ) =
                              bNat r1 * ((ls.length : ℤ) + 2) := by
                            cases r1 <;> (simp [bNat]; try omega)
                          have h3mul : (bNat w + bNat r1 - 1 + ((c3 nq w r1 r2 : ℤ) - (c3 q l1 hd r1 : ℤ))) *
                              ((ls.length : ℤ) + 1) = 0 := by rw [h3eq]; ring
                          simp only [Nat.cast_add]
                          rw [hmOL_w, hmOR_r1]
                          push_cast
                          have halg : (-2 * (bNat w * ((ls.length : ℤ) + 1)) - 2 * (bNat r1 * ((ls.length : ℤ) + 2)) +
                              (((ls.length : ℤ) + 1 + 1) * (((ls.length : ℤ) + 1 + 1) - 1) -
                                ((ls.length : ℤ) + 1) * (((ls.length : ℤ) + 1) - 1)) +
                              (5 - 2 * (c3 nq w r1 r2 : ℤ)) * ((ls.length : ℤ) + 1 + 1) -
                              (5 - 2 * (c3 q l1 hd r1 : ℤ)) * ((ls.length : ℤ) + 1)) =
                              -2 * ((bNat w + bNat r1 - 1 + ((c3 nq w r1 r2 : ℤ) - (c3 q l1 hd r1 : ℤ))) *
                                ((ls.length : ℤ) + 1)) +
                              (-2 * bNat r1 - 2 * (c3 nq w r1 r2 : ℤ) + 5) := by ring
                          linarith
                        by_cases h4lt : -2 * bNat r1 - 2 * (c3 nq w r1 r2 : ℤ) + 5 +
                            ((c4 nq w r1 r2 : ℤ) - (c4 q l1 hd r1 : ℤ)) < 0
                        · exact Or.inl (by omega)
                        · by_cases h4gt : -2 * bNat r1 - 2 * (c3 nq w r1 r2 : ℤ) + 5 +
                              ((c4 nq w r1 r2 : ℤ) - (c4 q l1 hd r1 : ℤ)) > 0
                          · rw [if_neg h4lt, if_pos h4gt] at hedge; cases hedge
                          · simp only [h4lt, h4gt, ↓reduceIte] at hedge
                            refine Or.inr ⟨by omega, ?_⟩
                            unfold z5
                            rw [hpt]
                            exact of_decide_eq_true hedge
        | false =>
          simp only [popB, Option.some.injEq] at hstep
          subst hstep
          cases ls with
          | nil => exact absurd rfl hl'
          | cons l2 ls' =>
            have hpt : pushTrim w (r1 :: rs) = w :: r1 :: rs := by cases w <;> rfl
            have hedge := lyap5_edge_holds q l1 hd r1 l2
            unfold lyap5_edge_ok at hedge
            rw [hrul] at hedge
            dsimp only at hedge
            apply rank5_lt_of_int
            have hbox : boxLen ⟨nq, l1, l2 :: ls', pushTrim w (r1 :: rs)⟩ =
                boxLen ⟨q, hd, l1 :: l2 :: ls', r1 :: rs⟩ := by
              rw [hpt]; unfold boxLen; simp; omega
            have hfl := flipsTot_int_L l1 hd r1 w (l2 :: ls') rs
            have hmf := mflips_int_L l1 hd r1 w (l2 :: ls') rs
            have hdz1 : z1 ⟨nq, l1, l2 :: ls', pushTrim w (r1 :: rs)⟩ -
                z1 ⟨q, hd, l1 :: l2 :: ls', r1 :: rs⟩ =
                -(((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) - ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) +
                2 * ((c1 nq l2 l1 w : ℤ) - (c1 q l1 hd r1 : ℤ)) := by
              unfold z1
              rw [hbox, hpt]
              simp only [headB]
              omega
            by_cases h1lt : -(((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) -
                ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) +
                2 * ((c1 nq l2 l1 w : ℤ) - (c1 q l1 hd r1 : ℤ)) < 0
            · exact Or.inl (by omega)
            · by_cases h1gt : -(((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) -
                  ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) +
                  2 * ((c1 nq l2 l1 w : ℤ) - (c1 q l1 hd r1 : ℤ)) > 0
              · rw [if_neg h1lt, if_pos h1gt] at hedge; cases hedge
              · have h1eq : -(((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) -
                    ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) +
                    2 * ((c1 nq l2 l1 w : ℤ) - (c1 q l1 hd r1 : ℤ)) = 0 := by omega
                simp only [h1lt, h1gt, ↓reduceIte] at hedge
                refine Or.inr ⟨by omega, ?_⟩
                have hdz2 : z2 ⟨nq, l1, l2 :: ls', pushTrim w (r1 :: rs)⟩ -
                    z2 ⟨q, hd, l1 :: l2 :: ls', r1 :: rs⟩ =
                    ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) -
                    (2 * (c1 nq l2 l1 w : ℤ) - 1) +
                    ((c2 nq l2 l1 w : ℤ) - (c2 q l1 hd r1 : ℤ)) := by
                  unfold z2
                  rw [hbox, hpt]
                  simp only [headB, List.length_cons]
                  have hlin : (((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) -
                      ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) =
                      2 * ((c1 nq l2 l1 w : ℤ) - (c1 q l1 hd r1 : ℤ)) := by omega
                  have hmf2 : ((mflipsL l1 (l2 :: ls') + mflipsR l1 (ls'.length + 2) (w :: r1 :: rs) : ℕ) : ℤ) -
                      ((mflipsL hd (l1 :: l2 :: ls') + mflipsR hd (ls'.length + 3) (r1 :: rs) : ℕ) : ℤ) =
                      2 * ((c1 nq l2 l1 w : ℤ) - (c1 q l1 hd r1 : ℤ)) * ((ls'.length + 3 : ℕ) : ℤ) -
                      ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) := by
                    have hmf' : ((mflipsL l1 (l2 :: ls') + mflipsR l1 ((l2 :: ls').length + 1) (w :: r1 :: rs) : ℕ) : ℤ) -
                        ((mflipsL hd (l1 :: l2 :: ls') + mflipsR hd ((l2 :: ls').length + 2) (r1 :: rs) : ℕ) : ℤ) =
                        (((bitDiff l1 w + bitDiff w r1 : ℕ) : ℤ) - ((bitDiff l1 hd + bitDiff hd r1 : ℕ) : ℤ)) *
                          (((l2 :: ls').length + 2 : ℕ) : ℤ) -
                          ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) := hmf
                    simp only [List.length_cons] at hmf'
                    rw [hmf', hlin]
                  have halg : (2 * (c1 nq l2 l1 w : ℤ) - 1) * (((ls'.length + 1 + 1 : ℕ) : ℤ)) -
                      (2 * (c1 q l1 hd r1 : ℤ) - 1) * (((ls'.length + 1 + 1 + 1 : ℕ) : ℤ)) =
                      2 * ((c1 nq l2 l1 w : ℤ) - (c1 q l1 hd r1 : ℤ)) * ((ls'.length + 3 : ℕ) : ℤ) -
                      (2 * (c1 nq l2 l1 w : ℤ) - 1) := by
                    push_cast; ring
                  have hidx1 : ls'.length + 1 + 1 + 1 = ls'.length + 3 := by omega
                  have hidx2 : ls'.length + 1 + 1 = ls'.length + 2 := by omega
                  rw [hidx1, hidx2] at *
                  linarith
                by_cases h2lt : ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) -
                    (2 * (c1 nq l2 l1 w : ℤ) - 1) +
                    ((c2 nq l2 l1 w : ℤ) - (c2 q l1 hd r1 : ℤ)) < 0
                · exact Or.inl (by omega)
                · by_cases h2gt : ((bitDiff l1 w : ℤ) - (bitDiff l1 hd : ℤ)) -
                      (2 * (c1 nq l2 l1 w : ℤ) - 1) +
                      ((c2 nq l2 l1 w : ℤ) - (c2 q l1 hd r1 : ℤ)) > 0
                  · rw [if_neg h2lt, if_pos h2gt] at hedge; cases hedge
                  · simp only [h2lt, h2gt, ↓reduceIte] at hedge
                    refine Or.inr ⟨by omega, ?_⟩
                    have hdz3 : z3 ⟨nq, l1, l2 :: ls', pushTrim w (r1 :: rs)⟩ -
                        z3 ⟨q, hd, l1 :: l2 :: ls', r1 :: rs⟩ =
                        -bNat l1 - bNat w + 1 + ((c3 nq l2 l1 w : ℤ) - (c3 q l1 hd r1 : ℤ)) := by
                      unfold z3
                      rw [hbox, hpt]
                      simp only [headB, List.length_cons]
                      cases l1 <;> cases w <;> simp [ones, bNat] <;> omega
                    by_cases h3lt : -bNat l1 - bNat w + 1 +
                        ((c3 nq l2 l1 w : ℤ) - (c3 q l1 hd r1 : ℤ)) < 0
                    · exact Or.inl (by omega)
                    · by_cases h3gt : -bNat l1 - bNat w + 1 +
                          ((c3 nq l2 l1 w : ℤ) - (c3 q l1 hd r1 : ℤ)) > 0
                      · rw [if_neg h3lt, if_pos h3gt] at hedge; cases hedge
                      · have h3eq : -bNat l1 - bNat w + 1 +
                            ((c3 nq l2 l1 w : ℤ) - (c3 q l1 hd r1 : ℤ)) = 0 := by omega
                        simp only [h3lt, h3gt, ↓reduceIte] at hedge
                        refine Or.inr ⟨by omega, ?_⟩
                        have hdz4 : z4 ⟨nq, l1, l2 :: ls', pushTrim w (r1 :: rs)⟩ -
                            z4 ⟨q, hd, l1 :: l2 :: ls', r1 :: rs⟩ =
                            2 * (1 - bNat l1) + 2 * (c3 nq l2 l1 w : ℤ) - 5 +
                            ((c4 nq l2 l1 w : ℤ) - (c4 q l1 hd r1 : ℤ)) := by
                          unfold z4
                          rw [hbox, hpt]
                          simp only [headB, List.length_cons, mOL, mOR]
                          have hmOL_l1 : ((if l1 then ls'.length + 1 else 0 : ℕ) : ℤ) =
                              bNat l1 * ((ls'.length : ℤ) + 1) := by
                            cases l1 <;> simp [bNat]
                          have hmOR_w : ((if w then ls'.length + 1 + 1 else 0 : ℕ) : ℤ) =
                              bNat w * ((ls'.length : ℤ) + 2) := by
                            cases w <;> (simp [bNat]; try omega)
                          have h3mul : (-bNat l1 - bNat w + 1 + ((c3 nq l2 l1 w : ℤ) - (c3 q l1 hd r1 : ℤ))) *
                              ((ls'.length : ℤ) + 2) = 0 := by rw [h3eq]; ring
                          simp only [Nat.cast_add]
                          rw [hmOL_l1, hmOR_w]
                          push_cast
                          have halg : (2 * (bNat l1 * ((ls'.length : ℤ) + 1)) + 2 * (bNat w * ((ls'.length : ℤ) + 2)) +
                              (((ls'.length : ℤ) + 1) * (((ls'.length : ℤ) + 1) - 1) -
                                ((ls'.length : ℤ) + 1 + 1) * (((ls'.length : ℤ) + 1 + 1) - 1)) +
                              (5 - 2 * (c3 nq l2 l1 w : ℤ)) * ((ls'.length : ℤ) + 1) -
                              (5 - 2 * (c3 q l1 hd r1 : ℤ)) * ((ls'.length : ℤ) + 1 + 1)) =
                              -2 * ((-bNat l1 - bNat w + 1 + ((c3 nq l2 l1 w : ℤ) - (c3 q l1 hd r1 : ℤ))) *
                                ((ls'.length : ℤ) + 2)) +
                              (2 * (1 - bNat l1) + 2 * (c3 nq l2 l1 w : ℤ) - 5) := by ring
                          linarith
                        by_cases h4lt : 2 * (1 - bNat l1) + 2 * (c3 nq l2 l1 w : ℤ) - 5 +
                            ((c4 nq l2 l1 w : ℤ) - (c4 q l1 hd r1 : ℤ)) < 0
                        · exact Or.inl (by omega)
                        · by_cases h4gt : 2 * (1 - bNat l1) + 2 * (c3 nq l2 l1 w : ℤ) - 5 +
                              ((c4 nq l2 l1 w : ℤ) - (c4 q l1 hd r1 : ℤ)) > 0
                          · rw [if_neg h4lt, if_pos h4gt] at hedge; cases hedge
                          · simp only [h4lt, h4gt, ↓reduceIte] at hedge
                            refine Or.inr ⟨by omega, ?_⟩
                            unfold z5
                            rw [hpt]
                            exact of_decide_eq_true hedge

/-! ## 4. Canonical 5-Mode Extremity Collapse & Closure -/

/-- Canonical 5-mode extremity predicate: `L_E0, L_E1, L_B1` (`l = []`) and `R_B0, R_F0` (`r = []`). -/
def IsCanonExt (s : State172) : Prop :=
  (s.l = [] ∧ s.q = .qE ∧ s.hd = false) ∨
  (s.l = [] ∧ s.q = .qE ∧ s.hd = true) ∨
  (s.l = [] ∧ s.q = .qB ∧ s.hd = true) ∨
  (s.r = [] ∧ s.q = .qB ∧ s.hd = false) ∨
  (s.r = [] ∧ s.q = .qF ∧ s.hd = false)

private theorem star_of_step {s s' : State172} (h : step172 s = some s') :
    ReachesStar tm172 (enc172 s) (enc172 s') :=
  ReachesPlus.to_star (step172_reachesPlus h)

private theorem collapse_L_exit (q : Q172) (hd : Bool) (r : List Bool)
    (hq : q ≠ .qA) (hD : D172 ⟨q, hd, [], r⟩ ≥ 0) :
    ∃ cfg', ReachesStar tm172 (enc172 ⟨q, hd, [], r⟩) cfg' ∧
      ((∃ s', D172 s' ≥ 0 ∧ IsCanonExt s' ∧ cfg' = enc172 s') ∨
        (step tm172 cfg').isNone) := by
  cases q with
  | qA => exact absurd rfl hq
  | qE =>
    cases hd with
    | false =>
      exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm172 _),
        Or.inl ⟨⟨.qE, false, [], r⟩, hD, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩⟩
    | true =>
      exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm172 _),
        Or.inl ⟨⟨.qE, true, [], r⟩, hD, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), rfl⟩⟩
  | qB =>
    cases hd with
    | true =>
      exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm172 _),
        Or.inl ⟨⟨.qB, true, [], r⟩, hD, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), rfl⟩⟩
    | false =>
      have h1 : step172 ⟨.qB, false, [], r⟩ = some ⟨.qC, false, [], pushTrim true r⟩ := rfl
      have h2 : step172 ⟨.qC, false, [], pushTrim true r⟩ =
          some ⟨.qD, false, [], pushTrim true (pushTrim true r)⟩ := rfl
      have h3 : step172 ⟨.qD, false, [], pushTrim true (pushTrim true r)⟩ =
          some ⟨.qE, false, [], pushTrim false (pushTrim true (pushTrim true r))⟩ := rfl
      have hD3 := le_trans (le_trans (le_trans hD (D172_step_le h1)) (D172_step_le h2)) (D172_step_le h3)
      exact ⟨_, ReachesStar.trans (star_of_step h1) (ReachesStar.trans (star_of_step h2) (star_of_step h3)),
        Or.inl ⟨_, hD3, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩⟩
  | qC =>
    cases hd with
    | false =>
      have h1 : step172 ⟨.qC, false, [], r⟩ = some ⟨.qD, false, [], pushTrim true r⟩ := rfl
      have h2 : step172 ⟨.qD, false, [], pushTrim true r⟩ =
          some ⟨.qE, false, [], pushTrim false (pushTrim true r)⟩ := rfl
      exact ⟨_, ReachesStar.trans (star_of_step h1) (star_of_step h2),
        Or.inl ⟨_, le_trans (le_trans hD (D172_step_le h1)) (D172_step_le h2), Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩⟩
    | true =>
      have h1 : step172 ⟨.qC, true, [], r⟩ = some ⟨.qC, false, [], pushTrim false r⟩ := rfl
      have h2 : step172 ⟨.qC, false, [], pushTrim false r⟩ =
          some ⟨.qD, false, [], pushTrim true (pushTrim false r)⟩ := rfl
      have h3 : step172 ⟨.qD, false, [], pushTrim true (pushTrim false r)⟩ =
          some ⟨.qE, false, [], pushTrim false (pushTrim true (pushTrim false r))⟩ := rfl
      have hD3 := le_trans (le_trans (le_trans hD (D172_step_le h1)) (D172_step_le h2)) (D172_step_le h3)
      exact ⟨_, ReachesStar.trans (star_of_step h1) (ReachesStar.trans (star_of_step h2) (star_of_step h3)),
        Or.inl ⟨_, hD3, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩⟩
  | qD =>
    cases hd with
    | false =>
      have h1 : step172 ⟨.qD, false, [], r⟩ = some ⟨.qE, false, [], pushTrim false r⟩ := rfl
      exact ⟨_, star_of_step h1,
        Or.inl ⟨_, le_trans hD (D172_step_le h1), Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩⟩
    | true =>
      have h1 : step172 ⟨.qD, true, [], r⟩ = some ⟨.qB, false, [], pushTrim false r⟩ := rfl
      have h2 : step172 ⟨.qB, false, [], pushTrim false r⟩ =
          some ⟨.qC, false, [], pushTrim true (pushTrim false r)⟩ := rfl
      have h3 : step172 ⟨.qC, false, [], pushTrim true (pushTrim false r)⟩ =
          some ⟨.qD, false, [], pushTrim true (pushTrim true (pushTrim false r))⟩ := rfl
      have h4 : step172 ⟨.qD, false, [], pushTrim true (pushTrim true (pushTrim false r))⟩ =
          some ⟨.qE, false, [], pushTrim false (pushTrim true (pushTrim true (pushTrim false r)))⟩ := rfl
      have hD4 := le_trans (le_trans (le_trans (le_trans hD (D172_step_le h1)) (D172_step_le h2)) (D172_step_le h3)) (D172_step_le h4)
      exact ⟨_, ReachesStar.trans (star_of_step h1) (ReachesStar.trans (star_of_step h2)
        (ReachesStar.trans (star_of_step h3) (star_of_step h4))),
        Or.inl ⟨_, hD4, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩⟩
  | qF =>
    cases hd with
    | true =>
      exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm172 _),
        Or.inr (step172_halt ⟨.qF, true, [], r⟩ rfl)⟩
    | false =>
      have h1 : step172 ⟨.qF, false, [], r⟩ = some ⟨.qC, false, [], pushTrim false r⟩ := rfl
      have h2 : step172 ⟨.qC, false, [], pushTrim false r⟩ =
          some ⟨.qD, false, [], pushTrim true (pushTrim false r)⟩ := rfl
      have h3 : step172 ⟨.qD, false, [], pushTrim true (pushTrim false r)⟩ =
          some ⟨.qE, false, [], pushTrim false (pushTrim true (pushTrim false r))⟩ := rfl
      have hD3 := le_trans (le_trans (le_trans hD (D172_step_le h1)) (D172_step_le h2)) (D172_step_le h3)
      exact ⟨_, ReachesStar.trans (star_of_step h1) (ReachesStar.trans (star_of_step h2) (star_of_step h3)),
        Or.inl ⟨_, hD3, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩⟩

private theorem collapse_R_exit (q : Q172) (hd : Bool) (l : List Bool)
    (hqC : q ≠ .qC) (hqD : q ≠ .qD) (hD : D172 ⟨q, hd, l, []⟩ ≥ 0) :
    ∃ cfg', ReachesStar tm172 (enc172 ⟨q, hd, l, []⟩) cfg' ∧
      ((∃ s', D172 s' ≥ 0 ∧ IsCanonExt s' ∧ cfg' = enc172 s') ∨
        (step tm172 cfg').isNone) := by
  cases q with
  | qC => exact absurd rfl hqC
  | qD => exact absurd rfl hqD
  | qB =>
    cases hd with
    | false =>
      exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm172 _),
        Or.inl ⟨⟨.qB, false, l, []⟩, hD, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl⟩⟩
    | true =>
      have h1 : step172 ⟨.qB, true, l, []⟩ = some ⟨.qA, false, pushTrim false l, []⟩ := rfl
      have h2 : step172 ⟨.qA, false, pushTrim false l, []⟩ =
          some ⟨.qB, false, pushTrim true (pushTrim false l), []⟩ := rfl
      exact ⟨_, ReachesStar.trans (star_of_step h1) (star_of_step h2),
        Or.inl ⟨_, le_trans (le_trans hD (D172_step_le h1)) (D172_step_le h2),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl⟩⟩
  | qA =>
    cases hd with
    | false =>
      have h1 : step172 ⟨.qA, false, l, []⟩ = some ⟨.qB, false, pushTrim true l, []⟩ := rfl
      exact ⟨_, star_of_step h1,
        Or.inl ⟨_, le_trans hD (D172_step_le h1), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl⟩⟩
    | true =>
      have h1 : step172 ⟨.qA, true, l, []⟩ = some ⟨.qE, false, pushTrim false l, []⟩ := rfl
      have h2 : step172 ⟨.qE, false, pushTrim false l, []⟩ =
          some ⟨.qA, false, pushTrim true (pushTrim false l), []⟩ := rfl
      have h3 : step172 ⟨.qA, false, pushTrim true (pushTrim false l), []⟩ =
          some ⟨.qB, false, pushTrim true (pushTrim true (pushTrim false l)), []⟩ := rfl
      have hD3 := le_trans (le_trans (le_trans hD (D172_step_le h1)) (D172_step_le h2)) (D172_step_le h3)
      exact ⟨_, ReachesStar.trans (star_of_step h1) (ReachesStar.trans (star_of_step h2) (star_of_step h3)),
        Or.inl ⟨_, hD3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl⟩⟩
  | qE =>
    cases hd with
    | false =>
      have h1 : step172 ⟨.qE, false, l, []⟩ = some ⟨.qA, false, pushTrim true l, []⟩ := rfl
      have h2 : step172 ⟨.qA, false, pushTrim true l, []⟩ =
          some ⟨.qB, false, pushTrim true (pushTrim true l), []⟩ := rfl
      exact ⟨_, ReachesStar.trans (star_of_step h1) (star_of_step h2),
        Or.inl ⟨_, le_trans (le_trans hD (D172_step_le h1)) (D172_step_le h2),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl⟩⟩
    | true =>
      have h1 : step172 ⟨.qE, true, l, []⟩ = some ⟨.qF, false, pushTrim true l, []⟩ := rfl
      exact ⟨_, star_of_step h1,
        Or.inl ⟨_, le_trans hD (D172_step_le h1), Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))), rfl⟩⟩
  | qF =>
    cases hd with
    | false =>
      exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm172 _),
        Or.inl ⟨⟨.qF, false, l, []⟩, hD, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))), rfl⟩⟩
    | true =>
      exact ⟨_, ReachesIn.to_star (ReachesIn.zero tm172 _),
        Or.inr (step172_halt ⟨.qF, true, l, []⟩ rfl)⟩

private theorem step_exit_L_ne_qA {s s' : State172} (h : step172 s = some s')
    (hl : s.l ≠ []) (hl' : s'.l = []) : s'.q ≠ .qA := by
  rcases s with ⟨q, hd, l, r⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons l1 ls =>
    cases q <;> cases hd <;> simp [step172, rule172, pushTrim, popB] at h
    all_goals (subst h; simp at hl' ⊢)

private theorem step_exit_R_ne_qC_qD {s s' : State172} (h : step172 s = some s')
    (hr : s.r ≠ []) (hr' : s'.r = []) : s'.q ≠ .qC ∧ s'.q ≠ .qD := by
  rcases s with ⟨q, hd, l, r⟩
  cases r with
  | nil => exact absurd rfl hr
  | cons r1 rs =>
    cases q <;> cases hd <;> simp [step172, rule172, pushTrim, popB] at h
    all_goals (subst h; simp at hr' ⊢)

/-- Every interior state (`s.l ≠ [] ∧ s.r ≠ []`) with `D172 s ≥ 0` reaches either a canonical
5-mode extremity (`IsCanonExt`) with `D172 ≥ 0` or a halting configuration. -/
theorem interior_to_canon (s : State172) (hl : s.l ≠ []) (hr : s.r ≠ []) (hD : D172 s ≥ 0) :
    ∃ cfg', ReachesStar tm172 (enc172 s) cfg' ∧
      ((∃ s', D172 s' ≥ 0 ∧ IsCanonExt s' ∧ cfg' = enc172 s') ∨
        (step tm172 cfg').isNone) := by
  induction hrk : rank5 s using rank5Rel_wf.induction generalizing s with
  | h rk ih =>
    cases hst : step172 s with
    | none =>
      exact ⟨enc172 s, ReachesIn.to_star (ReachesIn.zero tm172 _),
        Or.inr (step172_halt s hst)⟩
    | some s' =>
      have hD' : D172 s' ≥ 0 := le_trans hD (D172_step_le hst)
      have h1 : ReachesStar tm172 (enc172 s) (enc172 s') := star_of_step hst
      cases hl' : s'.l with
      | nil =>
        have hneA := step_exit_L_ne_qA hst hl hl'
        rcases s' with ⟨q', hd', l', r'⟩
        simp only at hl' hneA
        subst hl'
        obtain ⟨cfg', hcol, hres⟩ := collapse_L_exit q' hd' r' hneA hD'
        exact ⟨cfg', ReachesStar.trans h1 hcol, hres⟩
      | cons l1' ls' =>
        cases hr' : s'.r with
        | nil =>
          have ⟨hneC, hneD⟩ := step_exit_R_ne_qC_qD hst hr hr'
          rcases s' with ⟨q', hd', l', r'⟩
          simp only at hr' hneC hneD
          subst hr'
          obtain ⟨cfg', hcol, hres⟩ := collapse_R_exit q' hd' l' hneC hneD hD'
          exact ⟨cfg', ReachesStar.trans h1 hcol, hres⟩
        | cons r1' rs' =>
          have hlt : rank5Rel (rank5 s') rk := by
            rw [← hrk]
            exact rank5_step_lt hst hl hr (by simp [hl']) (by simp [hr'])
          obtain ⟨cfg', hstar, hres⟩ := ih (rank5 s') hlt s' (by simp [hl']) (by simp [hr']) hD' rfl
          exact ⟨cfg', ReachesStar.trans h1 hstar, hres⟩

/-- Complete 5-mode canonical extremity closure (`≥ 1` raw TM step from every valid canonical extremity). -/
theorem canonical_ext_closed (s : State172) (hc : IsCanonExt s) (hD : D172 s ≥ 0) :
    ∃ cfg', ((enc172 s) [tm172]⊢⁺ cfg') ∧
      ((∃ s', D172 s' ≥ 0 ∧ IsCanonExt s' ∧ cfg' = enc172 s') ∨
        (step tm172 cfg').isNone) := by
  rcases s with ⟨q, hd, l, r⟩
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- Mode 1: L_E0 = (qE, false, [], r) -> 1RA
    have h1 : step172 ⟨.qE, false, [], r⟩ = some ⟨.qA, (popB r).1, [true], (popB r).2⟩ := rfl
    have hD1 := le_trans hD (D172_step_le h1)
    have hp1 := step172_reachesPlus h1
    cases r with
    | nil =>
      obtain ⟨cfg', hcol, hres⟩ := collapse_R_exit .qA false [true] (by decide) (by decide) hD1
      exact ⟨cfg', ReachesPlus.trans_star hp1 hcol, hres⟩
    | cons r1 rs =>
      cases rs with
      | nil =>
        obtain ⟨cfg', hcol, hres⟩ := collapse_R_exit .qA r1 [true] (by decide) (by decide) hD1
        exact ⟨cfg', ReachesPlus.trans_star hp1 hcol, hres⟩
      | cons r2 rs' =>
        obtain ⟨cfg', hint, hres⟩ :=
          interior_to_canon ⟨.qA, r1, [true], r2 :: rs'⟩ (by simp) (by simp) hD1
        exact ⟨cfg', ReachesPlus.trans_star hp1 hint, hres⟩
  · -- Mode 2: L_E1 = (qE, true, [], r) -> 1RF
    have h1 : step172 ⟨.qE, true, [], r⟩ = some ⟨.qF, (popB r).1, [true], (popB r).2⟩ := rfl
    have hD1 := le_trans hD (D172_step_le h1)
    have hp1 := step172_reachesPlus h1
    cases r with
    | nil =>
      obtain ⟨cfg', hcol, hres⟩ := collapse_R_exit .qF false [true] (by decide) (by decide) hD1
      exact ⟨cfg', ReachesPlus.trans_star hp1 hcol, hres⟩
    | cons r1 rs =>
      cases rs with
      | nil =>
        obtain ⟨cfg', hcol, hres⟩ := collapse_R_exit .qF r1 [true] (by decide) (by decide) hD1
        exact ⟨cfg', ReachesPlus.trans_star hp1 hcol, hres⟩
      | cons r2 rs' =>
        obtain ⟨cfg', hint, hres⟩ :=
          interior_to_canon ⟨.qF, r1, [true], r2 :: rs'⟩ (by simp) (by simp) hD1
        exact ⟨cfg', ReachesPlus.trans_star hp1 hint, hres⟩
  · -- Mode 3: L_B1 = (qB, true, [], r) -> 0RA (pushTrim false [] = [])
    have h1 : step172 ⟨.qB, true, [], r⟩ = some ⟨.qA, (popB r).1, [], (popB r).2⟩ := rfl
    have hD1 := le_trans hD (D172_step_le h1)
    have hp1 := step172_reachesPlus h1
    cases r with
    | nil =>
      have h2 : step172 ⟨.qA, false, [], []⟩ = some ⟨.qB, false, [true], []⟩ := rfl
      exact ⟨_, ReachesPlus.trans hp1 (step172_reachesPlus h2),
        Or.inl ⟨_, le_trans hD1 (D172_step_le h2), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), rfl⟩⟩
    | cons r1 rs =>
      cases r1 with
      | true =>
        -- A1 -> 0RE at l = []
        have h2 : step172 ⟨.qA, true, [], rs⟩ = some ⟨.qE, (popB rs).1, [], (popB rs).2⟩ := rfl
        have hD2 := le_trans hD1 (D172_step_le h2)
        have hp2 := ReachesPlus.trans hp1 (step172_reachesPlus h2)
        cases hb : (popB rs).1 with
        | false =>
          exact ⟨_, hp2, Or.inl ⟨_, hD2, Or.inl ⟨rfl, rfl, hb⟩, rfl⟩⟩
        | true =>
          exact ⟨_, hp2, Or.inl ⟨_, hD2, Or.inr (Or.inl ⟨rfl, rfl, hb⟩), rfl⟩⟩
      | false =>
        -- A0 -> 1RB pushes [true] to l
        have h2 : step172 ⟨.qA, false, [], rs⟩ = some ⟨.qB, (popB rs).1, [true], (popB rs).2⟩ := rfl
        have hD2 := le_trans hD1 (D172_step_le h2)
        have hp2 := ReachesPlus.trans hp1 (step172_reachesPlus h2)
        cases rs with
        | nil =>
          obtain ⟨cfg', hcol, hres⟩ := collapse_R_exit .qB false [true] (by decide) (by decide) hD2
          exact ⟨cfg', ReachesPlus.trans_star hp2 hcol, hres⟩
        | cons r2 rs' =>
          cases rs' with
          | nil =>
            obtain ⟨cfg', hcol, hres⟩ := collapse_R_exit .qB r2 [true] (by decide) (by decide) hD2
            exact ⟨cfg', ReachesPlus.trans_star hp2 hcol, hres⟩
          | cons r3 rs'' =>
            obtain ⟨cfg', hint, hres⟩ :=
              interior_to_canon ⟨.qB, r2, [true], r3 :: rs''⟩ (by simp) (by simp) hD2
            exact ⟨cfg', ReachesPlus.trans_star hp2 hint, hres⟩
  · -- Mode 4: R_B0 = (qB, false, l, []) -> 1LC
    have h1 : step172 ⟨.qB, false, l, []⟩ = some ⟨.qC, (popB l).1, (popB l).2, [true]⟩ := rfl
    have hD1 := le_trans hD (D172_step_le h1)
    have hp1 := step172_reachesPlus h1
    cases l with
    | nil =>
      obtain ⟨cfg', hcol, hres⟩ := collapse_L_exit .qC false [true] (by decide) hD1
      exact ⟨cfg', ReachesPlus.trans_star hp1 hcol, hres⟩
    | cons l1 ls =>
      cases ls with
      | nil =>
        obtain ⟨cfg', hcol, hres⟩ := collapse_L_exit .qC l1 [true] (by decide) hD1
        exact ⟨cfg', ReachesPlus.trans_star hp1 hcol, hres⟩
      | cons l2 ls' =>
        obtain ⟨cfg', hint, hres⟩ :=
          interior_to_canon ⟨.qC, l1, l2 :: ls', [true]⟩ (by simp) (by simp) hD1
        exact ⟨cfg', ReachesPlus.trans_star hp1 hint, hres⟩
  · -- Mode 5: R_F0 = (qF, false, l, []) -> 0LC, invoking `sweep_C1_Rempty` on `true :: ls`
    have h1 : step172 ⟨.qF, false, l, []⟩ = some ⟨.qC, (popB l).1, (popB l).2, []⟩ := rfl
    have hD1 := le_trans hD (D172_step_le h1)
    have hp1 := step172_reachesPlus h1
    cases l with
    | nil =>
      obtain ⟨cfg', hcol, hres⟩ := collapse_L_exit .qC false [] (by decide) hD1
      exact ⟨cfg', ReachesPlus.trans_star hp1 hcol, hres⟩
    | cons l1 ls =>
      cases l1 with
      | false =>
        -- (qC, false, ls, []) -> C0 -> 1LD pushes [true] to r
        have h2 : step172 ⟨.qC, false, ls, []⟩ = some ⟨.qD, (popB ls).1, (popB ls).2, [true]⟩ := rfl
        have hD2 := le_trans hD1 (D172_step_le h2)
        have hp2 := ReachesPlus.trans hp1 (step172_reachesPlus h2)
        cases ls with
        | nil =>
          obtain ⟨cfg', hcol, hres⟩ := collapse_L_exit .qD false [true] (by decide) hD2
          exact ⟨cfg', ReachesPlus.trans_star hp2 hcol, hres⟩
        | cons l2 ls' =>
          cases ls' with
          | nil =>
            obtain ⟨cfg', hcol, hres⟩ := collapse_L_exit .qD l2 [true] (by decide) hD2
            exact ⟨cfg', ReachesPlus.trans_star hp2 hcol, hres⟩
          | cons l3 ls'' =>
            obtain ⟨cfg', hint, hres⟩ :=
              interior_to_canon ⟨.qD, l2, l3 :: ls'', [true]⟩ (by simp) (by simp) hD2
            exact ⟨cfg', ReachesPlus.trans_star hp2 hint, hres⟩
      | true =>
        -- (qC, true, ls, []): invoke structural `List.rec` multi-step sweep `sweep_C1_Rempty ls`!
        obtain ⟨l', hsw, hDsw⟩ := sweep_C1_Rempty ls
        have hD2 := le_trans hD1 hDsw
        have hp2 := ReachesPlus.trans hp1 hsw
        have h3 : step172 ⟨.qC, false, l', []⟩ = some ⟨.qD, (popB l').1, (popB l').2, [true]⟩ := rfl
        have hD3 := le_trans hD2 (D172_step_le h3)
        have hp3 := ReachesPlus.trans hp2 (step172_reachesPlus h3)
        cases l' with
        | nil =>
          obtain ⟨cfg', hcol, hres⟩ := collapse_L_exit .qD false [true] (by decide) hD3
          exact ⟨cfg', ReachesPlus.trans_star hp3 hcol, hres⟩
        | cons l2 ls' =>
          cases ls' with
          | nil =>
            obtain ⟨cfg', hcol, hres⟩ := collapse_L_exit .qD l2 [true] (by decide) hD3
            exact ⟨cfg', ReachesPlus.trans_star hp3 hcol, hres⟩
          | cons l3 ls'' =>
            obtain ⟨cfg', hint, hres⟩ :=
              interior_to_canon ⟨.qD, l2, l3 :: ls'', [true]⟩ (by simp) (by simp) hD3
            exact ⟨cfg', ReachesPlus.trans_star hp3 hint, hres⟩

end BusyBeaver.M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH
