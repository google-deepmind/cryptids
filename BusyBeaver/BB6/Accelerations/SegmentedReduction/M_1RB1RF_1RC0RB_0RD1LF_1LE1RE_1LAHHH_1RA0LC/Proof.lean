/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.WordRunStack`
and defines `target_tm` for `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LAHHH_1RA0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Eight boundary-aligned head modes of Holdout `#609` (`1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC`). -/
inductive SegMode where
  | mAR
  | mB
  | mCR
  | mDR
  | mFR
  | mAL
  | mCL
  | mFL
deriving DecidableEq, Repr

/-- Left half-tape parameterized one-run word `1^(m + 1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

/-- Left half-tape token word: `[0]` for `0`, `1^m` for `m ≥ 1`. -/
@[simp]
def lWord : ℕ → List (Fin 2)
  | 0 => [0]
  | m + 1 => oWord m

/-- Right half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | n :: L => lWord n +> encLeft L

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | k :: R => zWord k +> encRight R

abbrev SegState := SegMode × List ℕ × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- 38-state regular DFA over the left half-tape (reading far-to-near from blank state `0`,
    with absorbing dead state `37`). -/
def dfaStep (q : Fin 38) (b : Fin 2) : Fin 38 :=
  match q.val, b.val with
  | 0, 0 => 0 | 0, _ => 16
  | 1, 0 => 0 | 1, _ => 17
  | 2, 0 => 1 | 2, _ => 18
  | 3, 0 => 2 | 3, _ => 19
  | 4, 0 => 37 | 4, _ => 18
  | 5, 0 => 2 | 5, _ => 20
  | 6, 0 => 4 | 6, _ => 22
  | 7, 0 => 2 | 7, _ => 19
  | 8, 0 => 5 | 8, _ => 23
  | 9, 0 => 5 | 9, _ => 23
  | 10, 0 => 5 | 10, _ => 21
  | 11, 0 => 6 | 11, _ => 24
  | 12, 0 => 6 | 12, _ => 24
  | 13, 0 => 7 | 13, _ => 25
  | 14, 0 => 3 | 14, _ => 26
  | 15, 0 => 3 | 15, _ => 26
  | 16, 0 => 8 | 16, _ => 27
  | 17, 0 => 8 | 17, _ => 27
  | 18, 0 => 8 | 18, _ => 28
  | 19, 0 => 8 | 19, _ => 29
  | 20, 0 => 9 | 20, _ => 29
  | 21, 0 => 10 | 21, _ => 30
  | 22, 0 => 37 | 22, _ => 29
  | 23, 0 => 10 | 23, _ => 30
  | 24, 0 => 9 | 24, _ => 31
  | 25, 0 => 8 | 25, _ => 29
  | 26, 0 => 8 | 26, _ => 29
  | 27, 0 => 11 | 27, _ => 32
  | 28, 0 => 11 | 28, _ => 32
  | 29, 0 => 12 | 29, _ => 32
  | 30, 0 => 12 | 30, _ => 33
  | 31, 0 => 12 | 31, _ => 32
  | 32, 0 => 13 | 32, _ => 34
  | 33, 0 => 13 | 33, _ => 34
  | 34, 0 => 14 | 34, _ => 35
  | 35, 0 => 15 | 35, _ => 36
  | 36, 0 => 15 | 36, _ => 36
  | _, _ => 37

@[simp]
def dfaWord : List (Fin 2) → Fin 38 → Fin 38
  | [], q => q
  | b :: bs, q => dfaStep (dfaWord bs q) b

@[simp]
def dfaL : List ℕ → Fin 38
  | [] => 0
  | n :: L => dfaWord (lWord n) (dfaL L)

/-- 16-state 4-bit head-prefix DFA over the right half-tape (reading far-to-near from blank `0`). -/
def dfaStepR (q : Fin 16) (b : Fin 2) : Fin 16 :=
  match q.val, b.val with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 3
  | 2, 0 => 4 | 2, _ => 5
  | 3, 0 => 6 | 3, _ => 7
  | 4, 0 => 8 | 4, _ => 9
  | 5, 0 => 10 | 5, _ => 11
  | 6, 0 => 12 | 6, _ => 13
  | 7, 0 => 14 | 7, _ => 15
  | 8, 0 => 0 | 8, _ => 1
  | 9, 0 => 2 | 9, _ => 3
  | 10, 0 => 4 | 10, _ => 5
  | 11, 0 => 6 | 11, _ => 7
  | 12, 0 => 8 | 12, _ => 9
  | 13, 0 => 10 | 13, _ => 11
  | 14, 0 => 12 | 14, _ => 13
  | _, 0 => 14 | _, _ => 15

@[simp]
def dfaWordR : List (Fin 2) → Fin 16 → Fin 16
  | [], q => q
  | b :: bs, q => dfaStepR (dfaWordR bs q) b

@[simp]
def dfaR : List ℕ → Fin 16
  | [] => 0
  | k :: R => dfaWordR (zWord k) (dfaR R)

/-- Bitmask of valid `dfaL` states (`0..36`) for each `(SegMode, dfaR)` pair. -/
def validMask (m : SegMode) (qR : Fin 16) : ℕ :=
  match m, qR.val with
  | .mAR, 0 => 0x1c00000000
  | .mAR, 1 => 0x1fb8000000
  | .mAR, 2 => 0x1c00000000
  | .mAR, 3 => 0x1f00000000
  | .mAR, 4 => 0x1c00000000
  | .mAR, 5 => 0x1fffff0000
  | .mAR, 6 => 0x1c00000000
  | .mAR, 7 => 0x1f00000000
  | .mAR, 8 => 0x1c00000000
  | .mAR, 9 => 0x1fb8000000
  | .mAR, 10 => 0x1c00000000
  | .mAR, 11 => 0x1f00000000
  | .mAR, 12 => 0x1c00000000
  | .mAR, 13 => 0x1ffeff0000
  | .mAR, 14 => 0x1c00000000
  | .mAR, _ => 0x1f00000000
  | .mB, 0 => 0x180001801f
  | .mB, 1 => 0x18000080ef
  | .mB, 2 => 0x180000801f
  | .mB, 3 => 0x180000ff2f
  | .mB, 4 => 0x180000801f
  | .mB, 5 => 0x18000080ef
  | .mB, 6 => 0x180000801f
  | .mB, 7 => 0x1fffbfc72f
  | .mB, 8 => 0x180000801f
  | .mB, 9 => 0x18000080ef
  | .mB, 10 => 0x180000801f
  | .mB, 11 => 0x180000ff2f
  | .mB, 12 => 0x180000801f
  | .mB, 13 => 0x18000080ef
  | .mB, 14 => 0x180000801f
  | .mB, _ => 0x1c07bfc72f
  | .mCR, 0 => 0x100c0f0000
  | .mCR, 1 => 0x10040f0000
  | .mCR, 2 => 0x10040f0000
  | .mCR, 3 => 0x10040f0000
  | .mCR, 4 => 0x10040f0000
  | .mCR, 5 => 0x10040f0000
  | .mCR, 6 => 0x10040f0000
  | .mCR, 7 => 0x10040f0000
  | .mCR, 8 => 0x100c0f0000
  | .mCR, 9 => 0x10040f0000
  | .mCR, 10 => 0x10040f0000
  | .mCR, 11 => 0x10040f0000
  | .mCR, 12 => 0x10040f0000
  | .mCR, 13 => 0x10040f0000
  | .mCR, 14 => 0x10040f0000
  | .mCR, _ => 0x10040f0000
  | .mDR, 0 => 0x8900
  | .mDR, 1 => 0x8100
  | .mDR, 2 => 0xc19f
  | .mDR, 3 => 0x8100
  | .mDR, 4 => 0x8900
  | .mDR, 5 => 0x8100
  | .mDR, 6 => 0xc19f
  | .mDR, 7 => 0x8100
  | .mDR, 8 => 0x8900
  | .mDR, 9 => 0x8100
  | .mDR, 10 => 0xffff
  | .mDR, 11 => 0x8100
  | .mDR, 12 => 0x8900
  | .mDR, 13 => 0x8100
  | .mDR, 14 => 0xc19f
  | .mDR, _ => 0x8100
  | .mFR, 0 => 0x1d00000000
  | .mFR, 1 => 0x1c04800000
  | .mFR, 2 => 0x1ff8000000
  | .mFR, 3 => 0x1c1e8f0000
  | .mFR, 4 => 0x1d00000000
  | .mFR, 5 => 0x1c04800000
  | .mFR, 6 => 0x1f78000000
  | .mFR, 7 => 0x1fffbf0000
  | .mFR, 8 => 0x1d00000000
  | .mFR, 9 => 0x1c04800000
  | .mFR, 10 => 0x1ff8000000
  | .mFR, 11 => 0x1c1e8f0000
  | .mFR, 12 => 0x1d00000000
  | .mFR, 13 => 0x1c04800000
  | .mFR, 14 => 0x1f78000000
  | .mFR, _ => 0x1c068f0000
  | .mAL, 0 => 0x0
  | .mAL, 1 => 0x4800000
  | .mAL, 2 => 0x0
  | .mAL, 3 => 0x181e8f0000
  | .mAL, 4 => 0x0
  | .mAL, 5 => 0x4800000
  | .mAL, 6 => 0x0
  | .mAL, 7 => 0x1fffbfffef
  | .mAL, 8 => 0x0
  | .mAL, 9 => 0x4800000
  | .mAL, 10 => 0x0
  | .mAL, 11 => 0x181e8f0000
  | .mAL, 12 => 0x0
  | .mAL, 13 => 0x4800000
  | .mAL, 14 => 0x0
  | .mAL, _ => 0x1c068fe0ef
  | .mCL, 0 => 0x1c04800000
  | .mCL, 1 => 0x0
  | .mCL, 2 => 0x1ffe8fc09f
  | .mCL, 3 => 0x0
  | .mCL, 4 => 0x1c04800000
  | .mCL, 5 => 0x0
  | .mCL, 6 => 0x1fffbfc09f
  | .mCL, 7 => 0x0
  | .mCL, 8 => 0x1c04800000
  | .mCL, 9 => 0x0
  | .mCL, 10 => 0x1fffffffff
  | .mCL, 11 => 0x0
  | .mCL, 12 => 0x1c04800000
  | .mCL, 13 => 0x0
  | .mCL, 14 => 0x1c068fc09f
  | .mCL, _ => 0x0
  | .mFL, 0 => 0x0
  | .mFL, 1 => 0x1f040fc300
  | .mFL, 2 => 0x0
  | .mFL, 3 => 0x10040f0000
  | .mFL, 4 => 0x0
  | .mFL, 5 => 0x1fffffffff
  | .mFL, 6 => 0x0
  | .mFL, 7 => 0x10040f0000
  | .mFL, 8 => 0x0
  | .mFL, 9 => 0x1f040fc300
  | .mFL, 10 => 0x0
  | .mFL, 11 => 0x10040f0000
  | .mFL, 12 => 0x0
  | .mFL, 13 => 0x1fffffffbf
  | .mFL, 14 => 0x0
  | .mFL, _ => 0x10040f0000

def validPair (m : SegMode) (qL : Fin 38) (qR : Fin 16) : Bool :=
  Nat.testBit (validMask m qR) qL.val

/-- Structural invariant of the segmented system: `(m, dfaL L, dfaR R)` stays in the closed
    regular language accepted by `validPair` (forbidding synchronizing factor `0000110` on `L`). -/
def ValidSeg (s : SegState) : Prop :=
  validPair s.1 (dfaL s.2.1) (dfaR s.2.2) = true

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map zWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lWord (L : List ℕ) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons n rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord n) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_zWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map zWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons k rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (zWord k) (evalSegRegion (.finWord (rest.map zWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_zWord R

/-- Synchronizing forbidden factor mapping every state `q : Fin 38` of `dfaStep` to `37`. -/
def badPat : List (Fin 2) := [0, 0, 0, 0, 1, 1, 0]

def tailN : ℕ → zB → zB
  | 0, t => t
  | i + 1, t => tailN i t.tail

def dfaRun : ℕ → zB → Fin 38 → Fin 38
  | 0, _, q => q
  | k + 1, t, q => dfaStep (dfaRun k t.tail q) t.head

def encLen : List ℕ → ℕ
  | [] => 0
  | n :: L => (lWord n).length + encLen L

theorem tailN_nth : ∀ (i j : ℕ) (t : zB), (tailN i t).nth j = t.nth (i + j)
  | 0, j, t => by simp [tailN]
  | i + 1, j, t => by
    rw [tailN, tailN_nth i j t.tail, ← ListBlank.nth_succ, Nat.succ_add]

theorem dfaRun_default : ∀ k : ℕ, dfaRun k (default : zB) 0 = 0
  | 0 => rfl
  | k + 1 => by
    rw [dfaRun, default_head, default_tail, dfaRun_default k]
    rfl

theorem dfaRun_append : ∀ (w : List (Fin 2)) (k : ℕ) (t : zB) (q : Fin 38),
    dfaRun (w.length + k) (w +> t) q = dfaWord w (dfaRun k t q)
  | [], k, t, q => by simp [dfaWord]
  | b :: bs, k, t, q => by
    rw [List.length_cons, Nat.succ_add, ListBlank.append, dfaRun,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, dfaRun_append bs k t q, dfaWord]

theorem dfaRun_encLeft : ∀ (L : List ℕ) (k : ℕ),
    dfaRun (encLen L + k) (encLeft L) 0 = dfaL L
  | [], k => by simpa [encLen, encLeft, dfaL] using dfaRun_default k
  | n :: L, k => by
    rw [encLen, Nat.add_assoc, encLeft, dfaRun_append, dfaRun_encLeft L k, dfaL]

theorem dfaRun_add : ∀ (a b : ℕ) (t : zB) (q : Fin 38),
    dfaRun (a + b) t q = dfaRun a t (dfaRun b (tailN a t) q)
  | 0, b, t, q => by simp [dfaRun, tailN]
  | a + 1, b, t, q => by
    rw [Nat.succ_add, dfaRun, dfaRun_add a b t.tail q]
    rfl

theorem dfaRun_dead : ∀ (a : ℕ) (t : zB), dfaRun a t 37 = 37
  | 0, _ => rfl
  | a + 1, t => by
    rw [dfaRun, dfaRun_dead a t.tail]
    rfl

theorem dfaWord_badPat : ∀ q : Fin 38, dfaWord badPat q = 37 := by
  decide

theorem dfaRun_badPat (u : zB) (q : Fin 38)
    (hu : ∀ j : ℕ, j < badPat.length → u.nth j = badPat.getD j default) :
    dfaRun 7 u q = 37 := by
  have h0 : u.head = 0 := by rw [← ListBlank.nth_zero]; exact hu 0 (by decide)
  have h1 : u.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ]; exact hu 1 (by decide)
  have h2 : u.tail.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ]
    exact hu 2 (by decide)
  have h3 : u.tail.tail.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ]
    exact hu 3 (by decide)
  have h4 : u.tail.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ, ← ListBlank.nth_succ]
    exact hu 4 (by decide)
  have h5 : u.tail.tail.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ]
    exact hu 5 (by decide)
  have h6 : u.tail.tail.tail.tail.tail.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      ← ListBlank.nth_succ]
    exact hu 6 (by decide)
  dsimp only [dfaRun]
  rw [h6, h5, h4, h3, h2, h1, h0]
  exact dfaWord_badPat q

theorem validPair_ne_dead : ∀ (m : SegMode) (qL : Fin 38) (qR : Fin 16),
    validPair m qL qR = true → qL ≠ 37 := by
  intro m; cases m <;> decide

theorem noFactor_badPat_encLeft (L : List ℕ) (hL : dfaL L ≠ 37) :
    WordRunStack.NoFactor badPat (encLeft L) := by
  intro i hi
  have h1 : dfaRun (encLen L + (i + 7)) (encLeft L) 0 = dfaL L :=
    dfaRun_encLeft L (i + 7)
  have h2 : encLen L + (i + 7) = i + (7 + encLen L) := by omega
  rw [h2, dfaRun_add, dfaRun_add] at h1
  have hbad : dfaRun 7 (tailN i (encLeft L))
      (dfaRun (encLen L) (tailN 7 (tailN i (encLeft L))) 0) = 37 := by
    apply dfaRun_badPat
    intro j hj
    rw [tailN_nth]
    exact hi j hj
  rw [hbad, dfaRun_dead] at h1
  exact hL h1.symm

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL badPat
    (fun ⟨m, L, R⟩ hs => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_badPat_encLeft L (validPair_ne_dead m (dfaL L) (dfaR R) hs))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mB,  L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mDR, L, R => (applyView (.id []) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mFR, L, R => (applyView (.id []) (encLeft L)) {{5}}> (applyView (.id []) (encRight R))
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mFL, L, R => (applyView (.id []) (encLeft L)) <{{5}} (applyView (.id []) (encRight R))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem valid_seg_modes :
    ∀ m : SegMode, ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨0,
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  intro m
  cases m with
  | mAR =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mB =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mFR =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mCL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mFL =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem segsR_boundary_aligned :
    ∀ s : SegState, ValidSeg s → ∃ q vL,
      (evalCfg s = ⟨some q, ⟨0, vL, evalSegmentedHalf (segsR s)⟩⟩) ∨
      (evalCfg s = vL <{{q}} (evalSegmentedHalf (segsR s))) ∨
      (evalCfg s = vL {{q}}> (evalSegmentedHalf (segsR s))) := by
  rintro ⟨m, L, R⟩ _
  rw [evalSegmentedHalf_segsR]
  cases m with
  | mAR => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mB  => exact ⟨1, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mCR => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mDR => exact ⟨3, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mFR => exact ⟨5, applyView (.id []) (encLeft L), Or.inr (Or.inr rfl)⟩
  | mAL => exact ⟨0, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mCL => exact ⟨2, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩
  | mFL => exact ⟨5, applyView (.id []) (encLeft L), Or.inr (Or.inl rfl)⟩

def push0R : List ℕ → List ℕ
  | [] => []
  | r :: R => (r + 1) :: R

theorem encRight_push0R (R : List ℕ) :
    encRight (push0R R) = ListBlank.cons (0 : Fin 2) (encRight R) := by
  cases R with
  | nil => simp [push0R, encRight, zero_cons_default]
  | cons r R1 => rfl

/-- Alternating `(C, F)` leftward one-run sweep across `oWord m = 1^(m + 1)` on `L`. -/
@[simp]
def sweepL : Bool → ℕ → List ℕ → List ℕ → SegState
  | false, 0, L1, R => (.mFL, L1, 0 :: R)
  | true,  0, L1, R => (.mCL, L1, push0R R)
  | false, m + 1, L1, R => sweepL true m L1 (0 :: R)
  | true,  m + 1, L1, R => sweepL false m L1 (push0R R)

@[simp]
def stepMacro : SegMode → List ℕ → List ℕ → Option SegState
  | .mAR, L, [] => some (.mB, 1 :: L, [])
  | .mAR, L, 0 :: R1 => some (.mFR, 1 :: L, R1)
  | .mAR, L, (r + 1) :: R1 => some (.mB, 1 :: L, r :: R1)
  | .mB, L, [] => some (.mCR, 1 :: L, [])
  | .mB, L, 0 :: R1 => some (.mB, 0 :: L, R1)
  | .mB, L, (r + 1) :: R1 => some (.mCR, 1 :: L, r :: R1)
  | .mCR, L, [] => some (.mDR, 0 :: L, [])
  | .mCR, L, 0 :: R1 => some (.mFL, L, 0 :: R1)
  | .mCR, L, (r + 1) :: R1 => some (.mDR, 0 :: L, r :: R1)
  | .mFR, L, [] => some (.mAR, 1 :: L, [])
  | .mFR, L, 0 :: R1 => some (.mCL, L, push0R R1)
  | .mFR, L, (r + 1) :: R1 => some (.mAR, 1 :: L, r :: R1)
  | .mAL, [], R => some (.mB, [1], R)
  | .mAL, 0 :: L1, R => some (.mB, 1 :: L1, R)
  | .mAL, (m + 1) :: L1, R => some (.mFR, (m + 1) :: L1, R)
  | .mCL, [], R => some (.mDR, [0], R)
  | .mCL, 0 :: L1, R => some (.mDR, 0 :: L1, R)
  | .mCL, (m + 1) :: L1, R => some (sweepL false m L1 R)
  | .mFL, [], R => some (.mAR, [1], R)
  | .mFL, 0 :: L1, R => some (.mAR, 1 :: L1, R)
  | .mFL, (m + 1) :: L1, R => some (sweepL true m L1 R)
  | .mDR, [], [] => some (.mAL, [], [0, 0])
  | .mDR, 0 :: L1, [] => some (.mAL, L1, [0, 0])
  | .mDR, (_ + 1) :: _, [] => none
  | .mDR, [], (r + 1) :: R1 => some (.mAL, [], 0 :: 0 :: r :: R1)
  | .mDR, 0 :: L1, (r + 1) :: R1 => some (.mAL, L1, 0 :: 0 :: r :: R1)
  | .mDR, (_ + 1) :: _, (_ + 1) :: _ => none
  | .mDR, L, [0] => some (.mAL, 1 :: L, [0])
  | .mDR, L, 0 :: (r2 + 1) :: R2 => some (.mAL, 1 :: L, 0 :: r2 :: R2)
  | .mDR, _, 0 :: 0 :: _ => none

def s₀ : SegState := (.mB, [1], [])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  simp only [init, Tape.mk₁, s₀, evalCfg, evalSegCfg, applyView, encLeft, encRight,
    lWord, oWord, ListBlank.append, zero_cons_default]
  execute

theorem step_mAR_nil (L : List ℕ) :
    (evalSegCfg .mAR L []) [target_tm]⊢⁺ evalSegCfg .mB (1 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_zero (L R1 : List ℕ) :
    (evalSegCfg .mAR L (0 :: R1)) [target_tm]⊢⁺ evalSegCfg .mFR (1 :: L) R1 := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAR_succ (r : ℕ) (L R1 : List ℕ) :
    (evalSegCfg .mAR L ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mB (1 :: L) (r :: R1) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mB_nil (L : List ℕ) :
    (evalSegCfg .mB L []) [target_tm]⊢⁺ evalSegCfg .mCR (1 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mB_zero (L R1 : List ℕ) :
    (evalSegCfg .mB L (0 :: R1)) [target_tm]⊢⁺ evalSegCfg .mB (0 :: L) R1 := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mB_succ (r : ℕ) (L R1 : List ℕ) :
    (evalSegCfg .mB L ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mCR (1 :: L) (r :: R1) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_nil (L : List ℕ) :
    (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mDR (0 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_zero (L R1 : List ℕ) :
    (evalSegCfg .mCR L (0 :: R1)) [target_tm]⊢⁺ evalSegCfg .mFL L (0 :: R1) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCR_succ (r : ℕ) (L R1 : List ℕ) :
    (evalSegCfg .mCR L ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mDR (0 :: L) (r :: R1) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFR_nil (L : List ℕ) :
    (evalSegCfg .mFR L []) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) [] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFR_zero (L R1 : List ℕ) :
    (evalSegCfg .mFR L (0 :: R1)) [target_tm]⊢⁺ evalSegCfg .mCL L (push0R R1) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord, encRight_push0R,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFR_succ (r : ℕ) (L R1 : List ℕ) :
    (evalSegCfg .mFR L ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L) (r :: R1) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_nil (R : List ℕ) :
    (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mB [1] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_zero (L1 R : List ℕ) :
    (evalSegCfg .mAL (0 :: L1) R) [target_tm]⊢⁺ evalSegCfg .mB (1 :: L1) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mAL_ones (m : ℕ) (L1 R : List ℕ) :
    (evalSegCfg .mAL ((m + 1) :: L1) R) [target_tm]⊢⁺ evalSegCfg .mFR ((m + 1) :: L1) R := by
  cases m <;>
  · simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_nil (R : List ℕ) :
    (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mDR [0] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mCL_zero (L1 R : List ℕ) :
    (evalSegCfg .mCL (0 :: L1) R) [target_tm]⊢⁺ evalSegCfg .mDR (0 :: L1) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFL_nil (R : List ℕ) :
    (evalSegCfg .mFL [] R) [target_tm]⊢⁺ evalSegCfg .mAR [1] R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFL_zero (L1 R : List ℕ) :
    (evalSegCfg .mFL (0 :: L1) R) [target_tm]⊢⁺ evalSegCfg .mAR (1 :: L1) R := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_sweepL (m : ℕ) (isF : Bool) (L1 R : List ℕ) :
    (evalSegCfg (if isF then .mFL else .mCL) ((m + 1) :: L1) R) [target_tm]⊢⁺
      evalCfg (sweepL isF m L1 R) := by
  induction m generalizing isF R with
  | zero =>
    cases isF
    · change (evalSegCfg .mCL (1 :: L1) R) [target_tm]⊢⁺ evalSegCfg .mFL L1 (0 :: R)
      simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      execute
    · change (evalSegCfg .mFL (1 :: L1) R) [target_tm]⊢⁺ evalSegCfg .mCL L1 (push0R R)
      simp only [evalSegCfg, applyView, encLeft, lWord, oWord, encRight_push0R,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      execute
  | succ m ih =>
    cases isF
    · have h1 : (evalSegCfg .mCL ((m + 2) :: L1) R) [target_tm]⊢⁺
          evalSegCfg .mFL ((m + 1) :: L1) (0 :: R) := by
        simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
          ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
        execute
      exact stepPlus_trans h1 (ih true (0 :: R))
    · have h1 : (evalSegCfg .mFL ((m + 2) :: L1) R) [target_tm]⊢⁺
          evalSegCfg .mCL ((m + 1) :: L1) (push0R R) := by
        simp only [evalSegCfg, applyView, encLeft, lWord, oWord, encRight_push0R,
          ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
        execute
      exact stepPlus_trans h1 (ih false (push0R R))

theorem step_mDR_nil_nil :
    (evalSegCfg .mDR [] []) [target_tm]⊢⁺ evalSegCfg .mAL [] [0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR_zero_nil (L1 : List ℕ) :
    (evalSegCfg .mDR (0 :: L1) []) [target_tm]⊢⁺ evalSegCfg .mAL L1 [0, 0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR_nil_succ (r : ℕ) (R1 : List ℕ) :
    (evalSegCfg .mDR [] ((r + 1) :: R1)) [target_tm]⊢⁺ evalSegCfg .mAL [] (0 :: 0 :: r :: R1) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR_zero_succ (r : ℕ) (L1 R1 : List ℕ) :
    (evalSegCfg .mDR (0 :: L1) ((r + 1) :: R1)) [target_tm]⊢⁺
      evalSegCfg .mAL L1 (0 :: 0 :: r :: R1) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR_L_zero_nil (L : List ℕ) :
    (evalSegCfg .mDR L [0]) [target_tm]⊢⁺ evalSegCfg .mAL (1 :: L) [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR_L_zero_succ (r2 : ℕ) (L R2 : List ℕ) :
    (evalSegCfg .mDR L (0 :: (r2 + 1) :: R2)) [target_tm]⊢⁺
      evalSegCfg .mAL (1 :: L) (0 :: r2 :: R2) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDR_ones_nil_halts (m : ℕ) (L1 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mDR ((m + 1) :: L1) []) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mDR ((m + 1) :: L1) []) [target_tm]⊢⁺
      ((oWord m +> encLeft L1) <{{4}} (ListBlank.cons (1 : Fin 2) default)) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  cases m <;> simp [oWord, ListBlank.append, step, target_tm]

theorem step_mDR_ones_succ_halts (m r : ℕ) (L1 R1 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mDR ((m + 1) :: L1) ((r + 1) :: R1)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mDR ((m + 1) :: L1) ((r + 1) :: R1)) [target_tm]⊢⁺
      ((oWord m +> encLeft L1) <{{4}} (ListBlank.cons (1 : Fin 2) (zWord r +> encRight R1))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  cases m <;> simp [oWord, ListBlank.append, step, target_tm]

theorem step_mDR_0_0_halts (L R2 : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mDR L (0 :: 0 :: R2)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mDR L (0 :: 0 :: R2)) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (encLeft L)) {{4}}>
        (ListBlank.cons (1 : Fin 2) (encRight R2))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, lWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem stepMacro_none_iff (m : SegMode) (L R : List ℕ) :
    stepMacro m L R = none ↔
      (∃ mL L1, m = .mDR ∧ L = (mL + 1) :: L1 ∧ R = []) ∨
      (∃ mL r L1 R1, m = .mDR ∧ L = (mL + 1) :: L1 ∧ R = (r + 1) :: R1) ∨
      (∃ R2, m = .mDR ∧ R = 0 :: 0 :: R2) := by
  constructor
  · intro h
    cases m with
    | mAR | mB | mCR | mFR =>
      rcases R with _ | ⟨_ | r, R1⟩ <;> simp [stepMacro] at h
    | mAL | mCL | mFL =>
      rcases L with _ | ⟨_ | mL, L1⟩ <;> simp [stepMacro] at h
    | mDR =>
      rcases R with _ | ⟨_ | r, R1⟩
      · rcases L with _ | ⟨_ | mL, L1⟩ <;> simp [stepMacro] at h
        exact Or.inl ⟨mL, L1, rfl, rfl, rfl⟩
      · rcases R1 with _ | ⟨_ | r2, R2⟩
        · simp [stepMacro] at h
        · exact Or.inr (Or.inr ⟨R2, rfl, rfl⟩)
        · simp [stepMacro] at h
      · rcases L with _ | ⟨_ | mL, L1⟩ <;> simp [stepMacro] at h
        exact Or.inr (Or.inl ⟨mL, r, L1, R1, rfl, rfl, rfl⟩)
  · rintro (⟨mL, L1, rfl, rfl, rfl⟩ | ⟨mL, r, L1, R1, rfl, rfl, rfl⟩ | ⟨R2, rfl, rfl⟩)
    · rfl
    · rfl
    · rcases L with _ | ⟨_ | mL, L1⟩ <;> rfl

theorem segmented_step_sound (m : SegMode) (L R : List ℕ)
    (m' : SegMode) (L' R' : List ℕ)
    (h : stepMacro m L R = some (m', L', R')) :
    (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R' := by
  cases m with
  | mAR =>
    rcases R with _ | ⟨_ | r, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_zero L R1
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAR_succ r L R1
  | mB =>
    rcases R with _ | ⟨_ | r, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mB_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mB_zero L R1
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mB_succ r L R1
  | mCR =>
    rcases R with _ | ⟨_ | r, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_zero L R1
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCR_succ r L R1
  | mFR =>
    rcases R with _ | ⟨_ | r, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFR_nil L
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFR_zero L R1
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFR_succ r L R1
  | mAL =>
    rcases L with _ | ⟨_ | mL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_zero L1 R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mAL_ones mL L1 R
  | mCL =>
    rcases L with _ | ⟨_ | mL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mCL_zero L1 R
    · simp only [stepMacro, Option.some.injEq] at h
      have hs := step_sweepL mL false L1 R
      rw [h] at hs
      exact hs
  | mFL =>
    rcases L with _ | ⟨_ | mL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFL_nil R
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mFL_zero L1 R
    · simp only [stepMacro, Option.some.injEq] at h
      have hs := step_sweepL mL true L1 R
      rw [h] at hs
      exact hs
  | mDR =>
    rcases R with _ | ⟨_ | r, R1⟩
    · rcases L with _ | ⟨_ | mL, L1⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_nil_nil
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_zero_nil L1
      · simp [stepMacro] at h
    · rcases R1 with _ | ⟨_ | r2, R2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_L_zero_nil L
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_L_zero_succ r2 L R2
    · rcases L with _ | ⟨_ | mL, L1⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_nil_succ r R1
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact step_mDR_zero_succ r L1 R1
      · simp [stepMacro] at h

@[simp]
def dfaOnes : ℕ → Fin 38 → Fin 38
  | 0, q => dfaStep q 1
  | m + 1, q => dfaStep (dfaOnes m q) 1

theorem dfaWord_oWord (m : ℕ) (q : Fin 38) : dfaWord (oWord m) q = dfaOnes m q := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [oWord, dfaWord, ih, dfaOnes]

theorem dfaOnes_head (m : ℕ) (q : Fin 38) :
    ∃ q0 : Fin 38, dfaOnes m q = dfaStep q0 1 := by
  cases m with
  | zero => exact ⟨q, rfl⟩
  | succ m => exact ⟨dfaOnes m q, rfl⟩

theorem dfaR_push0R (R : List ℕ) : dfaR (push0R R) = dfaStepR (dfaR R) 0 := by
  cases R <;> rfl

@[simp]
def dfaSweepR : Bool → ℕ → Fin 16 → SegMode × Fin 16
  | false, 0, qR => (.mFL, dfaStepR qR 1)
  | true,  0, qR => (.mCL, dfaStepR qR 0)
  | false, m + 1, qR => dfaSweepR true m (dfaStepR qR 1)
  | true,  m + 1, qR => dfaSweepR false m (dfaStepR qR 0)

theorem dfa_sweepL (m : ℕ) (isF : Bool) (L1 R : List ℕ) :
    (sweepL isF m L1 R).1 = (dfaSweepR isF m (dfaR R)).1 ∧
    dfaL (sweepL isF m L1 R).2.1 = dfaL L1 ∧
    dfaR (sweepL isF m L1 R).2.2 = (dfaSweepR isF m (dfaR R)).2 := by
  induction m generalizing isF R with
  | zero =>
    cases isF <;> simp [sweepL, dfaSweepR, dfaR, zWord, dfaWordR, dfaR_push0R]
  | succ m ih =>
    cases isF
    · simpa [sweepL, dfaSweepR, dfaR, zWord, dfaWordR] using ih true (0 :: R)
    · simpa [sweepL, dfaSweepR, dfaR_push0R] using ih false (push0R R)

theorem dfaOnes_stabilize_base : ∀ qL : Fin 38, dfaOnes 6 qL = dfaOnes 5 qL := by
  decide

theorem dfaOnes_stabilize (m : ℕ) (qL : Fin 38) :
    dfaOnes (m + 6) qL = dfaOnes (m + 5) qL := by
  induction m with
  | zero => exact dfaOnes_stabilize_base qL
  | succ m ih =>
    show dfaStep (dfaOnes (m + 6) qL) 1 = dfaStep (dfaOnes (m + 5) qL) 1
    rw [ih]

theorem dfaSweepR_period_base : ∀ (isF : Bool) (qR : Fin 16),
    dfaSweepR isF 6 qR = dfaSweepR isF 4 qR := by
  decide

theorem dfaSweepR_period (m : ℕ) (isF : Bool) (qR : Fin 16) :
    dfaSweepR isF (m + 6) qR = dfaSweepR isF (m + 4) qR := by
  induction m generalizing isF qR with
  | zero => exact dfaSweepR_period_base isF qR
  | succ m ih =>
    cases isF
    · exact ih true (dfaStepR qR 1)
    · exact ih false (dfaStepR qR 0)

theorem valid_sweep_step (m : ℕ) : ∀ (isF : Bool) (qL : Fin 38) (qR : Fin 16),
    validPair (if isF then .mFL else .mCL) (dfaOnes m qL) qR = true →
    validPair (dfaSweepR isF m qR).1 qL (dfaSweepR isF m qR).2 = true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | _ | _ | _ | m7
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · intro isF qL qR hv
      have ho1 : dfaOnes (m7 + 7) qL = dfaOnes (m7 + 5) qL := by
        calc dfaOnes ((m7 + 1) + 6) qL
            = dfaOnes (m7 + 6) qL := dfaOnes_stabilize (m7 + 1) qL
          _ = dfaOnes (m7 + 5) qL := dfaOnes_stabilize m7 qL
      have hs1 : dfaSweepR isF (m7 + 7) qR = dfaSweepR isF (m7 + 5) qR :=
        dfaSweepR_period (m7 + 1) isF qR
      rw [ho1] at hv
      rw [hs1]
      exact ih (m7 + 5) (by omega) isF qL qR hv

theorem stepMacro_valid (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ)
    (hv : ValidSeg (m, L, R)) (h : stepMacro m L R = some (m', L', R')) :
    ValidSeg (m', L', R') := by
  cases m with
  | mAR =>
    rcases R with _ | ⟨_ | r, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, dfaWord] at hv ⊢
      generalize dfaL L = qL at hv ⊢; revert qL hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, zWord, dfaWord, dfaWordR] at hv ⊢
      generalize dfaL L = qL, dfaR R1 = qR at hv ⊢; revert qL qR hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, zWord, dfaWord, dfaWordR] at hv ⊢
      generalize dfaL L = qL, dfaWordR (zWord r) (dfaR R1) = qR at hv ⊢; revert qL qR hv; decide
  | mB =>
    rcases R with _ | ⟨_ | r, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, dfaWord] at hv ⊢
      generalize dfaL L = qL at hv ⊢; revert qL hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, zWord, dfaWord, dfaWordR] at hv ⊢
      generalize dfaL L = qL, dfaR R1 = qR at hv ⊢; revert qL qR hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, zWord, dfaWord, dfaWordR] at hv ⊢
      generalize dfaL L = qL, dfaWordR (zWord r) (dfaR R1) = qR at hv ⊢; revert qL qR hv; decide
  | mCR =>
    rcases R with _ | ⟨_ | r, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, dfaWord] at hv ⊢
      generalize dfaL L = qL at hv ⊢; revert qL hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, zWord, dfaWordR] at hv ⊢
      generalize dfaL L = qL, dfaR R1 = qR at hv ⊢; revert qL qR hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, zWord, dfaWord, dfaWordR] at hv ⊢
      generalize dfaL L = qL, dfaWordR (zWord r) (dfaR R1) = qR at hv ⊢; revert qL qR hv; decide
  | mFR =>
    rcases R with _ | ⟨_ | r, R1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, dfaWord] at hv ⊢
      generalize dfaL L = qL at hv ⊢; revert qL hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaR, zWord, dfaWordR] at hv ⊢; rw [dfaR_push0R]
      generalize dfaL L = qL, dfaR R1 = qR at hv ⊢; revert qL qR hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, zWord, dfaWord, dfaWordR] at hv ⊢
      generalize dfaL L = qL, dfaWordR (zWord r) (dfaR R1) = qR at hv ⊢; revert qL qR hv; decide
  | mAL =>
    rcases L with _ | ⟨_ | mL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord] at hv ⊢
      generalize dfaR R = qR at hv ⊢; revert qR hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord] at hv ⊢
      generalize dfaL L1 = qL, dfaR R = qR at hv ⊢; revert qL qR hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord] at hv ⊢
      rw [dfaWord_oWord] at hv ⊢
      rcases dfaOnes_head mL (dfaL L1) with ⟨q0, hq0⟩
      rw [hq0] at hv ⊢; clear hq0
      generalize dfaR R = qR at hv ⊢; revert q0 qR hv; decide
  | mCL =>
    rcases L with _ | ⟨_ | mL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord, dfaWord] at hv ⊢
      generalize dfaR R = qR at hv ⊢; revert qR hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord, dfaWord] at hv ⊢
      generalize dfaL L1 = qL, dfaR R = qR at hv ⊢; revert qL qR hv; decide
    · simp only [stepMacro, Option.some.injEq] at h
      dsimp [ValidSeg, dfaL, lWord] at hv
      rw [dfaWord_oWord] at hv
      rcases dfa_sweepL mL false L1 R with ⟨hm1, hL1, hR1⟩
      have hsw := valid_sweep_step mL false (dfaL L1) (dfaR R) hv
      unfold ValidSeg
      rw [← h, hm1, hL1, hR1]
      exact hsw
  | mFL =>
    rcases L with _ | ⟨_ | mL, L1⟩
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord] at hv ⊢
      generalize dfaR R = qR at hv ⊢; revert qR hv; decide
    · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
      dsimp [ValidSeg, dfaL, lWord, oWord, dfaWord] at hv ⊢
      generalize dfaL L1 = qL, dfaR R = qR at hv ⊢; revert qL qR hv; decide
    · simp only [stepMacro, Option.some.injEq] at h
      dsimp [ValidSeg, dfaL, lWord] at hv
      rw [dfaWord_oWord] at hv
      rcases dfa_sweepL mL true L1 R with ⟨hm1, hL1, hR1⟩
      have hsw := valid_sweep_step mL true (dfaL L1) (dfaR R) hv
      unfold ValidSeg
      rw [← h, hm1, hL1, hR1]
      exact hsw
  | mDR =>
    rcases R with _ | ⟨_ | r, R1⟩
    · rcases L with _ | ⟨_ | mL, L1⟩
      · cases hv
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, dfaR, lWord, zWord, dfaWord, dfaWordR] at hv ⊢
        generalize dfaL L1 = qL at hv ⊢; revert qL hv; decide
      · simp [stepMacro] at h
    · rcases R1 with _ | ⟨_ | r2, R2⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, zWord, dfaWord, dfaWordR] at hv ⊢
        generalize dfaL L = qL at hv ⊢; revert qL hv; decide
      · simp [stepMacro] at h
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, dfaR, lWord, oWord, zWord, dfaWord, dfaWordR] at hv ⊢
        generalize dfaL L = qL, dfaWordR (zWord r2) (dfaR R2) = qR at hv ⊢; revert qL qR hv; decide
    · rcases L with _ | ⟨_ | mL, L1⟩
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, dfaR, zWord, dfaWordR] at hv ⊢
        generalize dfaWordR (zWord r) (dfaR R1) = qR at hv ⊢; revert qR hv; decide
      · simp [stepMacro] at h; rcases h with ⟨rfl, rfl, rfl⟩
        dsimp [ValidSeg, dfaL, dfaR, lWord, zWord, dfaWord, dfaWordR] at hv ⊢
        generalize dfaL L1 = qL, dfaWordR (zWord r) (dfaR R1) = qR at hv ⊢; revert qL qR hv; decide
      · simp [stepMacro] at h

theorem stepOut_trans {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂)
    (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) :
    ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases res with ⟨cfg', h23, hout⟩
  exact ⟨cfg', stepPlus_trans h12 h23, hout⟩

theorem step_mB_drain (L R : List ℕ) (hs : ValidSeg (.mB, L, R)) :
    ∃ cfg', ((evalSegCfg .mB L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil =>
    exact ⟨evalCfg (.mCR, 1 :: L, []),
      segmented_step_sound .mB L [] .mCR (1 :: L) [] rfl,
      Or.inl ⟨(.mCR, 1 :: L, []), stepMacro_valid .mB L [] .mCR (1 :: L) [] hs rfl, rfl⟩⟩
  | cons d Rt ih =>
    rcases d with _ | r
    · exact stepOut_trans
        (segmented_step_sound .mB L (0 :: Rt) .mB (0 :: L) Rt rfl)
        (ih (0 :: L) (stepMacro_valid .mB L (0 :: Rt) .mB (0 :: L) Rt hs rfl))
    · exact ⟨evalCfg (.mCR, 1 :: L, r :: Rt),
        segmented_step_sound .mB L ((r + 1) :: Rt) .mCR (1 :: L) (r :: Rt) rfl,
        Or.inl ⟨(.mCR, 1 :: L, r :: Rt),
          stepMacro_valid .mB L ((r + 1) :: Rt) .mCR (1 :: L) (r :: Rt) hs rfl, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases hm : m with
  | mB =>
    rw [hm] at hs
    exact step_mB_drain L R hs
  | _ =>
    rw [← hm]
    cases hsm : stepMacro m L R with
    | some s' =>
      rcases s' with ⟨m', L', R'⟩
      exact ⟨evalCfg (m', L', R'), segmented_step_sound m L R m' L' R' hsm,
        Or.inl ⟨(m', L', R'), stepMacro_valid m L R m' L' R' hs hsm, rfl⟩⟩
    | none =>
      rcases (stepMacro_none_iff m L R).mp hsm with
        ⟨mL, L1, rfl, rfl, rfl⟩ | ⟨mL, r, L1, R1, rfl, rfl, rfl⟩ | ⟨R2, rfl, rfl⟩
      · rcases step_mDR_ones_nil_halts mL L1 with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩
      · rcases step_mDR_ones_succ_halts mL r L1 R1 with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩
      · rcases step_mDR_0_0_halts L R2 with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem is_segmented_cryptid_tm : IsSegmentedCryptid target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mAR, .mB, .mCR, .mDR, .mFR, .mAL, .mCL, .mFL],
      by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inr segsR_boundary_aligned)
    ⟨s₀, rfl, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LAHHH_1RA0LC
