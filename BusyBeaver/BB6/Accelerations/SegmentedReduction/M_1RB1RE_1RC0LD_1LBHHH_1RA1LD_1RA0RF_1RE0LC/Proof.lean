/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.WordRunStack

/-!
# Busy Beaver Machine `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 1 => none
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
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

/-- Six head modes of Holdout `#692` (`1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`). -/
inductive SegMode where
  | mAR
  | mBR
  | mER
  | mFR0
  | mBL
  | mDL
deriving DecidableEq, Repr

/-- Bounded zero-run token alphabet `0^k ++ [1]` (`k ∈ {0..6}`) on the right half-tape. -/
inductive TokL where
  | t0
  | t1
  | t2
  | t3
  | t4
  | t5
  | t6
deriving DecidableEq, Repr

@[simp]
def tokVal : TokL → ℕ
  | .t0 => 0
  | .t1 => 1
  | .t2 => 2
  | .t3 => 3
  | .t4 => 4
  | .t5 => 5
  | .t6 => 6

/-- Right half-tape parameterized zero-run word `0^k ++ [1]`. -/
@[simp]
def zWord : ℕ → List (Fin 2)
  | 0 => [1]
  | k + 1 => 0 :: zWord k

@[simp]
def zWordTok (t : TokL) : List (Fin 2) := zWord (tokVal t)

/-- Left half-tape parameterized one-run word `0 :: 1^(m+1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | m + 1 => 1 :: oWord m

@[simp]
def oneWord (m : ℕ) : List (Fin 2) := 0 :: oWord m

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | m :: R => oneWord m +> encLeft R

@[simp]
def encRight : List ℕ → zB
  | [] => default
  | k :: L => zWord k +> encRight L

@[simp]
def push0L : List ℕ → List ℕ
  | [] => []
  | k :: L => (k + 1) :: L

@[simp]
def push0LTok : List TokL → Option (List TokL)
  | [] => some []
  | .t0 :: L => some (.t1 :: L)
  | .t1 :: L => some (.t2 :: L)
  | .t2 :: L => some (.t3 :: L)
  | .t3 :: L => some (.t4 :: L)
  | .t4 :: L => some (.t5 :: L)
  | .t5 :: L => some (.t6 :: L)
  | .t6 :: _ => none

@[simp]
def bumpR : List ℕ → List ℕ
  | [] => [0]
  | m :: R => (m + 1) :: R

@[simp]
def prependZeros : ℕ → List ℕ → List ℕ
  | 0, L => L
  | m + 1, L => 0 :: prependZeros m L

@[simp]
def prependZerosTok : ℕ → List TokL → List TokL
  | 0, L => L
  | m + 1, L => .t0 :: prependZerosTok m L

theorem prependZeros_cons0 (m : ℕ) (L : List ℕ) :
    prependZeros m (0 :: L) = 0 :: prependZeros m L := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prependZeros, ih]

theorem map_prependZerosTok (m : ℕ) (L : List TokL) :
    (prependZerosTok m L).map tokVal = prependZeros m (L.map tokVal) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prependZerosTok, prependZeros, List.map_cons, tokVal, ih]

abbrev StateL := Bool × Bool × Bool × Bool × Bool × Bool
abbrev StateR := Bool × Bool × Bool × Bool × Bool × Bool

inductive Top10 where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
deriving DecidableEq, Repr

@[simp]
def bumpTop10 : Top10 → Top10
  | .c0 => .c1
  | .c1 => .c2
  | .c2 => .c3
  | .c3 => .c4
  | .c4 => .c5
  | .c5 => .c6
  | .c6 => .c7
  | .c7 => .c8
  | .c8 => .c9
  | .c9 => .c6

@[simp]
def top10Of : ℕ → Top10
  | 0 => .c0
  | m + 1 => bumpTop10 (top10Of m)

def qL0 : StateL := (false, false, false, false, false, false)
def qR0 : StateR := (false, false, false, false, false, false)

def stepL_t0 (q : StateL) : StateL :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (cond b2 (cond b3 (true, true, true, false, true, true) (cond b4 (cond b5 (true, true, true, false, true, true) (true, true, false, false, true, true)) (cond b5 (true, true, true, false, true, false) (true, true, true, false, false, true)))) (cond b3 (cond b4 (cond b5 (true, true, false, false, true, true) (true, true, false, true, true, true)) (cond b5 (true, true, false, true, true, false) (false, false, true, false, true, true))) (cond b4 (cond b5 (true, true, false, true, false, true) (true, false, false, false, false, false)) (cond b5 (true, true, false, false, true, false) (true, false, false, false, true, true))))) (cond b2 (cond b3 (cond b4 (cond b5 (true, true, true, false, true, true) (true, false, true, true, true, true)) (cond b5 (true, true, true, false, true, true) (true, false, true, true, false, true))) (cond b4 (cond b5 (true, true, false, false, true, true) (true, false, true, false, true, true)) (cond b5 (true, false, true, false, true, false) (false, false, true, true, true, false)))) (cond b3 (cond b4 (cond b5 (true, false, false, true, true, false) (true, false, false, true, true, true)) (cond b5 (true, false, false, true, true, false) (true, false, false, true, false, true))) (cond b4 (cond b5 (true, false, false, true, false, false) (true, false, false, false, true, true)) (cond b5 (true, true, false, false, false, true) (true, false, false, false, false, true)))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 (true, false, false, false, false, false) (false, true, true, true, true, true)) (cond b5 (false, true, true, true, true, false) (false, true, true, true, false, true))) (cond b4 (cond b5 (false, true, false, true, false, false) (false, true, true, false, true, true)) (cond b5 (true, true, true, false, true, true) (false, true, true, false, false, true)))) (cond b3 (cond b4 (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, true)) (cond b5 (true, true, true, false, true, true) (false, true, false, true, false, true))) (cond b4 (cond b5 (false, true, false, true, false, false) (false, true, false, false, true, true)) (cond b5 (true, true, true, false, true, true) (false, true, false, false, false, true))))) (cond b2 (cond b3 (cond b4 (cond b5 (true, true, true, false, true, true) (false, false, true, true, true, true)) (cond b5 (false, false, true, true, true, false) (false, false, true, true, false, true))) (cond b4 (cond b5 (true, true, true, false, true, true) (false, false, true, false, true, true)) (cond b5 (false, false, false, true, true, false) (false, false, true, false, false, true)))) (cond b3 (cond b4 (cond b5 (false, false, true, false, false, false) (false, false, false, true, true, true)) (cond b5 (false, false, false, true, true, false) (false, false, false, true, false, true))) (cond b4 (cond b5 (false, false, false, true, false, false) (false, false, false, false, true, true)) (cond b5 (true, true, true, false, true, true) (false, false, false, false, false, true)))))))

def stepL_t1 (q : StateL) : StateL :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (cond b2 (cond b3 (true, true, true, false, true, true) (cond b4 (cond b5 (true, true, true, false, true, true) (true, false, true, true, true, false)) (cond b5 (false, true, true, false, true, false) (true, false, true, true, true, false)))) (cond b3 (cond b4 (cond b5 (true, false, true, true, true, false) (false, true, true, false, true, false)) (cond b5 (true, false, true, true, true, false) (true, true, true, false, false, false))) (cond b4 (false, true, true, false, true, false) (cond b5 (true, true, false, true, false, false) (true, false, true, true, true, false))))) (cond b2 (cond b3 (cond b4 (cond b5 (true, true, true, false, true, true) (true, true, false, false, false, false)) (true, true, true, false, true, true)) (cond b4 (cond b5 (true, false, true, true, true, false) (false, true, true, false, true, false)) (cond b5 (true, false, true, true, true, false) (true, true, true, false, true, true)))) (cond b3 (cond b5 (false, true, true, false, true, false) (true, false, true, true, true, false)) (cond b4 (cond b5 (false, true, true, false, true, false) (true, false, true, true, true, false)) (cond b5 (false, true, true, false, true, false) (true, true, false, true, false, false)))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 (false, true, false, false, true, false) (true, true, false, true, false, false)) (cond b5 (false, true, true, false, true, false) (true, true, false, true, false, false))) (cond b4 (cond b5 (true, true, true, false, true, true) (true, false, true, true, false, false)) (cond b5 (true, true, true, false, true, true) (true, false, true, false, false, true)))) (cond b3 (cond b4 (cond b5 (true, true, true, false, true, true) (true, false, true, false, false, false)) (true, true, true, false, true, true)) (cond b4 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (true, false, false, false, true, false))))) (cond b2 (cond b3 (true, true, true, false, true, true) (cond b4 (cond b5 (true, true, true, false, true, true) (false, true, true, true, false, false)) (cond b5 (false, true, true, false, false, false) (false, true, true, false, true, false)))) (cond b3 (cond b5 (false, true, true, false, false, false) (false, true, true, false, true, false)) (cond b4 (cond b5 (false, true, true, false, false, false) (false, true, false, false, true, false)) (cond b5 (true, true, true, false, true, true) (false, false, false, false, true, false)))))))

def stepL_t2 (q : StateL) : StateL :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (cond b2 (cond b3 (true, true, true, false, true, true) (cond b4 (cond b5 (true, true, true, false, true, true) (false, false, true, true, false, false)) (cond b5 (false, true, false, true, true, false) (false, false, true, true, false, false)))) (cond b3 (cond b4 (cond b5 (false, false, true, true, false, false) (false, true, false, true, true, false)) (cond b5 (false, false, true, true, false, false) (false, true, false, false, true, false))) (cond b4 (false, true, false, true, true, false) (false, false, true, true, false, false)))) (cond b2 (cond b3 (cond b4 (cond b5 (true, true, true, false, true, true) (false, true, false, false, true, false)) (true, true, true, false, true, true)) (cond b4 (cond b5 (false, false, true, true, false, false) (false, true, false, true, true, false)) (cond b5 (false, false, true, true, false, false) (true, true, true, false, true, true)))) (cond b5 (false, true, false, true, true, false) (false, false, true, true, false, false)))) (cond b1 (cond b2 (cond b3 (cond b5 (false, true, false, true, true, false) (false, false, true, true, false, false)) (cond b4 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (false, true, false, false, true, false)))) (cond b3 (true, true, true, false, true, true) (cond b4 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (false, true, false, false, true, false))))) (cond b2 (cond b3 (true, true, true, false, true, true) (cond b4 (cond b5 (true, true, true, false, true, true) (false, true, false, false, true, false)) (cond b5 (false, false, true, true, false, false) (false, true, false, true, true, false)))) (cond b3 (cond b5 (false, false, true, true, false, false) (false, true, false, true, true, false)) (cond b4 (cond b5 (false, false, true, true, false, false) (false, true, false, true, true, false)) (cond b5 (true, true, true, false, true, true) (false, false, true, false, true, false)))))))

def stepL_t3 (q : StateL) : StateL :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (cond b2 (cond b3 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (false, true, false, false, false, false))) (cond b3 (cond b4 (cond b5 (false, true, false, false, false, false) (true, true, true, false, true, true)) (cond b5 (false, true, false, false, false, false) (false, true, false, true, true, false))) (cond b4 (true, true, true, false, true, true) (false, true, false, false, false, false)))) (cond b2 (cond b3 (cond b4 (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, false)) (true, true, true, false, true, true)) (cond b5 (false, true, false, false, false, false) (true, true, true, false, true, true))) (cond b5 (true, true, true, false, true, true) (false, true, false, false, false, false)))) (cond b1 (cond b2 (cond b3 (cond b5 (true, true, true, false, true, true) (false, true, false, false, false, false)) (cond b4 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, false)))) (cond b3 (true, true, true, false, true, true) (cond b4 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, false))))) (cond b2 (cond b3 (true, true, true, false, true, true) (cond b4 (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, false)) (cond b5 (false, true, false, false, false, false) (true, true, true, false, true, true)))) (cond b3 (cond b5 (false, true, false, false, false, false) (true, true, true, false, true, true)) (cond b4 (cond b5 (false, true, false, false, false, false) (true, true, true, false, true, true)) (cond b5 (true, true, true, false, true, true) (false, false, true, true, false, false)))))))

def stepL_t4 (q : StateL) : StateL :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (cond b2 (cond b3 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (false, true, false, false, true, false))) (cond b3 (cond b5 (false, true, false, false, true, false) (true, true, true, false, true, true)) (cond b4 (true, true, true, false, true, true) (false, true, false, false, true, false)))) (cond b2 (cond b3 (true, true, true, false, true, true) (cond b5 (false, true, false, false, true, false) (true, true, true, false, true, true))) (cond b5 (true, true, true, false, true, true) (false, true, false, false, true, false)))) (cond b1 (cond b2 (cond b3 (cond b5 (true, true, true, false, true, true) (false, true, false, false, true, false)) (true, true, true, false, true, true)) (true, true, true, false, true, true)) (cond b2 (cond b3 (true, true, true, false, true, true) (cond b4 (true, true, true, false, true, true) (cond b5 (false, true, false, false, true, false) (true, true, true, false, true, true)))) (cond b3 (cond b5 (false, true, false, false, true, false) (true, true, true, false, true, true)) (cond b4 (cond b5 (false, true, false, false, true, false) (true, true, true, false, true, true)) (cond b5 (true, true, true, false, true, true) (false, true, false, false, false, false)))))))

def stepL_t5 (q : StateL) : StateL :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (cond b2 (cond b3 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, false))) (cond b3 (cond b5 (false, true, false, true, true, false) (true, true, true, false, true, true)) (cond b4 (true, true, true, false, true, true) (false, true, false, true, true, false)))) (cond b2 (cond b3 (true, true, true, false, true, true) (cond b5 (false, true, false, true, true, false) (true, true, true, false, true, true))) (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, false)))) (cond b1 (cond b2 (cond b3 (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, false)) (true, true, true, false, true, true)) (true, true, true, false, true, true)) (cond b2 (cond b3 (true, true, true, false, true, true) (cond b4 (true, true, true, false, true, true) (cond b5 (false, true, false, true, true, false) (true, true, true, false, true, true)))) (cond b3 (cond b5 (false, true, false, true, true, false) (true, true, true, false, true, true)) (cond b4 (cond b5 (false, true, false, true, true, false) (true, true, true, false, true, true)) (cond b5 (true, true, true, false, true, true) (false, true, false, false, true, false)))))))

def stepL_t6 (q : StateL) : StateL :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (true, true, true, false, true, true) (cond b1 (true, true, true, false, true, true) (cond b2 (true, true, true, false, true, true) (cond b3 (true, true, true, false, true, true) (cond b4 (true, true, true, false, true, true) (cond b5 (true, true, true, false, true, true) (false, true, false, true, true, false)))))))

@[simp]
def stepL (q : StateL) : TokL → StateL
  | .t0 => stepL_t0 q
  | .t1 => stepL_t1 q
  | .t2 => stepL_t2 q
  | .t3 => stepL_t3 q
  | .t4 => stepL_t4 q
  | .t5 => stepL_t5 q
  | .t6 => stepL_t6 q

@[simp]
def dfaL : List TokL → StateL
  | [] => qL0
  | t :: L => stepL (dfaL L) t

def stepR_c0 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (true, false, false, false, false, false)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, true, false, true, false, true)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (true, false, false, false, false, false)) (cond b5 (true, false, false, false, false, false) (false, true, false, true, false, true))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, false, true, false, true)) (cond b5 (true, false, false, false, false, true) (false, true, false, true, true, false))))) (cond b2 (cond b3 (cond b5 (false, true, false, true, false, true) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, false, true, true, false) (false, false, true, false, true, true)) (cond b5 (true, false, false, false, false, true) (false, false, true, false, true, true)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, false, true, true)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, false, false, false, true)))))))

def stepR_c1 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, false, true, true, true)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, false, false)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, false, true, true, true)) (cond b5 (false, true, false, true, true, true) (false, false, true, true, false, false))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, false, false)) (cond b5 (true, false, false, false, false, true) (false, true, false, true, true, true))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, false, false) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, false, true, true, true) (false, false, true, true, false, false)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, false, false)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, false, false)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, false, false, true, false)))))))

def stepR_c2 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, true, false, false, false)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, false, true)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, true, false, false, false)) (cond b5 (false, true, true, false, false, false) (false, false, true, true, false, true))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, false, true)) (cond b5 (true, false, false, false, false, true) (false, true, true, false, false, false))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, false, true) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, true, false, false, false) (false, false, true, true, false, true)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, false, true)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, false, true)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, false, false, true, true)))))))

def stepR_c3 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, true, false, false, true)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, true, false, false, true)) (cond b5 (false, true, true, false, false, true) (false, false, true, true, true, false))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (cond b5 (true, false, false, false, false, true) (false, true, true, false, false, true))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, true, false) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, true, false, false, true) (false, false, true, true, true, false)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, false, true, false, false)))))))

def stepR_c4 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, true, false, true, false)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, true, false, true, false)) (cond b5 (false, true, true, false, true, false) (false, false, true, true, true, true))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (cond b5 (true, false, false, false, false, true) (false, true, true, false, true, false))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, true, true) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, true, false, true, false) (false, false, true, true, true, true)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, false, true, false, true)))))))

def stepR_c5 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, true, false, true, true)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, true, false, true, true)) (cond b5 (false, true, true, false, true, true) (false, false, true, true, true, false))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (cond b5 (true, false, false, false, false, true) (false, true, true, false, true, true))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, true, false) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, true, false, true, true) (false, false, true, true, true, false)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, false, true, true, false)))))))

def stepR_c6 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, true, true, false, false)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, true, true, false, false)) (cond b5 (false, true, true, true, false, false) (false, false, true, true, true, true))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (cond b5 (true, false, false, false, false, true) (false, true, true, true, false, false))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, true, true) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, true, true, false, false) (false, false, true, true, true, true)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, false, true, true, true)))))))

def stepR_c7 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, true, true, false, true)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, true, true, false, true)) (cond b5 (false, true, true, true, false, true) (false, false, true, true, true, false))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (cond b5 (true, false, false, false, false, true) (false, true, true, true, false, true))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, true, false) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, true, true, false, true) (false, false, true, true, true, false)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, true, false, false, false)))))))

def stepR_c8 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, true, true, true, false)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, true, true, true, false)) (cond b5 (false, true, true, true, true, false) (false, false, true, true, true, true))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (cond b5 (true, false, false, false, false, true) (false, true, true, true, true, false))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, true, true) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, true, true, true, false) (false, false, true, true, true, true)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, true)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, true, false, false, true)))))))

def stepR_c9 (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, true, true, true, true)))))) (cond b1 (cond b2 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, true, true, true, true, true)) (cond b5 (false, true, true, true, true, true) (false, false, true, true, true, false))) (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (cond b5 (true, false, false, false, false, true) (false, true, true, true, true, true))))) (cond b2 (cond b3 (cond b5 (false, false, true, true, true, false) (true, false, false, false, false, true)) (cond b4 (cond b5 (false, true, true, true, true, true) (false, false, true, true, true, false)) (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)))) (cond b3 (cond b4 (cond b5 (true, false, false, false, false, true) (false, false, true, true, true, false)) (true, false, false, false, false, true)) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, false, true, false, true, false)))))))

@[simp]
def stepR (q : StateR) : Top10 → StateR
  | .c0 => stepR_c0 q
  | .c1 => stepR_c1 q
  | .c2 => stepR_c2 q
  | .c3 => stepR_c3 q
  | .c4 => stepR_c4 q
  | .c5 => stepR_c5 q
  | .c6 => stepR_c6 q
  | .c7 => stepR_c7 q
  | .c8 => stepR_c8 q
  | .c9 => stepR_c9 q

def bumpRQ (q : StateR) : StateR :=
  let (b0, b1, b2, b3, b4, b5) := q
  (cond b0 (cond b1 (true, false, false, false, false, true) (cond b2 (true, false, false, false, false, true) (cond b3 (true, false, false, false, false, true) (cond b4 (true, false, false, false, false, true) (cond b5 (true, false, false, false, false, true) (false, true, false, true, true, true)))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 (false, true, true, true, false, false) (false, true, true, true, true, true)) (cond b5 (false, true, true, true, true, false) (false, true, true, true, false, true))) (cond b4 (cond b5 (false, true, true, true, false, false) (false, true, true, false, true, true)) (cond b5 (false, true, true, false, true, false) (false, true, true, false, false, true)))) (cond b3 (cond b4 (cond b5 (false, true, true, false, false, false) (false, true, false, true, true, true)) (cond b5 (false, false, true, true, false, false) (false, true, false, false, true, true))) (cond b4 (cond b5 (false, true, false, true, false, false) (false, true, false, false, true, true)) (cond b5 (false, true, false, false, true, false) (false, true, false, false, false, true))))) (cond b2 (cond b3 (cond b4 (cond b5 (false, false, true, true, true, false) (false, false, true, true, true, true)) (cond b5 (false, false, true, true, true, false) (false, false, true, true, false, true))) (cond b4 (cond b5 (false, false, true, true, false, false) (false, false, false, true, true, true)) (cond b5 (false, false, true, false, true, false) (false, false, true, false, false, true)))) (cond b3 (cond b4 (cond b5 (false, false, true, false, false, false) (false, false, false, true, true, true)) (cond b5 (false, false, false, true, true, false) (false, false, false, true, false, true))) (cond b4 (cond b5 (false, false, false, true, false, false) (false, false, false, false, true, true)) (cond b5 (false, false, false, false, true, false) (false, false, false, false, false, true)))))))

@[simp]
def dfaR : List ℕ → StateR
  | [] => qR0
  | m :: R => stepR (dfaR R) (top10Of m)

theorem dfaR_bumpR_step (t : Top10) :
    ∀ q : StateR, stepR q (bumpTop10 t) = bumpRQ (stepR q t) := by
  rintro ⟨b0, b1, b2, b3, b4, b5⟩
  revert b0 b1 b2 b3 b4 b5
  cases t <;> decide

theorem dfaR_bumpR (R : List ℕ) : dfaR (bumpR R) = bumpRQ (dfaR R) := by
  cases R with
  | nil => decide
  | cons m R => exact dfaR_bumpR_step (top10Of m) (dfaR R)

def vis_mAR (qL : StateL) (qR : StateR) : Bool :=
  let (b0, b1, b2, b3, b4, b5) := qL
  let (r0, r1, r2, r3, r4, r5) := qR
  (cond b0 (cond b1 (cond b2 (cond b3 false (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) (cond r3 (cond r4 false (cond r5 true false)) false))))) (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) false)))))) (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)))) (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 true false))))))) (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)))) (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) false)))) (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)))) (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) false))))))) (cond b2 (cond b3 (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) false))) (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 true false)))))) false)) (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r5 true false) (cond r3 (cond r4 (cond r5 true false) false) (cond r5 true false))) (cond r2 (cond r3 (cond r5 false true) (cond r4 false (cond r5 true false))) (cond r3 (cond r5 true false) false)))) false) (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) false))) false))) (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 true false)))))) (cond r0 false (cond r1 (cond r2 (cond r5 true false) (cond r3 (cond r4 (cond r5 true false) false) (cond r5 true false))) (cond r2 (cond r3 (cond r5 false true) (cond r4 false (cond r5 true false))) (cond r3 (cond r5 true false) false))))) (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r5 true false) (cond r3 (cond r4 (cond r5 true false) false) (cond r5 true false))) (cond r2 (cond r3 (cond r5 false true) (cond r4 false (cond r5 true false))) (cond r3 (cond r5 true false) false)))))) (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) false))) (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 true false)))))) (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false))))))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) (cond r3 (cond r4 false (cond r5 true false)) false))))) (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) false))))) (cond b4 (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 true false) false))))) false) (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) false))))) (cond b3 (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) false))) false)) (cond b4 false (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) false)))))) (cond b2 (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r5 true false) (cond r3 (cond r4 (cond r5 true false) false) (cond r5 true false))) (cond r2 (cond r3 (cond r5 false true) (cond r4 false (cond r5 true false))) (cond r3 (cond r4 (cond r5 true false) false) false)))) false) false) (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) false))) (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) (cond r3 (cond r4 false (cond r5 true false)) false)))) (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 true false))))))))) (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) (cond r3 (cond r4 false (cond r5 true false)) false)))) false) (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)))) false)) (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 false (cond r4 false (cond r5 true false)))))) false) (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 false (cond r4 (cond r5 true false) false))))) (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r5 true false)) false) (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false))))))))))

def vis_mBR (qL : StateL) (qR : StateR) : Bool :=
  let (b0, b1, b2, b3, b4, b5) := qL
  let (r0, r1, r2, r3, r4, r5) := qR
  (cond b0 (cond b1 (cond b2 (cond b3 false (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false)) false))) (cond b3 (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false))) false) (cond b4 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false)) false))) (cond b2 (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 false (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) false))) false) false) (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false))) false)) (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false)) false))) (cond b1 (cond b2 (cond b3 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false)) false) (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 false (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) false))) false))) (cond b3 false (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false)) false)))) (cond b2 (cond b3 (cond b4 false (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false)))) (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 false (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) false))) false) (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false))))) (cond b3 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false))) (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false))) (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 (cond r4 false (cond r5 false true)) (cond r4 (cond r5 false true) false)) false) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) (cond r4 false (cond r5 true false))))))))))))

def vis_mER (qL : StateL) (qR : StateR) : Bool :=
  let (b0, b1, b2, b3, b4, b5) := qL
  let (r0, r1, r2, r3, r4, r5) := qR
  (cond b0 (cond b1 (cond b2 (cond b3 false (cond b4 false (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false)))) false))) (cond b3 (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false))))) (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false))))) false)) (cond b4 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) false))) (cond b2 (cond b3 (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false))) false) (cond b5 false (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false))))))) (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false))))) false)) (cond b3 (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false)))) (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false)))))) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false)))) false)) (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false)))) false) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false)))))))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) false) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false)))) false)) (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 false (cond r5 false true)) false))))) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false))) false))) (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false))) false) (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 false (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) false))))) (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)) false))) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false))) false)))) (cond b2 (cond b3 (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r4 false (cond r5 false true)) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) false)))) (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)) false)))) (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false))) false) (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false))))))) (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false))))) (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false))))) (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))))) (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false)))))) (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r5 false true)) false) (cond r2 false (cond r3 (cond r4 false (cond r5 false true)) false))))))))))

def vis_mFR0 (qL : StateL) (qR : StateR) : Bool :=
  let (b0, b1, b2, b3, b4, b5) := qL
  let (r0, r1, r2, r3, r4, r5) := qR
  (cond b0 (cond b1 (cond b2 (cond b3 false (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false))))) (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false))))))) (cond b3 (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) false) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false))))) (cond b4 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false))))) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false)))))))) (cond b2 (cond b3 (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false)))) false) (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) false) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false)))) (cond r0 false (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r4 false (cond r5 false true)) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) false)))))) (cond b3 (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false))))) (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false))))) (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false))))) (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false))))))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false))))) (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false))))) (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false)))))) (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 false (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) false))) false) (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false)))))) (cond b3 (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false)))) false) (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 false (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) false))) false) (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false))))))) (cond b2 (cond b3 (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r4 false (cond r5 false true)) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) false))) false)) (cond b4 (cond b5 false (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)) (cond r2 (cond r3 false (cond r4 (cond r5 true false) false)) false)))) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false)))) false))) (cond b3 (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false)))) (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false)))))) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false)))) false)) (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) false) false)))))

def vis_mBL (qL : StateL) (qR : StateR) : Bool :=
  let (b0, b1, b2, b3, b4, b5) := qL
  let (r0, r1, r2, r3, r4, r5) := qR
  (cond b0 (cond b1 (cond b2 (cond b3 false (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false))) false)) (cond b3 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false)) false) (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false)) false)))) (cond b2 (cond b3 (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r5 false true) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) (cond r3 (cond r4 (cond r5 false true) false) false)))) false) false) (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false)) false) false)) (cond b3 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false))) (cond b4 false (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false))))))) (cond b1 (cond b2 (cond b3 (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false))) false) (cond b4 (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 (cond r5 false true) false))))) false) (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r4 (cond r5 false true) false)) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) (cond r3 (cond r4 (cond r5 false true) false) false)))) false))) (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 false (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) false))) false) false) (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 (cond r5 false true) (cond r3 (cond r4 false (cond r5 false true)) (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r5 true false) (cond r5 false true)) false))) false)))) (cond b2 (cond b3 false (cond b4 (cond b5 (cond r0 (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 false true))))) (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 (cond r4 (cond r5 false true) false) false)) (cond r2 false (cond r3 (cond r4 (cond r5 false true) false) false)))) false) (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false)) false))) (cond b3 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false)) false) (cond b4 (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 true false))) false) false)) false) (cond b5 (cond r0 false (cond r1 (cond r2 (cond r3 (cond r4 false (cond r5 true false)) (cond r4 (cond r5 true false) false)) false) (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 (cond r5 false true) false))))) false))))))

def vis_mDL (qL : StateL) (qR : StateR) : Bool :=
  let (b0, b1, b2, b3, b4, b5) := qL
  let (r0, r1, r2, r3, r4, r5) := qR
  (cond b0 (cond b1 (cond b2 (cond b3 false (cond b4 false (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false))))))) (cond b3 false (cond b4 false (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r5 true false) (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 (cond r3 (cond r5 false true) (cond r4 false (cond r5 true false))) (cond r3 (cond r5 true false) false)))))))) (cond b2 (cond b3 (cond b4 false (cond b5 false (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 true false)))))))) (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) (cond r3 (cond r4 false (cond r5 true false)) false)))) (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) false)))))) (cond b3 false (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r5 true false) (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 (cond r3 (cond r5 false true) (cond r4 false (cond r5 true false))) (cond r3 (cond r4 (cond r5 true false) false) false))))) false)))) (cond b1 (cond b2 (cond b3 (cond b4 false (cond b5 false (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) false)) (cond r2 false (cond r3 (cond r4 false (cond r5 true false)) false)))))) (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false))) false)) (cond b3 false (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) false) false))) false))) (cond b2 (cond b3 (cond b4 false (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 false (cond r4 false (cond r5 false true))) (cond r3 false (cond r4 (cond r5 false true) false))) (cond r2 (cond r3 (cond r4 false (cond r5 true false)) false) false))))) false) (cond b3 false (cond b4 (cond b5 false (cond r0 false (cond r1 (cond r2 (cond r3 (cond r4 false (cond r5 false true)) (cond r4 (cond r5 false true) false)) false) (cond r2 (cond r3 false (cond r4 (cond r5 false true) false)) (cond r3 (cond r4 (cond r5 false true) false) (cond r4 false (cond r5 true false))))))) false)))))

@[simp]
def visMode : SegMode → StateL → StateR → Bool
  | .mAR => vis_mAR
  | .mBR => vis_mBR
  | .mER => vis_mER
  | .mFR0 => vis_mFR0
  | .mBL => vis_mBL
  | .mDL => vis_mDL

def iter4Valid (qL : StateL) (qR : StateR) : Bool :=
  let (b0, b1, b2, b3, b4, b5) := qL
  let (r0, r1, r2, r3, r4, r5) := qR
  (cond b0 (cond b1 false (cond b2 false (cond b3 (cond b4 (cond b5 (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 true false)))))) (cond r0 false (cond r1 (cond r2 (cond r5 true false) (cond r3 (cond r4 (cond r5 true false) false) (cond r5 true false))) (cond r2 (cond r3 (cond r5 false true) (cond r4 false (cond r5 true false))) (cond r3 (cond r4 (cond r5 true false) false) false))))) false) false))) (cond b1 false (cond b2 (cond b3 false (cond b4 false (cond b5 (cond r0 false (cond r1 (cond r2 false (cond r3 (cond r4 (cond r5 true false) false) (cond r4 false (cond r5 true false)))) (cond r2 (cond r3 (cond r4 false (cond r5 false true)) false) false))) (cond r0 false (cond r1 false (cond r2 false (cond r3 false (cond r4 false (cond r5 true false))))))))) false)))

abbrev SegState := SegMode × List TokL × List ℕ

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (s : SegState) : Prop :=
  visMode s.1 (dfaL s.2.1) (dfaR s.2.2) = true

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map oneWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.2.1 with
  | [] => []
  | t :: Lt => [.gadget (zWordTok t), .finWord (Lt.map zWordTok)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_oneWord (R : List ℕ) :
    evalSegRegion (.finWord (R.map oneWord)) +> (default : zB) = encLeft R := by
  induction R with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons m rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (oneWord m) (evalSegRegion (.finWord (rest.map oneWord))) default

theorem evalSegRegion_zWordTok (L : List TokL) :
    evalSegRegion (.finWord (L.map zWordTok)) +> (default : zB) = encRight (L.map tokVal) := by
  induction L with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons t rest ih =>
    simp only [List.map_cons, evalSegRegion, zWordTok, encRight, ← ih]
    exact append_assoc_blank (zWord (tokVal t)) (evalSegRegion (.finWord (rest.map zWordTok))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List TokL) (R : List ℕ) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft R :=
  evalSegRegion_oneWord R

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List TokL) (R : List ℕ) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight (L.map tokVal) := by
  cases L with
  | nil => rfl
  | cons t Lt =>
    simp only [segsR, evalSegmentedHalf, evalSegRegion, zWordTok, List.map_cons, encRight]
    rw [evalSegRegion_zWordTok Lt]

theorem noFactor_001_oWord (m : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (oWord m +> t) := by
  induction m with
  | zero =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ m ih =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encLeft : ∀ R : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLeft R)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | m :: R => by
    simp only [encLeft, oneWord, ListBlank.append]
    refine WordRunStack.noFactor_cons_of_nth_ne _ _ _
      (noFactor_001_oWord m _ (noFactor_001_encLeft R)) 1 (by decide) ?_
    rw [WordRunStack.nth_cons_one]
    cases m <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero] <;> decide

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft R)

def patR8 : List (Fin 2) := [0, 0, 0, 0, 0, 0, 0, 1]

theorem noFactor_patR8_zWordTok (tok : TokL) (t : zB) (ht : WordRunStack.NoFactor patR8 t) :
    WordRunStack.NoFactor patR8 (zWord (tokVal tok) +> t) := by
  have h0 : WordRunStack.NoFactor patR8 ((1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne patR8 1 t ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  have h1 : WordRunStack.NoFactor patR8 ((0 : Fin 2) >> (1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne patR8 0 _ h0 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h2 : WordRunStack.NoFactor patR8 ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne patR8 0 _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h3 : WordRunStack.NoFactor patR8 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne patR8 0 _ h2 3 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h4 : WordRunStack.NoFactor patR8 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne patR8 0 _ h3 4 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h5 : WordRunStack.NoFactor patR8 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne patR8 0 _ h4 5 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  have h6 : WordRunStack.NoFactor patR8 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) :=
    WordRunStack.noFactor_cons_of_nth_ne patR8 0 _ h5 6 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  cases tok with
  | t0 => simpa only [tokVal, zWord, ListBlank.append] using h0
  | t1 => simpa only [tokVal, zWord, ListBlank.append] using h1
  | t2 => simpa only [tokVal, zWord, ListBlank.append] using h2
  | t3 => simpa only [tokVal, zWord, ListBlank.append] using h3
  | t4 => simpa only [tokVal, zWord, ListBlank.append] using h4
  | t5 => simpa only [tokVal, zWord, ListBlank.append] using h5
  | t6 => simpa only [tokVal, zWord, ListBlank.append] using h6

theorem noFactor_patR8_encRight : ∀ L : List TokL, WordRunStack.NoFactor patR8 (encRight (L.map tokVal))
  | [] => WordRunStack.noFactor_default patR8 7 (by decide) (by decide)
  | tok :: L => by
    simp only [List.map_cons, encRight]
    exact noFactor_patR8_zWordTok tok _ (noFactor_patR8_encRight L)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR patR8
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_patR8_encRight L)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨_, _ | ⟨t, Lt⟩, R⟩ <;> simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mAR, L, R => (applyView (.tail []) (encLeft R)) {{0}}> (applyView (.id []) (encRight L))
  | .mBR, L, R => (applyView (.tail []) (encLeft R)) {{1}}> (applyView (.id []) (encRight L))
  | .mER, L, R => (applyView (.tail []) (encLeft R)) {{4}}> (applyView (.id []) (encRight L))
  | .mFR0, L, R => (applyView (.id []) (encLeft R)) {{5}}> (applyView (.id []) (encRight L))
  | .mBL, L, R => (applyView (.tail []) (encLeft R)) <{{1}} (applyView (.id []) (encRight L))
  | .mDL, L, R => (applyView (.tail []) (encLeft R)) <{{3}} (applyView (.id []) (encRight L))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 (s.2.1.map tokVal) s.2.2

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
    refine ⟨0, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBR =>
    refine ⟨1, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mER =>
    refine ⟨4, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mFR0 =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBL =>
    refine ⟨1, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mDL =>
    refine ⟨3, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg (.mBR, [], [0]) := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, evalSegCfg, List.map_nil, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mAR_nil (R : List ℕ) :
    (evalSegCfg .mAR [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAR_0 (L R : List ℕ) :
    (evalSegCfg .mAR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mER L (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mAR_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mAR ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (k :: L) (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_nil (R : List ℕ) :
    (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mBL [0] (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_0 (L R : List ℕ) :
    (evalSegCfg .mBR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL (push0L L) R := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0L,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBR_succ2 (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBR ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBL (0 :: k :: L) (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mER_nil (R : List ℕ) :
    (evalSegCfg .mER [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mER_0 (L R : List ℕ) :
    (evalSegCfg .mER (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mFR0 L R := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mER_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mER ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mFR0_nil (R : List ℕ) :
    (evalSegCfg .mFR0 [] R) [target_tm]⊢⁺ evalSegCfg .mER [] (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mFR0_0 (L R : List ℕ) :
    (evalSegCfg .mFR0 (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mBL (0 :: push0L L) R := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0L,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mFR0_succ (k : ℕ) (L R : List ℕ) :
    (evalSegCfg .mFR0 ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER (k :: L) (0 :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBL_nil_nil :
    (evalSegCfg .mBL [] []) [target_tm]⊢⁺ evalSegCfg .mBL [0] [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBL_succ_nil (k : ℕ) (L : List ℕ) :
    (evalSegCfg .mBL ((k + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mBL (0 :: k :: L) [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mBL_0 (L R : List ℕ) :
    (evalSegCfg .mBL L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (push0L L) (bumpR R) := by
  cases L <;> cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0L, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mBL_succ (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mBL L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (push0L L) (m :: R) := by
  cases L <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, push0L,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mDL_nil (L : List ℕ) :
    (evalSegCfg .mDL L []) [target_tm]⊢⁺ evalSegCfg .mAR L [0] := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDL_0 (L R : List ℕ) :
    (evalSegCfg .mDL L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: L) (bumpR R) := by
  cases R <;> (
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord, bumpR,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute)

theorem step_mDL_succ (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mDL L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (0 :: L) (m :: R) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]; execute

theorem step_mDL_run (m : ℕ) (L R : List ℕ) :
    (evalSegCfg .mDL L (m :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: prependZeros m L) (bumpR R) := by
  induction m generalizing L with
  | zero => exact step_mDL_0 L R
  | succ m ih =>
    have ih' := ih (0 :: L)
    rw [prependZeros_cons0 m L] at ih'
    exact stepPlus_trans (step_mDL_succ m L R) ih'

theorem step_mBR_1_halts (L R : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mBR (1 :: L) R) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mBR (1 :: L) R) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) (applyView (.tail []) (encLeft R))) {{2}}> (ListBlank.cons (1 : Fin 2) (encRight L))) := by
    cases R <;> (
      simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]; execute)
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

theorem step_mBL_0_nil_halts (L : List ℕ) :
    ∃ cfg_h, ((evalSegCfg .mBL (0 :: L) []) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mBL (0 :: L) []) [target_tm]⊢⁺
      ((ListBlank.cons (1 : Fin 2) default) {{2}}> (ListBlank.cons (1 : Fin 2) (encRight L))) := by
    simp only [evalSegCfg, applyView, encLeft, encRight, oneWord, oWord, zWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]; execute
  refine ⟨_, h1, ?_⟩
  simp [step, target_tm]

/-- Multi-token `.mER` sweep consuming arbitrary `.t1` (`01`) runs across `L : List TokL`. -/
@[simp]
def sweepER : List TokL → List ℕ → SegState
  | [], R => (.mAR, [], bumpR R)
  | .t0 :: L, R => (.mFR0, L, R)
  | .t1 :: L, R => sweepER L (bumpR (bumpR R))
  | .t2 :: L, R => (.mAR, .t1 :: L, bumpR R)
  | .t3 :: L, R => (.mAR, .t2 :: L, bumpR R)
  | .t4 :: L, R => (.mAR, .t3 :: L, bumpR R)
  | .t5 :: L, R => (.mAR, .t4 :: L, bumpR R)
  | .t6 :: L, R => (.mAR, .t5 :: L, bumpR R)

theorem step_sweepER (L : List TokL) (R : List ℕ) :
    (evalCfg (.mER, L, R)) [target_tm]⊢⁺ evalCfg (sweepER L R) := by
  induction L generalizing R with
  | nil => exact step_mER_nil R
  | cons tok L ih =>
    cases tok with
    | t0 => exact step_mER_0 (L.map tokVal) R
    | t1 =>
      exact stepPlus_trans
        (stepPlus_trans (step_mER_succ 0 (L.map tokVal) R) (step_mAR_0 (L.map tokVal) (bumpR R)))
        (ih (bumpR (bumpR R)))
    | t2 => exact step_mER_succ 1 (L.map tokVal) R
    | t3 => exact step_mER_succ 2 (L.map tokVal) R
    | t4 => exact step_mER_succ 3 (L.map tokVal) R
    | t5 => exact step_mER_succ 4 (L.map tokVal) R
    | t6 => exact step_mER_succ 5 (L.map tokVal) R

@[simp]
def stepMacro : SegState → Option SegState
  | (.mAR, [], R) => some (.mBR, [], bumpR R)
  | (.mAR, .t0 :: L, R) => some (.mER, L, bumpR R)
  | (.mAR, .t1 :: L, R) => some (.mBR, .t0 :: L, bumpR R)
  | (.mAR, .t2 :: L, R) => some (.mBR, .t1 :: L, bumpR R)
  | (.mAR, .t3 :: L, R) => some (.mBR, .t2 :: L, bumpR R)
  | (.mAR, .t4 :: L, R) => some (.mBR, .t3 :: L, bumpR R)
  | (.mAR, .t5 :: L, R) => some (.mBR, .t4 :: L, bumpR R)
  | (.mAR, .t6 :: L, R) => some (.mBR, .t5 :: L, bumpR R)
  | (.mBR, [], R) => some (.mBL, [.t0], bumpR R)
  | (.mBR, .t0 :: L, R) => (push0LTok L).map (fun Lp => (.mDL, Lp, R))
  | (.mBR, .t1 :: _, _) => none
  | (.mBR, .t2 :: L, R) => some (.mBL, .t0 :: .t0 :: L, bumpR R)
  | (.mBR, .t3 :: L, R) => some (.mBL, .t0 :: .t1 :: L, bumpR R)
  | (.mBR, .t4 :: L, R) => some (.mBL, .t0 :: .t2 :: L, bumpR R)
  | (.mBR, .t5 :: L, R) => some (.mBL, .t0 :: .t3 :: L, bumpR R)
  | (.mBR, .t6 :: L, R) => some (.mBL, .t0 :: .t4 :: L, bumpR R)
  | (.mER, L, R) => some (sweepER L R)
  | (.mFR0, [], R) => some (.mER, [], 0 :: R)
  | (.mFR0, .t0 :: L, R) => (push0LTok L).map (fun Lp => (.mBL, .t0 :: Lp, R))
  | (.mFR0, .t1 :: L, R) => some (.mER, .t0 :: L, 0 :: R)
  | (.mFR0, .t2 :: L, R) => some (.mER, .t1 :: L, 0 :: R)
  | (.mFR0, .t3 :: L, R) => some (.mER, .t2 :: L, 0 :: R)
  | (.mFR0, .t4 :: L, R) => some (.mER, .t3 :: L, 0 :: R)
  | (.mFR0, .t5 :: L, R) => some (.mER, .t4 :: L, 0 :: R)
  | (.mFR0, .t6 :: L, R) => some (.mER, .t5 :: L, 0 :: R)
  | (.mBL, [], []) => some (.mBL, [.t0], [0])
  | (.mBL, .t0 :: _, []) => none
  | (.mBL, .t1 :: L, []) => some (.mBL, .t0 :: .t0 :: L, [0])
  | (.mBL, .t2 :: L, []) => some (.mBL, .t0 :: .t1 :: L, [0])
  | (.mBL, .t3 :: L, []) => some (.mBL, .t0 :: .t2 :: L, [0])
  | (.mBL, .t4 :: L, []) => some (.mBL, .t0 :: .t3 :: L, [0])
  | (.mBL, .t5 :: L, []) => some (.mBL, .t0 :: .t4 :: L, [0])
  | (.mBL, .t6 :: L, []) => some (.mBL, .t0 :: .t5 :: L, [0])
  | (.mBL, L, 0 :: R) => (push0LTok L).map (fun Lp => (.mAR, Lp, bumpR R))
  | (.mBL, L, (m + 1) :: R) => (push0LTok L).map (fun Lp => (.mDL, Lp, m :: R))
  | (.mDL, L, []) => some (.mAR, L, [0])
  | (.mDL, L, m :: R) => some (.mAR, .t0 :: prependZerosTok m L, bumpR R)

theorem map_push0LTok (L Lp : List TokL) (h : push0LTok L = some Lp) :
    Lp.map tokVal = push0L (L.map tokVal) := by
  rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩ <;>
    simp [push0LTok] at h <;> subst h <;> rfl

theorem segmented_step_sound (s s' : SegState) (h : stepMacro s = some s') :
    (evalCfg s) [target_tm]⊢⁺ evalCfg s' := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR =>
    rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩ <;>
      simp [stepMacro] at h <;> subst h
    · exact step_mAR_nil R
    · exact step_mAR_0 (L.map tokVal) R
    · exact step_mAR_succ 0 (L.map tokVal) R
    · exact step_mAR_succ 1 (L.map tokVal) R
    · exact step_mAR_succ 2 (L.map tokVal) R
    · exact step_mAR_succ 3 (L.map tokVal) R
    · exact step_mAR_succ 4 (L.map tokVal) R
    · exact step_mAR_succ 5 (L.map tokVal) R
  | mBR =>
    rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
    · simp [stepMacro] at h; subst h; exact step_mBR_nil R
    · simp only [stepMacro, Option.map_eq_some_iff] at h
      rcases h with ⟨Lp, hp, rfl⟩
      simp only [evalCfg, List.map_cons, tokVal, map_push0LTok L Lp hp]
      exact step_mBR_0 (L.map tokVal) R
    · simp [stepMacro] at h
    · simp [stepMacro] at h; subst h; exact step_mBR_succ2 0 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mBR_succ2 1 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mBR_succ2 2 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mBR_succ2 3 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mBR_succ2 4 (L.map tokVal) R
  | mER =>
    simp [stepMacro] at h; subst h; exact step_sweepER L R
  | mFR0 =>
    rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
    · simp [stepMacro] at h; subst h; exact step_mFR0_nil R
    · simp only [stepMacro, Option.map_eq_some_iff] at h
      rcases h with ⟨Lp, hp, rfl⟩
      simp only [evalCfg, List.map_cons, tokVal, map_push0LTok L Lp hp]
      exact step_mFR0_0 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mFR0_succ 0 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mFR0_succ 1 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mFR0_succ 2 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mFR0_succ 3 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mFR0_succ 4 (L.map tokVal) R
    · simp [stepMacro] at h; subst h; exact step_mFR0_succ 5 (L.map tokVal) R
  | mBL =>
    rcases R with _ | ⟨_ | mR, R⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
      · simp [stepMacro] at h; subst h; exact step_mBL_nil_nil
      · simp [stepMacro] at h
      · simp [stepMacro] at h; subst h; exact step_mBL_succ_nil 0 (L.map tokVal)
      · simp [stepMacro] at h; subst h; exact step_mBL_succ_nil 1 (L.map tokVal)
      · simp [stepMacro] at h; subst h; exact step_mBL_succ_nil 2 (L.map tokVal)
      · simp [stepMacro] at h; subst h; exact step_mBL_succ_nil 3 (L.map tokVal)
      · simp [stepMacro] at h; subst h; exact step_mBL_succ_nil 4 (L.map tokVal)
      · simp [stepMacro] at h; subst h; exact step_mBL_succ_nil 5 (L.map tokVal)
    · simp only [stepMacro, Option.map_eq_some_iff] at h
      rcases h with ⟨Lp, hp, rfl⟩
      simp only [evalCfg, map_push0LTok L Lp hp]
      exact step_mBL_0 (L.map tokVal) R
    · simp only [stepMacro, Option.map_eq_some_iff] at h
      rcases h with ⟨Lp, hp, rfl⟩
      simp only [evalCfg, map_push0LTok L Lp hp]
      exact step_mBL_succ mR (L.map tokVal) R
  | mDL =>
    rcases R with _ | ⟨mR, R⟩
    · simp [stepMacro] at h; subst h; exact step_mDL_nil (L.map tokVal)
    · simp [stepMacro] at h; subst h
      simp only [evalCfg, List.map_cons, tokVal, map_prependZerosTok]
      exact step_mDL_run mR (L.map tokVal) R

theorem valid_s0 : ValidSeg (.mBR, [], [0]) := by unfold ValidSeg; decide

theorem valid_mAR_nil : ∀ qR : StateR, vis_mAR qL0 qR = true → vis_mBR qL0 (bumpRQ qR) = true := by decide
theorem valid_mAR_t0 : ∀ (q1 : StateL) (qR : StateR), vis_mAR (stepL_t0 q1) qR = true → vis_mER q1 (bumpRQ qR) = true := by decide
theorem valid_mAR_t1 : ∀ (q1 : StateL) (qR : StateR), vis_mAR (stepL_t1 q1) qR = true → vis_mBR (stepL_t0 q1) (bumpRQ qR) = true := by decide
theorem valid_mAR_t2 : ∀ (q1 : StateL) (qR : StateR), vis_mAR (stepL_t2 q1) qR = true → vis_mBR (stepL_t1 q1) (bumpRQ qR) = true := by decide
theorem valid_mAR_t3 : ∀ (q1 : StateL) (qR : StateR), vis_mAR (stepL_t3 q1) qR = true → vis_mBR (stepL_t2 q1) (bumpRQ qR) = true := by decide
theorem valid_mAR_t4 : ∀ (q1 : StateL) (qR : StateR), vis_mAR (stepL_t4 q1) qR = true → vis_mBR (stepL_t3 q1) (bumpRQ qR) = true := by decide
theorem valid_mAR_t5 : ∀ (q1 : StateL) (qR : StateR), vis_mAR (stepL_t5 q1) qR = true → vis_mBR (stepL_t4 q1) (bumpRQ qR) = true := by decide
theorem valid_mAR_t6 : ∀ (q1 : StateL) (qR : StateR), vis_mAR (stepL_t6 q1) qR = true → vis_mBR (stepL_t5 q1) (bumpRQ qR) = true := by decide

theorem valid_mBR_nil : ∀ qR : StateR, vis_mBR qL0 qR = true → vis_mBL (stepL_t0 qL0) (bumpRQ qR) = true := by decide
theorem valid_mBR_0_nil : ∀ qR : StateR, vis_mBR (stepL_t0 qL0) qR = true → vis_mDL qL0 qR = true := by decide
theorem valid_mBR_0_t0 : ∀ (q2 : StateL) (qR : StateR), vis_mBR (stepL_t0 (stepL_t0 q2)) qR = true → vis_mDL (stepL_t1 q2) qR = true := by decide
theorem valid_mBR_0_t1 : ∀ (q2 : StateL) (qR : StateR), vis_mBR (stepL_t0 (stepL_t1 q2)) qR = true → vis_mDL (stepL_t2 q2) qR = true := by decide
theorem valid_mBR_0_t2 : ∀ (q2 : StateL) (qR : StateR), vis_mBR (stepL_t0 (stepL_t2 q2)) qR = true → vis_mDL (stepL_t3 q2) qR = true := by decide
theorem valid_mBR_0_t3 : ∀ (q2 : StateL) (qR : StateR), vis_mBR (stepL_t0 (stepL_t3 q2)) qR = true → vis_mDL (stepL_t4 q2) qR = true := by decide
theorem valid_mBR_0_t4 : ∀ (q2 : StateL) (qR : StateR), vis_mBR (stepL_t0 (stepL_t4 q2)) qR = true → vis_mDL (stepL_t5 q2) qR = true := by decide
theorem valid_mBR_0_t5 : ∀ (q2 : StateL) (qR : StateR), vis_mBR (stepL_t0 (stepL_t5 q2)) qR = true → vis_mDL (stepL_t6 q2) qR = true := by decide
theorem valid_mBR_0_no_t6 : ∀ (q2 : StateL) (qR : StateR), vis_mBR (stepL_t0 (stepL_t6 q2)) qR = false := by decide
theorem valid_mBR_t2 : ∀ (q1 : StateL) (qR : StateR), vis_mBR (stepL_t2 q1) qR = true → vis_mBL (stepL_t0 (stepL_t0 q1)) (bumpRQ qR) = true := by decide
theorem valid_mBR_t3 : ∀ (q1 : StateL) (qR : StateR), vis_mBR (stepL_t3 q1) qR = true → vis_mBL (stepL_t0 (stepL_t1 q1)) (bumpRQ qR) = true := by decide
theorem valid_mBR_t4 : ∀ (q1 : StateL) (qR : StateR), vis_mBR (stepL_t4 q1) qR = true → vis_mBL (stepL_t0 (stepL_t2 q1)) (bumpRQ qR) = true := by decide
theorem valid_mBR_t5 : ∀ (q1 : StateL) (qR : StateR), vis_mBR (stepL_t5 q1) qR = true → vis_mBL (stepL_t0 (stepL_t3 q1)) (bumpRQ qR) = true := by decide
theorem valid_mBR_t6 : ∀ (q1 : StateL) (qR : StateR), vis_mBR (stepL_t6 q1) qR = true → vis_mBL (stepL_t0 (stepL_t4 q1)) (bumpRQ qR) = true := by decide

theorem valid_mER_nil : ∀ qR : StateR, vis_mER qL0 qR = true → vis_mAR qL0 (bumpRQ qR) = true := by decide
theorem valid_mER_t0 : ∀ (q1 : StateL) (qR : StateR), vis_mER (stepL_t0 q1) qR = true → vis_mFR0 q1 qR = true := by decide
theorem valid_mER_t1 : ∀ (q1 : StateL) (qR : StateR), vis_mER (stepL_t1 q1) qR = true → vis_mAR (stepL_t0 q1) (bumpRQ qR) = true := by decide
theorem valid_mER_t2 : ∀ (q1 : StateL) (qR : StateR), vis_mER (stepL_t2 q1) qR = true → vis_mAR (stepL_t1 q1) (bumpRQ qR) = true := by decide
theorem valid_mER_t3 : ∀ (q1 : StateL) (qR : StateR), vis_mER (stepL_t3 q1) qR = true → vis_mAR (stepL_t2 q1) (bumpRQ qR) = true := by decide
theorem valid_mER_t4 : ∀ (q1 : StateL) (qR : StateR), vis_mER (stepL_t4 q1) qR = true → vis_mAR (stepL_t3 q1) (bumpRQ qR) = true := by decide
theorem valid_mER_t5 : ∀ (q1 : StateL) (qR : StateR), vis_mER (stepL_t5 q1) qR = true → vis_mAR (stepL_t4 q1) (bumpRQ qR) = true := by decide
theorem valid_mER_t6 : ∀ (q1 : StateL) (qR : StateR), vis_mER (stepL_t6 q1) qR = true → vis_mAR (stepL_t5 q1) (bumpRQ qR) = true := by decide

theorem valid_sweepER (L : List TokL) (R : List ℕ) (hv : ValidSeg (.mER, L, R)) :
    ValidSeg (sweepER L R) := by
  induction L generalizing R with
  | nil =>
    simp only [sweepER, ValidSeg, visMode, dfaL, dfaR_bumpR] at hv ⊢
    exact valid_mER_nil (dfaR R) hv
  | cons tok L ih =>
    cases tok with
    | t0 => exact valid_mER_t0 (dfaL L) (dfaR R) hv
    | t1 =>
      have h1 : ValidSeg (.mAR, .t0 :: L, bumpR R) := by
        simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢
        exact valid_mER_t1 (dfaL L) (dfaR R) hv
      have h2 : ValidSeg (.mER, L, bumpR (bumpR R)) := by
        simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at h1 ⊢
        exact valid_mAR_t0 (dfaL L) (bumpRQ (dfaR R)) h1
      exact ih (bumpR (bumpR R)) h2
    | t2 =>
      simp only [sweepER, ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢
      exact valid_mER_t2 (dfaL L) (dfaR R) hv
    | t3 =>
      simp only [sweepER, ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢
      exact valid_mER_t3 (dfaL L) (dfaR R) hv
    | t4 =>
      simp only [sweepER, ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢
      exact valid_mER_t4 (dfaL L) (dfaR R) hv
    | t5 =>
      simp only [sweepER, ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢
      exact valid_mER_t5 (dfaL L) (dfaR R) hv
    | t6 =>
      simp only [sweepER, ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢
      exact valid_mER_t6 (dfaL L) (dfaR R) hv

theorem valid_mFR0_nil : ∀ qR : StateR, vis_mFR0 qL0 qR = true → vis_mER qL0 (stepR_c0 qR) = true := by decide
theorem valid_mFR0_0_nil : ∀ qR : StateR, vis_mFR0 (stepL_t0 qL0) qR = true → vis_mBL (stepL_t0 qL0) qR = true := by decide
theorem valid_mFR0_0_t0 : ∀ (q2 : StateL) (qR : StateR), vis_mFR0 (stepL_t0 (stepL_t0 q2)) qR = true → vis_mBL (stepL_t0 (stepL_t1 q2)) qR = true := by decide
theorem valid_mFR0_0_t1 : ∀ (q2 : StateL) (qR : StateR), vis_mFR0 (stepL_t0 (stepL_t1 q2)) qR = true → vis_mBL (stepL_t0 (stepL_t2 q2)) qR = true := by decide
theorem valid_mFR0_0_t2 : ∀ (q2 : StateL) (qR : StateR), vis_mFR0 (stepL_t0 (stepL_t2 q2)) qR = true → vis_mBL (stepL_t0 (stepL_t3 q2)) qR = true := by decide
theorem valid_mFR0_0_t3 : ∀ (q2 : StateL) (qR : StateR), vis_mFR0 (stepL_t0 (stepL_t3 q2)) qR = true → vis_mBL (stepL_t0 (stepL_t4 q2)) qR = true := by decide
theorem valid_mFR0_0_t4 : ∀ (q2 : StateL) (qR : StateR), vis_mFR0 (stepL_t0 (stepL_t4 q2)) qR = true → vis_mBL (stepL_t0 (stepL_t5 q2)) qR = true := by decide
theorem valid_mFR0_0_t5 : ∀ (q2 : StateL) (qR : StateR), vis_mFR0 (stepL_t0 (stepL_t5 q2)) qR = true → vis_mBL (stepL_t0 (stepL_t6 q2)) qR = true := by decide
theorem valid_mFR0_0_no_t6 : ∀ (q2 : StateL) (qR : StateR), vis_mFR0 (stepL_t0 (stepL_t6 q2)) qR = false := by decide
theorem valid_mFR0_t1 : ∀ (q1 : StateL) (qR : StateR), vis_mFR0 (stepL_t1 q1) qR = true → vis_mER (stepL_t0 q1) (stepR_c0 qR) = true := by decide
theorem valid_mFR0_t2 : ∀ (q1 : StateL) (qR : StateR), vis_mFR0 (stepL_t2 q1) qR = true → vis_mER (stepL_t1 q1) (stepR_c0 qR) = true := by decide
theorem valid_mFR0_t3 : ∀ (q1 : StateL) (qR : StateR), vis_mFR0 (stepL_t3 q1) qR = true → vis_mER (stepL_t2 q1) (stepR_c0 qR) = true := by decide
theorem valid_mFR0_t4 : ∀ (q1 : StateL) (qR : StateR), vis_mFR0 (stepL_t4 q1) qR = true → vis_mER (stepL_t3 q1) (stepR_c0 qR) = true := by decide
theorem valid_mFR0_t5 : ∀ (q1 : StateL) (qR : StateR), vis_mFR0 (stepL_t5 q1) qR = true → vis_mER (stepL_t4 q1) (stepR_c0 qR) = true := by decide
theorem valid_mFR0_t6 : ∀ (q1 : StateL) (qR : StateR), vis_mFR0 (stepL_t6 q1) qR = true → vis_mER (stepL_t5 q1) (stepR_c0 qR) = true := by decide

theorem valid_mBL_nil_nil : vis_mBL qL0 qR0 = true → vis_mBL (stepL_t0 qL0) (stepR_c0 qR0) = true := by decide
theorem valid_mBL_t1_nil : ∀ q1 : StateL, vis_mBL (stepL_t1 q1) qR0 = true → vis_mBL (stepL_t0 (stepL_t0 q1)) (stepR_c0 qR0) = true := by decide
theorem valid_mBL_t2_nil : ∀ q1 : StateL, vis_mBL (stepL_t2 q1) qR0 = true → vis_mBL (stepL_t0 (stepL_t1 q1)) (stepR_c0 qR0) = true := by decide
theorem valid_mBL_t3_nil : ∀ q1 : StateL, vis_mBL (stepL_t3 q1) qR0 = true → vis_mBL (stepL_t0 (stepL_t2 q1)) (stepR_c0 qR0) = true := by decide
theorem valid_mBL_t4_nil : ∀ q1 : StateL, vis_mBL (stepL_t4 q1) qR0 = true → vis_mBL (stepL_t0 (stepL_t3 q1)) (stepR_c0 qR0) = true := by decide
theorem valid_mBL_t5_nil : ∀ q1 : StateL, vis_mBL (stepL_t5 q1) qR0 = true → vis_mBL (stepL_t0 (stepL_t4 q1)) (stepR_c0 qR0) = true := by decide
theorem valid_mBL_t6_nil : ∀ q1 : StateL, vis_mBL (stepL_t6 q1) qR0 = true → vis_mBL (stepL_t0 (stepL_t5 q1)) (stepR_c0 qR0) = true := by decide
theorem valid_mBL_0_nil : ∀ qR1 : StateR, vis_mBL qL0 (stepR_c0 qR1) = true → vis_mAR qL0 (bumpRQ qR1) = true := by decide
theorem valid_mBL_0_t0 : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t0 q1) (stepR_c0 qR1) = true → vis_mAR (stepL_t1 q1) (bumpRQ qR1) = true := by decide
theorem valid_mBL_0_t1 : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t1 q1) (stepR_c0 qR1) = true → vis_mAR (stepL_t2 q1) (bumpRQ qR1) = true := by decide
theorem valid_mBL_0_t2 : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t2 q1) (stepR_c0 qR1) = true → vis_mAR (stepL_t3 q1) (bumpRQ qR1) = true := by decide
theorem valid_mBL_0_t3 : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t3 q1) (stepR_c0 qR1) = true → vis_mAR (stepL_t4 q1) (bumpRQ qR1) = true := by decide
theorem valid_mBL_0_t4 : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t4 q1) (stepR_c0 qR1) = true → vis_mAR (stepL_t5 q1) (bumpRQ qR1) = true := by decide
theorem valid_mBL_0_t5 : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t5 q1) (stepR_c0 qR1) = true → vis_mAR (stepL_t6 q1) (bumpRQ qR1) = true := by decide
theorem valid_mBL_0_no_t6 : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t6 q1) (stepR_c0 qR1) = false := by decide
theorem valid_mBL_succ_nil (tk : Top10) : ∀ qR1 : StateR, vis_mBL qL0 (stepR qR1 (bumpTop10 tk)) = true → vis_mDL qL0 (stepR qR1 tk) = true := by cases tk <;> decide
theorem valid_mBL_succ_t0 (tk : Top10) : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t0 q1) (stepR qR1 (bumpTop10 tk)) = true → vis_mDL (stepL_t1 q1) (stepR qR1 tk) = true := by cases tk <;> decide
theorem valid_mBL_succ_t1 (tk : Top10) : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t1 q1) (stepR qR1 (bumpTop10 tk)) = true → vis_mDL (stepL_t2 q1) (stepR qR1 tk) = true := by cases tk <;> decide
theorem valid_mBL_succ_t2 (tk : Top10) : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t2 q1) (stepR qR1 (bumpTop10 tk)) = true → vis_mDL (stepL_t3 q1) (stepR qR1 tk) = true := by cases tk <;> decide
theorem valid_mBL_succ_t3 (tk : Top10) : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t3 q1) (stepR qR1 (bumpTop10 tk)) = true → vis_mDL (stepL_t4 q1) (stepR qR1 tk) = true := by cases tk <;> decide
theorem valid_mBL_succ_t4 (tk : Top10) : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t4 q1) (stepR qR1 (bumpTop10 tk)) = true → vis_mDL (stepL_t5 q1) (stepR qR1 tk) = true := by cases tk <;> decide
theorem valid_mBL_succ_t5 (tk : Top10) : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t5 q1) (stepR qR1 (bumpTop10 tk)) = true → vis_mDL (stepL_t6 q1) (stepR qR1 tk) = true := by cases tk <;> decide
theorem valid_mBL_succ_no_t6 (tk : Top10) : ∀ (q1 : StateL) (qR1 : StateR), vis_mBL (stepL_t6 q1) (stepR qR1 (bumpTop10 tk)) = false := by cases tk <;> decide

@[simp]
def iterStep0 : ℕ → StateL → StateL
  | 0, q => q
  | n + 1, q => stepL_t0 (iterStep0 n q)

theorem dfaL_prependZerosTok (m : ℕ) (L : List TokL) :
    dfaL (prependZerosTok m L) = iterStep0 m (dfaL L) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prependZerosTok, dfaL, stepL, iterStep0, ih]

theorem valid_mDL_nil : ∀ qL : StateL, vis_mDL qL qR0 = true → vis_mAR qL (stepR_c0 qR0) = true := by decide
theorem valid_mDL_c0 : ∀ (qL : StateL) (qR1 : StateR), vis_mDL qL (stepR_c0 qR1) = true → vis_mAR (iterStep0 1 qL) (bumpRQ qR1) = true := by decide
theorem valid_mDL_c1 : ∀ (qL : StateL) (qR1 : StateR), vis_mDL qL (stepR_c1 qR1) = true → vis_mAR (iterStep0 2 qL) (bumpRQ qR1) = true := by decide
theorem valid_mDL_c2 : ∀ (qL : StateL) (qR1 : StateR), vis_mDL qL (stepR_c2 qR1) = true → vis_mAR (iterStep0 3 qL) (bumpRQ qR1) = true := by decide
theorem valid_mDL_c3 : ∀ (qL : StateL) (qR1 : StateR), vis_mDL qL (stepR_c3 qR1) = true → vis_mAR (iterStep0 4 qL) (bumpRQ qR1) = true := by decide
theorem valid_mDL_c4 : ∀ (qL : StateL) (qR1 : StateR), vis_mDL qL (stepR_c4 qR1) = true → vis_mAR (iterStep0 5 qL) (bumpRQ qR1) = true := by decide
theorem valid_mDL_c5 : ∀ (qL : StateL) (qR1 : StateR), vis_mDL qL (stepR_c5 qR1) = true → vis_mAR (iterStep0 6 qL) (bumpRQ qR1) = true := by decide
abbrev Mod4 := Bool × Bool

@[simp]
def nextMod4 : Mod4 → Mod4
  | (false, false) => (false, true)
  | (false, true) => (true, false)
  | (true, false) => (true, true)
  | (true, true) => (false, false)

@[simp]
def mod4Of : ℕ → Mod4
  | 0 => (false, false)
  | k + 1 => nextMod4 (mod4Of k)

@[simp]
def top10Ge6 : Mod4 → Top10
  | (false, false) => .c6
  | (false, true) => .c7
  | (true, false) => .c8
  | (true, true) => .c9

theorem top10Of_ge6 (k : ℕ) : top10Of (k + 6) = top10Ge6 (mod4Of k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change bumpTop10 (top10Of (k + 6)) = top10Ge6 (nextMod4 (mod4Of k))
    rw [ih]
    rcases mod4Of k with ⟨_ | _, _ | _⟩ <;> rfl

@[simp]
def seedGe6 : Mod4 → StateL → StateL
  | (false, false), q => iterStep0 7 q
  | (false, true), q => iterStep0 8 q
  | (true, false), q => iterStep0 9 q
  | (true, true), q => iterStep0 10 q

@[simp]
def iter4Step0 : ℕ → StateL → StateL
  | 0, q => q
  | j + 1, q => iterStep0 4 (iter4Step0 j q)

theorem stepL0_iter4Step0 (j : ℕ) (q : StateL) :
    stepL_t0 (iter4Step0 j q) = iter4Step0 j (stepL_t0 q) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iter4Step0, iterStep0, ih]

theorem iterStep0_ge6 (k : ℕ) (q : StateL) :
    ∃ j : ℕ, iterStep0 (k + 7) q = iter4Step0 j (seedGe6 (mod4Of k) q) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨j, hj⟩
    change ∃ j', stepL_t0 (iterStep0 (k + 7) q) = iter4Step0 j' (seedGe6 (nextMod4 (mod4Of k)) q)
    rw [hj, stepL0_iter4Step0]
    rcases hmk : mod4Of k with ⟨_ | _, _ | _⟩
    · exact ⟨j, rfl⟩
    · exact ⟨j, rfl⟩
    · exact ⟨j, rfl⟩
    · refine ⟨j + 1, ?_⟩
      change iter4Step0 j (stepL_t0 (iterStep0 10 q)) =
        stepL_t0 (stepL_t0 (stepL_t0 (stepL_t0 (iter4Step0 j (iterStep0 7 q)))))
      rw [stepL0_iter4Step0, stepL0_iter4Step0, stepL0_iter4Step0, stepL0_iter4Step0]
      rfl

theorem iter4_seed (r : Mod4) : ∀ (qL : StateL) (qR1 : StateR),
    vis_mDL qL (stepR qR1 (top10Ge6 r)) = true → iter4Valid (seedGe6 r qL) (bumpRQ qR1) = true := by
  rcases r with ⟨_ | _, _ | _⟩ <;> decide

theorem iter4_step : ∀ (q : StateL) (bqR1 : StateR),
    iter4Valid q bqR1 = true → iter4Valid (iterStep0 4 q) bqR1 = true := by decide

theorem iter4_out : ∀ (q : StateL) (bqR1 : StateR),
    iter4Valid q bqR1 = true → vis_mAR q bqR1 = true := by decide

theorem iter4_preserve (j : ℕ) (q : StateL) (bqR1 : StateR) (h : iter4Valid q bqR1 = true) :
    iter4Valid (iter4Step0 j q) bqR1 = true := by
  induction j with
  | zero => exact h
  | succ j ih => exact iter4_step (iter4Step0 j q) bqR1 ih

theorem valid_mDL_ge6 (k : ℕ) (L : List TokL) (R : List ℕ) (hv : ValidSeg (.mDL, L, (k + 6) :: R)) :
    ValidSeg (.mAR, .t0 :: prependZerosTok (k + 6) L, bumpR R) := by
  simp only [ValidSeg, visMode, dfaR, top10Of_ge6] at hv
  simp only [ValidSeg, visMode, dfaL, stepL, dfaL_prependZerosTok, dfaR_bumpR]
  change vis_mAR (iterStep0 (k + 7) (dfaL L)) (bumpRQ (dfaR R)) = true
  rcases iterStep0_ge6 k (dfaL L) with ⟨j, hj⟩
  rw [hj]
  exact iter4_out _ _ (iter4_preserve j _ _ (iter4_seed (mod4Of k) (dfaL L) (dfaR R) hv))

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR =>
    rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
    · exact ⟨_, segmented_step_sound (.mAR, [], R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, dfaR_bumpR] at hv ⊢; exact valid_mAR_nil _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mAR, .t0 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mAR_t0 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mAR, .t1 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mAR_t1 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mAR, .t2 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mAR_t2 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mAR, .t3 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mAR_t3 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mAR, .t4 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mAR_t4 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mAR, .t5 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mAR_t5 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mAR, .t6 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mAR_t6 _ _ hv, rfl⟩⟩
  | mBR =>
    rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
    · exact ⟨_, segmented_step_sound (.mBR, [], R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mBR_nil _ hv, rfl⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L'⟩
      · exact ⟨_, segmented_step_sound (.mBR, [.t0], R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mBR_0_nil _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBR, .t0 :: .t0 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mBR_0_t0 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBR, .t0 :: .t1 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mBR_0_t1 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBR, .t0 :: .t2 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mBR_0_t2 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBR, .t0 :: .t3 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mBR_0_t3 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBR, .t0 :: .t4 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mBR_0_t4 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBR, .t0 :: .t5 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mBR_0_t5 _ _ hv, rfl⟩⟩
      · simp only [ValidSeg, visMode, dfaL, stepL] at hv; rw [valid_mBR_0_no_t6] at hv; cases hv
    · rcases step_mBR_1_halts (L.map tokVal) R with ⟨cfg_h, hplus, hhalt⟩
      exact ⟨cfg_h, hplus, Or.inr hhalt⟩
    · exact ⟨_, segmented_step_sound (.mBR, .t2 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mBR_t2 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mBR, .t3 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mBR_t3 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mBR, .t4 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mBR_t4 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mBR, .t5 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mBR_t5 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mBR, .t6 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR_bumpR] at hv ⊢; exact valid_mBR_t6 _ _ hv, rfl⟩⟩
  | mER =>
    exact ⟨_, segmented_step_sound (.mER, L, R) _ rfl, Or.inl ⟨_, valid_sweepER L R hv, rfl⟩⟩
  | mFR0 =>
    rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
    · exact ⟨_, segmented_step_sound (.mFR0, [], R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mFR0_nil _ hv, rfl⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L'⟩
      · exact ⟨_, segmented_step_sound (.mFR0, [.t0], R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mFR0_0_nil _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mFR0, .t0 :: .t0 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mFR0_0_t0 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mFR0, .t0 :: .t1 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mFR0_0_t1 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mFR0, .t0 :: .t2 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mFR0_0_t2 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mFR0, .t0 :: .t3 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mFR0_0_t3 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mFR0, .t0 :: .t4 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mFR0_0_t4 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mFR0, .t0 :: .t5 :: L', R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL] at hv ⊢; exact valid_mFR0_0_t5 _ _ hv, rfl⟩⟩
      · simp only [ValidSeg, visMode, dfaL, stepL] at hv; rw [valid_mFR0_0_no_t6] at hv; cases hv
    · exact ⟨_, segmented_step_sound (.mFR0, .t1 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mFR0_t1 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mFR0, .t2 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mFR0_t2 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mFR0, .t3 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mFR0_t3 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mFR0, .t4 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mFR0_t4 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mFR0, .t5 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mFR0_t5 _ _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mFR0, .t6 :: L, R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mFR0_t6 _ _ hv, rfl⟩⟩
  | mBL =>
    rcases R with _ | ⟨_ | mR, R⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
      · exact ⟨_, segmented_step_sound (.mBL, [], []) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mBL_nil_nil hv, rfl⟩⟩
      · rcases step_mBL_0_nil_halts (L.map tokVal) with ⟨cfg_h, hplus, hhalt⟩
        exact ⟨cfg_h, hplus, Or.inr hhalt⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t1 :: L, []) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mBL_t1_nil _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t2 :: L, []) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mBL_t2_nil _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t3 :: L, []) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mBL_t3_nil _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t4 :: L, []) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mBL_t4_nil _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t5 :: L, []) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mBL_t5_nil _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t6 :: L, []) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv ⊢; exact valid_mBL_t6_nil _ hv, rfl⟩⟩
    · rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
      · exact ⟨_, segmented_step_sound (.mBL, [], 0 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, dfaR, top10Of, stepR, dfaR_bumpR] at hv ⊢; exact valid_mBL_0_nil _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t0 :: L, 0 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR, dfaR_bumpR] at hv ⊢; exact valid_mBL_0_t0 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t1 :: L, 0 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR, dfaR_bumpR] at hv ⊢; exact valid_mBL_0_t1 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t2 :: L, 0 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR, dfaR_bumpR] at hv ⊢; exact valid_mBL_0_t2 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t3 :: L, 0 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR, dfaR_bumpR] at hv ⊢; exact valid_mBL_0_t3 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t4 :: L, 0 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR, dfaR_bumpR] at hv ⊢; exact valid_mBL_0_t4 _ _ hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t5 :: L, 0 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR, dfaR_bumpR] at hv ⊢; exact valid_mBL_0_t5 _ _ hv, rfl⟩⟩
      · simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, stepR] at hv; rw [valid_mBL_0_no_t6] at hv; cases hv
    · rcases L with _ | ⟨_ | _ | _ | _ | _ | _ | _, L⟩
      · exact ⟨_, segmented_step_sound (.mBL, [], (mR + 1) :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, dfaR, top10Of] at hv ⊢; exact valid_mBL_succ_nil (top10Of mR) (dfaR R) hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t0 :: L, (mR + 1) :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of] at hv ⊢; exact valid_mBL_succ_t0 (top10Of mR) (dfaL L) (dfaR R) hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t1 :: L, (mR + 1) :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of] at hv ⊢; exact valid_mBL_succ_t1 (top10Of mR) (dfaL L) (dfaR R) hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t2 :: L, (mR + 1) :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of] at hv ⊢; exact valid_mBL_succ_t2 (top10Of mR) (dfaL L) (dfaR R) hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t3 :: L, (mR + 1) :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of] at hv ⊢; exact valid_mBL_succ_t3 (top10Of mR) (dfaL L) (dfaR R) hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t4 :: L, (mR + 1) :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of] at hv ⊢; exact valid_mBL_succ_t4 (top10Of mR) (dfaL L) (dfaR R) hv, rfl⟩⟩
      · exact ⟨_, segmented_step_sound (.mBL, .t5 :: L, (mR + 1) :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of] at hv ⊢; exact valid_mBL_succ_t5 (top10Of mR) (dfaL L) (dfaR R) hv, rfl⟩⟩
      · simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of] at hv; rw [valid_mBL_succ_no_t6 (top10Of mR)] at hv; cases hv
  | mDL =>
    rcases R with _ | ⟨_ | _ | _ | _ | _ | _ | k, R⟩
    · exact ⟨_, segmented_step_sound (.mDL, L, []) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaR, top10Of, stepR] at hv ⊢; exact valid_mDL_nil _ hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mDL, L, 0 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, bumpTop10, stepR, dfaR_bumpR] at hv ⊢; exact valid_mDL_c0 (dfaL L) (dfaR R) hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mDL, L, 1 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, bumpTop10, stepR, dfaR_bumpR] at hv ⊢; exact valid_mDL_c1 (dfaL L) (dfaR R) hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mDL, L, 2 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, bumpTop10, stepR, dfaR_bumpR] at hv ⊢; exact valid_mDL_c2 (dfaL L) (dfaR R) hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mDL, L, 3 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, bumpTop10, stepR, dfaR_bumpR] at hv ⊢; exact valid_mDL_c3 (dfaL L) (dfaR R) hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mDL, L, 4 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, bumpTop10, stepR, dfaR_bumpR] at hv ⊢; exact valid_mDL_c4 (dfaL L) (dfaR R) hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mDL, L, 5 :: R) _ rfl, Or.inl ⟨_, by simp only [ValidSeg, visMode, dfaL, stepL, dfaR, top10Of, bumpTop10, stepR, dfaR_bumpR] at hv ⊢; exact valid_mDL_c5 (dfaL L) (dfaR R) hv, rfl⟩⟩
    · exact ⟨_, segmented_step_sound (.mDL, L, (k + 6) :: R) _ rfl, Or.inl ⟨_, valid_mDL_ge6 k L R hv, rfl⟩⟩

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
    ⟨[.mAR, .mBR, .mER, .mFR0, .mBL, .mDL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨(.mBR, [], [0]), valid_s0, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC
