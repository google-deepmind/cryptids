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

/-!
# Busy Beaver Machine `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_HHH0RE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 4, Stmt.write 0 Dir.right)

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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Nullary head modes of Holdout `#730` (`1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`). -/
inductive SegMode where
  | mBR
  | mCR
  | mDR
deriving DecidableEq, Repr

/-- Left-stack separator lengths `1..4` (`0^{z+1}`). -/
inductive Sep4 where
  | s0 | s1 | s2 | s3
deriving DecidableEq, Repr

abbrev LTok := ℕ × Sep4
abbrev RTok := ℕ × Bool
abbrev SegState := SegMode × List LTok × List RTok

@[simp]
def oRunAux : ℕ → List (Fin 2)
  | 0 => []
  | k + 1 => 1 :: oRunAux k

@[simp]
def sepL : Sep4 → List (Fin 2)
  | .s0 => [0]
  | .s1 => [0, 0]
  | .s2 => [0, 0, 0]
  | .s3 => [0, 0, 0, 0]

@[simp]
def sepR : Bool → List (Fin 2)
  | false => [0]
  | true => [0, 0]

@[simp]
def lWord (t : LTok) : List (Fin 2) := 1 :: (oRunAux t.1 ++ sepL t.2)

@[simp]
def rWord (t : RTok) : List (Fin 2) := 1 :: (oRunAux t.1 ++ sepR t.2)

@[simp]
def encL : List LTok → zB
  | [] => default
  | t :: L => lWord t +> encL L

@[simp]
def encR : List RTok → zB
  | [] => default
  | t :: R => rWord t +> encR R

def consL (a : ℕ) (z : Sep4) : List LTok → List LTok
  | [] => [(a, .s0)]
  | t :: L => (a, z) :: t :: L

def consR (d : ℕ) (b : Bool) : List RTok → List RTok
  | [] => [(d, false)]
  | t :: R => (d, b) :: t :: R

def bumpL : List LTok → List LTok
  | [] => [(0, .s0)]
  | (a, z) :: L => (a + 1, z) :: L

def incSep : Sep4 → Sep4
  | .s0 => .s1
  | .s1 => .s2
  | .s2 => .s3
  | .s3 => .s3

def decSep : Sep4 → List LTok → List LTok
  | .s0, L => bumpL L
  | .s1, L => consL 0 .s0 L
  | .s2, L => consL 0 .s1 L
  | .s3, L => consL 0 .s2 L

inductive Cap3 where
  | c0 | c1 | c2
deriving DecidableEq, Repr

def cap2 : ℕ → Cap3
  | 0 => .c0
  | 1 => .c1
  | _ + 2 => .c2

def bumpCap : Cap3 → Cap3
  | .c0 => .c1
  | .c1 => .c2
  | .c2 => .c2

def addCap : Cap3 → Cap3 → Cap3
  | .c0, d => d
  | .c1, .c0 => .c1
  | .c1, .c1 | .c1, .c2 => .c2
  | .c2, _ => .c2

def addOneCap : Cap3 → Cap3 → Cap3
  | .c0, .c0 => .c1
  | .c0, .c1 | .c0, .c2 => .c2
  | .c1, _ | .c2, _ => .c2

@[simp] theorem cap2_zero : cap2 0 = .c0 := rfl
@[simp] theorem cap2_one : cap2 1 = .c1 := rfl
@[simp] theorem cap2_two (n : ℕ) : cap2 (n + 2) = .c2 := rfl
@[simp] theorem cap2_succ (n : ℕ) : cap2 (n + 1) = bumpCap (cap2 n) := by
  rcases n with _ | _ | n <;> rfl
@[simp] theorem cap2_add (a d : ℕ) : cap2 (a + d) = addCap (cap2 a) (cap2 d) := by
  rcases a with _ | _ | a <;> rcases d with _ | _ | d <;> simp [cap2, addCap, Nat.add_assoc, Nat.succ_add, Nat.add_succ]
@[simp] theorem cap2_add_one (a d : ℕ) : cap2 (a + d + 1) = addOneCap (cap2 a) (cap2 d) := by
  rcases a with _ | _ | a <;> rcases d with _ | _ | d <;> simp [cap2, addOneCap, Nat.add_assoc, Nat.succ_add, Nat.add_succ]

inductive LState where
  | ls0 | ls1 | ls2 | ls3 | ls4 | ls5 | ls6 | ls7 | ls8 | ls9 | ls10 | ls11 | ls12
deriving DecidableEq, Repr

inductive RState where
  | rs0 | rs1 | rs2 | rs3 | rs4 | rs5 | rs6 | rs7 | rs8 | rs9 | rs10 | rs11
deriving DecidableEq, Repr

def stepL (ca : Cap3) (z : Sep4) (s : LState) : LState :=
  match ca with
  | .c0 => match z with
    | .s0 => match s with
      | .ls0 => .ls8
      | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
      | .ls3 | .ls5 | .ls6 => .ls9
      | .ls4 | .ls7 | .ls8 | .ls9 | .ls10 => .ls10
    | .s1 => match s with
      | .ls0 | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
      | .ls3 | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 => .ls4
    | .s2 => match s with
      | .ls0 | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
      | .ls3 => .ls7
      | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 => .ls1
    | .s3 => match s with
      | .ls0 | .ls1 | .ls2 | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 | .ls11 | .ls12 => .ls12
      | .ls3 => .ls11
  | .c1 => match z with
    | .s0 => match s with
      | .ls0 | .ls4 | .ls7 | .ls8 | .ls9 | .ls10 => .ls6
      | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
      | .ls3 | .ls5 | .ls6 => .ls5
    | .s1 => match s with
      | .ls0 | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
      | .ls3 | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 => .ls3
    | .s2 => match s with
      | .ls0 | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
      | .ls3 => .ls6
      | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 => .ls2
    | .s3 => match s with
      | .ls0 | .ls1 | .ls2 | .ls3 | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 | .ls11 | .ls12 => .ls12
  | .c2 => match z with
    | .s0 => match s with
      | .ls0 | .ls3 | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 => .ls6
      | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
    | .s1 => match s with
      | .ls0 | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
      | .ls3 | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 => .ls3
    | .s2 => match s with
      | .ls0 | .ls1 | .ls2 | .ls11 | .ls12 => .ls12
      | .ls3 => .ls6
      | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 => .ls2
    | .s3 => match s with
      | .ls0 | .ls1 | .ls2 | .ls3 | .ls4 | .ls5 | .ls6 | .ls7 | .ls8 | .ls9 | .ls10 | .ls11 | .ls12 => .ls12

def opConsL (ca : Cap3) (z : Sep4) (s : LState) : LState :=
  match s with
  | .ls0 => stepL ca .s0 .ls0
  | .ls1 => stepL ca z .ls1
  | .ls2 => stepL ca z .ls2
  | .ls3 => stepL ca z .ls3
  | .ls4 => stepL ca z .ls4
  | .ls5 => stepL ca z .ls5
  | .ls6 => stepL ca z .ls6
  | .ls7 => stepL ca z .ls7
  | .ls8 => stepL ca z .ls8
  | .ls9 => stepL ca z .ls9
  | .ls10 => stepL ca z .ls10
  | .ls11 => stepL ca z .ls11
  | .ls12 => stepL ca z .ls12

def opBumpL (s : LState) : LState :=
  match s with
  | .ls0 => .ls8
  | .ls1 | .ls2 => .ls2
  | .ls3 | .ls4 => .ls3
  | .ls5 | .ls6 | .ls7 | .ls8 | .ls10 => .ls6
  | .ls9 => .ls5
  | .ls11 | .ls12 => .ls12

def stepR (cd : Cap3) (b : Bool) (s : RState) : RState :=
  match cd with
  | .c0 => match b with
    | false => match s with
      | .rs0 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 => .rs10
      | .rs1 | .rs9 | .rs10 => .rs1
      | .rs7 | .rs8 | .rs11 => .rs11
    | true => match s with
      | .rs0 | .rs7 | .rs8 | .rs11 => .rs11
      | .rs1 | .rs9 | .rs10 => .rs8
      | .rs2 | .rs3 | .rs5 | .rs6 => .rs1
      | .rs4 => .rs9
  | .c1 => match b with
    | false => match s with
      | .rs0 => .rs6
      | .rs1 | .rs9 | .rs10 => .rs2
      | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 => .rs3
      | .rs7 | .rs8 | .rs11 => .rs11
    | true => match s with
      | .rs0 | .rs7 | .rs8 | .rs11 => .rs11
      | .rs1 | .rs9 | .rs10 => .rs7
      | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 => .rs5
  | .c2 => match b with
    | false => match s with
      | .rs0 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 => .rs4
      | .rs1 | .rs7 | .rs8 | .rs9 | .rs10 | .rs11 => .rs11
    | true => match s with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs8 | .rs9 | .rs10 | .rs11 => .rs11

def opConsR (cd : Cap3) (b : Bool) (s : RState) : RState :=
  match s with
  | .rs0 => stepR cd false .rs0
  | .rs1 => stepR cd b .rs1
  | .rs2 => stepR cd b .rs2
  | .rs3 => stepR cd b .rs3
  | .rs4 => stepR cd b .rs4
  | .rs5 => stepR cd b .rs5
  | .rs6 => stepR cd b .rs6
  | .rs7 => stepR cd b .rs7
  | .rs8 => stepR cd b .rs8
  | .rs9 => stepR cd b .rs9
  | .rs10 => stepR cd b .rs10
  | .rs11 => stepR cd b .rs11

@[simp] def evalL : List LTok → LState
  | [] => .ls0
  | (a, z) :: L => stepL (cap2 a) z (evalL L)

@[simp] def evalR : List RTok → RState
  | [] => .rs0
  | (d, b) :: R => stepR (cap2 d) b (evalR R)

def compat (m : SegMode) (l : LState) (r : RState) : Bool :=
  match m with
  | .mBR => match l with
    | .ls0 => match r with
      | .rs0 | .rs8 | .rs9 | .rs10 => true
      | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls1 => match r with
      | .rs8 => true
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs9 | .rs10 | .rs11 => false
    | .ls2 => match r with
      | .rs8 => true
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs9 | .rs10 | .rs11 => false
    | .ls3 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs8 | .rs9 | .rs10 => true
      | .rs11 => false
    | .ls4 => match r with
      | .rs0 | .rs1 | .rs8 | .rs9 | .rs10 => true
      | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls5 => match r with
      | .rs0 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs8 | .rs9 | .rs10 => true
      | .rs1 | .rs11 => false
    | .ls6 => match r with
      | .rs0 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs8 | .rs9 | .rs10 => true
      | .rs1 | .rs11 => false
    | .ls7 => match r with
      | .rs0 | .rs8 | .rs9 | .rs10 => true
      | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls8 => match r with
      | .rs0 | .rs8 | .rs9 | .rs10 => true
      | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls9 => match r with
      | .rs0 | .rs8 | .rs9 | .rs10 => true
      | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls10 => match r with
      | .rs0 | .rs8 | .rs9 | .rs10 => true
      | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls11 => false
    | .ls12 => false
  | .mCR => match l with
    | .ls0 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs8 | .rs9 | .rs10 => true
      | .rs7 | .rs11 => false
    | .ls1 => match r with
      | .rs1 | .rs8 | .rs9 | .rs10 => true
      | .rs0 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls2 => match r with
      | .rs1 | .rs8 | .rs9 | .rs10 => true
      | .rs0 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls3 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs8 | .rs9 | .rs10 => true
      | .rs7 | .rs11 => false
    | .ls4 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs8 | .rs9 | .rs10 => true
      | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls5 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs8 | .rs9 | .rs10 => true
      | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls6 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs8 | .rs9 | .rs10 => true
      | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls7 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs8 | .rs9 | .rs10 => true
      | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls8 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs8 | .rs9 | .rs10 => true
      | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls9 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs8 | .rs9 | .rs10 => true
      | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls10 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs8 | .rs9 | .rs10 => true
      | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls11 => match r with
      | .rs1 | .rs8 | .rs9 | .rs10 => true
      | .rs0 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs11 => false
    | .ls12 => false
  | .mDR => match l with
    | .ls0 => match r with
      | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs7 | .rs8 | .rs9 | .rs10 => true
      | .rs0 | .rs1 | .rs11 => false
    | .ls1 => match r with
      | .rs1 | .rs3 | .rs4 | .rs6 | .rs8 | .rs9 | .rs10 => true
      | .rs0 | .rs2 | .rs5 | .rs7 | .rs11 => false
    | .ls2 => match r with
      | .rs3 | .rs4 | .rs6 | .rs10 => true
      | .rs0 | .rs1 | .rs2 | .rs5 | .rs7 | .rs8 | .rs9 | .rs11 => false
    | .ls3 => match r with
      | .rs3 | .rs4 | .rs6 | .rs10 => true
      | .rs0 | .rs1 | .rs2 | .rs5 | .rs7 | .rs8 | .rs9 | .rs11 => false
    | .ls4 => match r with
      | .rs1 | .rs3 | .rs4 | .rs6 | .rs8 | .rs9 | .rs10 => true
      | .rs0 | .rs2 | .rs5 | .rs7 | .rs11 => false
    | .ls5 => match r with
      | .rs1 | .rs3 | .rs4 | .rs6 | .rs9 | .rs10 => true
      | .rs0 | .rs2 | .rs5 | .rs7 | .rs8 | .rs11 => false
    | .ls6 => match r with
      | .rs3 | .rs4 | .rs6 | .rs10 => true
      | .rs0 | .rs1 | .rs2 | .rs5 | .rs7 | .rs8 | .rs9 | .rs11 => false
    | .ls7 => match r with
      | .rs1 | .rs3 | .rs4 | .rs6 | .rs8 | .rs9 | .rs10 => true
      | .rs0 | .rs2 | .rs5 | .rs7 | .rs11 => false
    | .ls8 => match r with
      | .rs0 | .rs1 | .rs3 | .rs4 | .rs6 | .rs8 | .rs9 | .rs10 => true
      | .rs2 | .rs5 | .rs7 | .rs11 => false
    | .ls9 => match r with
      | .rs0 | .rs1 | .rs2 | .rs3 | .rs4 | .rs5 | .rs6 | .rs9 | .rs10 => true
      | .rs7 | .rs8 | .rs11 => false
    | .ls10 => match r with
      | .rs0 | .rs1 | .rs3 | .rs4 | .rs6 | .rs9 | .rs10 => true
      | .rs2 | .rs5 | .rs7 | .rs8 | .rs11 => false
    | .ls11 => match r with
      | .rs1 | .rs3 | .rs4 | .rs6 | .rs8 | .rs9 | .rs10 => true
      | .rs0 | .rs2 | .rs5 | .rs7 | .rs11 => false
    | .ls12 => false

theorem evalL_not_nil (t : LTok) (L : List LTok) : evalL (t :: L) ≠ .ls0 := by
  rcases t with ⟨a, z⟩; simp only [evalL]
  cases cap2 a <;> cases z <;> cases evalL L <;> intro h <;> cases h

theorem evalR_not_nil (t : RTok) (R : List RTok) : evalR (t :: R) ≠ .rs0 := by
  rcases t with ⟨d, b⟩; simp only [evalR]
  cases cap2 d <;> cases b <;> cases evalR R <;> intro h <;> cases h

@[simp] theorem evalL_consL (a : ℕ) (z : Sep4) (L : List LTok) :
    evalL (consL a z L) = opConsL (cap2 a) z (evalL L) := by
  cases L with
  | nil => rfl
  | cons t ts =>
    have hne := evalL_not_nil t ts
    simp only [consL, evalL]
    cases h : evalL (t :: ts) <;> simp_all [opConsL]

@[simp] theorem evalL_bumpL (L : List LTok) :
    evalL (bumpL L) = opBumpL (evalL L) := by
  cases L with
  | nil => rfl
  | cons t ts =>
    rcases t with ⟨a, z⟩
    simp only [bumpL, evalL, cap2_succ]
    cases cap2 a <;> cases z <;> cases evalL ts <;> rfl

@[simp] theorem evalR_consR (d : ℕ) (b : Bool) (R : List RTok) :
    evalR (consR d b R) = opConsR (cap2 d) b (evalR R) := by
  cases R with
  | nil => rfl
  | cons t ts =>
    have hne := evalR_not_nil t ts
    simp only [consR, evalR]
    cases h : evalR (t :: ts) <;> simp_all [opConsR]

@[simp] def modeOf (s : SegState) : SegMode := s.1

@[simp] def ValidSeg (s : SegState) : Prop :=
  compat s.1 (evalL s.2.1) (evalR s.2.2) = true

@[simp] def topOnes : List LTok → ℕ
  | [] => 0
  | (a, _) :: _ => a + 1

@[simp] def restWordsL : List LTok → List (List (Fin 2))
  | [] => []
  | (_, z) :: Lt => sepL z :: Lt.map lWord

@[simp] def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] (topOnes s.2.1), .finWord (restWordsL s.2.1)]

@[simp] def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem pow_one_oRunAux : ∀ a : ℕ, (([1] : List (Fin 2)) ^ (a + 1)) = 1 :: oRunAux a
  | 0 => rfl
  | a + 1 => by
    change (1 : Fin 2) :: (([1] : List (Fin 2)) ^ (a + 1)) = 1 :: 1 :: oRunAux a
    rw [pow_one_oRunAux a]

theorem evalSegRegion_lWord (L : List LTok) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encL L := by
  induction L with
  | nil => simp [evalSegRegion, encL, listblank_append_nil]
  | cons t rest ih =>
    simp only [List.map_cons, evalSegRegion, encL, ← ih]
    exact append_assoc_blank (lWord t) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_rWord (R : List RTok) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encR R := by
  induction R with
  | nil => simp [evalSegRegion, encR, listblank_append_nil]
  | cons t rest ih =>
    simp only [List.map_cons, evalSegRegion, encR, ← ih]
    exact append_assoc_blank (rWord t) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp] theorem evalSegmentedHalf_segsL (m : SegMode) (L : List LTok) (R : List RTok) :
    evalSegmentedHalf (segsL (m, L, R)) = encL L := by
  cases L with
  | nil => simp [segsL, topOnes, restWordsL, evalSegmentedHalf, evalSegRegion, encL, listblank_append_nil]
  | cons t Lt =>
    rcases t with ⟨a, z⟩
    simp only [segsL, topOnes, restWordsL, evalSegmentedHalf, evalSegRegion,
      pow_one_oRunAux, append_assoc_blank, evalSegRegion_lWord, encL, lWord, ListBlank.append]

@[simp] theorem evalSegmentedHalf_segsR (m : SegMode) (L : List LTok) (R : List RTok) :
    evalSegmentedHalf (segsR (m, L, R)) = encR R := evalSegRegion_rWord R

theorem sepL_append_default (z : Sep4) : sepL z +> (default : zB) = default := by
  cases z <;> simp [sepL, ListBlank.append, zero_cons_default]

theorem sepR_append_default (b : Bool) : sepR b +> (default : zB) = default := by
  cases b <;> simp [sepR, ListBlank.append, zero_cons_default]

theorem noFactor_L_ones (a : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (oRunAux a +> t) := by
  induction a with
  | zero => exact ht
  | succ a ih =>
    simp only [oRunAux, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_L_sep_one (z : Sep4) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((1 : Fin 2) >> t)) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (sepL z +> ((1 : Fin 2) >> t)) := by
  cases z with
  | s0 =>
    simp only [sepL, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ht 1 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  | s1 =>
    simp only [sepL, ListBlank.append]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ ht 1 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ h1 2 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  | s2 =>
    simp only [sepL, ListBlank.append]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ ht 1 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    have h2 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h1 2 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ h2 3 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  | s3 =>
    simp only [sepL, ListBlank.append]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ ht 1 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    have h2 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h1 2 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    have h3 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ h2 3 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ h3 4 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_L_encL : ∀ L : List LTok, WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (encL L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1] 5 (by decide) (by decide)
  | (a, z) :: [] => by
    simp only [encL, lWord, ListBlank.append, append_assoc_blank, sepL_append_default]
    have h0 := noFactor_L_ones a default (WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1] 5 (by decide) (by decide))
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ h0 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | (a, z) :: t1 :: Lt => by
    have ih := noFactor_L_encL (t1 :: Lt)
    rcases t1 with ⟨a1, z1⟩
    simp only [encL, lWord, ListBlank.append, append_assoc_blank] at ih ⊢
    have hs := noFactor_L_sep_one z _ ih
    have ho := noFactor_L_ones a _ hs
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ho 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_L_encL L)

theorem noFactor_R_ones (d : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 0, 1] (oRunAux d +> t) := by
  induction d with
  | zero => exact ht
  | succ d ih =>
    simp only [oRunAux, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_R_sep_one (b : Bool) (t : zB)
    (ht : WordRunStack.NoFactor [0, 0, 0, 1] ((1 : Fin 2) >> t)) :
    WordRunStack.NoFactor [0, 0, 0, 1] (sepR b +> ((1 : Fin 2) >> t)) := by
  cases b with
  | false =>
    simp only [sepR, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ht 1 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
  | true =>
    simp only [sepR, ListBlank.append]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne _ (0 : Fin 2) _ ht 1 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ h1 2 (by decide)
      (by simp only [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero]; decide)

theorem noFactor_R_encR : ∀ R : List RTok, WordRunStack.NoFactor [0, 0, 0, 1] (encR R)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide)
  | (d, b) :: [] => by
    simp only [encR, rWord, ListBlank.append, append_assoc_blank, sepR_append_default]
    have h0 := noFactor_R_ones d default (WordRunStack.noFactor_default [0, 0, 0, 1] 3 (by decide) (by decide))
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ h0 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | (d, b) :: t1 :: Rt => by
    have ih := noFactor_R_encR (t1 :: Rt)
    rcases t1 with ⟨d1, b1⟩
    simp only [encR, rWord, ListBlank.append, append_assoc_blank] at ih ⊢
    have hs := noFactor_R_sep_one b _ ih
    have ho := noFactor_R_ones d _ hs
    exact WordRunStack.noFactor_cons_of_nth_ne _ _ _ ho 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_R_encR R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp] theorem encL_consL (a : ℕ) (z : Sep4) (L : List LTok) :
    encL (consL a z L) = lWord (a, z) +> encL L := by
  cases L with
  | nil => simp only [consL, encL, lWord, ListBlank.append, append_assoc_blank, sepL_append_default]
  | cons t ts => rfl

@[simp] theorem encR_consR (d : ℕ) (b : Bool) (R : List RTok) :
    encR (consR d b R) = rWord (d, b) +> encR R := by
  cases R with
  | nil => simp only [consR, encR, rWord, ListBlank.append, append_assoc_blank, sepR_append_default]
  | cons t ts => rfl

@[simp] theorem encL_bumpL (L : List LTok) :
    encL (bumpL L) = (1 : Fin 2) >> encL L := by
  cases L with
  | nil => simp [bumpL, encL, lWord, oRunAux, sepL, ListBlank.append, zero_cons_default]
  | cons t ts => rcases t with ⟨a, z⟩; simp [bumpL, encL, lWord, oRunAux, ListBlank.append]

theorem oRunAux_snoc (a : ℕ) (t : zB) :
    oRunAux a +> ((1 : Fin 2) >> t) = (1 : Fin 2) >> (oRunAux a +> t) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [oRunAux, ListBlank.append, ih]

theorem oRunAux_add (a b : ℕ) (t : zB) :
    oRunAux a +> (oRunAux b +> t) = oRunAux (a + b) +> t := by
  induction a with
  | zero => simp [oRunAux, Nat.zero_add]
  | succ a ih => simp only [oRunAux, ListBlank.append, ih, Nat.succ_add]

@[simp]
def evalSegCfg : SegMode → List LTok → List RTok → Cfg (Fin 2) (Fin 6)
  | .mBR, L, R => (applyView (.id []) (encL L)) {{1}}> (applyView (.id []) (encR R))
  | .mCR, L, R => (applyView (.id [0]) (encL L)) {{2}}> (applyView (.id []) (encR R))
  | .mDR, L, R => (applyView (.id []) (encL L)) {{3}}> (applyView (.id []) (encR R))

@[simp] def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) := evalSegCfg s.1 s.2.1 s.2.2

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
  intro m; cases m with
  | mBR =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]; exact Or.inr (Or.inr rfl)
  | mCR =>
    refine ⟨2, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]; exact Or.inr (Or.inr rfl)
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl; rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]; exact Or.inr (Or.inr rfl)

@[simp] def s₀ : SegState := (.mBR, [(0, .s0)], [])

theorem valid_s₀ : ValidSeg s₀ := rfl

local macro "simp_cfg" : tactic =>
  `(tactic| simp only [evalCfg, evalSegCfg, s₀, decSep, incSep, applyView,
    encL_bumpL, encL_consL, encR_consR, encL, encR,
    lWord, rWord, oRunAux, sepL, sepR,
    List.nil_append, List.cons_append, append_assoc_blank, ListBlank.append,
    zero_cons_default])

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]; simp_cfg; execute

-- Inductive unary 1-run sweep in state D (`1LD`)
theorem sweep_D_ones (a : ℕ) (restL restR : zB) :
    (((1 : Fin 2) >> (oRunAux a +> restL)) <{{3}} restR) [target_tm]⊢⁺
      (restL <{{3}} ((1 : Fin 2) >> (oRunAux a +> restR))) := by
  induction a generalizing restR with
  | zero =>
    simp only [oRunAux, ListBlank.append]; execute
  | succ a ih =>
    simp only [oRunAux, ListBlank.append]
    have h1 : (((1 : Fin 2) >> ((1 : Fin 2) >> (oRunAux a +> restL))) <{{3}} restR) [target_tm]⊢⁺
        (((1 : Fin 2) >> (oRunAux a +> restL)) <{{3}} ((1 : Fin 2) >> restR)) := by execute
    have h2 := ih ((1 : Fin 2) >> restR)
    rw [oRunAux_snoc] at h2
    exact stepPlus_trans h1 h2

theorem enter_sweep_D (a dR : ℕ) (restL restR : zB) :
    (((1 : Fin 2) >> (oRunAux a +> restL)) {{3}}> ((1 : Fin 2) >> (oRunAux dR +> restR))) [target_tm]⊢⁺
      (restL <{{3}} ((1 : Fin 2) >> ((1 : Fin 2) >> (oRunAux (a + dR) +> restR)))) := by
  have h1 : (((1 : Fin 2) >> (oRunAux a +> restL)) {{3}}> ((1 : Fin 2) >> (oRunAux dR +> restR))) [target_tm]⊢⁺
      (((1 : Fin 2) >> (oRunAux a +> restL)) <{{3}} ((1 : Fin 2) >> (oRunAux dR +> restR))) := by execute
  have h2 := sweep_D_ones a restL ((1 : Fin 2) >> (oRunAux dR +> restR))
  rw [oRunAux_snoc, oRunAux_add] at h2
  exact stepPlus_trans h1 h2

-- 24 Symbolic Macro-Step Lemmas
theorem step_mBR_nil (L : List LTok) :
    (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mCR L [] := by
  simp_cfg; execute

theorem step_mBR_r00 (L : List LTok) (Rt : List RTok) :
    (evalSegCfg .mBR L ((0, false) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (bumpL (bumpL L)) Rt := by
  simp_cfg; execute

theorem step_mBR_r01 (L : List LTok) (Rt : List RTok) :
    (evalSegCfg .mBR L ((0, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mCR (bumpL (bumpL L)) Rt := by
  simp_cfg; execute

theorem step_mBR_r10 (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok) :
    (evalSegCfg .mBR ((a + 1, z) :: Lt) ((1, false) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR (consL 1 .s1 (consL a z Lt)) Rt := by
  simp_cfg; execute

theorem step_mBR_r11 (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok) :
    (evalSegCfg .mBR ((a + 1, z) :: Lt) ((1, true) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mCR (consL 1 .s1 (consL a z Lt)) Rt := by
  simp_cfg; execute

theorem step_mBR_r20 (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok) :
    (evalSegCfg .mBR ((a + 1, z) :: Lt) ((2, false) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDR (consL 0 .s0 (consL a z Lt)) (consR 0 true Rt) := by
  simp_cfg; execute

theorem step_mBR_rge3 (a : ℕ) (z : Sep4) (Lt : List LTok) (d : ℕ) (Rt : List RTok) :
    (evalSegCfg .mBR ((a + 1, z) :: Lt) ((d + 3, false) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDR (consL 0 .s0 (consL a z Lt)) (consR 0 false (consR d false Rt)) := by
  simp_cfg; execute

theorem step_mCR_nil (L : List LTok) :
    (evalSegCfg .mCR L []) [target_tm]⊢⁺ evalSegCfg .mDR (consL 0 .s0 L) [] := by
  simp_cfg; execute

theorem step_mCR_r0_halts (L : List LTok) (b : Bool) (Rt : List RTok) :
    ∃ cfg_h, ((evalSegCfg .mCR L ((0, b) :: Rt)) [target_tm]⊢⁺ cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : (evalSegCfg .mCR L ((0, b) :: Rt)) [target_tm]⊢⁺
      (((0 : Fin 2) >> ((0 : Fin 2) >> encL L)) {{5}}> (sepR b +> encR Rt)) := by
    simp only [evalSegCfg, applyView, encR, rWord, oRunAux, List.nil_append, ListBlank.append]; execute
  refine ⟨_, h1, ?_⟩
  cases b <;> simp [sepR, ListBlank.append, step, target_tm]

theorem step_mCR_r10_nil (L : List LTok) :
    (evalSegCfg .mCR L [(1, false)]) [target_tm]⊢⁺ evalSegCfg .mBR (consL 1 .s2 L) [] := by
  simp_cfg; execute

theorem step_mCR_r10_r00 (L : List LTok) (Rt2 : List RTok) :
    (evalSegCfg .mCR L ((1, false) :: (0, false) :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mDR (consL 0 .s1 L) (consR 0 true Rt2) := by
  simp_cfg; execute

theorem step_mCR_r10_r01 (L : List LTok) (Rt2 : List RTok) :
    (evalSegCfg .mCR L ((1, false) :: (0, true) :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mDR (consL 0 .s0 (consL 1 .s1 (bumpL L))) Rt2 := by
  simp_cfg; execute

theorem step_mCR_r10_rge1 (L : List LTok) (d1 : ℕ) (b1 : Bool) (Rt2 : List RTok) :
    (evalSegCfg .mCR L ((1, false) :: (d1 + 1, b1) :: Rt2)) [target_tm]⊢⁺
      evalSegCfg .mDR (consL 0 .s1 L) (consR 0 false (consR d1 b1 Rt2)) := by
  simp_cfg; execute

theorem step_mCR_r11 (L : List LTok) (Rt : List RTok) :
    (evalSegCfg .mCR L ((1, true) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR (consL 1 .s2 L) Rt := by
  simp_cfg; execute

theorem step_mCR_rge2 (L : List LTok) (d : ℕ) (Rt : List RTok) :
    (evalSegCfg .mCR L ((d + 2, false) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDR (consL 0 .s1 L) (consR d false Rt) := by
  simp_cfg; execute

theorem step_mDR_rnil (Lt : List LTok) :
    (evalSegCfg .mDR ((0, .s0) :: Lt) []) [target_tm]⊢⁺ evalSegCfg .mDR (bumpL Lt) [(0, false)] := by
  simp_cfg; execute

theorem step_mDR_lnil (dR : ℕ) (bR : Bool) (Rt : List RTok) :
    (evalSegCfg .mDR [] ((dR, bR) :: Rt)) [target_tm]⊢⁺ evalSegCfg .mBR [(1, .s0)] ((dR, bR) :: Rt) := by
  simp_cfg; execute

theorem step_mDR_s1 (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) :
    (evalSegCfg .mDR ((a, .s1) :: Lt) ((dR, bR) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR (bumpL (bumpL Lt)) (consR (a + dR + 1) bR Rt) := by
  simp_cfg; refine stepPlus_trans (enter_sweep_D a dR _ _) ?_; execute

theorem step_mDR_s2 (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) :
    (evalSegCfg .mDR ((a, .s2) :: Lt) ((dR, bR) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR (consL 1 .s0 Lt) (consR (a + dR + 1) bR Rt) := by
  simp_cfg; refine stepPlus_trans (enter_sweep_D a dR _ _) ?_; execute

theorem step_mDR_s3 (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) :
    (evalSegCfg .mDR ((a, .s3) :: Lt) ((dR, bR) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR (consL 1 .s1 Lt) (consR (a + dR + 1) bR Rt) := by
  simp_cfg; refine stepPlus_trans (enter_sweep_D a dR _ _) ?_; execute

theorem step_mDR_s0_nil (a : ℕ) (dR : ℕ) (bR : Bool) (Rt : List RTok) :
    (evalSegCfg .mDR [(a, .s0)] ((dR, bR) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mBR [(1, .s0)] (consR (a + dR + 1) bR Rt) := by
  simp_cfg; refine stepPlus_trans (enter_sweep_D a dR _ _) ?_; execute

theorem step_mDR_s0_a0 (a : ℕ) (z2 : Sep4) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) :
    (evalSegCfg .mDR ((a, .s0) :: (0, z2) :: Lt2) ((dR, bR) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDR (decSep z2 Lt2) (consR 0 false (consR (a + dR + 1) bR Rt)) := by
  cases z2 <;> (simp_cfg; refine stepPlus_trans (enter_sweep_D a dR _ _) ?_; execute)

theorem step_mDR_s0_a1 (a : ℕ) (z2 : Sep4) (hz2 : z2 ≠ .s3) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) :
    (evalSegCfg .mDR ((a, .s0) :: (1, z2) :: Lt2) ((dR, bR) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDR (consL 0 (incSep z2) Lt2) (consR 0 false (consR (a + dR) bR Rt)) := by
  cases z2 <;> first | exact False.elim (hz2 rfl) | (simp_cfg; refine stepPlus_trans (enter_sweep_D a dR _ _) ?_; execute)

theorem step_mDR_s0_ge2 (a a3 : ℕ) (z2 : Sep4) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok) :
    (evalSegCfg .mDR ((a, .s0) :: (a3 + 2, z2) :: Lt2) ((dR, bR) :: Rt)) [target_tm]⊢⁺
      evalSegCfg .mDR (consL 0 .s0 (consL a3 z2 Lt2)) (consR 0 false (consR (a + dR) bR Rt)) := by
  simp_cfg; refine stepPlus_trans (enter_sweep_D a dR _ _) ?_; execute

-- Pure definitional DFA validity & impossibility lemmas (zero table-simp!)
theorem valid_mBR_nil (L : List LTok) (hv : ValidSeg (.mBR, L, [])) : ValidSeg (.mCR, L, []) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> intro hv <;> cases hv <;> rfl

theorem valid_mBR_r00 (L : List LTok) (Rt : List RTok) (hv : ValidSeg (.mBR, L, (0, false) :: Rt)) :
    ValidSeg (.mBR, bumpL (bumpL L), Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mBR_r01 (L : List LTok) (Rt : List RTok) (hv : ValidSeg (.mBR, L, (0, true) :: Rt)) :
    ValidSeg (.mCR, bumpL (bumpL L), Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem imp_mBR_l0 (L : List LTok) (d : ℕ) (b : Bool) (Rt : List RTok)
    (hl : L = [] ∨ ∃ z Lt, L = (0, z) :: Lt)
    (hv : ValidSeg (.mBR, L, (d + 1, b) :: Rt)) : False := by
  rcases hl with rfl | ⟨z, Lt, rfl⟩
  · simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv; revert hv; cases cap2 d <;> cases b <;> cases evalR Rt <;> intro hv <;> cases hv
  · simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv; revert hv; cases z <;> cases evalL Lt <;> cases cap2 d <;> cases b <;> cases evalR Rt <;> intro hv <;> cases hv

theorem imp_mBR_rge2_true (L : List LTok) (d : ℕ) (Rt : List RTok)
    (hv : ValidSeg (.mBR, L, (d + 2, true) :: Rt)) : False := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv; revert hv; cases evalL L <;> cases evalR Rt <;> intro hv <;> cases hv

theorem valid_mBR_r10 (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok)
    (hv : ValidSeg (.mBR, (a + 1, z) :: Lt, (1, false) :: Rt)) :
    ValidSeg (.mBR, consL 1 .s1 (consL a z Lt), Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases z <;> cases evalL Lt <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mBR_r11 (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok)
    (hv : ValidSeg (.mBR, (a + 1, z) :: Lt, (1, true) :: Rt)) :
    ValidSeg (.mCR, consL 1 .s1 (consL a z Lt), Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases z <;> cases evalL Lt <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mBR_r20 (a : ℕ) (z : Sep4) (Lt : List LTok) (Rt : List RTok)
    (hv : ValidSeg (.mBR, (a + 1, z) :: Lt, (2, false) :: Rt)) :
    ValidSeg (.mDR, consL 0 .s0 (consL a z Lt), consR 0 true Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases z <;> cases evalL Lt <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mBR_rge3 (a : ℕ) (z : Sep4) (Lt : List LTok) (d : ℕ) (Rt : List RTok)
    (hv : ValidSeg (.mBR, (a + 1, z) :: Lt, (d + 3, false) :: Rt)) :
    ValidSeg (.mDR, consL 0 .s0 (consL a z Lt), consR 0 false (consR d false Rt)) := by
  have hd : cap2 (d + 3) = .c2 := cap2_two (d + 1)
  rw [ValidSeg, evalR, hd] at hv; simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢
  revert hv; cases cap2 a <;> cases z <;> cases evalL Lt <;> cases evalR Rt <;> intro hv <;> cases hv <;> cases cap2 d <;> rfl

theorem valid_mCR_nil (L : List LTok) (hv : ValidSeg (.mCR, L, [])) :
    ValidSeg (.mDR, consL 0 .s0 L, []) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> intro hv <;> cases hv <;> rfl

theorem valid_mCR_r10_nil (L : List LTok) (hv : ValidSeg (.mCR, L, [(1, false)])) :
    ValidSeg (.mBR, consL 1 .s2 L, []) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> intro hv <;> cases hv <;> rfl

theorem valid_mCR_r10_r00 (L : List LTok) (Rt2 : List RTok)
    (hv : ValidSeg (.mCR, L, (1, false) :: (0, false) :: Rt2)) :
    ValidSeg (.mDR, consL 0 .s1 L, consR 0 true Rt2) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> cases evalR Rt2 <;> intro hv <;> cases hv <;> rfl

theorem valid_mCR_r10_r01 (L : List LTok) (Rt2 : List RTok)
    (hv : ValidSeg (.mCR, L, (1, false) :: (0, true) :: Rt2)) :
    ValidSeg (.mDR, consL 0 .s0 (consL 1 .s1 (bumpL L)), Rt2) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> cases evalR Rt2 <;> intro hv <;> cases hv <;> rfl

theorem valid_mCR_r10_rge1 (L : List LTok) (d1 : ℕ) (b1 : Bool) (Rt2 : List RTok)
    (hv : ValidSeg (.mCR, L, (1, false) :: (d1 + 1, b1) :: Rt2)) :
    ValidSeg (.mDR, consL 0 .s1 L, consR 0 false (consR d1 b1 Rt2)) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> cases cap2 d1 <;> cases b1 <;> cases evalR Rt2 <;> intro hv <;> cases hv <;> rfl

theorem valid_mCR_r11 (L : List LTok) (Rt : List RTok) (hv : ValidSeg (.mCR, L, (1, true) :: Rt)) :
    ValidSeg (.mBR, consL 1 .s2 L, Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mCR_rge2 (L : List LTok) (d : ℕ) (Rt : List RTok)
    (hv : ValidSeg (.mCR, L, (d + 2, false) :: Rt)) :
    ValidSeg (.mDR, consL 0 .s1 L, consR d false Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL L <;> cases evalR Rt <;> intro hv <;> cases hv <;> cases cap2 d <;> rfl

theorem imp_mCR_rge2_true (L : List LTok) (d : ℕ) (Rt : List RTok)
    (hv : ValidSeg (.mCR, L, (d + 2, true) :: Rt)) : False := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv; revert hv; cases evalL L <;> cases evalR Rt <;> intro hv <;> cases hv

theorem imp_mDR_rnil (L : List LTok)
    (hl : L = [] ∨ (∃ a z Lt, L = (a + 1, z) :: Lt) ∨ (∃ z Lt, z ≠ .s0 ∧ L = (0, z) :: Lt))
    (hv : ValidSeg (.mDR, L, [])) : False := by
  rcases hl with rfl | ⟨a, z, Lt, rfl⟩ | ⟨z, Lt, hz, rfl⟩
  · simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv; cases hv
  · simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv; revert hv; cases cap2 a <;> cases z <;> cases evalL Lt <;> intro hv <;> cases hv
  · simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv; cases z <;> first | exact hz rfl | (revert hv; cases evalL Lt <;> intro hv <;> cases hv)

theorem valid_mDR_rnil (Lt : List LTok) (hv : ValidSeg (.mDR, (0, .s0) :: Lt, [])) :
    ValidSeg (.mDR, bumpL Lt, [(0, false)]) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases evalL Lt <;> intro hv <;> cases hv <;> rfl

theorem valid_mDR_lnil (dR : ℕ) (bR : Bool) (Rt : List RTok)
    (hv : ValidSeg (.mDR, [], (dR, bR) :: Rt)) :
    ValidSeg (.mBR, [(1, .s0)], (dR, bR) :: Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 dR <;> cases bR <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mDR_s1 (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok)
    (hv : ValidSeg (.mDR, (a, .s1) :: Lt, (dR, bR) :: Rt)) :
    ValidSeg (.mBR, bumpL (bumpL Lt), consR (a + dR + 1) bR Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases evalL Lt <;> cases cap2 dR <;> cases bR <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mDR_s2 (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok)
    (hv : ValidSeg (.mDR, (a, .s2) :: Lt, (dR, bR) :: Rt)) :
    ValidSeg (.mBR, consL 1 .s0 Lt, consR (a + dR + 1) bR Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases evalL Lt <;> cases cap2 dR <;> cases bR <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mDR_s3 (a : ℕ) (Lt : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok)
    (hv : ValidSeg (.mDR, (a, .s3) :: Lt, (dR, bR) :: Rt)) :
    ValidSeg (.mBR, consL 1 .s1 Lt, consR (a + dR + 1) bR Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases evalL Lt <;> cases cap2 dR <;> cases bR <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem valid_mDR_s0_nil (a : ℕ) (dR : ℕ) (bR : Bool) (Rt : List RTok)
    (hv : ValidSeg (.mDR, [(a, .s0)], (dR, bR) :: Rt)) :
    ValidSeg (.mBR, [(1, .s0)], consR (a + dR + 1) bR Rt) := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases cap2 dR <;> cases bR <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl

theorem imp_mDR_s0_s3 (a a2 : ℕ) (Lt2 : List LTok) (R : List RTok)
    (hv : ValidSeg (.mDR, (a, .s0) :: (a2, .s3) :: Lt2, R)) : False := by
  simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv; revert hv; cases cap2 a <;> cases cap2 a2 <;> cases evalL Lt2 <;> cases evalR R <;> intro hv <;> cases hv

theorem valid_mDR_s0_a0 (a : ℕ) (z2 : Sep4) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok)
    (hv : ValidSeg (.mDR, (a, .s0) :: (0, z2) :: Lt2, (dR, bR) :: Rt)) :
    ValidSeg (.mDR, decSep z2 Lt2, consR 0 false (consR (a + dR + 1) bR Rt)) := by
  cases z2 <;> (simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases evalL Lt2 <;> cases cap2 dR <;> cases bR <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl)

theorem valid_mDR_s0_a1 (a : ℕ) (z2 : Sep4) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok)
    (hv : ValidSeg (.mDR, (a, .s0) :: (1, z2) :: Lt2, (dR, bR) :: Rt)) :
    ValidSeg (.mDR, consL 0 (incSep z2) Lt2, consR 0 false (consR (a + dR) bR Rt)) := by
  cases z2 <;> (simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases evalL Lt2 <;> cases cap2 dR <;> cases bR <;> cases evalR Rt <;> intro hv <;> cases hv <;> rfl)

theorem valid_mDR_s0_ge2 (a a3 : ℕ) (z2 : Sep4) (Lt2 : List LTok) (dR : ℕ) (bR : Bool) (Rt : List RTok)
    (hv : ValidSeg (.mDR, (a, .s0) :: (a3 + 2, z2) :: Lt2, (dR, bR) :: Rt)) :
    ValidSeg (.mDR, consL 0 .s0 (consL a3 z2 Lt2), consR 0 false (consR (a + dR) bR Rt)) := by
  cases z2 <;> (simp only [ValidSeg, decSep, incSep, evalL_bumpL, evalL_consL, evalR_consR, evalL, evalR, cap2_zero, cap2_one, cap2_two, cap2_succ, cap2_add, cap2_add_one] at hv ⊢; revert hv; cases cap2 a <;> cases evalL Lt2 <;> cases cap2 dR <;> cases bR <;> cases evalR Rt <;> intro hv <;> cases hv <;> cases cap2 a3 <;> rfl)

-- Inductive List-sweep theorem for `.mBR` draining arbitrary `(0, false)^k` prefixes on `R`
theorem step_mBR_ind (L : List LTok) (R : List RTok) (hv : ValidSeg (.mBR, L, R)) :
    ∃ cfg', ((evalSegCfg .mBR L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction R generalizing L with
  | nil =>
    exact ⟨evalCfg (.mCR, L, []), step_mBR_nil L, Or.inl ⟨(.mCR, L, []), valid_mBR_nil L hv, rfl⟩⟩
  | cons tr Rt ih =>
    rcases tr with ⟨_ | _ | _ | d, b⟩
    · cases b with
      | false =>
        rcases ih (bumpL (bumpL L)) (valid_mBR_r00 L Rt hv) with ⟨cfg', hplus, hpost⟩
        exact ⟨cfg', stepPlus_trans (step_mBR_r00 L Rt) hplus, hpost⟩
      | true =>
        exact ⟨evalCfg (.mCR, bumpL (bumpL L), Rt), step_mBR_r01 L Rt,
          Or.inl ⟨(.mCR, bumpL (bumpL L), Rt), valid_mBR_r01 L Rt hv, rfl⟩⟩
    · rcases L with _ | ⟨⟨_ | a, z⟩, Lt⟩
      · exact False.elim (imp_mBR_l0 [] 0 b Rt (Or.inl rfl) hv)
      · exact False.elim (imp_mBR_l0 ((0, z) :: Lt) 0 b Rt (Or.inr ⟨z, Lt, rfl⟩) hv)
      · cases b with
        | false =>
          exact ⟨evalCfg (.mBR, consL 1 .s1 (consL a z Lt), Rt), step_mBR_r10 a z Lt Rt,
            Or.inl ⟨(.mBR, consL 1 .s1 (consL a z Lt), Rt), valid_mBR_r10 a z Lt Rt hv, rfl⟩⟩
        | true =>
          exact ⟨evalCfg (.mCR, consL 1 .s1 (consL a z Lt), Rt), step_mBR_r11 a z Lt Rt,
            Or.inl ⟨(.mCR, consL 1 .s1 (consL a z Lt), Rt), valid_mBR_r11 a z Lt Rt hv, rfl⟩⟩
    · cases b with
      | true => exact False.elim (imp_mBR_rge2_true L 0 Rt hv)
      | false =>
        rcases L with _ | ⟨⟨_ | a, z⟩, Lt⟩
        · exact False.elim (imp_mBR_l0 [] 1 false Rt (Or.inl rfl) hv)
        · exact False.elim (imp_mBR_l0 ((0, z) :: Lt) 1 false Rt (Or.inr ⟨z, Lt, rfl⟩) hv)
        · exact ⟨evalCfg (.mDR, consL 0 .s0 (consL a z Lt), consR 0 true Rt), step_mBR_r20 a z Lt Rt,
            Or.inl ⟨(.mDR, consL 0 .s0 (consL a z Lt), consR 0 true Rt), valid_mBR_r20 a z Lt Rt hv, rfl⟩⟩
    · cases b with
      | true => exact False.elim (imp_mBR_rge2_true L (d + 1) Rt hv)
      | false =>
        rcases L with _ | ⟨⟨_ | a, z⟩, Lt⟩
        · exact False.elim (imp_mBR_l0 [] (d + 2) false Rt (Or.inl rfl) hv)
        · exact False.elim (imp_mBR_l0 ((0, z) :: Lt) (d + 2) false Rt (Or.inr ⟨z, Lt, rfl⟩) hv)
        · exact ⟨evalCfg (.mDR, consL 0 .s0 (consL a z Lt), consR 0 false (consR d false Rt)),
            step_mBR_rge3 a z Lt d Rt,
            Or.inl ⟨(.mDR, consL 0 .s0 (consL a z Lt), consR 0 false (consR d false Rt)),
              valid_mBR_rge3 a z Lt d Rt hv, rfl⟩⟩

theorem segmented_step_sound (m : SegMode) (L : List LTok) (R : List RTok) (hv : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mBR => exact step_mBR_ind L R hv
  | mCR =>
    rcases R with _ | ⟨⟨_ | _ | d, b⟩, Rt⟩
    · exact ⟨evalCfg (.mDR, consL 0 .s0 L, []), step_mCR_nil L,
        Or.inl ⟨(.mDR, consL 0 .s0 L, []), valid_mCR_nil L hv, rfl⟩⟩
    · rcases step_mCR_r0_halts L b Rt with ⟨cfg_h, hplus, hhalt⟩
      exact ⟨cfg_h, hplus, Or.inr hhalt⟩
    · cases b with
      | false =>
        rcases Rt with _ | ⟨⟨_ | d1, b1⟩, Rt2⟩
        · exact ⟨evalCfg (.mBR, consL 1 .s2 L, []), step_mCR_r10_nil L,
            Or.inl ⟨(.mBR, consL 1 .s2 L, []), valid_mCR_r10_nil L hv, rfl⟩⟩
        · cases b1 with
          | false =>
            exact ⟨evalCfg (.mDR, consL 0 .s1 L, consR 0 true Rt2), step_mCR_r10_r00 L Rt2,
              Or.inl ⟨(.mDR, consL 0 .s1 L, consR 0 true Rt2), valid_mCR_r10_r00 L Rt2 hv, rfl⟩⟩
          | true =>
            exact ⟨evalCfg (.mDR, consL 0 .s0 (consL 1 .s1 (bumpL L)), Rt2), step_mCR_r10_r01 L Rt2,
              Or.inl ⟨(.mDR, consL 0 .s0 (consL 1 .s1 (bumpL L)), Rt2), valid_mCR_r10_r01 L Rt2 hv, rfl⟩⟩
        · exact ⟨evalCfg (.mDR, consL 0 .s1 L, consR 0 false (consR d1 b1 Rt2)),
            step_mCR_r10_rge1 L d1 b1 Rt2,
            Or.inl ⟨(.mDR, consL 0 .s1 L, consR 0 false (consR d1 b1 Rt2)),
              valid_mCR_r10_rge1 L d1 b1 Rt2 hv, rfl⟩⟩
      | true =>
        exact ⟨evalCfg (.mBR, consL 1 .s2 L, Rt), step_mCR_r11 L Rt,
          Or.inl ⟨(.mBR, consL 1 .s2 L, Rt), valid_mCR_r11 L Rt hv, rfl⟩⟩
    · cases b with
      | false =>
        exact ⟨evalCfg (.mDR, consL 0 .s1 L, consR d false Rt), step_mCR_rge2 L d Rt,
          Or.inl ⟨(.mDR, consL 0 .s1 L, consR d false Rt), valid_mCR_rge2 L d Rt hv, rfl⟩⟩
      | true => exact False.elim (imp_mCR_rge2_true L d Rt hv)
  | mDR =>
    rcases R with _ | ⟨⟨dR, bR⟩, Rt⟩
    · rcases L with _ | ⟨⟨_ | a, z⟩, Lt⟩
      · exact False.elim (imp_mDR_rnil [] (Or.inl rfl) hv)
      · cases z with
        | s0 =>
          exact ⟨evalCfg (.mDR, bumpL Lt, [(0, false)]), step_mDR_rnil Lt,
            Or.inl ⟨(.mDR, bumpL Lt, [(0, false)]), valid_mDR_rnil Lt hv, rfl⟩⟩
        | s1 => exact False.elim (imp_mDR_rnil ((0, .s1) :: Lt) (Or.inr (Or.inr ⟨.s1, Lt, (fun h => by cases h), rfl⟩)) hv)
        | s2 => exact False.elim (imp_mDR_rnil ((0, .s2) :: Lt) (Or.inr (Or.inr ⟨.s2, Lt, (fun h => by cases h), rfl⟩)) hv)
        | s3 => exact False.elim (imp_mDR_rnil ((0, .s3) :: Lt) (Or.inr (Or.inr ⟨.s3, Lt, (fun h => by cases h), rfl⟩)) hv)
      · exact False.elim (imp_mDR_rnil ((a + 1, z) :: Lt) (Or.inr (Or.inl ⟨a, z, Lt, rfl⟩)) hv)
    · rcases L with _ | ⟨⟨a, z0⟩, Lt⟩
      · exact ⟨evalCfg (.mBR, [(1, .s0)], (dR, bR) :: Rt), step_mDR_lnil dR bR Rt,
          Or.inl ⟨(.mBR, [(1, .s0)], (dR, bR) :: Rt), valid_mDR_lnil dR bR Rt hv, rfl⟩⟩
      · cases z0 with
        | s1 =>
          exact ⟨evalCfg (.mBR, bumpL (bumpL Lt), consR (a + dR + 1) bR Rt), step_mDR_s1 a Lt dR bR Rt,
            Or.inl ⟨(.mBR, bumpL (bumpL Lt), consR (a + dR + 1) bR Rt), valid_mDR_s1 a Lt dR bR Rt hv, rfl⟩⟩
        | s2 =>
          exact ⟨evalCfg (.mBR, consL 1 .s0 Lt, consR (a + dR + 1) bR Rt), step_mDR_s2 a Lt dR bR Rt,
            Or.inl ⟨(.mBR, consL 1 .s0 Lt, consR (a + dR + 1) bR Rt), valid_mDR_s2 a Lt dR bR Rt hv, rfl⟩⟩
        | s3 =>
          exact ⟨evalCfg (.mBR, consL 1 .s1 Lt, consR (a + dR + 1) bR Rt), step_mDR_s3 a Lt dR bR Rt,
            Or.inl ⟨(.mBR, consL 1 .s1 Lt, consR (a + dR + 1) bR Rt), valid_mDR_s3 a Lt dR bR Rt hv, rfl⟩⟩
        | s0 =>
          rcases Lt with _ | ⟨⟨_ | _ | a3, z2⟩, Lt2⟩
          · exact ⟨evalCfg (.mBR, [(1, .s0)], consR (a + dR + 1) bR Rt), step_mDR_s0_nil a dR bR Rt,
              Or.inl ⟨(.mBR, [(1, .s0)], consR (a + dR + 1) bR Rt), valid_mDR_s0_nil a dR bR Rt hv, rfl⟩⟩
          · exact ⟨evalCfg (.mDR, decSep z2 Lt2, consR 0 false (consR (a + dR + 1) bR Rt)),
              step_mDR_s0_a0 a z2 Lt2 dR bR Rt,
              Or.inl ⟨(.mDR, decSep z2 Lt2, consR 0 false (consR (a + dR + 1) bR Rt)),
                valid_mDR_s0_a0 a z2 Lt2 dR bR Rt hv, rfl⟩⟩
          · cases z2 with
            | s3 => exact False.elim (imp_mDR_s0_s3 a 1 Lt2 ((dR, bR) :: Rt) hv)
            | s0 =>
              exact ⟨evalCfg (.mDR, consL 0 (incSep .s0) Lt2, consR 0 false (consR (a + dR) bR Rt)),
                step_mDR_s0_a1 a .s0 (fun h => by cases h) Lt2 dR bR Rt,
                Or.inl ⟨(.mDR, consL 0 (incSep .s0) Lt2, consR 0 false (consR (a + dR) bR Rt)),
                  valid_mDR_s0_a1 a .s0 Lt2 dR bR Rt hv, rfl⟩⟩
            | s1 =>
              exact ⟨evalCfg (.mDR, consL 0 (incSep .s1) Lt2, consR 0 false (consR (a + dR) bR Rt)),
                step_mDR_s0_a1 a .s1 (fun h => by cases h) Lt2 dR bR Rt,
                Or.inl ⟨(.mDR, consL 0 (incSep .s1) Lt2, consR 0 false (consR (a + dR) bR Rt)),
                  valid_mDR_s0_a1 a .s1 Lt2 dR bR Rt hv, rfl⟩⟩
            | s2 =>
              exact ⟨evalCfg (.mDR, consL 0 (incSep .s2) Lt2, consR 0 false (consR (a + dR) bR Rt)),
                step_mDR_s0_a1 a .s2 (fun h => by cases h) Lt2 dR bR Rt,
                Or.inl ⟨(.mDR, consL 0 (incSep .s2) Lt2, consR 0 false (consR (a + dR) bR Rt)),
                  valid_mDR_s0_a1 a .s2 Lt2 dR bR Rt hv, rfl⟩⟩
          · exact ⟨evalCfg (.mDR, consL 0 .s0 (consL a3 z2 Lt2), consR 0 false (consR (a + dR) bR Rt)),
              step_mDR_s0_ge2 a a3 z2 Lt2 dR bR Rt,
              Or.inl ⟨(.mDR, consL 0 .s0 (consL a3 z2 Lt2), consR 0 false (consR (a + dR) bR Rt)),
                valid_mDR_s0_ge2 a a3 z2 Lt2 dR bR Rt hv, rfl⟩⟩

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hv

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
    ⟨[.mBR, .mCR, .mDR], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_HHH0RE
