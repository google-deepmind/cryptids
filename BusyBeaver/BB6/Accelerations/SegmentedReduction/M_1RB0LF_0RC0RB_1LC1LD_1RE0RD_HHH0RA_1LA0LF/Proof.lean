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
# Busy Beaver Machine `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

open Counter
open BusyBeaver

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "execute" : tactic => `(tactic| repeat (any_goals (first | finish | gstep)))

/-- Three directed hub modes of `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`. -/
inductive SegMode where
  | mAR
  | mCD
  | mEL
deriving DecidableEq, Repr

/-- Four left-tape one-run tokens (`[0], [1, 0], [1, 1, 0], [1, 1, 1, 0]`). -/
inductive LTok where
  | l0
  | l1
  | l2
  | l3
deriving DecidableEq, Repr

/-- Four right-tape zero-run tokens (`[1], [0, 1], [0, 0, 1], [0, 0, 0, 1]`). -/
inductive RTok where
  | r0
  | r1
  | r2
  | r3
deriving DecidableEq, Repr

/-- Minimized 24-state bottom-up left-tape DFA (`p1` = dead state). -/
inductive QL where
  | p0
  | p1
  | p2
  | p3
  | p4
  | p5
  | p6
  | p7
  | p8
  | p9
  | p10
  | p11
  | p12
  | p13
  | p14
  | p15
  | p16
  | p17
  | p18
  | p19
  | p20
  | p21
  | p22
  | p23
deriving DecidableEq, Repr

/-- Minimized 48-state bottom-up right-tape DFA (`q4` = dead state). -/
inductive QR where
  | q0
  | q1
  | q2
  | q3
  | q4
  | q5
  | q6
  | q7
  | q8
  | q9
  | q10
  | q11
  | q12
  | q13
  | q14
  | q15
  | q16
  | q17
  | q18
  | q19
  | q20
  | q21
  | q22
  | q23
  | q24
  | q25
  | q26
  | q27
  | q28
  | q29
  | q30
  | q31
  | q32
  | q33
  | q34
  | q35
  | q36
  | q37
  | q38
  | q39
  | q40
  | q41
  | q42
  | q43
  | q44
  | q45
  | q46
  | q47
deriving DecidableEq, Repr

/-- Abstract sweep-count residue `k ∈ {0, 1, 2, 3, ≥4 even, ≥5 odd}`. -/
inductive KMod where
  | k0
  | k1
  | k2
  | k3
  | k4
  | k5
deriving DecidableEq, Repr

/-- Abstract period-2 stabilization counter at threshold `6` (`{0..5, ≥6 even, ≥7 odd}`). -/
inductive K6 where
  | c0
  | c1
  | c2
  | c3
  | c4
  | c5
  | c6
  | c7
deriving DecidableEq, Repr

/-- Left token codeword (`l0..l3 ↦ 1^c 0` outward from the head). -/
def lWord : LTok → List (Fin 2)
  | .l0 => [0]
  | .l1 => [1, 0]
  | .l2 => [1, 1, 0]
  | .l3 => [1, 1, 1, 0]

/-- Right token codeword (`r0..r3 ↦ 0^z 1` outward from the head). -/
def rWord : RTok → List (Fin 2)
  | .r0 => [1]
  | .r1 => [0, 1]
  | .r2 => [0, 0, 1]
  | .r3 => [0, 0, 0, 1]

/-- Prepends `k` leading `l0 = [0]` tokens onto a left token stack. -/
def zeroRunsL : ℕ → List LTok → List LTok
  | 0, Ls => Ls
  | k + 1, Ls => .l0 :: zeroRunsL k Ls

/-- Prepends `k` leading `r0 = [1]` tokens onto a right token stack. -/
def oneRunsR : ℕ → List RTok → List RTok
  | 0, Rs => Rs
  | k + 1, Rs => .r0 :: oneRunsR k Rs

/-- Encodes a left token list onto `ListBlank (Fin 2)`. -/
def encLT : List LTok → zB
  | [] => default
  | .l0 :: rest => (0 : Fin 2) >> encLT rest
  | .l1 :: rest => (1 : Fin 2) >> (0 : Fin 2) >> encLT rest
  | .l2 :: rest => (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLT rest
  | .l3 :: rest => (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLT rest

/-- Encodes a right token list onto `ListBlank (Fin 2)`. -/
def encRT : List RTok → zB
  | [] => default
  | .r0 :: rest => (1 : Fin 2) >> encRT rest
  | .r1 :: rest => (0 : Fin 2) >> (1 : Fin 2) >> encRT rest
  | .r2 :: rest => (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRT rest
  | .r3 :: rest => (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRT rest

def stepL0 : QL → QL
  | .p0 => .p1
  | .p1 => .p1
  | .p2 => .p1
  | .p3 => .p5
  | .p4 => .p1
  | .p5 => .p8
  | .p6 => .p10
  | .p7 => .p5
  | .p8 => .p13
  | .p9 => .p1
  | .p10 => .p15
  | .p11 => .p16
  | .p12 => .p5
  | .p13 => .p18
  | .p14 => .p1
  | .p15 => .p20
  | .p16 => .p21
  | .p17 => .p16
  | .p18 => .p20
  | .p19 => .p1
  | .p20 => .p22
  | .p21 => .p23
  | .p22 => .p20
  | .p23 => .p22

def stepL1 : QL → QL
  | .p0 => .p2
  | .p1 => .p1
  | .p2 => .p3
  | .p3 => .p6
  | .p4 => .p3
  | .p5 => .p9
  | .p6 => .p7
  | .p7 => .p11
  | .p8 => .p14
  | .p9 => .p3
  | .p10 => .p7
  | .p11 => .p17
  | .p12 => .p11
  | .p13 => .p19
  | .p14 => .p3
  | .p15 => .p7
  | .p16 => .p7
  | .p17 => .p17
  | .p18 => .p19
  | .p19 => .p3
  | .p20 => .p7
  | .p21 => .p7
  | .p22 => .p7
  | .p23 => .p7

def stepL2 : QL → QL
  | .p0 => .p1
  | .p1 => .p1
  | .p2 => .p4
  | .p3 => .p7
  | .p4 => .p4
  | .p5 => .p1
  | .p6 => .p4
  | .p7 => .p12
  | .p8 => .p1
  | .p9 => .p4
  | .p10 => .p4
  | .p11 => .p12
  | .p12 => .p12
  | .p13 => .p1
  | .p14 => .p4
  | .p15 => .p4
  | .p16 => .p4
  | .p17 => .p12
  | .p18 => .p1
  | .p19 => .p4
  | .p20 => .p4
  | .p21 => .p4
  | .p22 => .p4
  | .p23 => .p4

def stepL3 : QL → QL
  | .p0 => .p1
  | .p1 => .p1
  | .p2 => .p1
  | .p3 => .p4
  | .p4 => .p1
  | .p5 => .p1
  | .p6 => .p1
  | .p7 => .p4
  | .p8 => .p1
  | .p9 => .p1
  | .p10 => .p1
  | .p11 => .p4
  | .p12 => .p4
  | .p13 => .p1
  | .p14 => .p1
  | .p15 => .p1
  | .p16 => .p1
  | .p17 => .p4
  | .p18 => .p1
  | .p19 => .p1
  | .p20 => .p1
  | .p21 => .p1
  | .p22 => .p1
  | .p23 => .p1

def stepL (p : QL) : LTok → QL
  | .l0 => stepL0 p
  | .l1 => stepL1 p
  | .l2 => stepL2 p
  | .l3 => stepL3 p

def evalL : List LTok → QL
  | [] => .p0
  | z :: rest => stepL (evalL rest) z

def stepR0 : QR → QR
  | .q0 => .q1
  | .q1 => .q5
  | .q2 => .q8
  | .q3 => .q11
  | .q4 => .q4
  | .q5 => .q13
  | .q6 => .q15
  | .q7 => .q17
  | .q8 => .q19
  | .q9 => .q20
  | .q10 => .q21
  | .q11 => .q23
  | .q12 => .q8
  | .q13 => .q25
  | .q14 => .q15
  | .q15 => .q19
  | .q16 => .q27
  | .q17 => .q23
  | .q18 => .q29
  | .q19 => .q30
  | .q20 => .q32
  | .q21 => .q19
  | .q22 => .q33
  | .q23 => .q34
  | .q24 => .q20
  | .q25 => .q35
  | .q26 => .q27
  | .q27 => .q32
  | .q28 => .q36
  | .q29 => .q23
  | .q30 => .q13
  | .q31 => .q15
  | .q32 => .q38
  | .q33 => .q39
  | .q34 => .q40
  | .q35 => .q41
  | .q36 => .q23
  | .q37 => .q27
  | .q38 => .q42
  | .q39 => .q43
  | .q40 => .q44
  | .q41 => .q35
  | .q42 => .q45
  | .q43 => .q46
  | .q44 => .q47
  | .q45 => .q45
  | .q46 => .q41
  | .q47 => .q44

def stepR1 : QR → QR
  | .q0 => .q2
  | .q1 => .q6
  | .q2 => .q9
  | .q3 => .q12
  | .q4 => .q4
  | .q5 => .q14
  | .q6 => .q16
  | .q7 => .q18
  | .q8 => .q14
  | .q9 => .q10
  | .q10 => .q22
  | .q11 => .q4
  | .q12 => .q24
  | .q13 => .q14
  | .q14 => .q26
  | .q15 => .q14
  | .q16 => .q28
  | .q17 => .q4
  | .q18 => .q28
  | .q19 => .q31
  | .q20 => .q14
  | .q21 => .q14
  | .q22 => .q22
  | .q23 => .q14
  | .q24 => .q10
  | .q25 => .q14
  | .q26 => .q28
  | .q27 => .q14
  | .q28 => .q10
  | .q29 => .q4
  | .q30 => .q14
  | .q31 => .q37
  | .q32 => .q14
  | .q33 => .q14
  | .q34 => .q4
  | .q35 => .q14
  | .q36 => .q4
  | .q37 => .q28
  | .q38 => .q14
  | .q39 => .q31
  | .q40 => .q14
  | .q41 => .q14
  | .q42 => .q14
  | .q43 => .q14
  | .q44 => .q4
  | .q45 => .q14
  | .q46 => .q14
  | .q47 => .q14

def stepR2 : QR → QR
  | .q0 => .q3
  | .q1 => .q7
  | .q2 => .q10
  | .q3 => .q3
  | .q4 => .q4
  | .q5 => .q7
  | .q6 => .q10
  | .q7 => .q3
  | .q8 => .q7
  | .q9 => .q3
  | .q10 => .q10
  | .q11 => .q4
  | .q12 => .q10
  | .q13 => .q7
  | .q14 => .q10
  | .q15 => .q7
  | .q16 => .q3
  | .q17 => .q4
  | .q18 => .q3
  | .q19 => .q7
  | .q20 => .q7
  | .q21 => .q7
  | .q22 => .q10
  | .q23 => .q7
  | .q24 => .q3
  | .q25 => .q7
  | .q26 => .q3
  | .q27 => .q7
  | .q28 => .q3
  | .q29 => .q4
  | .q30 => .q7
  | .q31 => .q10
  | .q32 => .q7
  | .q33 => .q7
  | .q34 => .q4
  | .q35 => .q7
  | .q36 => .q4
  | .q37 => .q3
  | .q38 => .q7
  | .q39 => .q7
  | .q40 => .q7
  | .q41 => .q7
  | .q42 => .q7
  | .q43 => .q7
  | .q44 => .q4
  | .q45 => .q7
  | .q46 => .q7
  | .q47 => .q7

def stepR3 : QR → QR
  | .q0 => .q4
  | .q1 => .q4
  | .q2 => .q3
  | .q3 => .q4
  | .q4 => .q4
  | .q5 => .q4
  | .q6 => .q3
  | .q7 => .q4
  | .q8 => .q4
  | .q9 => .q4
  | .q10 => .q3
  | .q11 => .q4
  | .q12 => .q3
  | .q13 => .q4
  | .q14 => .q3
  | .q15 => .q4
  | .q16 => .q4
  | .q17 => .q4
  | .q18 => .q4
  | .q19 => .q4
  | .q20 => .q4
  | .q21 => .q4
  | .q22 => .q3
  | .q23 => .q4
  | .q24 => .q4
  | .q25 => .q4
  | .q26 => .q4
  | .q27 => .q4
  | .q28 => .q4
  | .q29 => .q4
  | .q30 => .q4
  | .q31 => .q3
  | .q32 => .q4
  | .q33 => .q4
  | .q34 => .q4
  | .q35 => .q4
  | .q36 => .q4
  | .q37 => .q4
  | .q38 => .q4
  | .q39 => .q4
  | .q40 => .q4
  | .q41 => .q4
  | .q42 => .q4
  | .q43 => .q4
  | .q44 => .q4
  | .q45 => .q4
  | .q46 => .q4
  | .q47 => .q4

def stepR (q : QR) : RTok → QR
  | .r0 => stepR0 q
  | .r1 => stepR1 q
  | .r2 => stepR2 q
  | .r3 => stepR3 q

def evalR : List RTok → QR
  | [] => .q0
  | r :: rest => stepR (evalR rest) r

def qlBit : QL → ℕ
  | .p0 => 0
  | .p1 => 1
  | .p2 => 2
  | .p3 => 3
  | .p4 => 4
  | .p5 => 5
  | .p6 => 6
  | .p7 => 7
  | .p8 => 8
  | .p9 => 9
  | .p10 => 10
  | .p11 => 11
  | .p12 => 12
  | .p13 => 13
  | .p14 => 14
  | .p15 => 15
  | .p16 => 16
  | .p17 => 17
  | .p18 => 18
  | .p19 => 19
  | .p20 => 20
  | .p21 => 21
  | .p22 => 22
  | .p23 => 23

def ksQlBit (ks : KMod) (p : QL) : ℕ :=
  match ks with
  | .k0 => qlBit p
  | .k1 => 24 + qlBit p
  | .k2 => 48 + qlBit p
  | .k3 => 72 + qlBit p
  | .k4 => 96 + qlBit p
  | .k5 => 120 + qlBit p

def maskHubAR : QR → ℕ
  | .q0 => 0x21080
  | .q1 => 0x0
  | .q2 => 0xf39cd4
  | .q3 => 0x21888
  | .q4 => 0x0
  | .q5 => 0x0
  | .q6 => 0x21090
  | .q7 => 0x21080
  | .q8 => 0x0
  | .q9 => 0xf39cc9
  | .q10 => 0xfbdedc
  | .q11 => 0x0
  | .q12 => 0xfbded4
  | .q13 => 0x0
  | .q14 => 0x21090
  | .q15 => 0x0
  | .q16 => 0xf39cc0
  | .q17 => 0x0
  | .q18 => 0xf39cc0
  | .q19 => 0x0
  | .q20 => 0x0
  | .q21 => 0x0
  | .q22 => 0xfffffd
  | .q23 => 0x0
  | .q24 => 0xf7bde9
  | .q25 => 0x0
  | .q26 => 0xf39cc0
  | .q27 => 0x0
  | .q28 => 0xf39cc8
  | .q29 => 0x0
  | .q30 => 0x0
  | .q31 => 0xa5090
  | .q32 => 0x0
  | .q33 => 0x0
  | .q34 => 0x0
  | .q35 => 0x0
  | .q36 => 0x0
  | .q37 => 0xf7bdc0
  | .q38 => 0x0
  | .q39 => 0x0
  | .q40 => 0x0
  | .q41 => 0x0
  | .q42 => 0x0
  | .q43 => 0x0
  | .q44 => 0x0
  | .q45 => 0x0
  | .q46 => 0x0
  | .q47 => 0x0

def maskHubCD : QR → ℕ
  | .q0 => 0x20840020840020840020840020840020844
  | .q1 => 0x20840020840020840020840020840020840
  | .q2 => 0x208400208400208400208400a18c0020840
  | .q3 => 0x20840000000020840000000020840000000
  | .q4 => 0x0
  | .q5 => 0x20840020840020840020840020840020840
  | .q6 => 0x20840020840020840020840020840020840
  | .q7 => 0x20840000000020840000000020840000000
  | .q8 => 0x20840020840020840020840020840020840
  | .q9 => 0x208400208400208400208400a18c4020840
  | .q10 => 0x208400208400208400208400a18c0020840
  | .q11 => 0x20840000000020840000000020840
  | .q12 => 0x208400208400208400208400a18c0020840
  | .q13 => 0x20840020840020840020840020840020840
  | .q14 => 0x20840020840020840020840020840020840
  | .q15 => 0x20840020840020840020840020840020840
  | .q16 => 0x208400208400208400208400a18c0020840
  | .q17 => 0x20840000000020840000000020840
  | .q18 => 0x208400000000208400000000a18c0020840
  | .q19 => 0x20840020840020840020840020840020840
  | .q20 => 0x20840020840020840020840020840020840
  | .q21 => 0x20840020840020840020840020840020840
  | .q22 => 0x208400208400208400208400a5ad4020840
  | .q23 => 0x20840000000020840000000020840000000
  | .q24 => 0x208400208400208400208400a5ad4020840
  | .q25 => 0x20840020840020840020840020840020840
  | .q26 => 0x208400208400208400208400a18c0020840
  | .q27 => 0x20840020840020840020840020840020840
  | .q28 => 0x208400000000208400000000a18c0020840
  | .q29 => 0x20840000000020840000000020840
  | .q30 => 0x20840020840020840020840020840020840
  | .q31 => 0x20840020840020840020840020840020840
  | .q32 => 0x20840020840020840020840020840020840
  | .q33 => 0x20840020840020840020840020840020840
  | .q34 => 0x20840000000020840000000020840
  | .q35 => 0x20840020840020840020840020840020840
  | .q36 => 0x20840000000020840000000020840
  | .q37 => 0x208400208400208400208400a5ac0020840
  | .q38 => 0x20840020840020840020840020840020840
  | .q39 => 0x20840020840020840020840020840020840
  | .q40 => 0x20840000000020840000000020840000000
  | .q41 => 0x20840020840020840020840020840020840
  | .q42 => 0x20840020840020840020840020840020840
  | .q43 => 0x20840020840020840020840020840020840
  | .q44 => 0x20840000000020840000000020840
  | .q45 => 0x20840020840020840020840020840020840
  | .q46 => 0x20840020840020840020840020840020840
  | .q47 => 0x20840000000020840000000020840000000

def maskHubEL : QR → ℕ
  | .q0 => 0x0
  | .q1 => 0x0
  | .q2 => 0x200100000000000000000000000000000000
  | .q3 => 0x0
  | .q4 => 0x0
  | .q5 => 0x0
  | .q6 => 0x200100000000000000000000000000000000
  | .q7 => 0x0
  | .q8 => 0x200100000000000000000000000000
  | .q9 => 0x0
  | .q10 => 0x200100000000000000000000000000000000
  | .q11 => 0x0
  | .q12 => 0x200100000000000000000000000000000000
  | .q13 => 0x0
  | .q14 => 0x200100000000000000000000000000000000
  | .q15 => 0x200100000000000000000000000000
  | .q16 => 0x0
  | .q17 => 0x0
  | .q18 => 0x0
  | .q19 => 0x0
  | .q20 => 0x0
  | .q21 => 0x200100000000000000000000000000
  | .q22 => 0x200100000000000000000000000000000000
  | .q23 => 0x0
  | .q24 => 0x0
  | .q25 => 0x0
  | .q26 => 0x0
  | .q27 => 0x0
  | .q28 => 0x0
  | .q29 => 0x0
  | .q30 => 0x0
  | .q31 => 0x200100000000000000000000000000000000
  | .q32 => 0x0
  | .q33 => 0x200100000000000000000000000000
  | .q34 => 0x0
  | .q35 => 0x0
  | .q36 => 0x0
  | .q37 => 0x0
  | .q38 => 0x0
  | .q39 => 0x0
  | .q40 => 0x0
  | .q41 => 0x0
  | .q42 => 0x0
  | .q43 => 0x0
  | .q44 => 0x0
  | .q45 => 0x0
  | .q46 => 0x0
  | .q47 => 0x0

def maskR1Pop2 : QR → ℕ
  | .q0 => 0x2209400208400208400208400a18c0020840
  | .q1 => 0x220940020840020840020840020840020840
  | .q2 => 0x208400208400208400208400a18c4020840
  | .q3 => 0x2209400208400208400208400a18c0020840
  | .q4 => 0x0
  | .q5 => 0x220940020840020840020840020840020840
  | .q6 => 0x208400208400208400208400a18c0020840
  | .q7 => 0x208400000000208400000000a18c0020840
  | .q8 => 0x220940020840020840020840020840020840
  | .q9 => 0x2209400208400208400208400a18c0020840
  | .q10 => 0x2209400208400208400208400a5ad4020840
  | .q11 => 0x0
  | .q12 => 0x208400208400208400208400a5ad4020840
  | .q13 => 0x220940020840020840020840020840020840
  | .q14 => 0x208400208400208400208400a18c0020840
  | .q15 => 0x220940020840020840020840020840020840
  | .q16 => 0x208400000000208400000000a18c0020840
  | .q17 => 0x0
  | .q18 => 0x208400000000208400000000a18c0020840
  | .q19 => 0x220940020840020840020840020840020840
  | .q20 => 0x220940020840020840020840020840020840
  | .q21 => 0x220940020840020840020840020840020840
  | .q22 => 0x2209400208400208400208400a5ad4020840
  | .q23 => 0x220940020840020840020840020840020840
  | .q24 => 0x2209400208400208400208400a18c0020840
  | .q25 => 0x220940020840020840020840020840020840
  | .q26 => 0x208400000000208400000000a18c0020840
  | .q27 => 0x220940020840020840020840020840020840
  | .q28 => 0x2209400208400208400208400a18c0020840
  | .q29 => 0x0
  | .q30 => 0x220940020840020840020840020840020840
  | .q31 => 0x208400208400208400208400a5ac0020840
  | .q32 => 0x220940020840020840020840020840020840
  | .q33 => 0x220940020840020840020840020840020840
  | .q34 => 0x0
  | .q35 => 0x220940020840020840020840020840020840
  | .q36 => 0x0
  | .q37 => 0x208400000000208400000000a18c0020840
  | .q38 => 0x220940020840020840020840020840020840
  | .q39 => 0x220940020840020840020840020840020840
  | .q40 => 0x220940020840020840020840020840020840
  | .q41 => 0x220940020840020840020840020840020840
  | .q42 => 0x220940020840020840020840020840020840
  | .q43 => 0x220940020840020840020840020840020840
  | .q44 => 0x0
  | .q45 => 0x220940020840020840020840020840020840
  | .q46 => 0x220940020840020840020840020840020840
  | .q47 => 0x220940020840020840020840020840020840

def maskLtCD0 : QR → ℕ
  | .q0 => 0x2209400208400208400208400a18c0020840
  | .q1 => 0x208400208400208400208400a18c4020840
  | .q2 => 0x2209400208400208400208400a18c0020840
  | .q3 => 0x0
  | .q4 => 0x0
  | .q5 => 0x208400208400208400208400a18c0020840
  | .q6 => 0x208400000000208400000000a18c0020840
  | .q7 => 0x0
  | .q8 => 0x2209400208400208400208400a18c0020840
  | .q9 => 0x2209400208400208400208400a5ad4020840
  | .q10 => 0x2209400208400208400208400a18c0020840
  | .q11 => 0x208400208400208400208400a5ad4020840
  | .q12 => 0x2209400208400208400208400a18c0020840
  | .q13 => 0x208400208400208400208400a18c0020840
  | .q14 => 0x208400000000208400000000a18c0020840
  | .q15 => 0x208400000000208400000000a18c0020840
  | .q16 => 0x2209400208400208400208400a5ad4020840
  | .q17 => 0x208400000000208400000000a18c0020840
  | .q18 => 0x2209400208400208400208400a18c0020840
  | .q19 => 0x208400208400208400208400a18c0020840
  | .q20 => 0x2209400208400208400208400a5ad4020840
  | .q21 => 0x2209400208400208400208400a5ad4020840
  | .q22 => 0x2209400208400208400208400a5ad4020840
  | .q23 => 0x0
  | .q24 => 0x2209400208400208400208400a5ad4020840
  | .q25 => 0x208400208400208400208400a18c0020840
  | .q26 => 0x2209400208400208400208400a5ad4020840
  | .q27 => 0x2209400208400208400208400a18c0020840
  | .q28 => 0x2209400208400208400208400a18c0020840
  | .q29 => 0x2209400208400208400208400a18c0020840
  | .q30 => 0x208400208400208400208400a5ac0020840
  | .q31 => 0x208400000000208400000000a18c0020840
  | .q32 => 0x208400208400208400208400a18c0020840
  | .q33 => 0x2209400208400208400208400a5ad4020840
  | .q34 => 0x208400208400208400208400a18c0020840
  | .q35 => 0x208400208400208400208400a18c0020840
  | .q36 => 0x2209400208400208400208400a5ad4020840
  | .q37 => 0x2209400208400208400208400a5ad4020840
  | .q38 => 0x208400208400208400208400a18c0020840
  | .q39 => 0x208400208400208400208400a18c0020840
  | .q40 => 0x0
  | .q41 => 0x208400208400208400208400a18c0020840
  | .q42 => 0x208400208400208400208400a18c0020840
  | .q43 => 0x208400208400208400208400a5ac0020840
  | .q44 => 0x208400208400208400208400a18c0020840
  | .q45 => 0x208400208400208400208400a18c0020840
  | .q46 => 0x208400208400208400208400a18c0020840
  | .q47 => 0x0

def maskLtAR : QR → ℕ
  | .q0 => 0x220940020840020840020840020840020840
  | .q1 => 0x220940020840020840020840020840020840
  | .q2 => 0x220940020840020840020840020840020840
  | .q3 => 0x0
  | .q4 => 0x0
  | .q5 => 0x220940020840020840020840020840020840
  | .q6 => 0x220940020840020840020840020840020840
  | .q7 => 0x0
  | .q8 => 0x220940020840020840020840020840020840
  | .q9 => 0x220940020840020840020840020840020840
  | .q10 => 0x220940020840020840020840020840020840
  | .q11 => 0x220940020840020840020840020840020840
  | .q12 => 0x220940020840020840020840020840020840
  | .q13 => 0x220940020840020840020840020840020840
  | .q14 => 0x220940020840020840020840020840020840
  | .q15 => 0x220940020840020840020840020840020840
  | .q16 => 0x220940020840020840020840020840020840
  | .q17 => 0x220940020840020840020840020840020840
  | .q18 => 0x0
  | .q19 => 0x220940020840020840020840020840020840
  | .q20 => 0x220940020840020840020840020840020840
  | .q21 => 0x220940020840020840020840020840020840
  | .q22 => 0x220940020840020840020840020840020840
  | .q23 => 0x0
  | .q24 => 0x220940020840020840020840020840020840
  | .q25 => 0x220940020840020840020840020840020840
  | .q26 => 0x220940020840020840020840020840020840
  | .q27 => 0x220940020840020840020840020840020840
  | .q28 => 0x0
  | .q29 => 0x220940020840020840020840020840020840
  | .q30 => 0x220940020840020840020840020840020840
  | .q31 => 0x220940020840020840020840020840020840
  | .q32 => 0x220940020840020840020840020840020840
  | .q33 => 0x220940020840020840020840020840020840
  | .q34 => 0x220940020840020840020840020840020840
  | .q35 => 0x220940020840020840020840020840020840
  | .q36 => 0x220940020840020840020840020840020840
  | .q37 => 0x220940020840020840020840020840020840
  | .q38 => 0x220940020840020840020840020840020840
  | .q39 => 0x220940020840020840020840020840020840
  | .q40 => 0x0
  | .q41 => 0x220940020840020840020840020840020840
  | .q42 => 0x220940020840020840020840020840020840
  | .q43 => 0x220940020840020840020840020840020840
  | .q44 => 0x220940020840020840020840020840020840
  | .q45 => 0x220940020840020840020840020840020840
  | .q46 => 0x220940020840020840020840020840020840
  | .q47 => 0x0

def maskPushZeroRAR : QR → ℕ
  | .q0 => 0x21080
  | .q1 => 0x21080
  | .q2 => 0x21080
  | .q3 => 0x0
  | .q4 => 0x0
  | .q5 => 0x21080
  | .q6 => 0x21080
  | .q7 => 0x0
  | .q8 => 0x21080
  | .q9 => 0x21080
  | .q10 => 0x21080
  | .q11 => 0x21080
  | .q12 => 0x21080
  | .q13 => 0x21080
  | .q14 => 0x21080
  | .q15 => 0x21080
  | .q16 => 0x21080
  | .q17 => 0x21080
  | .q18 => 0x0
  | .q19 => 0x21080
  | .q20 => 0x21080
  | .q21 => 0x21080
  | .q22 => 0x21080
  | .q23 => 0x0
  | .q24 => 0x21080
  | .q25 => 0x21080
  | .q26 => 0x21080
  | .q27 => 0x21080
  | .q28 => 0x0
  | .q29 => 0x21080
  | .q30 => 0x21080
  | .q31 => 0x21080
  | .q32 => 0x21080
  | .q33 => 0x21080
  | .q34 => 0x21080
  | .q35 => 0x21080
  | .q36 => 0x21080
  | .q37 => 0x21080
  | .q38 => 0x21080
  | .q39 => 0x21080
  | .q40 => 0x0
  | .q41 => 0x21080
  | .q42 => 0x21080
  | .q43 => 0x21080
  | .q44 => 0x21080
  | .q45 => 0x21080
  | .q46 => 0x21080
  | .q47 => 0x0

def maskCD00 : QR → ℕ
  | .q0 => 0x20840020840020840020840020840020844
  | .q1 => 0x20840000000020840000000020840000000
  | .q2 => 0x0
  | .q3 => 0x0
  | .q4 => 0x0
  | .q5 => 0x20840000000020840000000020840000000
  | .q6 => 0x0
  | .q7 => 0x0
  | .q8 => 0x208400208400208400208400a18c0020840
  | .q9 => 0x20840000000020840000000020840000000
  | .q10 => 0x0
  | .q11 => 0x20840000000020840000000020840000000
  | .q12 => 0x0
  | .q13 => 0x20840000000020840000000020840000000
  | .q14 => 0x0
  | .q15 => 0x208400208400208400208400a18c0020840
  | .q16 => 0x20840000000020840000000020840000000
  | .q17 => 0x20840000000020840000000020840000000
  | .q18 => 0x0
  | .q19 => 0x20840000000020840000000020840000000
  | .q20 => 0x20840000000020840000000020840000000
  | .q21 => 0x208400208400208400208400a18c0020840
  | .q22 => 0x20840000000020840000000020840000000
  | .q23 => 0x0
  | .q24 => 0x20840000000020840000000020840000000
  | .q25 => 0x20840000000020840000000020840000000
  | .q26 => 0x20840000000020840000000020840000000
  | .q27 => 0x20840000000020840000000020840000000
  | .q28 => 0x0
  | .q29 => 0x20840000000020840000000020840000000
  | .q30 => 0x20840000000020840000000020840000000
  | .q31 => 0x0
  | .q32 => 0x20840000000020840000000020840000000
  | .q33 => 0x208400208400208400208400a18c0020840
  | .q34 => 0x20840000000020840000000020840000000
  | .q35 => 0x20840000000020840000000020840000000
  | .q36 => 0x20840000000020840000000020840000000
  | .q37 => 0x20840000000020840000000020840000000
  | .q38 => 0x20840000000020840000000020840000000
  | .q39 => 0x20840000000020840000000020840000000
  | .q40 => 0x0
  | .q41 => 0x20840000000020840000000020840000000
  | .q42 => 0x20840000000020840000000020840000000
  | .q43 => 0x20840000000020840000000020840000000
  | .q44 => 0x20840000000020840000000020840000000
  | .q45 => 0x20840000000020840000000020840000000
  | .q46 => 0x20840000000020840000000020840000000
  | .q47 => 0x0

def incKs : KMod → KMod
  | .k0 => .k1
  | .k1 => .k2
  | .k2 => .k3
  | .k3 => .k4
  | .k4 => .k5
  | .k5 => .k4

def add3Ks : KMod → KMod
  | .k0 => .k3
  | .k1 => .k4
  | .k2 => .k5
  | .k3 => .k4
  | .k4 => .k5
  | .k5 => .k4

def ksMode : ℕ → KMod
  | 0 => .k0
  | k + 1 => incKs (ksMode k)

def incK6 : K6 → K6
  | .c0 => .c1
  | .c1 => .c2
  | .c2 => .c3
  | .c3 => .c4
  | .c4 => .c5
  | .c5 => .c6
  | .c6 => .c7
  | .c7 => .c6

def ks6 : ℕ → K6
  | 0 => .c0
  | n + 1 => incK6 (ks6 n)

def stepL0K6 : K6 → QL → QL
  | .c0, p => p
  | .c1, p => stepL0 p
  | .c2, p => stepL0 (stepL0 p)
  | .c3, p => stepL0 (stepL0 (stepL0 p))
  | .c4, p => stepL0 (stepL0 (stepL0 (stepL0 p)))
  | .c5, p => stepL0 (stepL0 (stepL0 (stepL0 (stepL0 p))))
  | .c6, p => stepL0 (stepL0 (stepL0 (stepL0 (stepL0 (stepL0 p)))))
  | .c7, p => stepL0 (stepL0 (stepL0 (stepL0 (stepL0 (stepL0 (stepL0 p))))))

def stepR0K6 : K6 → QR → QR
  | .c0, q => q
  | .c1, q => stepR0 q
  | .c2, q => stepR0 (stepR0 q)
  | .c3, q => stepR0 (stepR0 (stepR0 q))
  | .c4, q => stepR0 (stepR0 (stepR0 (stepR0 q)))
  | .c5, q => stepR0 (stepR0 (stepR0 (stepR0 (stepR0 q))))
  | .c6, q => stepR0 (stepR0 (stepR0 (stepR0 (stepR0 (stepR0 q)))))
  | .c7, q => stepR0 (stepR0 (stepR0 (stepR0 (stepR0 (stepR0 (stepR0 q))))))

def validHub : SegMode → KMod → QL → QR → Bool
  | .mAR, _, p, q => Nat.testBit (maskHubAR q) (qlBit p)
  | .mCD, ks, p, q => Nat.testBit (maskHubCD q) (ksQlBit ks p)
  | .mEL, ks, p, q => Nat.testBit (maskHubEL q) (ksQlBit ks p)

def validR1Pop2 (ks : KMod) (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskR1Pop2 q) (ksQlBit ks p)

def validLtCD0 (ks : KMod) (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskLtCD0 q) (ksQlBit ks p)

def validLtAR (ks : KMod) (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskLtAR q) (ksQlBit ks p)

def validPushZeroRAR (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskPushZeroRAR q) (qlBit p)

def validCD00 (ks : KMod) (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskCD00 q) (ksQlBit ks p)

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Closed coupled two-DFA validity invariant on `SegState`. -/
def ValidSeg (s : SegState) : Prop :=
  (s.1 = .mAR → s.2.1 = 0) ∧
    validHub s.1 (ksMode s.2.1) (evalL s.2.2.1) (evalR s.2.2.2) = true

/-- Left half-tape `LTok` block stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.1.map lWord)]

/-- Two-region right half-tape: leading `[1]^k` sweep run `.reg` plus `RTok` stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.2.map rWord)]

theorem one_pow_encRT :
    ∀ (k : ℕ) (Rs : List RTok), (([1] : List (Fin 2)) ^ k) +> encRT Rs = encRT (oneRunsR k Rs)
  | 0, Rs => by simp [oneRunsR]
  | k + 1, Rs => by
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc, one_pow_encRT k Rs]
    rfl

theorem evalSegmentedHalf_lWord :
    ∀ Ls : List LTok, evalSegmentedHalf [.finWord (Ls.map lWord)] = encLT Ls
  | [] => by simp [encLT, evalSegmentedHalf, evalSegRegion]
  | z :: rest => by
    have ih := evalSegmentedHalf_lWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih]
    cases z <;> rfl

theorem evalSegmentedHalf_rWord :
    ∀ Rs : List RTok, evalSegmentedHalf [.finWord (Rs.map rWord)] = encRT Rs
  | [] => by simp [encRT, evalSegmentedHalf, evalSegRegion]
  | r :: rest => by
    have ih := evalSegmentedHalf_rWord rest
    simp only [List.map_cons, evalSegmentedHalf, evalSegRegion,
      BusyBeaver.listblank_append_right_assoc] at ih ⊢
    rw [ih]
    cases r <;> rfl

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encLT s.2.2.1 := by
  rcases s with ⟨_, _, Ls, _⟩
  exact evalSegmentedHalf_lWord Ls

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encRT (oneRunsR s.2.1 s.2.2.2) := by
  rcases s with ⟨_, k, _, Rs⟩
  have h1 := evalSegmentedHalf_rWord Rs
  simp only [segsR, evalSegmentedHalf, evalSegRegion]
  simp only [evalSegmentedHalf] at h1
  rw [h1, one_pow_encRT]

theorem noFactor_1111_encLT :
    ∀ Ls : List LTok, WordRunStack.NoFactor [1, 1, 1, 1] (encLT Ls)
  | [] => WordRunStack.noFactor_default [1, 1, 1, 1] 0 (by decide) (by decide)
  | .l0 :: rest =>
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 0 _ (noFactor_1111_encLT rest) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | .l1 :: rest =>
    have h0 : WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 0 _ (noFactor_1111_encLT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h0 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .l2 :: rest =>
    have h0 : WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 0 _ (noFactor_1111_encLT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h10 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (0 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h0 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h10 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .l3 :: rest =>
    have h0 : WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 0 _ (noFactor_1111_encLT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h10 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (0 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h0 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h110 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h10 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h110 3 (by decide)
      (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
          WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
        decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1, 1, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_1111_encLT s.2.2.1)

theorem noFactor_00001_encRT :
    ∀ Rs : List RTok, WordRunStack.NoFactor [0, 0, 0, 0, 1] (encRT Rs)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  | .r0 :: rest =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encRT rest) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | .r1 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encRT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .r2 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encRT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h01 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h01 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .r3 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encRT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h01 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h001 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h01 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h001 3 (by decide)
      (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
          WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
        decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_00001_encRT (oneRunsR s.2.1 s.2.2.2))

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := encLT s.2.2.1
  let Rb := encRT (oneRunsR s.2.1 s.2.2.2)
  match s.1 with
  | .mAR => ((0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} Rb
  | .mCD => Lb {{(1 : Fin 6)}}> Rb
  | .mEL => Lb {{(3 : Fin 6)}}> Rb

theorem valid_seg_modes (m : SegMode) :
    ∃ (q : Fin 6) (vL vR : HalfTapeView (Fin 2)),
      viewPrefixLen vL ≤ 8 ∧ viewPrefixLen vR ≤ 8 ∧
      ∀ s : SegState, ValidSeg s → modeOf s = m →
        (evalCfg s = ⟨some q, ⟨(0 : Fin 2),
          applyView vL (evalSegmentedHalf (segsL s)),
          applyView vR (evalSegmentedHalf (segsR s))⟩⟩) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) <{{q}}
          (applyView vR (evalSegmentedHalf (segsR s)))) ∨
        (evalCfg s = (applyView vL (evalSegmentedHalf (segsL s))) {{q}}>
          (applyView vR (evalSegmentedHalf (segsR s)))) := by
  cases m with
  | mAR =>
    refine ⟨5, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView, ListBlank.append]))
  | mCD =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))
  | mEL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView]))

/-- Initial segmented state reached in 1 step from the blank tape (`A0 -> 1RB`). -/
def s₀ : SegState := (.mCD, 0, [.l1], [])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨(fun h => nomatch h), by decide⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, oneRunsR, encLT, encRT]
  simp only [zero_cons_default]
  execute

-- Finite domain enumerators & decidable universal checkers

def allQL : List QL := [.p0, .p1, .p2, .p3, .p4, .p5, .p6, .p7, .p8, .p9, .p10, .p11, .p12, .p13, .p14, .p15, .p16, .p17, .p18, .p19, .p20, .p21, .p22, .p23]

def allQR : List QR := [.q0, .q1, .q2, .q3, .q4, .q5, .q6, .q7, .q8, .q9, .q10, .q11, .q12, .q13, .q14, .q15, .q16, .q17, .q18, .q19, .q20, .q21, .q22, .q23, .q24, .q25, .q26, .q27, .q28, .q29, .q30, .q31, .q32, .q33, .q34, .q35, .q36, .q37, .q38, .q39, .q40, .q41, .q42, .q43, .q44, .q45, .q46, .q47]

def allKMod : List KMod := [.k0, .k1, .k2, .k3, .k4, .k5]

def validKsPairs : List (KMod × K6) :=
  [(.k0, .c0), (.k1, .c1), (.k2, .c2), (.k3, .c3),
   (.k4, .c4), (.k4, .c6), (.k5, .c5), (.k5, .c7)]

theorem mem_allQL (p : QL) : p ∈ allQL := by
  cases p <;> decide

theorem mem_allQR (q : QR) : q ∈ allQR := by
  cases q <;> decide

theorem mem_allKMod (k : KMod) : k ∈ allKMod := by
  cases k <;> decide

theorem mem_validKsPairs_of_nat (n : ℕ) : (ksMode n, ks6 n) ∈ validKsPairs := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [ksMode, ks6]
    revert ih
    generalize ksMode n = km
    generalize ks6 n = kc
    cases km <;> cases kc <;> decide

theorem of_all_ql {f : QL → Bool} (h : allQL.all f = true) (p : QL) : f p = true :=
  List.all_eq_true.mp h p (mem_allQL p)

theorem of_all_qr {f : QR → Bool} (h : allQR.all f = true) (q : QR) : f q = true :=
  List.all_eq_true.mp h q (mem_allQR q)

theorem of_all_ql_qr {f : QL → QR → Bool}
    (h : allQL.all (fun p => allQR.all (f p)) = true) (p : QL) (q : QR) : f p q = true :=
  of_all_qr (of_all_ql h p) q

theorem of_all_kmod_ql_qr {f : KMod → QL → QR → Bool}
    (h : allKMod.all (fun k => allQL.all (fun p => allQR.all (f k p))) = true)
    (k : KMod) (p : QL) (q : QR) : f k p q = true :=
  of_all_ql_qr (List.all_eq_true.mp h k (mem_allKMod k)) p q

theorem of_validKsPairs_ql_qr {f : (KMod × K6) → QL → QR → Bool}
    (h : validKsPairs.all (fun pkc => allQL.all (fun p => allQR.all (fun q => f pkc p q))) = true)
    (n : ℕ) (p : QL) (q : QR) : f (ksMode n, ks6 n) p q = true :=
  of_all_ql_qr (List.all_eq_true.mp h (ksMode n, ks6 n) (mem_validKsPairs_of_nat n)) p q

theorem stepL0_stab_check :
    allQL.all (fun p => stepL0 (stepL0K6 .c7 p) == stepL0K6 .c6 p) = true := by
  decide +kernel

theorem stepR0_stab_check :
    allQR.all (fun q => stepR0 (stepR0K6 .c7 q) == stepR0K6 .c6 q) = true := by
  decide +kernel

theorem stepL0K6_inc (c : K6) (p : QL) :
    stepL0 (stepL0K6 c p) = stepL0K6 (incK6 c) p := by
  cases c with
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 => rfl
  | c7 => exact eq_of_beq (of_all_ql stepL0_stab_check p)

theorem stepR0K6_inc (c : K6) (q : QR) :
    stepR0 (stepR0K6 c q) = stepR0K6 (incK6 c) q := by
  cases c with
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 => rfl
  | c7 => exact eq_of_beq (of_all_qr stepR0_stab_check q)

theorem evalL_zeroRunsL (n : ℕ) (Ls : List LTok) :
    evalL (zeroRunsL n Ls) = stepL0K6 (ks6 n) (evalL Ls) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zeroRunsL, evalL, stepL, ks6, ih]
    exact stepL0K6_inc (ks6 n) (evalL Ls)

theorem evalR_oneRunsR (n : ℕ) (Rs : List RTok) :
    evalR (oneRunsR n Rs) = stepR0K6 (ks6 n) (evalR Rs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [oneRunsR, evalR, stepR, ks6, ih]
    exact stepR0K6_inc (ks6 n) (evalR Rs)

theorem ksMode_add3 (k : ℕ) : ksMode (k + 3) = add3Ks (ksMode k) := by
  change incKs (incKs (incKs (ksMode k))) = add3Ks (ksMode k)
  generalize ksMode k = km
  cases km <;> rfl

theorem zeroRunsL_succ_right (k : ℕ) (Ls : List LTok) :
    zeroRunsL k (.l0 :: Ls) = zeroRunsL (k + 1) Ls := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [zeroRunsL, ih]

theorem oneRunsR_succ_right (k : ℕ) (Rs : List RTok) :
    oneRunsR k (.r0 :: Rs) = oneRunsR (k + 1) Rs := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [oneRunsR, ih]

/-- Prepends a `0` bit onto a right token stack. -/
def pushZeroR : List RTok → List RTok
  | [] => []
  | .r0 :: rest => .r1 :: rest
  | .r1 :: rest => .r2 :: rest
  | .r2 :: rest => .r3 :: rest
  | .r3 :: rest => .r3 :: rest

def canPushZeroR : List RTok → Bool
  | .r3 :: _ => false
  | _ => true

theorem zero_cons_encRT (Rs : List RTok) (h : canPushZeroR Rs = true) :
    (0 : Fin 2) >> encRT Rs = encRT (pushZeroR Rs) := by
  rcases Rs with _ | ⟨_ | _ | _ | _, rest⟩
  · simp [encRT, pushZeroR]
  · rfl
  · rfl
  · rfl
  · simp [canPushZeroR] at h

/-- Prepends a `1` bit onto a left token stack. -/
def pushOneL : List LTok → List LTok
  | [] => [.l1]
  | .l0 :: rest => .l1 :: rest
  | .l1 :: rest => .l2 :: rest
  | .l2 :: rest => .l3 :: rest
  | .l3 :: rest => .l3 :: rest

def canPushOneL : List LTok → Bool
  | .l3 :: _ => false
  | _ => true

theorem one_cons_encLT (Ls : List LTok) (h : canPushOneL Ls = true) :
    (1 : Fin 2) >> encLT Ls = encLT (pushOneL Ls) := by
  rcases Ls with _ | ⟨_ | _ | _ | _, rest⟩
  · simp [encLT, pushOneL]
  · rfl
  · rfl
  · rfl
  · simp [canPushOneL] at h

/-- Encodes `(1 : Fin 2) >> encLT (zeroRunsL kt Ls)` as an `LTok` list. -/
def ltailKs : ℕ → List LTok → List LTok
  | 0, Ls => pushOneL Ls
  | k' + 1, Ls => .l1 :: zeroRunsL k' Ls

theorem one_cons_zeroRunsL (kt : ℕ) (Ls : List LTok) (h : kt = 0 → canPushOneL Ls = true) :
    (1 : Fin 2) >> encLT (zeroRunsL kt Ls) = encLT (ltailKs kt Ls) := by
  rcases kt with _ | k'
  · exact one_cons_encLT Ls (h rfl)
  · rfl

-- Decidable DFA transition closure checks

theorem dfa_ar_checks :
    allQR.all (fun q =>
      (!validHub .mAR .k0 .p0 q || validHub .mCD .k1 (stepL1 .p0) q) &&
      (!validHub .mAR .k0 (stepL0 .p0) q || validHub .mCD .k1 (stepL1 .p0) q) &&
      allQL.all (fun p =>
        (!validHub .mAR .k0 (stepL0 (stepL0 p)) q || validHub .mCD .k1 (stepL1 p) q) &&
        (!validHub .mAR .k0 (stepL0 (stepL1 p)) q || validHub .mCD .k1 (stepL2 p) q) &&
        (!validHub .mAR .k0 (stepL0 (stepL2 p)) q || validHub .mCD .k1 (stepL3 p) q) &&
        !validHub .mAR .k0 (stepL0 (stepL3 p)) q &&
        (!validHub .mAR .k0 (stepL1 p) q || validHub .mAR .k0 p (stepR1 q)) &&
        (!validHub .mAR .k0 (stepL2 p) q || validHub .mAR .k0 p (stepR2 q)) &&
        (!validHub .mAR .k0 (stepL3 p) q || validHub .mAR .k0 p (stepR3 q)))) = true := by
  decide +kernel

theorem dfa_r0_r1_checks :
    allKMod.all (fun ks => allQL.all (fun p => allQR.all (fun q =>
      (!validHub .mCD ks p (stepR0 q) || validHub .mCD (incKs ks) p q) &&
      (!validHub .mEL ks p (stepR0 q) || validHub .mEL (incKs ks) p q) &&
      (!validHub .mCD ks p (stepR1 q) || validR1Pop2 ks p q) &&
      (!validHub .mEL ks p (stepR1 q) || validR1Pop2 ks p q)))) = true := by
  decide +kernel

theorem dfa_r1pop2_checks :
    allKMod.all (fun ks => allQL.all (fun p => allQR.all (fun q =>
      (!validR1Pop2 ks p .q0 || validLtCD0 ks p .q0) &&
      (!validR1Pop2 ks p (stepR0 q) || validLtAR ks p q) &&
      (!validR1Pop2 ks p (stepR1 q) || validLtCD0 ks p (stepR0 q)) &&
      (!validR1Pop2 ks p (stepR2 q) || validLtCD0 ks p (stepR1 q)) &&
      (!validR1Pop2 ks p (stepR3 q) || validLtCD0 ks p (stepR2 q))))) = true := by
  decide +kernel

theorem dfa_cd_to_cd00_checks :
    allKMod.all (fun ks => allQL.all (fun p => allQR.all (fun q =>
      (!validHub .mCD ks p .q0 || validCD00 ks p .q0) &&
      (!validHub .mCD ks p (stepR2 q) || validCD00 ks p (stepR0 q)) &&
      (!validHub .mCD ks p (stepR3 q) || validCD00 ks p (stepR1 q))))) = true := by
  decide +kernel

theorem dfa_cd00_checks :
    allKMod.all (fun ks => allQL.all (fun p => allQR.all (fun q =>
      !validCD00 ks .p0 q &&
      !validCD00 ks (stepL0 p) q &&
      (!validCD00 ks (stepL2 p) q || validHub .mEL (add3Ks ks) (stepL0 (stepL0 p)) q) &&
      (!validCD00 ks (stepL3 p) q || validHub .mEL (add3Ks ks) (stepL0 (stepL1 p)) q)))) = true := by
  decide +kernel

theorem dfa_ltail_zero_cd_checks :
    allQR.all (fun q =>
      (!validLtCD0 .k0 .p0 q || validHub .mCD .k0 (stepL1 (stepL1 .p0)) q) &&
      allQL.all (fun p =>
        (!validLtCD0 .k0 (stepL0 p) q || validHub .mCD .k0 (stepL1 (stepL1 p)) q) &&
        (!validLtCD0 .k0 (stepL1 p) q || validHub .mCD .k0 (stepL1 (stepL2 p)) q) &&
        (!validLtCD0 .k0 (stepL2 p) q || validHub .mCD .k0 (stepL1 (stepL3 p)) q) &&
        !validLtCD0 .k0 (stepL3 p) q)) = true := by
  decide +kernel

theorem dfa_ltail_zero_ar_checks :
    allQR.all (fun q =>
      (!validLtAR .k0 .p0 q || validPushZeroRAR (stepL1 .p0) q) &&
      allQL.all (fun p =>
        (!validLtAR .k0 (stepL0 p) q || validPushZeroRAR (stepL1 p) q) &&
        (!validLtAR .k0 (stepL1 p) q || validPushZeroRAR (stepL2 p) q) &&
        (!validLtAR .k0 (stepL2 p) q || validPushZeroRAR (stepL3 p) q) &&
        !validLtAR .k0 (stepL3 p) q)) = true := by
  decide +kernel

theorem dfa_pushZeroR_checks :
    allQL.all (fun p => allQR.all (fun q =>
      (!validPushZeroRAR p .q0 || validHub .mAR .k0 p .q0) &&
      (!validPushZeroRAR p (stepR0 q) || validHub .mAR .k0 p (stepR1 q)) &&
      (!validPushZeroRAR p (stepR1 q) || validHub .mAR .k0 p (stepR2 q)) &&
      (!validPushZeroRAR p (stepR2 q) || validHub .mAR .k0 p (stepR3 q)) &&
      !validPushZeroRAR p (stepR3 q))) = true := by
  decide +kernel

theorem dfa_ltail_succ_checks :
    validKsPairs.all (fun pkc => allQL.all (fun p => allQR.all (fun q =>
      (!validLtCD0 (incKs pkc.1) p q || validHub .mCD .k0 (stepL1 (stepL1 (stepL0K6 pkc.2 p))) q) &&
      (!validLtAR (incKs pkc.1) p q || validPushZeroRAR (stepL1 (stepL0K6 pkc.2 p)) q)))) = true := by
  decide +kernel

theorem dfa_cd00_l1_checks :
    validKsPairs.all (fun pkc => allQL.all (fun p => allQR.all (fun q =>
      (!validCD00 pkc.1 (stepL1 .p0) q || validHub .mAR .k0 (stepL1 .p0) (stepR1 (stepR0K6 pkc.2 q))) &&
      (!validCD00 pkc.1 (stepL1 (stepL0 p)) q || validHub .mAR .k0 (stepL1 p) (stepR1 (stepR0K6 pkc.2 q))) &&
      (!validCD00 pkc.1 (stepL1 (stepL1 p)) q || validHub .mAR .k0 (stepL2 p) (stepR1 (stepR0K6 pkc.2 q))) &&
      (!validCD00 pkc.1 (stepL1 (stepL2 p)) q || validHub .mAR .k0 (stepL3 p) (stepR1 (stepR0K6 pkc.2 q))) &&
      !validCD00 pkc.1 (stepL1 (stepL3 p)) q))) = true := by
  decide +kernel

theorem imp_of_nand {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  rw [ha] at h
  exact h

-- Atomic multi-step machine rules (independent of `Lb` / `Rb`)

theorem raw_AR_end (Rb : zB) :
    (((0 : Fin 2) >> default) <{{(5 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((1 : Fin 2) >> default) {{(1 : Fin 6)}}> ((1 : Fin 2) >> Rb)) := by
  simp only [zero_cons_default]
  execute

theorem raw_AR_l0 (Lb Rb : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) {{(1 : Fin 6)}}> ((1 : Fin 2) >> Rb)) := by
  execute

theorem raw_AR_l1 (Lb Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_AR_l2 (Lb Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_AR_l3 (Lb Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_B_1 (Lb Rb : zB) :
    (Lb {{(1 : Fin 6)}}> ((1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) {{(1 : Fin 6)}}> Rb) := by
  execute

theorem raw_D_1 (Lb Rb : zB) :
    (Lb {{(3 : Fin 6)}}> ((1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) {{(3 : Fin 6)}}> Rb) := by
  execute

theorem raw_C_0 (Lb Rb : zB) :
    (((0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((1 : Fin 2) >> Rb)) := by
  execute

theorem raw_CD_r1_to_A (Lb Rb : zB) :
    (Lb {{(1 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_EL_r1_to_A (Lb Rb : zB) :
    (Lb {{(3 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> Rb) := by
  execute

theorem raw_A_1 (Lb Rb : zB) :
    (((0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} ((0 : Fin 2) >> Rb)) := by
  execute

theorem raw_A_0 (Lb Rb : zB) :
    (((0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(1 : Fin 6)}}> Rb) := by
  execute

theorem raw_CD_00_start (Lb Rb : zB) :
    (Lb {{(1 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} ((1 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_l1 (Lb Rb : zB) :
    (((1 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} ((1 : Fin 2) >> (1 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(5 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_l2 (Lb Rb : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> Lb) {{(3 : Fin 6)}}> ((1 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_l3 (Lb Rb : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Lb) {{(3 : Fin 6)}}> ((1 : Fin 2) >> Rb)) := by
  execute

theorem raw_EL_00_halt (Lb Rb : zB) :
    (Lb {{(3 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) {{(4 : Fin 6)}}> ((0 : Fin 2) >> Rb)) := by
  execute

-- Inductive unary block sweeps

theorem reach_B_ones (k : ℕ) (Ls : List LTok) (Rs : List RTok) :
    ((encLT Ls) {{(1 : Fin 6)}}> encRT (oneRunsR k Rs)) [target_tm]⊢*
      ((encLT (zeroRunsL k Ls)) {{(1 : Fin 6)}}> encRT Rs) := by
  induction k generalizing Ls with
  | zero => exact stepStar_refl target_tm _
  | succ k ih =>
    refine stepStar_trans (stepPlus_stepStar (raw_B_1 (encLT Ls) (encRT (oneRunsR k Rs)))) ?_
    have h := ih (.l0 :: Ls)
    rwa [zeroRunsL_succ_right] at h

theorem reach_D_ones (k : ℕ) (Ls : List LTok) (Rs : List RTok) :
    ((encLT Ls) {{(3 : Fin 6)}}> encRT (oneRunsR k Rs)) [target_tm]⊢*
      ((encLT (zeroRunsL k Ls)) {{(3 : Fin 6)}}> encRT Rs) := by
  induction k generalizing Ls with
  | zero => exact stepStar_refl target_tm _
  | succ k ih =>
    refine stepStar_trans (stepPlus_stepStar (raw_D_1 (encLT Ls) (encRT (oneRunsR k Rs)))) ?_
    have h := ih (.l0 :: Ls)
    rwa [zeroRunsL_succ_right] at h

theorem reach_C_zeros (k : ℕ) (Ls : List LTok) (Rs : List RTok) :
    ((encLT (zeroRunsL k Ls)) <{{(2 : Fin 6)}} encRT Rs) [target_tm]⊢*
      ((encLT Ls) <{{(2 : Fin 6)}} encRT (oneRunsR k Rs)) := by
  induction k generalizing Rs with
  | zero => exact stepStar_refl target_tm _
  | succ k ih =>
    refine stepStar_trans (stepPlus_stepStar (raw_C_0 (encLT (zeroRunsL k Ls)) (encRT Rs))) ?_
    have h := ih (.r0 :: Rs)
    rwa [oneRunsR_succ_right] at h

-- Mode `.mAR` full-list inductive sweep

/-- Inductive leftward `AR`-sweep over `Ls : List LTok`. -/
def stepARLoop (Rs : List RTok) : List LTok → SegState
  | [] => (.mCD, 1, [.l1], Rs)
  | .l0 :: Lt => (.mCD, 1, pushOneL Lt, Rs)
  | .l1 :: Lt => stepARLoop (.r1 :: Rs) Lt
  | .l2 :: Lt => stepARLoop (.r2 :: Rs) Lt
  | .l3 :: Lt => stepARLoop (.r3 :: Rs) Lt

theorem ar_l0_pushOneL (Lt : List LTok) (q : QR)
    (hv : validHub .mAR .k0 (evalL (.l0 :: Lt)) q = true) :
    canPushOneL Lt = true ∧ validHub .mCD .k1 (evalL (pushOneL Lt)) q = true := by
  have hq := of_all_qr dfa_ar_checks q
  simp only [Bool.and_eq_true] at hq
  rcases hq with ⟨⟨_, h0⟩, hql⟩
  rcases Lt with _ | ⟨_ | _ | _ | _, L2⟩
  · exact ⟨rfl, imp_of_nand h0 hv⟩
  · have hp := of_all_ql hql (evalL L2)
    simp only [Bool.and_eq_true] at hp
    exact ⟨rfl, imp_of_nand hp.1.1.1.1.1.1 hv⟩
  · have hp := of_all_ql hql (evalL L2)
    simp only [Bool.and_eq_true] at hp
    exact ⟨rfl, imp_of_nand hp.1.1.1.1.1.2 hv⟩
  · have hp := of_all_ql hql (evalL L2)
    simp only [Bool.and_eq_true] at hp
    exact ⟨rfl, imp_of_nand hp.1.1.1.1.2 hv⟩
  · exfalso
    have hp := of_all_ql hql (evalL L2)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp only [evalL, stepL] at hv
    rw [hp.1.1.1.2] at hv
    cases hv

theorem reach_AR_sweep (Ls : List LTok) (Rs : List RTok)
    (hv : validHub .mAR .k0 (evalL Ls) (evalR Rs) = true) :
    ValidSeg (stepARLoop Rs Ls) ∧
      ((evalCfg (.mAR, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepARLoop Rs Ls)) := by
  induction Ls generalizing Rs with
  | nil =>
    have hq := of_all_qr dfa_ar_checks (evalR Rs)
    simp only [Bool.and_eq_true] at hq
    refine ⟨⟨(fun h => nomatch h), imp_of_nand hq.1.1 hv⟩, ?_⟩
    dsimp only [stepARLoop, evalCfg, oneRunsR, encLT, encRT]
    simpa only [zero_cons_default] using raw_AR_end (encRT Rs)
  | cons z Lt ih =>
    cases z with
    | l0 =>
      rcases ar_l0_pushOneL Lt (evalR Rs) hv with ⟨hcan, hv'⟩
      refine ⟨⟨(fun h => nomatch h), hv'⟩, ?_⟩
      dsimp only [stepARLoop, evalCfg, oneRunsR, encLT, encRT]
      rw [← one_cons_encLT Lt hcan]
      exact raw_AR_l0 (encLT Lt) (encRT Rs)
    | l1 =>
      have hq := of_all_qr dfa_ar_checks (evalR Rs)
      simp only [Bool.and_eq_true] at hq
      have hp := of_all_ql hq.2 (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      have hv1 : validHub .mAR .k0 (evalL Lt) (evalR (.r1 :: Rs)) = true :=
        imp_of_nand hp.1.1.2 hv
      rcases ih (.r1 :: Rs) hv1 with ⟨hvs, hstep⟩
      refine ⟨hvs, stepPlus_trans ?_ hstep⟩
      dsimp only [evalCfg, oneRunsR, encLT, encRT]
      exact raw_AR_l1 (encLT Lt) (encRT Rs)
    | l2 =>
      have hq := of_all_qr dfa_ar_checks (evalR Rs)
      simp only [Bool.and_eq_true] at hq
      have hp := of_all_ql hq.2 (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      have hv2 : validHub .mAR .k0 (evalL Lt) (evalR (.r2 :: Rs)) = true :=
        imp_of_nand hp.1.2 hv
      rcases ih (.r2 :: Rs) hv2 with ⟨hvs, hstep⟩
      refine ⟨hvs, stepPlus_trans ?_ hstep⟩
      dsimp only [evalCfg, oneRunsR, encLT, encRT]
      exact raw_AR_l2 (encLT Lt) (encRT Rs)
    | l3 =>
      have hq := of_all_qr dfa_ar_checks (evalR Rs)
      simp only [Bool.and_eq_true] at hq
      have hp := of_all_ql hq.2 (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      have hv3 : validHub .mAR .k0 (evalL Lt) (evalR (.r3 :: Rs)) = true :=
        imp_of_nand hp.2 hv
      rcases ih (.r3 :: Rs) hv3 with ⟨hvs, hstep⟩
      refine ⟨hvs, stepPlus_trans ?_ hstep⟩
      dsimp only [evalCfg, oneRunsR, encLT, encRT]
      exact raw_AR_l3 (encLT Lt) (encRT Rs)

theorem step_AR_sound (k : ℕ) (Ls : List LTok) (Rs : List RTok)
    (hv : ValidSeg (.mAR, k, Ls, Rs)) :
    ValidSeg (stepARLoop Rs Ls) ∧
      ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepARLoop Rs Ls)) := by
  rcases hv with ⟨hk0, hhub⟩
  have hk := hk0 rfl
  subst hk
  exact reach_AR_sweep Ls Rs hhub

-- Shared turnaround helpers for `.mCD` and `.mEL`

/-- Absorbs leading `r0 = [1]` tokens from `Rs` into the sweep register `k`. -/
def splitR0 (k : ℕ) : List RTok → ℕ × List RTok
  | .r0 :: rest => splitR0 (k + 1) rest
  | Rs => (k, Rs)

theorem not_r0_splitR0 (k : ℕ) (Rs : List RTok) :
    ∀ rest, (splitR0 k Rs).2 ≠ .r0 :: rest := by
  induction Rs generalizing k with
  | nil => intro _ h; cases h
  | cons r rest ih =>
    cases r with
    | r0 => exact ih (k + 1)
    | r1 | r2 | r3 => intro _ h; cases h

theorem oneRunsR_splitR0 (k : ℕ) (Rs : List RTok) :
    oneRunsR (splitR0 k Rs).1 (splitR0 k Rs).2 = oneRunsR k Rs := by
  induction Rs generalizing k with
  | nil => rfl
  | cons r rest ih =>
    cases r with
    | r0 =>
      simp only [splitR0, ih (k + 1)]
      exact (oneRunsR_succ_right k rest).symm
    | r1 | r2 | r3 => rfl

theorem splitR0_cd_ok (k : ℕ) (p : QL) (Rs : List RTok)
    (hv : validHub .mCD (ksMode k) p (evalR Rs) = true) :
    validHub .mCD (ksMode (splitR0 k Rs).1) p (evalR (splitR0 k Rs).2) = true := by
  induction Rs generalizing k with
  | nil => exact hv
  | cons r rest ih =>
    cases r with
    | r0 =>
      have hc := of_all_kmod_ql_qr dfa_r0_r1_checks (ksMode k) p (evalR rest)
      simp only [Bool.and_eq_true] at hc
      exact ih (k + 1) (imp_of_nand hc.1.1.1 hv)
    | r1 | r2 | r3 => exact hv

theorem splitR0_el_ok (k : ℕ) (p : QL) (Rs : List RTok)
    (hv : validHub .mEL (ksMode k) p (evalR Rs) = true) :
    validHub .mEL (ksMode (splitR0 k Rs).1) p (evalR (splitR0 k Rs).2) = true := by
  induction Rs generalizing k with
  | nil => exact hv
  | cons r rest ih =>
    cases r with
    | r0 =>
      have hc := of_all_kmod_ql_qr dfa_r0_r1_checks (ksMode k) p (evalR rest)
      simp only [Bool.and_eq_true] at hc
      exact ih (k + 1) (imp_of_nand hc.1.1.2 hv)
    | r1 | r2 | r3 => exact hv

theorem lt_cd0_sound (kt : ℕ) (Ls : List LTok) (q : QR)
    (hv : validLtCD0 (ksMode kt) (evalL Ls) q = true) :
    (kt = 0 → canPushOneL Ls = true) ∧
      validHub .mCD .k0 (evalL (.l1 :: ltailKs kt Ls)) q = true := by
  rcases kt with _ | k'
  · have hq := of_all_qr dfa_ltail_zero_cd_checks q
    simp only [Bool.and_eq_true] at hq
    rcases hq with ⟨h0_cd, hql⟩
    rcases Ls with _ | ⟨_ | _ | _ | _, Lt⟩
    · exact ⟨fun _ => rfl, imp_of_nand h0_cd hv⟩
    · have hp := of_all_ql hql (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun _ => rfl, imp_of_nand hp.1.1.1 hv⟩
    · have hp := of_all_ql hql (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun _ => rfl, imp_of_nand hp.1.1.2 hv⟩
    · have hp := of_all_ql hql (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun _ => rfl, imp_of_nand hp.1.2 hv⟩
    · exfalso
      have hp := of_all_ql hql (evalL Lt)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      simp only [ksMode, evalL, stepL] at hv
      rw [hp.2] at hv
      cases hv
  · refine ⟨(fun h => nomatch h), ?_⟩
    have hc := of_validKsPairs_ql_qr dfa_ltail_succ_checks k' (evalL Ls) q
    simp only [Bool.and_eq_true] at hc
    simp only [ltailKs, evalL, stepL, evalL_zeroRunsL]
    exact imp_of_nand hc.1 hv

theorem lt_ar_sound (kt : ℕ) (Ls : List LTok) (q : QR)
    (hv : validLtAR (ksMode kt) (evalL Ls) q = true) :
    (kt = 0 → canPushOneL Ls = true) ∧
      validPushZeroRAR (evalL (ltailKs kt Ls)) q = true := by
  rcases kt with _ | k'
  · have hq := of_all_qr dfa_ltail_zero_ar_checks q
    simp only [Bool.and_eq_true] at hq
    rcases hq with ⟨h0_ar, hql⟩
    rcases Ls with _ | ⟨_ | _ | _ | _, Lt⟩
    · exact ⟨fun _ => rfl, imp_of_nand h0_ar hv⟩
    · have hp := of_all_ql hql (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun _ => rfl, imp_of_nand hp.1.1.1 hv⟩
    · have hp := of_all_ql hql (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun _ => rfl, imp_of_nand hp.1.1.2 hv⟩
    · have hp := of_all_ql hql (evalL Lt)
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun _ => rfl, imp_of_nand hp.1.2 hv⟩
    · exfalso
      have hp := of_all_ql hql (evalL Lt)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      simp only [ksMode, evalL, stepL] at hv
      rw [hp.2] at hv
      cases hv
  · refine ⟨(fun h => nomatch h), ?_⟩
    have hc := of_validKsPairs_ql_qr dfa_ltail_succ_checks k' (evalL Ls) q
    simp only [Bool.and_eq_true] at hc
    simp only [ltailKs, evalL, stepL, evalL_zeroRunsL]
    exact imp_of_nand hc.2 hv

theorem pushZeroR_ar_sound (pm : QL) (Rt2 : List RTok)
    (hv : validPushZeroRAR pm (evalR Rt2) = true) :
    canPushZeroR Rt2 = true ∧ validHub .mAR .k0 pm (evalR (pushZeroR Rt2)) = true := by
  rcases Rt2 with _ | ⟨_ | _ | _ | _, R3⟩
  · have hq := of_all_ql_qr dfa_pushZeroR_checks pm .q0
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.1.1 hv⟩
  · have hq := of_all_ql_qr dfa_pushZeroR_checks pm (evalR R3)
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.1.2 hv⟩
  · have hq := of_all_ql_qr dfa_pushZeroR_checks pm (evalR R3)
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.2 hv⟩
  · have hq := of_all_ql_qr dfa_pushZeroR_checks pm (evalR R3)
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.2 hv⟩
  · exfalso
    have hq := of_all_ql_qr dfa_pushZeroR_checks pm (evalR R3)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    simp only [evalR, stepR] at hv
    rw [hq.2] at hv
    cases hv

/-- Shared post-`r1` state dispatch from state `A` (`0`) for `.mCD` and `.mEL`. -/
def stepR1After (kt : ℕ) (Ls : List LTok) (Rt : List RTok) : SegState :=
  let lm := ltailKs kt Ls
  match Rt with
  | [] => (.mCD, 0, .l1 :: lm, [])
  | .r0 :: Rt2 => (.mAR, 0, lm, pushZeroR Rt2)
  | .r1 :: Rt2 => (.mCD, 0, .l1 :: lm, .r0 :: Rt2)
  | .r2 :: Rt2 => (.mCD, 0, .l1 :: lm, .r1 :: Rt2)
  | .r3 :: Rt2 => (.mCD, 0, .l1 :: lm, .r2 :: Rt2)

theorem stepR1After_sound (kt : ℕ) (Ls : List LTok) (Rt : List RTok)
    (hv : validR1Pop2 (ksMode kt) (evalL Ls) (evalR Rt) = true) :
    ValidSeg (stepR1After kt Ls Rt) ∧
      ((((0 : Fin 2) >> (1 : Fin 2) >> encLT (zeroRunsL kt Ls)) {{(0 : Fin 6)}}> encRT Rt)
        [target_tm]⊢⁺ evalCfg (stepR1After kt Ls Rt)) := by
  rcases Rt with _ | ⟨r, Rt2⟩
  · have hc := of_all_kmod_ql_qr dfa_r1pop2_checks (ksMode kt) (evalL Ls) .q0
    simp only [Bool.and_eq_true] at hc
    have hlt := imp_of_nand hc.1.1.1.1 hv
    rcases lt_cd0_sound kt Ls .q0 hlt with ⟨hcanL, hhub'⟩
    refine ⟨⟨(fun h => nomatch h), hhub'⟩, ?_⟩
    rw [one_cons_zeroRunsL kt Ls hcanL]
    dsimp only [stepR1After, evalCfg, oneRunsR, encLT, encRT]
    simpa only [zero_cons_default] using raw_A_0 (encLT (ltailKs kt Ls)) default
  · cases r with
    | r0 =>
      have hc := of_all_kmod_ql_qr dfa_r1pop2_checks (ksMode kt) (evalL Ls) (evalR Rt2)
      simp only [Bool.and_eq_true] at hc
      have hlt := imp_of_nand hc.1.1.1.2 hv
      rcases lt_ar_sound kt Ls (evalR Rt2) hlt with ⟨hcanL, hpz⟩
      rcases pushZeroR_ar_sound (evalL (ltailKs kt Ls)) Rt2 hpz with ⟨hcanR, hhub'⟩
      refine ⟨⟨fun _ => rfl, hhub'⟩, ?_⟩
      rw [one_cons_zeroRunsL kt Ls hcanL]
      dsimp only [stepR1After, evalCfg, oneRunsR, encLT, encRT]
      rw [← zero_cons_encRT Rt2 hcanR]
      exact raw_A_1 (encLT (ltailKs kt Ls)) (encRT Rt2)
    | r1 =>
      have hc := of_all_kmod_ql_qr dfa_r1pop2_checks (ksMode kt) (evalL Ls) (evalR Rt2)
      simp only [Bool.and_eq_true] at hc
      have hlt := imp_of_nand hc.1.1.2 hv
      rcases lt_cd0_sound kt Ls (evalR (.r0 :: Rt2)) hlt with ⟨hcanL, hhub'⟩
      refine ⟨⟨(fun h => nomatch h), hhub'⟩, ?_⟩
      rw [one_cons_zeroRunsL kt Ls hcanL]
      dsimp only [stepR1After, evalCfg, oneRunsR, encLT, encRT]
      exact raw_A_0 (encLT (ltailKs kt Ls)) ((1 : Fin 2) >> encRT Rt2)
    | r2 =>
      have hc := of_all_kmod_ql_qr dfa_r1pop2_checks (ksMode kt) (evalL Ls) (evalR Rt2)
      simp only [Bool.and_eq_true] at hc
      have hlt := imp_of_nand hc.1.2 hv
      rcases lt_cd0_sound kt Ls (evalR (.r1 :: Rt2)) hlt with ⟨hcanL, hhub'⟩
      refine ⟨⟨(fun h => nomatch h), hhub'⟩, ?_⟩
      rw [one_cons_zeroRunsL kt Ls hcanL]
      dsimp only [stepR1After, evalCfg, oneRunsR, encLT, encRT]
      exact raw_A_0 (encLT (ltailKs kt Ls)) ((0 : Fin 2) >> (1 : Fin 2) >> encRT Rt2)
    | r3 =>
      have hc := of_all_kmod_ql_qr dfa_r1pop2_checks (ksMode kt) (evalL Ls) (evalR Rt2)
      simp only [Bool.and_eq_true] at hc
      have hlt := imp_of_nand hc.2 hv
      rcases lt_cd0_sound kt Ls (evalR (.r2 :: Rt2)) hlt with ⟨hcanL, hhub'⟩
      refine ⟨⟨(fun h => nomatch h), hhub'⟩, ?_⟩
      rw [one_cons_zeroRunsL kt Ls hcanL]
      dsimp only [stepR1After, evalCfg, oneRunsR, encLT, encRT]
      exact raw_A_0 (encLT (ltailKs kt Ls)) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRT Rt2)

/-- Mode `.mCD` `00`-turnaround dispatch after sweeping `0^(kt+1)` back in state `C` (`2`). -/
def stepCD00 (kt : ℕ) (Ls : List LTok) (R2 : List RTok) : SegState :=
  match Ls with
  | .l1 :: Lt => (.mAR, 0, pushOneL Lt, .r1 :: oneRunsR kt R2)
  | .l2 :: Lt => (.mEL, kt + 3, .l0 :: .l0 :: Lt, R2)
  | .l3 :: Lt => (.mEL, kt + 3, .l0 :: .l1 :: Lt, R2)
  | _ => (.mAR, 0, [], [])

theorem cd00_l1_sound (kt : ℕ) (Lt : List LTok) (R2 : List RTok)
    (hv : validCD00 (ksMode kt) (evalL (.l1 :: Lt)) (evalR R2) = true) :
    canPushOneL Lt = true ∧
      validHub .mAR .k0 (evalL (pushOneL Lt)) (evalR (.r1 :: oneRunsR kt R2)) = true := by
  simp only [evalR, stepR, evalR_oneRunsR]
  rcases Lt with _ | ⟨_ | _ | _ | _, L2⟩
  · have hc := of_validKsPairs_ql_qr dfa_cd00_l1_checks kt .p0 (evalR R2)
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, imp_of_nand hc.1.1.1.1 hv⟩
  · have hc := of_validKsPairs_ql_qr dfa_cd00_l1_checks kt (evalL L2) (evalR R2)
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, imp_of_nand hc.1.1.1.2 hv⟩
  · have hc := of_validKsPairs_ql_qr dfa_cd00_l1_checks kt (evalL L2) (evalR R2)
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, imp_of_nand hc.1.1.2 hv⟩
  · have hc := of_validKsPairs_ql_qr dfa_cd00_l1_checks kt (evalL L2) (evalR R2)
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, imp_of_nand hc.1.2 hv⟩
  · exfalso
    have hc := of_validKsPairs_ql_qr dfa_cd00_l1_checks kt (evalL L2) (evalR R2)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [evalL, stepL] at hv
    rw [hc.2] at hv
    cases hv

theorem stepCD00_sound (kt : ℕ) (Ls : List LTok) (R2 : List RTok)
    (hv : validCD00 (ksMode kt) (evalL Ls) (evalR R2) = true) :
    ValidSeg (stepCD00 kt Ls R2) ∧
      (((encLT (zeroRunsL kt Ls)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> encRT R2))
        [target_tm]⊢⁺ evalCfg (stepCD00 kt Ls R2)) := by
  have hstart :
      ((encLT (zeroRunsL kt Ls)) {{(1 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> encRT R2)) [target_tm]⊢⁺
        ((encLT (zeroRunsL (kt + 1) Ls)) <{{(2 : Fin 6)}} encRT (.r0 :: R2)) :=
    raw_CD_00_start (encLT (zeroRunsL kt Ls)) (encRT R2)
  have hc0 :
      ((encLT (zeroRunsL (kt + 1) Ls)) <{{(2 : Fin 6)}} encRT (.r0 :: R2)) [target_tm]⊢*
        ((encLT Ls) <{{(2 : Fin 6)}} encRT (oneRunsR (kt + 2) R2)) := by
    have h0 := reach_C_zeros (kt + 1) Ls (.r0 :: R2)
    rwa [oneRunsR_succ_right] at h0
  have hmid := stepPlus_stepStar_stepPlus hstart hc0
  rcases Ls with _ | ⟨tok, Lt⟩
  · exfalso
    have hc := of_all_kmod_ql_qr dfa_cd00_checks (ksMode kt) .p0 (evalR R2)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [evalL] at hv
    rw [hc.1.1.1] at hv
    cases hv
  · cases tok with
    | l0 =>
      exfalso
      have hc := of_all_kmod_ql_qr dfa_cd00_checks (ksMode kt) (evalL Lt) (evalR R2)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      simp only [evalL, stepL] at hv
      rw [hc.1.1.2] at hv
      cases hv
    | l1 =>
      rcases cd00_l1_sound kt Lt R2 hv with ⟨hcan, hhub'⟩
      refine ⟨⟨fun _ => rfl, hhub'⟩, stepPlus_trans hmid ?_⟩
      dsimp only [stepCD00, evalCfg, oneRunsR, encLT, encRT]
      rw [← one_cons_encLT Lt hcan]
      exact raw_C_l1 (encLT Lt) (encRT (oneRunsR kt R2))
    | l2 =>
      have hc := of_all_kmod_ql_qr dfa_cd00_checks (ksMode kt) (evalL Lt) (evalR R2)
      simp only [Bool.and_eq_true] at hc
      have hhub' := imp_of_nand hc.1.2 hv
      refine ⟨⟨(fun h => nomatch h), ?_⟩, stepPlus_trans hmid ?_⟩
      · dsimp only [stepCD00, evalL, stepL]
        rw [ksMode_add3]
        exact hhub'
      · dsimp only [stepCD00, evalCfg, oneRunsR, encLT, encRT]
        exact raw_C_l2 (encLT Lt) (encRT (oneRunsR (kt + 2) R2))
    | l3 =>
      have hc := of_all_kmod_ql_qr dfa_cd00_checks (ksMode kt) (evalL Lt) (evalR R2)
      simp only [Bool.and_eq_true] at hc
      have hhub' := imp_of_nand hc.2 hv
      refine ⟨⟨(fun h => nomatch h), ?_⟩, stepPlus_trans hmid ?_⟩
      · dsimp only [stepCD00, evalL, stepL]
        rw [ksMode_add3]
        exact hhub'
      · dsimp only [stepCD00, evalCfg, oneRunsR, encLT, encRT]
        exact raw_C_l3 (encLT Lt) (encRT (oneRunsR (kt + 2) R2))

/-- Macro-step from `.mCD`. -/
def stepCD (k : ℕ) (Ls : List LTok) (Rs : List RTok) : SegState :=
  let sp := splitR0 k Rs
  match sp.2 with
  | .r1 :: Rt => stepR1After sp.1 Ls Rt
  | [] => stepCD00 sp.1 Ls []
  | .r2 :: Rt => stepCD00 sp.1 Ls (.r0 :: Rt)
  | .r3 :: Rt => stepCD00 sp.1 Ls (.r1 :: Rt)
  | .r0 :: _ => (.mAR, 0, [], [])

theorem step_CD_sound (k : ℕ) (Ls : List LTok) (Rs : List RTok)
    (hv : ValidSeg (.mCD, k, Ls, Rs)) :
    ValidSeg (stepCD k Ls Rs) ∧
      ((evalCfg (.mCD, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepCD k Ls Rs)) := by
  have hsp := splitR0_cd_ok k (evalL Ls) Rs hv.2
  have hnr0 := not_r0_splitR0 k Rs
  have hlhs : evalCfg (.mCD, k, Ls, Rs) = ((encLT Ls) {{(1 : Fin 6)}}> encRT (oneRunsR k Rs)) := rfl
  rw [hlhs, ← oneRunsR_splitR0 k Rs]
  dsimp only [stepCD]
  set kt := (splitR0 k Rs).1
  set Rrem := (splitR0 k Rs).2
  have hsw := reach_B_ones kt Ls Rrem
  rcases Rrem with _ | ⟨r, Rt⟩
  · have hc := of_all_kmod_ql_qr dfa_cd_to_cd00_checks (ksMode kt) (evalL Ls) .q0
    simp only [Bool.and_eq_true] at hc
    rcases stepCD00_sound kt Ls [] (imp_of_nand hc.1.1 hsp) with ⟨hvs, hp⟩
    refine ⟨hvs, stepStar_stepPlus_stepPlus hsw ?_⟩
    dsimp only [encRT] at hp ⊢
    simpa only [zero_cons_default] using hp
  · cases r with
    | r0 => exfalso; exact hnr0 Rt rfl
    | r1 =>
      have hc := of_all_kmod_ql_qr dfa_r0_r1_checks (ksMode kt) (evalL Ls) (evalR Rt)
      simp only [Bool.and_eq_true] at hc
      rcases stepR1After_sound kt Ls Rt (imp_of_nand hc.1.2 hsp) with ⟨hvs, hp⟩
      refine ⟨hvs, stepStar_stepPlus_stepPlus hsw (stepPlus_trans ?_ hp)⟩
      dsimp only [encRT]
      exact raw_CD_r1_to_A (encLT (zeroRunsL kt Ls)) (encRT Rt)
    | r2 =>
      have hc := of_all_kmod_ql_qr dfa_cd_to_cd00_checks (ksMode kt) (evalL Ls) (evalR Rt)
      simp only [Bool.and_eq_true] at hc
      rcases stepCD00_sound kt Ls (.r0 :: Rt) (imp_of_nand hc.1.2 hsp) with ⟨hvs, hp⟩
      exact ⟨hvs, stepStar_stepPlus_stepPlus hsw hp⟩
    | r3 =>
      have hc := of_all_kmod_ql_qr dfa_cd_to_cd00_checks (ksMode kt) (evalL Ls) (evalR Rt)
      simp only [Bool.and_eq_true] at hc
      rcases stepCD00_sound kt Ls (.r1 :: Rt) (imp_of_nand hc.2 hsp) with ⟨hvs, hp⟩
      exact ⟨hvs, stepStar_stepPlus_stepPlus hsw hp⟩

/-- Macro-step from `.mEL` (`none` iff `Rrem` starts with `00`, reaching `E0` halt). -/
def stepEL (k : ℕ) (Ls : List LTok) (Rs : List RTok) : Option SegState :=
  let sp := splitR0 k Rs
  match sp.2 with
  | .r1 :: Rt => some (stepR1After sp.1 Ls Rt)
  | _ => none

theorem step_EL_sound (k : ℕ) (Ls : List LTok) (Rs : List RTok) (s' : SegState)
    (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL k Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  have hsp := splitR0_el_ok k (evalL Ls) Rs hv.2
  have hlhs : evalCfg (.mEL, k, Ls, Rs) = ((encLT Ls) {{(3 : Fin 6)}}> encRT (oneRunsR k Rs)) := rfl
  rw [hlhs, ← oneRunsR_splitR0 k Rs]
  dsimp only [stepEL] at h
  set kt := (splitR0 k Rs).1
  set Rrem := (splitR0 k Rs).2
  have hsw := reach_D_ones kt Ls Rrem
  rcases Rrem with _ | ⟨r, Rt⟩
  · simp at h
  · cases r with
    | r0 | r2 | r3 => simp at h
    | r1 =>
      simp only [Option.some.injEq] at h
      subst h
      have hc := of_all_kmod_ql_qr dfa_r0_r1_checks (ksMode kt) (evalL Ls) (evalR Rt)
      simp only [Bool.and_eq_true] at hc
      rcases stepR1After_sound kt Ls Rt (imp_of_nand hc.2 hsp) with ⟨hvs, hp⟩
      refine ⟨hvs, stepStar_stepPlus_stepPlus hsw (stepPlus_trans ?_ hp)⟩
      dsimp only [encRT]
      exact raw_EL_r1_to_A (encLT (zeroRunsL kt Ls)) (encRT Rt)

theorem step_EL_halts (k : ℕ) (Ls : List LTok) (Rs : List RTok)
    (_ : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL k Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have hnr0 := not_r0_splitR0 k Rs
  have hlhs : evalCfg (.mEL, k, Ls, Rs) = ((encLT Ls) {{(3 : Fin 6)}}> encRT (oneRunsR k Rs)) := rfl
  rw [hlhs, ← oneRunsR_splitR0 k Rs]
  dsimp only [stepEL] at h
  set kt := (splitR0 k Rs).1
  set Rrem := (splitR0 k Rs).2
  have hsw := reach_D_ones kt Ls Rrem
  rcases Rrem with _ | ⟨r, Rt⟩
  · refine ⟨((1 : Fin 2) >> encLT (zeroRunsL kt Ls)) {{(4 : Fin 6)}}> ((0 : Fin 2) >> default),
      stepStar_stepPlus_stepPlus hsw ?_, by simp [step, target_tm]⟩
    dsimp only [encRT]
    simpa only [zero_cons_default] using raw_EL_00_halt (encLT (zeroRunsL kt Ls)) default
  · cases r with
    | r0 => exfalso; exact hnr0 Rt rfl
    | r1 => simp at h
    | r2 =>
      refine ⟨((1 : Fin 2) >> encLT (zeroRunsL kt Ls)) {{(4 : Fin 6)}}>
          ((0 : Fin 2) >> (1 : Fin 2) >> encRT Rt),
        stepStar_stepPlus_stepPlus hsw ?_, by simp [step, target_tm]⟩
      dsimp only [encRT]
      exact raw_EL_00_halt (encLT (zeroRunsL kt Ls)) ((1 : Fin 2) >> encRT Rt)
    | r3 =>
      refine ⟨((1 : Fin 2) >> encLT (zeroRunsL kt Ls)) {{(4 : Fin 6)}}>
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encRT Rt),
        stepStar_stepPlus_stepPlus hsw ?_, by simp [step, target_tm]⟩
      dsimp only [encRT]
      exact raw_EL_00_halt (encLT (zeroRunsL kt Ls)) ((0 : Fin 2) >> (1 : Fin 2) >> encRT Rt)

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => some (stepARLoop s.2.2.2 s.2.2.1)
  | .mCD => some (stepCD s.2.1 s.2.2.1 s.2.2.2)
  | .mEL => stepEL s.2.1 s.2.2.1 s.2.2.2

theorem segmented_step_sound (s s' : SegState) (hv : ValidSeg s)
    (h : stepMacro s = some s') :
    ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s') := by
  rcases s with ⟨m, k, Ls, Rs⟩
  cases m with
  | mAR =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_AR_sound k Ls Rs hv
  | mCD =>
    simp only [stepMacro, Option.some.injEq] at h
    subst h
    exact step_CD_sound k Ls Rs hv
  | mEL => exact step_EL_sound k Ls Rs s' hv h

theorem segmented_system_closed (s : SegState) (hv : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases hsm : stepMacro s with
  | some s' =>
    rcases segmented_step_sound s s' hv hsm with ⟨hv', hstep⟩
    exact ⟨evalCfg s', hstep, Or.inl ⟨s', hv', rfl⟩⟩
  | none =>
    rcases s with ⟨m, k, Ls, Rs⟩
    cases m with
    | mAR => simp [stepMacro] at hsm
    | mCD => simp [stepMacro] at hsm
    | mEL =>
      rcases step_EL_halts k Ls Rs hv hsm with ⟨cfg', hp, hn⟩
      exact ⟨cfg', hp, Or.inr hn⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_segmented_reduction_tm : HasSegmentedReduction target_tm :=
  WordRunStack.isSegmentedCryptid_of_google3 SegState
    SegMode
    ValidSeg
    modeOf
    segsL
    segsR
    evalCfg
    ⟨[.mAR, .mCD, .mEL], by decide, by decide,
      fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LF_0RC0RB_1LC1LD_1RE0RD_HHH0RA_1LA0LF
