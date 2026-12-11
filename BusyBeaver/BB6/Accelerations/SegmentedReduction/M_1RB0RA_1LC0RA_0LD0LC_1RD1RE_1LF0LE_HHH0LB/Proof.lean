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
# Busy Beaver Machine `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_HHH0LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 1, Stmt.write 0 Dir.left)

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

/-- Three directed hub modes of `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`. -/
inductive SegMode where
  | mAR
  | mCD
  | mEL
deriving DecidableEq, Repr

/-- Four left-tape zero-run tokens (`[1], [0, 1], [0, 0, 1], [0, 0, 0, 1]`). -/
inductive LTok where
  | l0
  | l1
  | l2
  | l3
deriving DecidableEq, Repr

/-- Four right-tape one-run tokens (`[0], [1, 0], [1, 1, 0], [1, 1, 1, 0]`). -/
inductive RTok where
  | r0
  | r1
  | r2
  | r3
deriving DecidableEq, Repr

/-- Minimized 48-state bottom-up left-tape DFA (`q4` = dead state). -/
inductive QL where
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

/-- Minimized 24-state bottom-up right-tape DFA (`s1` = dead state). -/
inductive QR where
  | s0
  | s1
  | s2
  | s3
  | s4
  | s5
  | s6
  | s7
  | s8
  | s9
  | s10
  | s11
  | s12
  | s13
  | s14
  | s15
  | s16
  | s17
  | s18
  | s19
  | s20
  | s21
  | s22
  | s23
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

/-- Left token codeword (`l0..l3 ↦ 0^z 1` outward from the head). -/
def lWord : LTok → List (Fin 2)
  | .l0 => [1]
  | .l1 => [0, 1]
  | .l2 => [0, 0, 1]
  | .l3 => [0, 0, 0, 1]

/-- Right token codeword (`r0..r3 ↦ 1^c 0` outward from the head). -/
def rWord : RTok → List (Fin 2)
  | .r0 => [0]
  | .r1 => [1, 0]
  | .r2 => [1, 1, 0]
  | .r3 => [1, 1, 1, 0]

/-- Prepends `k` leading `l0 = [1]` tokens onto a left token stack. -/
def oneRunsL : ℕ → List LTok → List LTok
  | 0, Ls => Ls
  | k + 1, Ls => .l0 :: oneRunsL k Ls

/-- Prepends `k` leading `r0 = [0]` tokens onto a right token stack. -/
def zeroRunsR : ℕ → List RTok → List RTok
  | 0, Rs => Rs
  | k + 1, Rs => .r0 :: zeroRunsR k Rs

/-- Encodes a left token list onto `ListBlank (Fin 2)`. -/
def encLT : List LTok → zB
  | [] => default
  | .l0 :: rest => (1 : Fin 2) >> encLT rest
  | .l1 :: rest => (0 : Fin 2) >> (1 : Fin 2) >> encLT rest
  | .l2 :: rest => (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLT rest
  | .l3 :: rest => (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLT rest

/-- Encodes a right token list onto `ListBlank (Fin 2)`. -/
def encRT : List RTok → zB
  | [] => default
  | .r0 :: rest => (0 : Fin 2) >> encRT rest
  | .r1 :: rest => (1 : Fin 2) >> (0 : Fin 2) >> encRT rest
  | .r2 :: rest => (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRT rest
  | .r3 :: rest => (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRT rest

def stepL0 : QL → QL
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

def stepL1 : QL → QL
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

def stepL2 : QL → QL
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

def stepL3 : QL → QL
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

def stepL (p : QL) : LTok → QL
  | .l0 => stepL0 p
  | .l1 => stepL1 p
  | .l2 => stepL2 p
  | .l3 => stepL3 p

def evalL : List LTok → QL
  | [] => .q0
  | z :: rest => stepL (evalL rest) z

def stepR0 : QR → QR
  | .s0 => .s1
  | .s1 => .s1
  | .s2 => .s1
  | .s3 => .s5
  | .s4 => .s1
  | .s5 => .s8
  | .s6 => .s10
  | .s7 => .s5
  | .s8 => .s13
  | .s9 => .s1
  | .s10 => .s15
  | .s11 => .s16
  | .s12 => .s5
  | .s13 => .s18
  | .s14 => .s1
  | .s15 => .s20
  | .s16 => .s21
  | .s17 => .s16
  | .s18 => .s20
  | .s19 => .s1
  | .s20 => .s22
  | .s21 => .s23
  | .s22 => .s20
  | .s23 => .s22

def stepR1 : QR → QR
  | .s0 => .s2
  | .s1 => .s1
  | .s2 => .s3
  | .s3 => .s6
  | .s4 => .s3
  | .s5 => .s9
  | .s6 => .s7
  | .s7 => .s11
  | .s8 => .s14
  | .s9 => .s3
  | .s10 => .s7
  | .s11 => .s17
  | .s12 => .s11
  | .s13 => .s19
  | .s14 => .s3
  | .s15 => .s7
  | .s16 => .s7
  | .s17 => .s17
  | .s18 => .s19
  | .s19 => .s3
  | .s20 => .s7
  | .s21 => .s7
  | .s22 => .s7
  | .s23 => .s7

def stepR2 : QR → QR
  | .s0 => .s1
  | .s1 => .s1
  | .s2 => .s4
  | .s3 => .s7
  | .s4 => .s4
  | .s5 => .s1
  | .s6 => .s4
  | .s7 => .s12
  | .s8 => .s1
  | .s9 => .s4
  | .s10 => .s4
  | .s11 => .s12
  | .s12 => .s12
  | .s13 => .s1
  | .s14 => .s4
  | .s15 => .s4
  | .s16 => .s4
  | .s17 => .s12
  | .s18 => .s1
  | .s19 => .s4
  | .s20 => .s4
  | .s21 => .s4
  | .s22 => .s4
  | .s23 => .s4

def stepR3 : QR → QR
  | .s0 => .s1
  | .s1 => .s1
  | .s2 => .s1
  | .s3 => .s4
  | .s4 => .s1
  | .s5 => .s1
  | .s6 => .s1
  | .s7 => .s4
  | .s8 => .s1
  | .s9 => .s1
  | .s10 => .s1
  | .s11 => .s4
  | .s12 => .s4
  | .s13 => .s1
  | .s14 => .s1
  | .s15 => .s1
  | .s16 => .s1
  | .s17 => .s4
  | .s18 => .s1
  | .s19 => .s1
  | .s20 => .s1
  | .s21 => .s1
  | .s22 => .s1
  | .s23 => .s1

def stepR (q : QR) : RTok → QR
  | .r0 => stepR0 q
  | .r1 => stepR1 q
  | .r2 => stepR2 q
  | .r3 => stepR3 q

def evalR : List RTok → QR
  | [] => .s0
  | r :: rest => stepR (evalR rest) r

def qrBit : QR → ℕ
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
  | .s4 => 4
  | .s5 => 5
  | .s6 => 6
  | .s7 => 7
  | .s8 => 8
  | .s9 => 9
  | .s10 => 10
  | .s11 => 11
  | .s12 => 12
  | .s13 => 13
  | .s14 => 14
  | .s15 => 15
  | .s16 => 16
  | .s17 => 17
  | .s18 => 18
  | .s19 => 19
  | .s20 => 20
  | .s21 => 21
  | .s22 => 22
  | .s23 => 23

def ksQrBit (ks : KMod) (q : QR) : ℕ :=
  match ks with
  | .k0 => qrBit q
  | .k1 => 24 + qrBit q
  | .k2 => 48 + qrBit q
  | .k3 => 72 + qrBit q
  | .k4 => 96 + qrBit q
  | .k5 => 120 + qrBit q

def maskHubAR : QL → ℕ
  | .q0 => 0x21081
  | .q1 => 0x0
  | .q2 => 0xf39cd0
  | .q3 => 0x21888
  | .q4 => 0x0
  | .q5 => 0x0
  | .q6 => 0x21094
  | .q7 => 0x21080
  | .q8 => 0x0
  | .q9 => 0xf39cc8
  | .q10 => 0xfbdedc
  | .q11 => 0x0
  | .q12 => 0xfbded4
  | .q13 => 0x0
  | .q14 => 0x21090
  | .q15 => 0x0
  | .q16 => 0xf39cc1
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

def maskHubCD : QL → ℕ
  | .q0 => 0x20840020840020840020840020844020840
  | .q1 => 0x20840020840020840020840020840020840
  | .q2 => 0x208400208400208400208400a18c0020840
  | .q3 => 0x20840000000020840000000020840000000
  | .q4 => 0x0
  | .q5 => 0x20840020840020840020840020840020840
  | .q6 => 0x20840020840020840020840020840020840
  | .q7 => 0x20840000000020840000000020840000000
  | .q8 => 0x20840020840020840020840020840020840
  | .q9 => 0x208400208400208400208400a18c0020840
  | .q10 => 0x208400208400208400208400a18c0020840
  | .q11 => 0x20840000000020840000000020840
  | .q12 => 0x208400208400208400208400a18c0020840
  | .q13 => 0x20840020840020840020840020840020840
  | .q14 => 0x20840020840020840020840020840020840
  | .q15 => 0x20840020840020840020840020840020840
  | .q16 => 0x208400208400208400208400a18c4020840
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

def maskHubEL : QL → ℕ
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

def maskL1Pop2 : QL → ℕ
  | .q0 => 0x2209400208400208400208400a18c0020840
  | .q1 => 0x220940020840020840020840020840020840
  | .q2 => 0x208400208400208400208400a18c0020840
  | .q3 => 0x2209400208400208400208400a18c0020840
  | .q4 => 0x0
  | .q5 => 0x220940020840020840020840020840020840
  | .q6 => 0x208400208400208400208400a18c4020840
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

def maskRtCD0 : QL → ℕ
  | .q0 => 0x220940020840020840030c40fb9cc0020840
  | .q1 => 0x20840020840020840030c40fb9cc0020840
  | .q2 => 0x220940020840020840030c40fb9cc0020840
  | .q3 => 0x0
  | .q4 => 0x0
  | .q5 => 0x20840020840020840030c40fb9cc4020840
  | .q6 => 0x208400000000208400104006a98c0020840
  | .q7 => 0x0
  | .q8 => 0x220940020840020840030c40fb9cc0020840
  | .q9 => 0x220940020840020840030c40fbded4020840
  | .q10 => 0x220940020840020840030c40fb9cc0020840
  | .q11 => 0x20840020840020840030c40fbded4020840
  | .q12 => 0x220940020840020840030c40fb9cc0020840
  | .q13 => 0x20840020840020840030c40fb9cc0020840
  | .q14 => 0x208400000000208400104006a98c0020840
  | .q15 => 0x208400000000208400104006a98c0020840
  | .q16 => 0x220940020840020840030c40fbded4020840
  | .q17 => 0x208400000000208400104006a98c0020840
  | .q18 => 0x220940020840020840030c40fb9cc0020840
  | .q19 => 0x20840020840020840030c40fb9cc0020840
  | .q20 => 0x220940020840020840030c40fbded4020840
  | .q21 => 0x220940020840020840030c40fbded4020840
  | .q22 => 0x220940020840020840030c40fbded4020840
  | .q23 => 0x0
  | .q24 => 0x220940020840020840030c40fbded4020840
  | .q25 => 0x20840020840020840030c40fb9cc0020840
  | .q26 => 0x220940020840020840030c40fbded4020840
  | .q27 => 0x220940020840020840030c40fb9cc0020840
  | .q28 => 0x220940020840020840030c40fb9cc0020840
  | .q29 => 0x220940020840020840030c40fb9cc0020840
  | .q30 => 0x20840020840020840030c40fbdec0020840
  | .q31 => 0x208400000000208400104006a98c0020840
  | .q32 => 0x20840020840020840030c40fb9cc0020840
  | .q33 => 0x220940020840020840030c40fbded4020840
  | .q34 => 0x20840020840020840030c40fb9cc0020840
  | .q35 => 0x20840020840020840030c40fb9cc0020840
  | .q36 => 0x220940020840020840030c40fbded4020840
  | .q37 => 0x220940020840020840030c40fbded4020840
  | .q38 => 0x20840020840020840030c40fb9cc0020840
  | .q39 => 0x20840020840020840030c40fb9cc0020840
  | .q40 => 0x0
  | .q41 => 0x20840020840020840030c40fb9cc0020840
  | .q42 => 0x20840020840020840030c40fb9cc0020840
  | .q43 => 0x20840020840020840030c40fbdec0020840
  | .q44 => 0x20840020840020840030c40fb9cc0020840
  | .q45 => 0x20840020840020840030c40fb9cc0020840
  | .q46 => 0x20840020840020840030c40fb9cc0020840
  | .q47 => 0x0

def maskRtAR : QL → ℕ
  | .q0 => 0x220940020840020840030c40f38c40020840
  | .q1 => 0x220940020840020840030c40f38c40020840
  | .q2 => 0x220940020840020840030c40f38c40020840
  | .q3 => 0x0
  | .q4 => 0x0
  | .q5 => 0x220940020840020840030c40f38c40020840
  | .q6 => 0x220940020840020840030c40f38c40020840
  | .q7 => 0x0
  | .q8 => 0x220940020840020840030c40f38c40020840
  | .q9 => 0x220940020840020840030c40f38c40020840
  | .q10 => 0x220940020840020840030c40f38c40020840
  | .q11 => 0x220940020840020840030c40f38c40020840
  | .q12 => 0x220940020840020840030c40f38c40020840
  | .q13 => 0x220940020840020840030c40f38c40020840
  | .q14 => 0x220940020840020840030c40f38c40020840
  | .q15 => 0x220940020840020840030c40f38c40020840
  | .q16 => 0x220940020840020840030c40f38c40020840
  | .q17 => 0x220940020840020840030c40f38c40020840
  | .q18 => 0x0
  | .q19 => 0x220940020840020840030c40f38c40020840
  | .q20 => 0x220940020840020840030c40f38c40020840
  | .q21 => 0x220940020840020840030c40f38c40020840
  | .q22 => 0x220940020840020840030c40f38c40020840
  | .q23 => 0x0
  | .q24 => 0x220940020840020840030c40f38c40020840
  | .q25 => 0x220940020840020840030c40f38c40020840
  | .q26 => 0x220940020840020840030c40f38c40020840
  | .q27 => 0x220940020840020840030c40f38c40020840
  | .q28 => 0x0
  | .q29 => 0x220940020840020840030c40f38c40020840
  | .q30 => 0x220940020840020840030c40f38c40020840
  | .q31 => 0x220940020840020840030c40f38c40020840
  | .q32 => 0x220940020840020840030c40f38c40020840
  | .q33 => 0x220940020840020840030c40f38c40020840
  | .q34 => 0x220940020840020840030c40f38c40020840
  | .q35 => 0x220940020840020840030c40f38c40020840
  | .q36 => 0x220940020840020840030c40f38c40020840
  | .q37 => 0x220940020840020840030c40f38c40020840
  | .q38 => 0x220940020840020840030c40f38c40020840
  | .q39 => 0x220940020840020840030c40f38c40020840
  | .q40 => 0x0
  | .q41 => 0x220940020840020840030c40f38c40020840
  | .q42 => 0x220940020840020840030c40f38c40020840
  | .q43 => 0x220940020840020840030c40f38c40020840
  | .q44 => 0x220940020840020840030c40f38c40020840
  | .q45 => 0x220940020840020840030c40f38c40020840
  | .q46 => 0x220940020840020840030c40f38c40020840
  | .q47 => 0x0

def maskPushZeroLAR : QL → ℕ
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

def maskCD00 : QL → ℕ
  | .q0 => 0x20840020840020840020840020844020840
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
  | .mAR, _, p, q => Nat.testBit (maskHubAR p) (qrBit q)
  | .mCD, ks, p, q => Nat.testBit (maskHubCD p) (ksQrBit ks q)
  | .mEL, ks, p, q => Nat.testBit (maskHubEL p) (ksQrBit ks q)

def validL1Pop2 (ks : KMod) (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskL1Pop2 p) (ksQrBit ks q)

def validRtCD0 (ks : KMod) (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskRtCD0 p) (ksQrBit ks q)

def validRtAR (ks : KMod) (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskRtAR p) (ksQrBit ks q)

def validPushZeroLAR (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskPushZeroLAR p) (qrBit q)

def validCD00 (ks : KMod) (p : QL) (q : QR) : Bool :=
  Nat.testBit (maskCD00 p) (ksQrBit ks q)

abbrev SegState := SegMode × ℕ × List LTok × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

/-- Closed coupled two-DFA validity invariant on `SegState`. -/
def ValidSeg (s : SegState) : Prop :=
  (s.1 = .mAR → s.2.1 = 0) ∧
    validHub s.1 (ksMode s.2.1) (evalL s.2.2.1) (evalR s.2.2.2) = true

/-- Two-region left half-tape: leading `[1]^k` sweep run `.reg` plus `LTok` stack `.finWord`. -/
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map lWord)]

/-- Right half-tape `RTok` block stack `.finWord`. -/
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.2.map rWord)]

theorem one_pow_encLT :
    ∀ (k : ℕ) (Ls : List LTok), (([1] : List (Fin 2)) ^ k) +> encLT Ls = encLT (oneRunsL k Ls)
  | 0, Ls => by simp [oneRunsL]
  | k + 1, Ls => by
    rw [BusyBeaver.pow_succ_list, BusyBeaver.listblank_append_right_assoc, one_pow_encLT k Ls]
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
    evalSegmentedHalf (segsL s) = encLT (oneRunsL s.2.1 s.2.2.1) := by
  rcases s with ⟨_, k, Ls, _⟩
  have h1 := evalSegmentedHalf_lWord Ls
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  simp only [evalSegmentedHalf] at h1
  rw [h1, one_pow_encLT]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encRT s.2.2.2 := by
  rcases s with ⟨_, _, _, Rs⟩
  exact evalSegmentedHalf_rWord Rs

theorem noFactor_00001_encLT :
    ∀ Ls : List LTok, WordRunStack.NoFactor [0, 0, 0, 0, 1] (encLT Ls)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 1] 4 (by decide) (by decide)
  | .l0 :: rest =>
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encLT rest) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | .l1 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encLT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .l2 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encLT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h01 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h01 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .l3 :: rest =>
    have h1 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((1 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 1 _ (noFactor_00001_encLT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h01 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h1 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h001 : WordRunStack.NoFactor [0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h01 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 1] 0 _ h001 3 (by decide)
      (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
          WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
        decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsL]
      exact noFactor_00001_encLT (oneRunsL s.2.1 s.2.2.1))

theorem noFactor_1111_encRT :
    ∀ Rs : List RTok, WordRunStack.NoFactor [1, 1, 1, 1] (encRT Rs)
  | [] => WordRunStack.noFactor_default [1, 1, 1, 1] 0 (by decide) (by decide)
  | .r0 :: rest =>
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 0 _ (noFactor_1111_encRT rest) 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | .r1 :: rest =>
    have h0 : WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 0 _ (noFactor_1111_encRT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h0 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .r2 :: rest =>
    have h0 : WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 0 _ (noFactor_1111_encRT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h10 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (0 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h0 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h10 2 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  | .r3 :: rest =>
    have h0 : WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 0 _ (noFactor_1111_encRT rest) 0 (by decide)
        (by rw [WordRunStack.nth_cons_zero]; decide)
    have h10 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (0 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h0 1 (by decide)
        (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    have h110 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encRT rest) :=
      WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h10 2 (by decide)
        (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h110 3 (by decide)
      (by
        rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_succ,
          WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]
        decide)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 1, 1, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact noFactor_1111_encRT s.2.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

/-- Evaluates a segmented state into a concrete machine configuration. -/
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  let Lb := encLT (oneRunsL s.2.1 s.2.2.1)
  let Rb := encRT s.2.2.2
  match s.1 with
  | .mAR => Lb {{(0 : Fin 6)}}> ((0 : Fin 2) >> Rb)
  | .mCD => Lb <{{(2 : Fin 6)}} Rb
  | .mEL => Lb <{{(4 : Fin 6)}} Rb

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
    refine ⟨0, .id [], .id [0], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr (by simp [evalCfg, applyView, ListBlank.append]))
  | mCD =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, k, Ls, Rs⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl (by simp [evalCfg, applyView]))

/-- Initial segmented state reached in 2 steps from the blank tape. -/
def s₀ : SegState := (.mCD, 1, [], [.r1])

theorem valid_s₀ : ValidSeg s₀ :=
  ⟨(fun h => nomatch h), by decide⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{(0 : Fin 6)}}> (default : zB)) := rfl
  rw [h_init]
  dsimp only [evalCfg, s₀, oneRunsL, encLT, encRT]
  simp only [zero_cons_default]
  execute

-- Finite domain enumerators & decidable universal checkers

def allQL : List QL := [.q0, .q1, .q2, .q3, .q4, .q5, .q6, .q7, .q8, .q9, .q10, .q11, .q12, .q13, .q14, .q15, .q16, .q17, .q18, .q19, .q20, .q21, .q22, .q23, .q24, .q25, .q26, .q27, .q28, .q29, .q30, .q31, .q32, .q33, .q34, .q35, .q36, .q37, .q38, .q39, .q40, .q41, .q42, .q43, .q44, .q45, .q46, .q47]

def allQR : List QR := [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11, .s12, .s13, .s14, .s15, .s16, .s17, .s18, .s19, .s20, .s21, .s22, .s23]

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

theorem evalL_oneRunsL (n : ℕ) (Ls : List LTok) :
    evalL (oneRunsL n Ls) = stepL0K6 (ks6 n) (evalL Ls) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [oneRunsL, evalL, stepL, ks6, ih]
    exact stepL0K6_inc (ks6 n) (evalL Ls)

theorem evalR_zeroRunsR (n : ℕ) (Rs : List RTok) :
    evalR (zeroRunsR n Rs) = stepR0K6 (ks6 n) (evalR Rs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zeroRunsR, evalR, stepR, ks6, ih]
    exact stepR0K6_inc (ks6 n) (evalR Rs)

theorem ksMode_add3 (k : ℕ) : ksMode (k + 3) = add3Ks (ksMode k) := by
  change incKs (incKs (incKs (ksMode k))) = add3Ks (ksMode k)
  generalize ksMode k = km
  cases km <;> rfl

theorem oneRunsL_succ_right (k : ℕ) (Ls : List LTok) :
    oneRunsL k (.l0 :: Ls) = oneRunsL (k + 1) Ls := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [oneRunsL, ih]

theorem zeroRunsR_succ_right (k : ℕ) (Rs : List RTok) :
    zeroRunsR k (.r0 :: Rs) = zeroRunsR (k + 1) Rs := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [zeroRunsR, ih]

/-- Prepends a `0` bit onto a left token stack. -/
def pushZeroL : List LTok → List LTok
  | [] => []
  | .l0 :: rest => .l1 :: rest
  | .l1 :: rest => .l2 :: rest
  | .l2 :: rest => .l3 :: rest
  | .l3 :: rest => .l3 :: rest

def canPushZeroL : List LTok → Bool
  | .l3 :: _ => false
  | _ => true

theorem zero_cons_encLT (Ls : List LTok) (h : canPushZeroL Ls = true) :
    (0 : Fin 2) >> encLT Ls = encLT (pushZeroL Ls) := by
  rcases Ls with _ | ⟨_ | _ | _ | _, rest⟩
  · simp [encLT, pushZeroL]
  · rfl
  · rfl
  · rfl
  · simp [canPushZeroL] at h

/-- Prepends a `1` bit onto a right token stack. -/
def pushOneR : List RTok → List RTok
  | [] => [.r1]
  | .r0 :: rest => .r1 :: rest
  | .r1 :: rest => .r2 :: rest
  | .r2 :: rest => .r3 :: rest
  | .r3 :: rest => .r3 :: rest

def canPushOneR : List RTok → Bool
  | .r3 :: _ => false
  | _ => true

theorem one_cons_encRT (Rs : List RTok) (h : canPushOneR Rs = true) :
    (1 : Fin 2) >> encRT Rs = encRT (pushOneR Rs) := by
  rcases Rs with _ | ⟨_ | _ | _ | _, rest⟩
  · simp [encRT, pushOneR]
  · rfl
  · rfl
  · rfl
  · simp [canPushOneR] at h

/-- Encodes `(1 : Fin 2) >> encRT (zeroRunsR kt Rs)` as an `RTok` list. -/
def rtailKs : ℕ → List RTok → List RTok
  | 0, Rs => pushOneR Rs
  | k' + 1, Rs => .r1 :: zeroRunsR k' Rs

theorem one_cons_zeroRunsR (kt : ℕ) (Rs : List RTok) (h : kt = 0 → canPushOneR Rs = true) :
    (1 : Fin 2) >> encRT (zeroRunsR kt Rs) = encRT (rtailKs kt Rs) := by
  rcases kt with _ | k'
  · exact one_cons_encRT Rs (h rfl)
  · rfl

-- Decidable DFA transition closure checks (factored into small 3–5 conjunct checks)

theorem dfa_ar_checks :
    allQL.all (fun p =>
      (!validHub .mAR .k0 p .s0 || validHub .mCD .k1 p (stepR1 .s0)) &&
      (!validHub .mAR .k0 p (stepR0 .s0) || validHub .mCD .k1 p (stepR1 .s0)) &&
      allQR.all (fun q =>
        (!validHub .mAR .k0 p (stepR0 (stepR0 q)) || validHub .mCD .k1 p (stepR1 q)) &&
        (!validHub .mAR .k0 p (stepR0 (stepR1 q)) || validHub .mCD .k1 p (stepR2 q)) &&
        (!validHub .mAR .k0 p (stepR0 (stepR2 q)) || validHub .mCD .k1 p (stepR3 q)) &&
        !validHub .mAR .k0 p (stepR0 (stepR3 q)) &&
        (!validHub .mAR .k0 p (stepR1 q) || validHub .mAR .k0 (stepL1 p) q) &&
        (!validHub .mAR .k0 p (stepR2 q) || validHub .mAR .k0 (stepL2 p) q) &&
        (!validHub .mAR .k0 p (stepR3 q) || validHub .mAR .k0 (stepL3 p) q))) = true := by
  decide +kernel

theorem dfa_l0_l1_checks :
    allKMod.all (fun ks => allQL.all (fun p => allQR.all (fun q =>
      (!validHub .mCD ks (stepL0 p) q || validHub .mCD (incKs ks) p q) &&
      (!validHub .mEL ks (stepL0 p) q || validHub .mEL (incKs ks) p q) &&
      (!validHub .mCD ks (stepL1 p) q || validL1Pop2 ks p q) &&
      (!validHub .mEL ks (stepL1 p) q || validL1Pop2 ks p q)))) = true := by
  decide +kernel

theorem dfa_l1pop2_checks :
    allKMod.all (fun ks => allQL.all (fun p => allQR.all (fun q =>
      (!validL1Pop2 ks .q0 q || validRtCD0 ks .q0 q) &&
      (!validL1Pop2 ks (stepL0 p) q || validRtAR ks p q) &&
      (!validL1Pop2 ks (stepL1 p) q || validRtCD0 ks (stepL0 p) q) &&
      (!validL1Pop2 ks (stepL2 p) q || validRtCD0 ks (stepL1 p) q) &&
      (!validL1Pop2 ks (stepL3 p) q || validRtCD0 ks (stepL2 p) q)))) = true := by
  decide +kernel

theorem dfa_cd_to_cd00_checks :
    allKMod.all (fun ks => allQL.all (fun p => allQR.all (fun q =>
      (!validHub .mCD ks .q0 q || validCD00 ks .q0 q) &&
      (!validHub .mCD ks (stepL2 p) q || validCD00 ks (stepL0 p) q) &&
      (!validHub .mCD ks (stepL3 p) q || validCD00 ks (stepL1 p) q)))) = true := by
  decide +kernel

theorem dfa_cd00_checks :
    allKMod.all (fun ks => allQL.all (fun p => allQR.all (fun q =>
      !validCD00 ks p .s0 &&
      !validCD00 ks p (stepR0 q) &&
      (!validCD00 ks p (stepR2 q) || validHub .mEL (add3Ks ks) p (stepR0 (stepR0 q))) &&
      (!validCD00 ks p (stepR3 q) || validHub .mEL (add3Ks ks) p (stepR0 (stepR1 q)))))) = true := by
  decide +kernel

theorem dfa_rtail_zero_cd_checks :
    allQL.all (fun p =>
      (!validRtCD0 .k0 p .s0 || validHub .mCD .k0 p (stepR1 (stepR1 .s0))) &&
      allQR.all (fun q =>
        (!validRtCD0 .k0 p (stepR0 q) || validHub .mCD .k0 p (stepR1 (stepR1 q))) &&
        (!validRtCD0 .k0 p (stepR1 q) || validHub .mCD .k0 p (stepR1 (stepR2 q))) &&
        (!validRtCD0 .k0 p (stepR2 q) || validHub .mCD .k0 p (stepR1 (stepR3 q))) &&
        !validRtCD0 .k0 p (stepR3 q))) = true := by
  decide +kernel

theorem dfa_rtail_zero_ar_checks :
    allQL.all (fun p =>
      (!validRtAR .k0 p .s0 || validPushZeroLAR p (stepR1 .s0)) &&
      allQR.all (fun q =>
        (!validRtAR .k0 p (stepR0 q) || validPushZeroLAR p (stepR1 q)) &&
        (!validRtAR .k0 p (stepR1 q) || validPushZeroLAR p (stepR2 q)) &&
        (!validRtAR .k0 p (stepR2 q) || validPushZeroLAR p (stepR3 q)) &&
        !validRtAR .k0 p (stepR3 q))) = true := by
  decide +kernel

theorem dfa_pushZeroL_checks :
    allQL.all (fun p => allQR.all (fun q =>
      (!validPushZeroLAR .q0 q || validHub .mAR .k0 .q0 q) &&
      (!validPushZeroLAR (stepL0 p) q || validHub .mAR .k0 (stepL1 p) q) &&
      (!validPushZeroLAR (stepL1 p) q || validHub .mAR .k0 (stepL2 p) q) &&
      (!validPushZeroLAR (stepL2 p) q || validHub .mAR .k0 (stepL3 p) q) &&
      !validPushZeroLAR (stepL3 p) q)) = true := by
  decide +kernel

theorem dfa_rtail_succ_checks :
    validKsPairs.all (fun pkc => allQL.all (fun p => allQR.all (fun q =>
      (!validRtCD0 (incKs pkc.1) p q || validHub .mCD .k0 p (stepR1 (stepR1 (stepR0K6 pkc.2 q)))) &&
      (!validRtAR (incKs pkc.1) p q || validPushZeroLAR p (stepR1 (stepR0K6 pkc.2 q)))))) = true := by
  decide +kernel

theorem dfa_cd00_r1_checks :
    validKsPairs.all (fun pkc => allQL.all (fun p => allQR.all (fun q =>
      (!validCD00 pkc.1 p (stepR1 .s0) || validHub .mAR .k0 (stepL1 (stepL0K6 pkc.2 p)) (stepR1 .s0)) &&
      (!validCD00 pkc.1 p (stepR1 (stepR0 q)) || validHub .mAR .k0 (stepL1 (stepL0K6 pkc.2 p)) (stepR1 q)) &&
      (!validCD00 pkc.1 p (stepR1 (stepR1 q)) || validHub .mAR .k0 (stepL1 (stepL0K6 pkc.2 p)) (stepR2 q)) &&
      (!validCD00 pkc.1 p (stepR1 (stepR2 q)) || validHub .mAR .k0 (stepL1 (stepL0K6 pkc.2 p)) (stepR3 q)) &&
      !validCD00 pkc.1 p (stepR1 (stepR3 q))))) = true := by
  decide +kernel

theorem imp_of_nand {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  rw [ha] at h
  exact h

-- Atomic multi-step machine rules (independent of `Lb` / `Rb`)

theorem raw_AR_end (Lb : zB) :
    (Lb {{(0 : Fin 6)}}> ((0 : Fin 2) >> default)) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) <{{(2 : Fin 6)}} ((1 : Fin 2) >> default)) := by
  simp only [zero_cons_default]
  execute

theorem raw_AR_r0 (Lb Rb : zB) :
    (Lb {{(0 : Fin 6)}}> ((0 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) <{{(2 : Fin 6)}} ((1 : Fin 2) >> Rb)) := by
  execute

theorem raw_AR_r1 (Lb Rb : zB) :
    (Lb {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> Rb)) := by
  execute

theorem raw_AR_r2 (Lb Rb : zB) :
    (Lb {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> Rb)) := by
  execute

theorem raw_AR_r3 (Lb Rb : zB) :
    (Lb {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> Rb)) := by
  execute

theorem raw_C_1 (Lb Rb : zB) :
    (((1 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((0 : Fin 2) >> Rb)) := by
  execute

theorem raw_E_1 (Lb Rb : zB) :
    (((1 : Fin 2) >> Lb) <{{(4 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(4 : Fin 6)}} ((0 : Fin 2) >> Rb)) := by
  execute

theorem raw_D_0 (Lb Rb : zB) :
    (Lb {{(3 : Fin 6)}}> ((0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) {{(3 : Fin 6)}}> Rb) := by
  execute

theorem raw_CD_l1_to_B (Lb Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(1 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_EL_l1_to_B (Lb Rb : zB) :
    (((0 : Fin 2) >> (1 : Fin 2) >> Lb) <{{(4 : Fin 6)}} Rb) [target_tm]⊢⁺
      (Lb <{{(1 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_B_1 (Lb Rb : zB) :
    (((1 : Fin 2) >> Lb) <{{(1 : Fin 6)}} ((0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> Rb)) := by
  execute

theorem raw_B_0 (Lb Rb : zB) :
    (((0 : Fin 2) >> Lb) <{{(1 : Fin 6)}} ((0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (Lb <{{(2 : Fin 6)}} ((1 : Fin 2) >> (0 : Fin 2) >> Rb)) := by
  execute

theorem raw_CD_00_start (Lb Rb : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(2 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) {{(3 : Fin 6)}}> ((0 : Fin 2) >> Rb)) := by
  execute

theorem raw_D_r1 (Lb Rb : zB) :
    (((1 : Fin 2) >> (1 : Fin 2) >> Lb) {{(3 : Fin 6)}}> ((1 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((0 : Fin 2) >> (1 : Fin 2) >> Lb) {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> Rb)) := by
  execute

theorem raw_D_r2 (Lb Rb : zB) :
    (Lb {{(3 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) <{{(4 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> Rb)) := by
  execute

theorem raw_D_r3 (Lb Rb : zB) :
    (Lb {{(3 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) [target_tm]⊢⁺
      (((1 : Fin 2) >> Lb) <{{(4 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> Rb)) := by
  execute

theorem raw_EL_00_halt (Lb Rb : zB) :
    (((0 : Fin 2) >> (0 : Fin 2) >> Lb) <{{(4 : Fin 6)}} Rb) [target_tm]⊢⁺
      (((0 : Fin 2) >> Lb) <{{(5 : Fin 6)}} ((1 : Fin 2) >> Rb)) := by
  execute

-- Inductive unary block sweeps

theorem reach_C_ones (k : ℕ) (Ls : List LTok) (Rs : List RTok) :
    ((encLT (oneRunsL k Ls)) <{{(2 : Fin 6)}} encRT Rs) [target_tm]⊢*
      ((encLT Ls) <{{(2 : Fin 6)}} encRT (zeroRunsR k Rs)) := by
  induction k generalizing Rs with
  | zero => exact stepStar_refl target_tm _
  | succ k ih =>
    refine stepStar_trans (stepPlus_stepStar (raw_C_1 (encLT (oneRunsL k Ls)) (encRT Rs))) ?_
    have h := ih (.r0 :: Rs)
    rwa [zeroRunsR_succ_right] at h

theorem reach_E_ones (k : ℕ) (Ls : List LTok) (Rs : List RTok) :
    ((encLT (oneRunsL k Ls)) <{{(4 : Fin 6)}} encRT Rs) [target_tm]⊢*
      ((encLT Ls) <{{(4 : Fin 6)}} encRT (zeroRunsR k Rs)) := by
  induction k generalizing Rs with
  | zero => exact stepStar_refl target_tm _
  | succ k ih =>
    refine stepStar_trans (stepPlus_stepStar (raw_E_1 (encLT (oneRunsL k Ls)) (encRT Rs))) ?_
    have h := ih (.r0 :: Rs)
    rwa [zeroRunsR_succ_right] at h

theorem reach_D_zeros (k : ℕ) (Ls : List LTok) (Rs : List RTok) :
    ((encLT Ls) {{(3 : Fin 6)}}> encRT (zeroRunsR k Rs)) [target_tm]⊢*
      ((encLT (oneRunsL k Ls)) {{(3 : Fin 6)}}> encRT Rs) := by
  induction k generalizing Ls with
  | zero => exact stepStar_refl target_tm _
  | succ k ih =>
    refine stepStar_trans (stepPlus_stepStar (raw_D_0 (encLT Ls) (encRT (zeroRunsR k Rs)))) ?_
    have h := ih (.l0 :: Ls)
    rwa [oneRunsL_succ_right] at h

-- Mode `.mAR` full-list inductive sweep

/-- Inductive rightward `AR`-sweep over `Rs : List RTok`. -/
def stepARLoop (Ls : List LTok) : List RTok → SegState
  | [] => (.mCD, 1, Ls, [.r1])
  | .r0 :: Rt => (.mCD, 1, Ls, pushOneR Rt)
  | .r1 :: Rt => stepARLoop (.l1 :: Ls) Rt
  | .r2 :: Rt => stepARLoop (.l2 :: Ls) Rt
  | .r3 :: Rt => stepARLoop (.l3 :: Ls) Rt

theorem ar_r0_pushOneR (p : QL) (Rt : List RTok)
    (hv : validHub .mAR .k0 p (evalR (.r0 :: Rt)) = true) :
    canPushOneR Rt = true ∧ validHub .mCD .k1 p (evalR (pushOneR Rt)) = true := by
  have hp := of_all_ql dfa_ar_checks p
  simp only [Bool.and_eq_true] at hp
  rcases hp with ⟨⟨_, h0⟩, hqr⟩
  rcases Rt with _ | ⟨_ | _ | _ | _, R2⟩
  · exact ⟨rfl, imp_of_nand h0 hv⟩
  · have hq := of_all_qr hqr (evalR R2)
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.1.1.1.1 hv⟩
  · have hq := of_all_qr hqr (evalR R2)
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.1.1.1.2 hv⟩
  · have hq := of_all_qr hqr (evalR R2)
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.1.1.2 hv⟩
  · exfalso
    have hq := of_all_qr hqr (evalR R2)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    simp only [evalR, stepR] at hv
    rw [hq.1.1.1.2] at hv
    cases hv

theorem reach_AR_sweep (Rs : List RTok) (Ls : List LTok)
    (hv : validHub .mAR .k0 (evalL Ls) (evalR Rs) = true) :
    ValidSeg (stepARLoop Ls Rs) ∧
      ((evalCfg (.mAR, 0, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepARLoop Ls Rs)) := by
  induction Rs generalizing Ls with
  | nil =>
    have hp := of_all_ql dfa_ar_checks (evalL Ls)
    simp only [Bool.and_eq_true] at hp
    refine ⟨⟨(fun h => nomatch h), imp_of_nand hp.1.1 hv⟩, ?_⟩
    dsimp only [stepARLoop, evalCfg, oneRunsL, encLT, encRT]
    simpa only [zero_cons_default] using raw_AR_end (encLT Ls)
  | cons r Rt ih =>
    cases r with
    | r0 =>
      rcases ar_r0_pushOneR (evalL Ls) Rt hv with ⟨hcan, hv'⟩
      refine ⟨⟨(fun h => nomatch h), hv'⟩, ?_⟩
      dsimp only [stepARLoop, evalCfg, oneRunsL, encLT, encRT]
      rw [← one_cons_encRT Rt hcan]
      exact raw_AR_r0 (encLT Ls) (encRT Rt)
    | r1 =>
      have hp := of_all_ql dfa_ar_checks (evalL Ls)
      simp only [Bool.and_eq_true] at hp
      have hq := of_all_qr hp.2 (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      have hv1 : validHub .mAR .k0 (evalL (.l1 :: Ls)) (evalR Rt) = true :=
        imp_of_nand hq.1.1.2 hv
      rcases ih (.l1 :: Ls) hv1 with ⟨hvs, hstep⟩
      refine ⟨hvs, stepPlus_trans ?_ hstep⟩
      dsimp only [evalCfg, oneRunsL, encLT, encRT]
      exact raw_AR_r1 (encLT Ls) (encRT Rt)
    | r2 =>
      have hp := of_all_ql dfa_ar_checks (evalL Ls)
      simp only [Bool.and_eq_true] at hp
      have hq := of_all_qr hp.2 (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      have hv2 : validHub .mAR .k0 (evalL (.l2 :: Ls)) (evalR Rt) = true :=
        imp_of_nand hq.1.2 hv
      rcases ih (.l2 :: Ls) hv2 with ⟨hvs, hstep⟩
      refine ⟨hvs, stepPlus_trans ?_ hstep⟩
      dsimp only [evalCfg, oneRunsL, encLT, encRT]
      exact raw_AR_r2 (encLT Ls) (encRT Rt)
    | r3 =>
      have hp := of_all_ql dfa_ar_checks (evalL Ls)
      simp only [Bool.and_eq_true] at hp
      have hq := of_all_qr hp.2 (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      have hv3 : validHub .mAR .k0 (evalL (.l3 :: Ls)) (evalR Rt) = true :=
        imp_of_nand hq.2 hv
      rcases ih (.l3 :: Ls) hv3 with ⟨hvs, hstep⟩
      refine ⟨hvs, stepPlus_trans ?_ hstep⟩
      dsimp only [evalCfg, oneRunsL, encLT, encRT]
      exact raw_AR_r3 (encLT Ls) (encRT Rt)

theorem step_AR_sound (k : ℕ) (Ls : List LTok) (Rs : List RTok)
    (hv : ValidSeg (.mAR, k, Ls, Rs)) :
    ValidSeg (stepARLoop Ls Rs) ∧
      ((evalCfg (.mAR, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepARLoop Ls Rs)) := by
  rcases hv with ⟨hk0, hhub⟩
  have hk := hk0 rfl
  subst hk
  exact reach_AR_sweep Rs Ls hhub

-- Shared turnaround helpers for `.mCD` and `.mEL`

/-- Absorbs leading `l0 = [1]` tokens from `Ls` into the sweep register `k`. -/
def splitL0 (k : ℕ) : List LTok → ℕ × List LTok
  | .l0 :: rest => splitL0 (k + 1) rest
  | Ls => (k, Ls)

theorem not_l0_splitL0 (k : ℕ) (Ls : List LTok) :
    ∀ rest, (splitL0 k Ls).2 ≠ .l0 :: rest := by
  induction Ls generalizing k with
  | nil => intro _ h; cases h
  | cons z rest ih =>
    cases z with
    | l0 => exact ih (k + 1)
    | l1 | l2 | l3 => intro _ h; cases h

theorem oneRunsL_splitL0 (k : ℕ) (Ls : List LTok) :
    oneRunsL (splitL0 k Ls).1 (splitL0 k Ls).2 = oneRunsL k Ls := by
  induction Ls generalizing k with
  | nil => rfl
  | cons z rest ih =>
    cases z with
    | l0 =>
      simp only [splitL0, ih (k + 1)]
      exact (oneRunsL_succ_right k rest).symm
    | l1 | l2 | l3 => rfl

theorem splitL0_cd_ok (k : ℕ) (Ls : List LTok) (q : QR)
    (hv : validHub .mCD (ksMode k) (evalL Ls) q = true) :
    validHub .mCD (ksMode (splitL0 k Ls).1) (evalL (splitL0 k Ls).2) q = true := by
  induction Ls generalizing k with
  | nil => exact hv
  | cons z rest ih =>
    cases z with
    | l0 =>
      have hc := of_all_kmod_ql_qr dfa_l0_l1_checks (ksMode k) (evalL rest) q
      simp only [Bool.and_eq_true] at hc
      exact ih (k + 1) (imp_of_nand hc.1.1.1 hv)
    | l1 | l2 | l3 => exact hv

theorem splitL0_el_ok (k : ℕ) (Ls : List LTok) (q : QR)
    (hv : validHub .mEL (ksMode k) (evalL Ls) q = true) :
    validHub .mEL (ksMode (splitL0 k Ls).1) (evalL (splitL0 k Ls).2) q = true := by
  induction Ls generalizing k with
  | nil => exact hv
  | cons z rest ih =>
    cases z with
    | l0 =>
      have hc := of_all_kmod_ql_qr dfa_l0_l1_checks (ksMode k) (evalL rest) q
      simp only [Bool.and_eq_true] at hc
      exact ih (k + 1) (imp_of_nand hc.1.1.2 hv)
    | l1 | l2 | l3 => exact hv

theorem rt_cd0_sound (kt : ℕ) (p : QL) (Rs : List RTok)
    (hv : validRtCD0 (ksMode kt) p (evalR Rs) = true) :
    (kt = 0 → canPushOneR Rs = true) ∧
      validHub .mCD .k0 p (evalR (.r1 :: rtailKs kt Rs)) = true := by
  rcases kt with _ | k'
  · have hp := of_all_ql dfa_rtail_zero_cd_checks p
    simp only [Bool.and_eq_true] at hp
    rcases hp with ⟨h0_cd, hqr⟩
    rcases Rs with _ | ⟨_ | _ | _ | _, Rt⟩
    · exact ⟨fun _ => rfl, imp_of_nand h0_cd hv⟩
    · have hq := of_all_qr hqr (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      exact ⟨fun _ => rfl, imp_of_nand hq.1.1.1 hv⟩
    · have hq := of_all_qr hqr (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      exact ⟨fun _ => rfl, imp_of_nand hq.1.1.2 hv⟩
    · have hq := of_all_qr hqr (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      exact ⟨fun _ => rfl, imp_of_nand hq.1.2 hv⟩
    · exfalso
      have hq := of_all_qr hqr (evalR Rt)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
      simp only [ksMode, evalR, stepR] at hv
      rw [hq.2] at hv
      cases hv
  · refine ⟨(fun h => nomatch h), ?_⟩
    have hc := of_validKsPairs_ql_qr dfa_rtail_succ_checks k' p (evalR Rs)
    simp only [Bool.and_eq_true] at hc
    simp only [rtailKs, evalR, stepR, evalR_zeroRunsR]
    exact imp_of_nand hc.1 hv

theorem rt_ar_sound (kt : ℕ) (p : QL) (Rs : List RTok)
    (hv : validRtAR (ksMode kt) p (evalR Rs) = true) :
    (kt = 0 → canPushOneR Rs = true) ∧
      validPushZeroLAR p (evalR (rtailKs kt Rs)) = true := by
  rcases kt with _ | k'
  · have hp := of_all_ql dfa_rtail_zero_ar_checks p
    simp only [Bool.and_eq_true] at hp
    rcases hp with ⟨h0_ar, hqr⟩
    rcases Rs with _ | ⟨_ | _ | _ | _, Rt⟩
    · exact ⟨fun _ => rfl, imp_of_nand h0_ar hv⟩
    · have hq := of_all_qr hqr (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      exact ⟨fun _ => rfl, imp_of_nand hq.1.1.1 hv⟩
    · have hq := of_all_qr hqr (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      exact ⟨fun _ => rfl, imp_of_nand hq.1.1.2 hv⟩
    · have hq := of_all_qr hqr (evalR Rt)
      simp only [Bool.and_eq_true] at hq
      exact ⟨fun _ => rfl, imp_of_nand hq.1.2 hv⟩
    · exfalso
      have hq := of_all_qr hqr (evalR Rt)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
      simp only [ksMode, evalR, stepR] at hv
      rw [hq.2] at hv
      cases hv
  · refine ⟨(fun h => nomatch h), ?_⟩
    have hc := of_validKsPairs_ql_qr dfa_rtail_succ_checks k' p (evalR Rs)
    simp only [Bool.and_eq_true] at hc
    simp only [rtailKs, evalR, stepR, evalR_zeroRunsR]
    exact imp_of_nand hc.2 hv

theorem pushZeroL_ar_sound (Lt2 : List LTok) (qm : QR)
    (hv : validPushZeroLAR (evalL Lt2) qm = true) :
    canPushZeroL Lt2 = true ∧ validHub .mAR .k0 (evalL (pushZeroL Lt2)) qm = true := by
  rcases Lt2 with _ | ⟨_ | _ | _ | _, L3⟩
  · have hq := of_all_ql_qr dfa_pushZeroL_checks .q0 qm
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.1.1 hv⟩
  · have hq := of_all_ql_qr dfa_pushZeroL_checks (evalL L3) qm
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.1.2 hv⟩
  · have hq := of_all_ql_qr dfa_pushZeroL_checks (evalL L3) qm
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.1.2 hv⟩
  · have hq := of_all_ql_qr dfa_pushZeroL_checks (evalL L3) qm
    simp only [Bool.and_eq_true] at hq
    exact ⟨rfl, imp_of_nand hq.1.2 hv⟩
  · exfalso
    have hq := of_all_ql_qr dfa_pushZeroL_checks (evalL L3) qm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    simp only [evalL, stepL] at hv
    rw [hq.2] at hv
    cases hv

/-- Shared post-`l1` state dispatch from state `B` (`1`) for `.mCD` and `.mEL`. -/
def stepL1After (kt : ℕ) (Lt : List LTok) (Rs : List RTok) : SegState :=
  let rm := rtailKs kt Rs
  match Lt with
  | [] => (.mCD, 0, [], .r1 :: rm)
  | .l0 :: Lt2 => (.mAR, 0, pushZeroL Lt2, rm)
  | .l1 :: Lt2 => (.mCD, 0, .l0 :: Lt2, .r1 :: rm)
  | .l2 :: Lt2 => (.mCD, 0, .l1 :: Lt2, .r1 :: rm)
  | .l3 :: Lt2 => (.mCD, 0, .l2 :: Lt2, .r1 :: rm)

theorem stepL1After_sound (kt : ℕ) (Lt : List LTok) (Rs : List RTok)
    (hv : validL1Pop2 (ksMode kt) (evalL Lt) (evalR Rs) = true) :
    ValidSeg (stepL1After kt Lt Rs) ∧
      (((encLT Lt) <{{(1 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> encRT (zeroRunsR kt Rs)))
        [target_tm]⊢⁺ evalCfg (stepL1After kt Lt Rs)) := by
  rcases Lt with _ | ⟨z, Lt2⟩
  · have hc := of_all_kmod_ql_qr dfa_l1pop2_checks (ksMode kt) .q0 (evalR Rs)
    simp only [Bool.and_eq_true] at hc
    have hrt := imp_of_nand hc.1.1.1.1 hv
    rcases rt_cd0_sound kt .q0 Rs hrt with ⟨hcanR, hhub'⟩
    refine ⟨⟨(fun h => nomatch h), hhub'⟩, ?_⟩
    rw [one_cons_zeroRunsR kt Rs hcanR]
    dsimp only [stepL1After, evalCfg, oneRunsL, encLT, encRT]
    simpa only [zero_cons_default] using raw_B_0 default (encRT (rtailKs kt Rs))
  · cases z with
    | l0 =>
      have hc := of_all_kmod_ql_qr dfa_l1pop2_checks (ksMode kt) (evalL Lt2) (evalR Rs)
      simp only [Bool.and_eq_true] at hc
      have hrt := imp_of_nand hc.1.1.1.2 hv
      rcases rt_ar_sound kt (evalL Lt2) Rs hrt with ⟨hcanR, hpz⟩
      rcases pushZeroL_ar_sound Lt2 (evalR (rtailKs kt Rs)) hpz with ⟨hcanL, hhub'⟩
      refine ⟨⟨fun _ => rfl, hhub'⟩, ?_⟩
      rw [one_cons_zeroRunsR kt Rs hcanR]
      dsimp only [stepL1After, evalCfg, oneRunsL, encLT, encRT]
      rw [← zero_cons_encLT Lt2 hcanL]
      exact raw_B_1 (encLT Lt2) (encRT (rtailKs kt Rs))
    | l1 =>
      have hc := of_all_kmod_ql_qr dfa_l1pop2_checks (ksMode kt) (evalL Lt2) (evalR Rs)
      simp only [Bool.and_eq_true] at hc
      have hrt := imp_of_nand hc.1.1.2 hv
      rcases rt_cd0_sound kt (evalL (.l0 :: Lt2)) Rs hrt with ⟨hcanR, hhub'⟩
      refine ⟨⟨(fun h => nomatch h), hhub'⟩, ?_⟩
      rw [one_cons_zeroRunsR kt Rs hcanR]
      dsimp only [stepL1After, evalCfg, oneRunsL, encLT, encRT]
      exact raw_B_0 ((1 : Fin 2) >> encLT Lt2) (encRT (rtailKs kt Rs))
    | l2 =>
      have hc := of_all_kmod_ql_qr dfa_l1pop2_checks (ksMode kt) (evalL Lt2) (evalR Rs)
      simp only [Bool.and_eq_true] at hc
      have hrt := imp_of_nand hc.1.2 hv
      rcases rt_cd0_sound kt (evalL (.l1 :: Lt2)) Rs hrt with ⟨hcanR, hhub'⟩
      refine ⟨⟨(fun h => nomatch h), hhub'⟩, ?_⟩
      rw [one_cons_zeroRunsR kt Rs hcanR]
      dsimp only [stepL1After, evalCfg, oneRunsL, encLT, encRT]
      exact raw_B_0 ((0 : Fin 2) >> (1 : Fin 2) >> encLT Lt2) (encRT (rtailKs kt Rs))
    | l3 =>
      have hc := of_all_kmod_ql_qr dfa_l1pop2_checks (ksMode kt) (evalL Lt2) (evalR Rs)
      simp only [Bool.and_eq_true] at hc
      have hrt := imp_of_nand hc.2 hv
      rcases rt_cd0_sound kt (evalL (.l2 :: Lt2)) Rs hrt with ⟨hcanR, hhub'⟩
      refine ⟨⟨(fun h => nomatch h), hhub'⟩, ?_⟩
      rw [one_cons_zeroRunsR kt Rs hcanR]
      dsimp only [stepL1After, evalCfg, oneRunsL, encLT, encRT]
      exact raw_B_0 ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLT Lt2) (encRT (rtailKs kt Rs))

/-- Mode `.mCD` `00`-turnaround dispatch after sweeping `0^(kt+1)` back in state `D`. -/
def stepCD00 (kt : ℕ) (L2 : List LTok) (Rs : List RTok) : SegState :=
  match Rs with
  | .r1 :: Rt => (.mAR, 0, .l1 :: oneRunsL kt L2, pushOneR Rt)
  | .r2 :: Rt => (.mEL, kt + 3, L2, .r0 :: .r0 :: Rt)
  | .r3 :: Rt => (.mEL, kt + 3, L2, .r0 :: .r1 :: Rt)
  | _ => (.mAR, 0, [], [])

theorem cd00_r1_sound (kt : ℕ) (L2 : List LTok) (Rt : List RTok)
    (hv : validCD00 (ksMode kt) (evalL L2) (evalR (.r1 :: Rt)) = true) :
    canPushOneR Rt = true ∧
      validHub .mAR .k0 (evalL (.l1 :: oneRunsL kt L2)) (evalR (pushOneR Rt)) = true := by
  simp only [evalL, stepL, evalL_oneRunsL]
  rcases Rt with _ | ⟨_ | _ | _ | _, R2⟩
  · have hc := of_validKsPairs_ql_qr dfa_cd00_r1_checks kt (evalL L2) .s0
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, imp_of_nand hc.1.1.1.1 hv⟩
  · have hc := of_validKsPairs_ql_qr dfa_cd00_r1_checks kt (evalL L2) (evalR R2)
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, imp_of_nand hc.1.1.1.2 hv⟩
  · have hc := of_validKsPairs_ql_qr dfa_cd00_r1_checks kt (evalL L2) (evalR R2)
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, imp_of_nand hc.1.1.2 hv⟩
  · have hc := of_validKsPairs_ql_qr dfa_cd00_r1_checks kt (evalL L2) (evalR R2)
    simp only [Bool.and_eq_true] at hc
    exact ⟨rfl, imp_of_nand hc.1.2 hv⟩
  · exfalso
    have hc := of_validKsPairs_ql_qr dfa_cd00_r1_checks kt (evalL L2) (evalR R2)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [evalR, stepR] at hv
    rw [hc.2] at hv
    cases hv

theorem stepCD00_sound (kt : ℕ) (L2 : List LTok) (Rs : List RTok)
    (hv : validCD00 (ksMode kt) (evalL L2) (evalR Rs) = true) :
    ValidSeg (stepCD00 kt L2 Rs) ∧
      ((((0 : Fin 2) >> (0 : Fin 2) >> encLT L2) <{{(2 : Fin 6)}} encRT (zeroRunsR kt Rs))
        [target_tm]⊢⁺ evalCfg (stepCD00 kt L2 Rs)) := by
  have hstart :
      (((0 : Fin 2) >> (0 : Fin 2) >> encLT L2) <{{(2 : Fin 6)}} encRT (zeroRunsR kt Rs)) [target_tm]⊢⁺
        ((encLT (.l0 :: L2)) {{(3 : Fin 6)}}> encRT (zeroRunsR (kt + 1) Rs)) :=
    raw_CD_00_start (encLT L2) (encRT (zeroRunsR kt Rs))
  have hd :
      ((encLT (.l0 :: L2)) {{(3 : Fin 6)}}> encRT (zeroRunsR (kt + 1) Rs)) [target_tm]⊢*
        ((encLT (oneRunsL (kt + 2) L2)) {{(3 : Fin 6)}}> encRT Rs) := by
    have h0 := reach_D_zeros (kt + 1) (.l0 :: L2) Rs
    rwa [oneRunsL_succ_right] at h0
  have hmid := stepPlus_stepStar_stepPlus hstart hd
  rcases Rs with _ | ⟨tok, Rt⟩
  · exfalso
    have hc := of_all_kmod_ql_qr dfa_cd00_checks (ksMode kt) (evalL L2) .s0
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [evalR] at hv
    rw [hc.1.1.1] at hv
    cases hv
  · cases tok with
    | r0 =>
      exfalso
      have hc := of_all_kmod_ql_qr dfa_cd00_checks (ksMode kt) (evalL L2) (evalR Rt)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      simp only [evalR, stepR] at hv
      rw [hc.1.1.2] at hv
      cases hv
    | r1 =>
      rcases cd00_r1_sound kt L2 Rt hv with ⟨hcan, hhub'⟩
      refine ⟨⟨fun _ => rfl, hhub'⟩, stepPlus_trans hmid ?_⟩
      dsimp only [stepCD00, evalCfg, oneRunsL, encLT, encRT]
      rw [← one_cons_encRT Rt hcan]
      exact raw_D_r1 (encLT (oneRunsL kt L2)) (encRT Rt)
    | r2 =>
      have hc := of_all_kmod_ql_qr dfa_cd00_checks (ksMode kt) (evalL L2) (evalR Rt)
      simp only [Bool.and_eq_true] at hc
      have hhub' := imp_of_nand hc.1.2 hv
      refine ⟨⟨(fun h => nomatch h), ?_⟩, stepPlus_trans hmid ?_⟩
      · dsimp only [stepCD00, evalR, stepR]
        rw [ksMode_add3]
        exact hhub'
      · dsimp only [stepCD00, evalCfg, oneRunsL, encLT, encRT]
        exact raw_D_r2 (encLT (oneRunsL (kt + 2) L2)) (encRT Rt)
    | r3 =>
      have hc := of_all_kmod_ql_qr dfa_cd00_checks (ksMode kt) (evalL L2) (evalR Rt)
      simp only [Bool.and_eq_true] at hc
      have hhub' := imp_of_nand hc.2 hv
      refine ⟨⟨(fun h => nomatch h), ?_⟩, stepPlus_trans hmid ?_⟩
      · dsimp only [stepCD00, evalR, stepR]
        rw [ksMode_add3]
        exact hhub'
      · dsimp only [stepCD00, evalCfg, oneRunsL, encLT, encRT]
        exact raw_D_r3 (encLT (oneRunsL (kt + 2) L2)) (encRT Rt)

/-- Macro-step from `.mCD`. -/
def stepCD (k : ℕ) (Ls : List LTok) (Rs : List RTok) : SegState :=
  let sp := splitL0 k Ls
  match sp.2 with
  | .l1 :: Lt => stepL1After sp.1 Lt Rs
  | [] => stepCD00 sp.1 [] Rs
  | .l2 :: Lt => stepCD00 sp.1 (.l0 :: Lt) Rs
  | .l3 :: Lt => stepCD00 sp.1 (.l1 :: Lt) Rs
  | .l0 :: _ => (.mAR, 0, [], [])

theorem step_CD_sound (k : ℕ) (Ls : List LTok) (Rs : List RTok)
    (hv : ValidSeg (.mCD, k, Ls, Rs)) :
    ValidSeg (stepCD k Ls Rs) ∧
      ((evalCfg (.mCD, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepCD k Ls Rs)) := by
  have hsp := splitL0_cd_ok k Ls (evalR Rs) hv.2
  have hnl0 := not_l0_splitL0 k Ls
  have hlhs : evalCfg (.mCD, k, Ls, Rs) = ((encLT (oneRunsL k Ls)) <{{(2 : Fin 6)}} encRT Rs) := rfl
  rw [hlhs, ← oneRunsL_splitL0 k Ls]
  dsimp only [stepCD]
  set kt := (splitL0 k Ls).1
  set Lrem := (splitL0 k Ls).2
  have hsw := reach_C_ones kt Lrem Rs
  rcases Lrem with _ | ⟨z, Lt⟩
  · have hc := of_all_kmod_ql_qr dfa_cd_to_cd00_checks (ksMode kt) .q0 (evalR Rs)
    simp only [Bool.and_eq_true] at hc
    rcases stepCD00_sound kt [] Rs (imp_of_nand hc.1.1 hsp) with ⟨hvs, hp⟩
    refine ⟨hvs, stepStar_stepPlus_stepPlus hsw ?_⟩
    dsimp only [encLT] at hp ⊢
    simpa only [zero_cons_default] using hp
  · cases z with
    | l0 => exfalso; exact hnl0 Lt rfl
    | l1 =>
      have hc := of_all_kmod_ql_qr dfa_l0_l1_checks (ksMode kt) (evalL Lt) (evalR Rs)
      simp only [Bool.and_eq_true] at hc
      rcases stepL1After_sound kt Lt Rs (imp_of_nand hc.1.2 hsp) with ⟨hvs, hp⟩
      refine ⟨hvs, stepStar_stepPlus_stepPlus hsw (stepPlus_trans ?_ hp)⟩
      dsimp only [encLT]
      exact raw_CD_l1_to_B (encLT Lt) (encRT (zeroRunsR kt Rs))
    | l2 =>
      have hc := of_all_kmod_ql_qr dfa_cd_to_cd00_checks (ksMode kt) (evalL Lt) (evalR Rs)
      simp only [Bool.and_eq_true] at hc
      rcases stepCD00_sound kt (.l0 :: Lt) Rs (imp_of_nand hc.1.2 hsp) with ⟨hvs, hp⟩
      exact ⟨hvs, stepStar_stepPlus_stepPlus hsw hp⟩
    | l3 =>
      have hc := of_all_kmod_ql_qr dfa_cd_to_cd00_checks (ksMode kt) (evalL Lt) (evalR Rs)
      simp only [Bool.and_eq_true] at hc
      rcases stepCD00_sound kt (.l1 :: Lt) Rs (imp_of_nand hc.2 hsp) with ⟨hvs, hp⟩
      exact ⟨hvs, stepStar_stepPlus_stepPlus hsw hp⟩

/-- Macro-step from `.mEL` (`none` iff `Lrem` starts with `00`, reaching `F0` halt). -/
def stepEL (k : ℕ) (Ls : List LTok) (Rs : List RTok) : Option SegState :=
  let sp := splitL0 k Ls
  match sp.2 with
  | .l1 :: Lt => some (stepL1After sp.1 Lt Rs)
  | _ => none

theorem step_EL_sound (k : ℕ) (Ls : List LTok) (Rs : List RTok) (s' : SegState)
    (hv : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL k Ls Rs = some s') :
    ValidSeg s' ∧ ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ evalCfg s') := by
  have hsp := splitL0_el_ok k Ls (evalR Rs) hv.2
  have hlhs : evalCfg (.mEL, k, Ls, Rs) = ((encLT (oneRunsL k Ls)) <{{(4 : Fin 6)}} encRT Rs) := rfl
  rw [hlhs, ← oneRunsL_splitL0 k Ls]
  dsimp only [stepEL] at h
  set kt := (splitL0 k Ls).1
  set Lrem := (splitL0 k Ls).2
  have hsw := reach_E_ones kt Lrem Rs
  rcases Lrem with _ | ⟨z, Lt⟩
  · simp at h
  · cases z with
    | l0 | l2 | l3 => simp at h
    | l1 =>
      simp only [Option.some.injEq] at h
      subst h
      have hc := of_all_kmod_ql_qr dfa_l0_l1_checks (ksMode kt) (evalL Lt) (evalR Rs)
      simp only [Bool.and_eq_true] at hc
      rcases stepL1After_sound kt Lt Rs (imp_of_nand hc.2 hsp) with ⟨hvs, hp⟩
      refine ⟨hvs, stepStar_stepPlus_stepPlus hsw (stepPlus_trans ?_ hp)⟩
      dsimp only [encLT]
      exact raw_EL_l1_to_B (encLT Lt) (encRT (zeroRunsR kt Rs))

theorem step_EL_halts (k : ℕ) (Ls : List LTok) (Rs : List RTok)
    (_ : ValidSeg (.mEL, k, Ls, Rs)) (h : stepEL k Ls Rs = none) :
    ∃ cfg', ((evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  have hnl0 := not_l0_splitL0 k Ls
  have hlhs : evalCfg (.mEL, k, Ls, Rs) = ((encLT (oneRunsL k Ls)) <{{(4 : Fin 6)}} encRT Rs) := rfl
  rw [hlhs, ← oneRunsL_splitL0 k Ls]
  dsimp only [stepEL] at h
  set kt := (splitL0 k Ls).1
  set Lrem := (splitL0 k Ls).2
  have hsw := reach_E_ones kt Lrem Rs
  rcases Lrem with _ | ⟨z, Lt⟩
  · refine ⟨((0 : Fin 2) >> default) <{{(5 : Fin 6)}} ((1 : Fin 2) >> encRT (zeroRunsR kt Rs)),
      stepStar_stepPlus_stepPlus hsw ?_, by simp [step, target_tm]⟩
    dsimp only [encLT]
    simpa only [zero_cons_default] using raw_EL_00_halt default (encRT (zeroRunsR kt Rs))
  · cases z with
    | l0 => exfalso; exact hnl0 Lt rfl
    | l1 => simp at h
    | l2 =>
      refine ⟨((0 : Fin 2) >> (1 : Fin 2) >> encLT Lt) <{{(5 : Fin 6)}}
          ((1 : Fin 2) >> encRT (zeroRunsR kt Rs)),
        stepStar_stepPlus_stepPlus hsw ?_, by simp [step, target_tm]⟩
      dsimp only [encLT]
      exact raw_EL_00_halt ((1 : Fin 2) >> encLT Lt) (encRT (zeroRunsR kt Rs))
    | l3 =>
      refine ⟨((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encLT Lt) <{{(5 : Fin 6)}}
          ((1 : Fin 2) >> encRT (zeroRunsR kt Rs)),
        stepStar_stepPlus_stepPlus hsw ?_, by simp [step, target_tm]⟩
      dsimp only [encLT]
      exact raw_EL_00_halt ((0 : Fin 2) >> (1 : Fin 2) >> encLT Lt) (encRT (zeroRunsR kt Rs))

/-- Macro-transition function on `SegState`. -/
def stepMacro (s : SegState) : Option SegState :=
  match s.1 with
  | .mAR => some (stepARLoop s.2.2.1 s.2.2.2)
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

end BusyBeaver.M_1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_HHH0LB
