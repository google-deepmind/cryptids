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
public import BusyBeaver.Calculi.ProofKit

/-!
# Busy Beaver Machine `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`, `BusyBeaver.ProofKit`
and defines `target_tm` for `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LFHHH_1LA0LE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

open scoped BusyBeaver.ProofKit

set_option maxHeartbeats 800000

/-! ## 1. Segmented Modes, Stack Encodings, and Bilateral `NoFactor` -/

inductive SegMode where
  | mB0
  | mB1
  | mB2
  | mDR
  | mDL
  | mEL
deriving DecidableEq

inductive LFrame where
  | f1 (d : ℕ)
  | f2 (d : ℕ)
deriving DecidableEq

abbrev SegState := SegMode × List LFrame × List ℕ

def modeOf (s : SegState) : SegMode := s.1

def z1Word : ℕ → List (Fin 2)
  | 0 => [0, 1]
  | d + 1 => 0 :: z1Word d

def z2Word : ℕ → List (Fin 2)
  | 0 => [0, 1, 1]
  | d + 1 => 0 :: z2Word d

def encLFrame : LFrame → List (Fin 2)
  | .f1 d => z1Word d
  | .f2 d => z2Word d

abbrev encL : List LFrame → ListBlank (Fin 2) :=
  WordRunStack.encWords encLFrame

def segsL : SegState → List (SegRegionKind (Fin 2))
  | (.mB1, L, _) => [.gadget [1], .finWord (L.map encLFrame)]
  | (.mB2, L, _) => [.gadget [1, 1], .finWord (L.map encLFrame)]
  | (_, L, _) => [.finWord (L.map encLFrame)]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map WordRunStack.oneWord)]

def evalSegCfg : SegMode → List LFrame → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mB0, L, R => (encL L) {{1}}> (WordRunStack.encOne R).tail
  | .mB1, L, R => ((1 : Fin 2) >> encL L) {{1}}> (WordRunStack.encOne R).tail
  | .mB2, L, R => ((1 : Fin 2) >> (1 : Fin 2) >> encL L) {{1}}> (WordRunStack.encOne R).tail
  | .mDR, L, R => (encL L) {{3}}> (WordRunStack.encOne R).tail
  | .mDL, L, R => (encL L) <{{3}} (WordRunStack.encOne R)
  | .mEL, L, R => (encL L) <{{4}} (WordRunStack.encOne R)

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = WordRunStack.encOne s.2.2 :=
  WordRunStack.evalSegmentedHalf_oneWord s.2.2

theorem evalSegmentedHalf_segsL_mB1 (L : List LFrame) (R : List ℕ) :
    evalSegmentedHalf (segsL (.mB1, L, R)) = (1 : Fin 2) >> encL L := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  rw [WordRunStack.evalSegRegion_finWord_map encLFrame L default]
  rfl

theorem evalSegmentedHalf_segsL_mB2 (L : List LFrame) (R : List ℕ) :
    evalSegmentedHalf (segsL (.mB2, L, R)) = (1 : Fin 2) >> (1 : Fin 2) >> encL L := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion]
  rw [WordRunStack.evalSegRegion_finWord_map encLFrame L default]
  rfl

theorem encL_nth_zero : ∀ L : List LFrame, (encL L).nth 0 = 0
  | [] => WordRunStack.nth_default 0
  | .f1 0 :: _ => WordRunStack.nth_cons_zero (0 : Fin 2) _
  | .f1 (_ + 1) :: _ => WordRunStack.nth_cons_zero (0 : Fin 2) _
  | .f2 0 :: _ => WordRunStack.nth_cons_zero (0 : Fin 2) _
  | .f2 (_ + 1) :: _ => WordRunStack.nth_cons_zero (0 : Fin 2) _

theorem noFactor_111_zero_cons {t : ListBlank (Fin 2)}
    (ht : WordRunStack.NoFactor [1, 1, 1] t) :
    WordRunStack.NoFactor [1, 1, 1] ((0 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 0 t ht 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_111_one_of_nth0 {t : ListBlank (Fin 2)}
    (ht : WordRunStack.NoFactor [1, 1, 1] t) (h0 : t.nth 0 = 0) :
    WordRunStack.NoFactor [1, 1, 1] ((1 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 t ht 1 (by decide)
    (by rw [WordRunStack.nth_cons_one, h0]; decide)

theorem noFactor_111_two_ones_of_nth0 {t : ListBlank (Fin 2)}
    (ht : WordRunStack.NoFactor [1, 1, 1] t) (h0 : t.nth 0 = 0) :
    WordRunStack.NoFactor [1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> t) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1] 1 ((1 : Fin 2) >> t)
    (noFactor_111_one_of_nth0 ht h0) 2 (by decide)
    (by rw [WordRunStack.nth_cons_two, WordRunStack.nth_cons_one, h0]; decide)

theorem noFactor_111_z1Word : ∀ (d : ℕ) {t : ListBlank (Fin 2)},
    WordRunStack.NoFactor [1, 1, 1] t → t.nth 0 = 0 →
      WordRunStack.NoFactor [1, 1, 1] (z1Word d +> t)
  | 0, _, ht, h0 => noFactor_111_zero_cons (noFactor_111_one_of_nth0 ht h0)
  | d + 1, _, ht, h0 => noFactor_111_zero_cons (noFactor_111_z1Word d ht h0)

theorem noFactor_111_z2Word : ∀ (d : ℕ) {t : ListBlank (Fin 2)},
    WordRunStack.NoFactor [1, 1, 1] t → t.nth 0 = 0 →
      WordRunStack.NoFactor [1, 1, 1] (z2Word d +> t)
  | 0, _, ht, h0 => noFactor_111_zero_cons (noFactor_111_two_ones_of_nth0 ht h0)
  | d + 1, _, ht, h0 => noFactor_111_zero_cons (noFactor_111_z2Word d ht h0)

theorem noFactor_111_encL : ∀ L : List LFrame, WordRunStack.NoFactor [1, 1, 1] (encL L)
  | [] => WordRunStack.noFactor_default [1, 1, 1] 0 (by decide) (by decide)
  | .f1 d :: L => noFactor_111_z1Word d (noFactor_111_encL L) (encL_nth_zero L)
  | .f2 d :: L => noFactor_111_z2Word d (noFactor_111_encL L) (encL_nth_zero L)

/-! ## 2. Finite Subshift Invariant (`AbsL`, `AbsR`, `ValidSeg`) -/

inductive AbsL where
  | endL
  | a01 | a02
  | a11 | a12
  | a21 | a22
  | a31 | a32
  | a41 | a42
  | a51 | a52
deriving DecidableEq

inductive AbsR where
  | endR
  | r0 | r1 | r2 | r3 | r4 | r5
deriving DecidableEq

def flipL1 : AbsL → AbsL
  | .a41 => .a51
  | _ => .a41

def flipL2 : AbsL → AbsL
  | .a42 => .a52
  | _ => .a42

def absD1Tail : ℕ → AbsL
  | 0 => .a41
  | k + 1 => flipL1 (absD1Tail k)

def absD2Tail : ℕ → AbsL
  | 0 => .a42
  | k + 1 => flipL2 (absD2Tail k)

def absD1 : ℕ → AbsL
  | 0 => .a01
  | 1 => .a11
  | 2 => .a21
  | 3 => .a31
  | k + 4 => absD1Tail k

def absD2 : ℕ → AbsL
  | 0 => .a02
  | 1 => .a12
  | 2 => .a22
  | 3 => .a32
  | k + 4 => absD2Tail k

def absLFrame : LFrame → AbsL
  | .f1 d => absD1 d
  | .f2 d => absD2 d

def flipR : AbsR → AbsR
  | .r4 => .r5
  | _ => .r4

def absRTail : ℕ → AbsR
  | 0 => .r4
  | k + 1 => flipR (absRTail k)

def absRTok : ℕ → AbsR
  | 0 => .r0
  | 1 => .r1
  | 2 => .r2
  | 3 => .r3
  | k + 4 => absRTail k

def absIncL : AbsL → AbsL
  | .endL => .endL
  | .a01 => .a11
  | .a02 => .a12
  | .a11 => .a21
  | .a12 => .a22
  | .a21 => .a31
  | .a22 => .a32
  | .a31 => .a41
  | .a32 => .a42
  | .a41 => .a51
  | .a42 => .a52
  | .a51 => .a41
  | .a52 => .a42

def absIncR : AbsR → AbsR
  | .endR => .r0
  | .r0 => .r1
  | .r1 => .r2
  | .r2 => .r3
  | .r3 => .r4
  | .r4 => .r5
  | .r5 => .r4

def lAdj : AbsL → AbsL → Bool
  | .endL => fun _ => false
  | .a01 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a02 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a11 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a12 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a21 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a22 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a31 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a32 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a41 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a31 | .a51 => true | _ => false
  | .a42 => fun | .endL | .a01 | .a11 | .a21 | .a31 | .a41 | .a51 => true | _ => false
  | .a51 => fun | .endL | .a01 | .a02 | .a11 | .a12 | .a31 | .a51 => true | _ => false
  | .a52 => fun | .endL | .a01 | .a11 | .a21 | .a31 | .a41 | .a51 => true | _ => false

inductive RPred where
  | rFalse
  | rp0
  | rp1
  | rp2
  | rp3
  | rp4
  | rp5
  | rp6
  | rp7
  | rp8
  | rp9
  | rp10
  | rp11
  | rp12
  | rp13
  | rp14
  | rp15
  | rp16
  | rp17
  | rp18
  | rp19
  | rp20
  | rp21
  | rp22
  | rp23
  | rp24
  | rp25
  | rp26
  | rp27
  | rp28
  | rp29
  | rp30
  | rp31
  | rp32
  | rp33
  | rp34
  | rp35
  | rp36
  | rp37
deriving DecidableEq

def evalRP0 : AbsR → AbsR → Bool
  | .endR => fun | .endR => true | _ => false
  | .r0 => fun _ => false
  | .r1 => fun _ => false
  | .r2 => fun _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP1 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 => true | _ => false
  | .r1 => fun _ => false
  | .r2 => fun _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP2 : AbsR → AbsR → Bool
  | .endR => fun | .endR => true | _ => false
  | .r0 => fun | .endR | .r0 => true | _ => false
  | .r1 => fun _ => false
  | .r2 => fun _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP3 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r1 => fun _ => false
  | .r2 => fun _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP4 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .endR | .r0 | .r1 | .r3 => true | _ => false
  | .r1 => fun _ => false
  | .r2 => fun _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP5 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun | .endR | .r0 | .r1 | .r3 => true | _ => false
  | .r2 => fun _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP6 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r2 => true | _ => false
  | .r1 => fun _ => false
  | .r2 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP7 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r2 => true | _ => false
  | .r1 => fun _ => false
  | .r2 => fun | .endR | .r0 | .r1 | .r3 => true | _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP8 : AbsR → AbsR → Bool
  | .endR => fun | .endR => true | _ => false
  | .r0 => fun _ => false
  | .r1 => fun | .r0 | .r2 => true | _ => false
  | .r2 => fun _ => false
  | .r3 => fun | .endR | .r0 | .r1 | .r3 => true | _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP9 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun _ => false
  | .r2 => fun _ => true
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP10 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r1 | .r2 | .r3 | .r4 | .r5 => true | _ => false
  | .r1 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r2 => fun _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP11 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => true
  | .r1 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r2 => fun _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP12 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r2 => true | _ => false
  | .r1 => fun | .r0 | .r1 | .r2 | .r3 | .r4 | .r5 => true | _ => false
  | .r2 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP13 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r2 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r3 => fun _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP14 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun | .r0 | .r2 => true | _ => false
  | .r2 => fun _ => true
  | .r3 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP15 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r1 | .r2 | .r4 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => false
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP16 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r1 | .r2 | .r4 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => false
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP17 : AbsR → AbsR → Bool
  | .endR => fun | .endR => true | _ => false
  | .r0 => fun | .r0 | .r1 | .r2 | .r4 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => false
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => false

def evalRP18 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun | .r0 | .r2 => true | _ => false
  | .r2 => fun _ => true
  | .r3 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r4 => fun _ => true
  | .r5 => fun _ => false

def evalRP19 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => true
  | .r1 => fun _ => false
  | .r2 => fun _ => true
  | .r3 => fun _ => false
  | .r4 => fun _ => true
  | .r5 => fun _ => false

def evalRP20 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => true
  | .r3 => fun _ => false
  | .r4 => fun _ => true
  | .r5 => fun _ => false

def evalRP21 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => false
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => true

def evalRP22 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun _ => false
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => true

def evalRP23 : AbsR → AbsR → Bool
  | .endR => fun | .endR => true | _ => false
  | .r0 => fun _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => false
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => true

def evalRP24 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => true
  | .r3 => fun _ => false
  | .r4 => fun _ => true
  | .r5 => fun _ => false

def evalRP25 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .endR | .r0 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => true
  | .r3 => fun _ => false
  | .r4 => fun _ => true
  | .r5 => fun _ => false

def evalRP26 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun | .r0 | .r2 => true | _ => false
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => true

def evalRP27 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => true
  | .r1 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r2 => fun _ => true
  | .r3 => fun _ => false
  | .r4 => fun _ => true
  | .r5 => fun _ => false

def evalRP28 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => false
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => true

def evalRP29 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r2 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun | .r0 | .r1 | .r3 => true | _ => false
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => true

def evalRP30 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => true
  | .r1 => fun _ => true
  | .r2 => fun _ => false
  | .r3 => fun _ => true
  | .r4 => fun _ => false
  | .r5 => fun _ => true

def evalRP31 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun _ => false
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => true
  | .r5 => fun _ => true

def evalRP32 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => false
  | .r1 => fun | .r0 | .r2 => true | _ => false
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => true
  | .r5 => fun _ => true

def evalRP33 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .endR => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => true
  | .r5 => fun _ => true

def evalRP34 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => true
  | .r5 => fun _ => true

def evalRP35 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun | .r0 | .r2 => true | _ => false
  | .r1 => fun _ => true
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => true
  | .r5 => fun _ => true

def evalRP36 : AbsR → AbsR → Bool
  | .endR => fun _ => false
  | .r0 => fun _ => true
  | .r1 => fun _ => true
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => true
  | .r5 => fun _ => true

def evalRP37 : AbsR → AbsR → Bool
  | .endR => fun | .endR => true | _ => false
  | .r0 => fun _ => true
  | .r1 => fun _ => true
  | .r2 => fun _ => true
  | .r3 => fun _ => true
  | .r4 => fun _ => true
  | .r5 => fun _ => true

def evalRPred : RPred → AbsR → AbsR → Bool
  | .rFalse => fun _ _ => false
  | .rp0 => evalRP0
  | .rp1 => evalRP1
  | .rp2 => evalRP2
  | .rp3 => evalRP3
  | .rp4 => evalRP4
  | .rp5 => evalRP5
  | .rp6 => evalRP6
  | .rp7 => evalRP7
  | .rp8 => evalRP8
  | .rp9 => evalRP9
  | .rp10 => evalRP10
  | .rp11 => evalRP11
  | .rp12 => evalRP12
  | .rp13 => evalRP13
  | .rp14 => evalRP14
  | .rp15 => evalRP15
  | .rp16 => evalRP16
  | .rp17 => evalRP17
  | .rp18 => evalRP18
  | .rp19 => evalRP19
  | .rp20 => evalRP20
  | .rp21 => evalRP21
  | .rp22 => evalRP22
  | .rp23 => evalRP23
  | .rp24 => evalRP24
  | .rp25 => evalRP25
  | .rp26 => evalRP26
  | .rp27 => evalRP27
  | .rp28 => evalRP28
  | .rp29 => evalRP29
  | .rp30 => evalRP30
  | .rp31 => evalRP31
  | .rp32 => evalRP32
  | .rp33 => evalRP33
  | .rp34 => evalRP34
  | .rp35 => evalRP35
  | .rp36 => evalRP36
  | .rp37 => evalRP37

def seenClass_mB0 : AbsL → AbsL → RPred
  | .endL => fun _ => .rFalse
  | .a01 => fun | .endL => .rp12 | .a01 => .rp12 | .a02 => .rp12 | .a11 => .rp12 | .a12 => .rp12 | .a21 => .rp12 | .a31 => .rp12 | .a41 => .rp12 | .a51 => .rp12 | _ => .rFalse
  | .a02 => fun | .endL => .rp12 | .a01 => .rp12 | .a02 => .rp12 | .a11 => .rp12 | .a12 => .rp12 | .a21 => .rp12 | .a31 => .rp12 | .a41 => .rp12 | .a51 => .rp12 | _ => .rFalse
  | .a11 => fun | .endL => .rp5 | .a01 => .rp36 | .a02 => .rp36 | .a11 => .rp36 | .a12 => .rp30 | .a21 => .rp11 | .a31 => .rp36 | .a41 => .rp11 | .a51 => .rp36 | _ => .rFalse
  | .a12 => fun | .endL => .rp27 | .a01 => .rp27 | .a02 => .rp11 | .a11 => .rp27 | .a12 => .rp11 | .a21 => .rp27 | .a31 => .rp27 | .a41 => .rp27 | .a51 => .rp27 | _ => .rFalse
  | .a21 => fun | .endL => .rp3 | .a01 => .rp3 | .a02 => .rp3 | .a11 => .rp3 | .a12 => .rp3 | .a21 => .rp3 | .a31 => .rp3 | .a41 => .rp3 | .a51 => .rp3 | _ => .rFalse
  | .a22 => fun | .endL => .rp3 | .a01 => .rp3 | .a02 => .rp3 | .a11 => .rp3 | .a12 => .rp3 | .a21 => .rp3 | .a31 => .rp3 | .a41 => .rp3 | .a51 => .rp3 | _ => .rFalse
  | .a31 => fun | .endL => .rp0 | .a01 => .rp37 | .a02 => .rp37 | .a11 => .rp37 | .a12 => .rp23 | .a31 => .rp37 | .a51 => .rp37 | _ => .rFalse
  | .a32 => fun | .endL => .rp19 | .a01 => .rp19 | .a11 => .rp19 | .a21 => .rp19 | .a31 => .rp19 | .a41 => .rp19 | .a51 => .rp19 | _ => .rFalse
  | .a41 => fun _ => .rFalse
  | .a42 => fun _ => .rFalse
  | .a51 => fun | .a01 => .rp37 | .a02 => .rp37 | .a11 => .rp37 | .a12 => .rp23 | .a31 => .rp37 | .a51 => .rp37 | _ => .rFalse
  | .a52 => fun | .endL => .rp19 | .a01 => .rp19 | .a11 => .rp19 | .a21 => .rp19 | .a31 => .rp19 | .a41 => .rp19 | .a51 => .rp19 | _ => .rFalse

def seenClass_mB1 : AbsL → AbsL → RPred
  | .endL => fun | .endL => .rp8 | _ => .rFalse
  | .a01 => fun | .endL => .rp32 | .a01 => .rp32 | .a02 => .rp32 | .a11 => .rp32 | .a12 => .rp32 | .a21 => .rp32 | .a31 => .rp32 | .a41 => .rp32 | .a51 => .rp32 | _ => .rFalse
  | .a02 => fun | .endL => .rp31 | .a01 => .rp31 | .a02 => .rp31 | .a11 => .rp31 | .a12 => .rp31 | .a21 => .rp31 | .a31 => .rp31 | .a41 => .rp31 | .a51 => .rp31 | _ => .rFalse
  | .a11 => fun | .endL => .rp26 | .a01 => .rp32 | .a02 => .rp32 | .a11 => .rp32 | .a12 => .rp32 | .a21 => .rp22 | .a31 => .rp32 | .a41 => .rp22 | .a51 => .rp32 | _ => .rFalse
  | .a12 => fun | .endL => .rp22 | .a01 => .rp22 | .a02 => .rp22 | .a11 => .rp22 | .a12 => .rp22 | .a21 => .rp22 | .a31 => .rp22 | .a41 => .rp22 | .a51 => .rp22 | _ => .rFalse
  | .a21 => fun | .endL => .rp14 | .a01 => .rp14 | .a02 => .rp14 | .a11 => .rp14 | .a12 => .rp14 | .a21 => .rp9 | .a31 => .rp14 | .a41 => .rp9 | .a51 => .rp14 | _ => .rFalse
  | .a22 => fun _ => .rFalse
  | .a31 => fun | .endL => .rp14 | .a01 => .rp32 | .a02 => .rp32 | .a11 => .rp32 | .a12 => .rp32 | .a31 => .rp32 | .a51 => .rp32 | _ => .rFalse
  | .a32 => fun _ => .rFalse
  | .a41 => fun | .endL => .rp14 | .a01 => .rp14 | .a02 => .rp14 | .a11 => .rp14 | .a12 => .rp14 | .a31 => .rp14 | .a51 => .rp14 | _ => .rFalse
  | .a42 => fun _ => .rFalse
  | .a51 => fun | .endL => .rp14 | .a01 => .rp32 | .a02 => .rp32 | .a11 => .rp32 | .a12 => .rp32 | .a31 => .rp32 | .a51 => .rp32 | _ => .rFalse
  | .a52 => fun _ => .rFalse

def seenClass_mB2 : AbsL → AbsL → RPred
  | .endL => fun | .endL => .rp18 | _ => .rFalse
  | .a01 => fun | .endL => .rp18 | .a01 => .rp18 | .a02 => .rp18 | .a11 => .rp18 | .a12 => .rp18 | .a21 => .rp18 | .a31 => .rp18 | .a41 => .rp18 | .a51 => .rp18 | _ => .rFalse
  | .a02 => fun | .endL => .rp14 | .a01 => .rp14 | .a02 => .rp14 | .a11 => .rp14 | .a12 => .rp14 | .a21 => .rp14 | .a31 => .rp14 | .a41 => .rp14 | .a51 => .rp14 | _ => .rFalse
  | .a11 => fun | .endL => .rp18 | .a01 => .rp18 | .a02 => .rp18 | .a11 => .rp18 | .a12 => .rp18 | .a21 => .rp18 | .a31 => .rp18 | .a41 => .rp18 | .a51 => .rp18 | _ => .rFalse
  | .a12 => fun | .endL => .rp14 | .a01 => .rp14 | .a02 => .rp14 | .a11 => .rp14 | .a12 => .rp14 | .a21 => .rp14 | .a31 => .rp14 | .a41 => .rp14 | .a51 => .rp14 | _ => .rFalse
  | .a21 => fun | .endL => .rp18 | .a01 => .rp18 | .a02 => .rp18 | .a11 => .rp18 | .a12 => .rp18 | .a21 => .rp18 | .a31 => .rp18 | .a41 => .rp18 | .a51 => .rp18 | _ => .rFalse
  | .a22 => fun _ => .rFalse
  | .a31 => fun | .endL => .rp18 | .a01 => .rp18 | .a02 => .rp18 | .a11 => .rp18 | .a12 => .rp18 | .a21 => .rp18 | .a31 => .rp18 | .a41 => .rp18 | .a51 => .rp18 | _ => .rFalse
  | .a32 => fun _ => .rFalse
  | .a41 => fun | .endL => .rp18 | .a01 => .rp18 | .a02 => .rp18 | .a11 => .rp18 | .a12 => .rp18 | .a31 => .rp18 | .a51 => .rp18 | _ => .rFalse
  | .a42 => fun _ => .rFalse
  | .a51 => fun | .endL => .rp18 | .a01 => .rp18 | .a02 => .rp18 | .a11 => .rp18 | .a12 => .rp18 | .a31 => .rp18 | .a51 => .rp18 | _ => .rFalse
  | .a52 => fun _ => .rFalse

def seenClass_mDR : AbsL → AbsL → RPred
  | .endL => fun _ => .rFalse
  | .a01 => fun | .endL => .rp7 | .a01 => .rp35 | .a02 => .rp34 | .a11 => .rp35 | .a12 => .rp24 | .a21 => .rp13 | .a31 => .rp35 | .a41 => .rp13 | .a51 => .rp35 | _ => .rFalse
  | .a02 => fun | .endL => .rp29 | .a01 => .rp29 | .a02 => .rp13 | .a11 => .rp29 | .a12 => .rp13 | .a21 => .rp29 | .a31 => .rp29 | .a41 => .rp29 | .a51 => .rp29 | _ => .rFalse
  | .a11 => fun | .endL => .rp10 | .a01 => .rp10 | .a02 => .rp10 | .a11 => .rp10 | .a12 => .rp10 | .a21 => .rp10 | .a31 => .rp10 | .a41 => .rp10 | .a51 => .rp10 | _ => .rFalse
  | .a12 => fun | .endL => .rp10 | .a01 => .rp10 | .a02 => .rp10 | .a11 => .rp10 | .a12 => .rp10 | .a21 => .rp10 | .a31 => .rp10 | .a41 => .rp10 | .a51 => .rp10 | _ => .rFalse
  | .a21 => fun | .endL => .rp4 | .a01 => .rp36 | .a02 => .rp36 | .a11 => .rp36 | .a12 => .rp19 | .a21 => .rp3 | .a31 => .rp36 | .a41 => .rp3 | .a51 => .rp36 | _ => .rFalse
  | .a22 => fun | .endL => .rp28 | .a01 => .rp28 | .a02 => .rp3 | .a11 => .rp28 | .a12 => .rp3 | .a21 => .rp28 | .a31 => .rp28 | .a41 => .rp28 | .a51 => .rp28 | _ => .rFalse
  | .a31 => fun | .endL => .rp1 | .a01 => .rp1 | .a02 => .rp1 | .a11 => .rp1 | .a12 => .rp1 | .a21 => .rp1 | .a31 => .rp1 | .a41 => .rp1 | .a51 => .rp1 | _ => .rFalse
  | .a32 => fun _ => .rFalse
  | .a41 => fun | .endL => .rp1 | .a01 => .rp36 | .a02 => .rp36 | .a11 => .rp36 | .a12 => .rp19 | .a31 => .rp36 | .a51 => .rp36 | _ => .rFalse
  | .a42 => fun | .endL => .rp21 | .a01 => .rp21 | .a11 => .rp21 | .a21 => .rp21 | .a31 => .rp21 | .a41 => .rp21 | .a51 => .rp21 | _ => .rFalse
  | .a51 => fun | .endL => .rp1 | .a01 => .rp1 | .a02 => .rp1 | .a11 => .rp1 | .a12 => .rp1 | .a31 => .rp1 | .a51 => .rp1 | _ => .rFalse
  | .a52 => fun _ => .rFalse

def seenClass_mDL : AbsL → AbsL → RPred
  | .endL => fun _ => .rFalse
  | .a01 => fun | .endL => .rp17 | .a01 => .rp16 | .a02 => .rp16 | .a11 => .rp16 | .a12 => .rp16 | .a21 => .rp15 | .a31 => .rp16 | .a41 => .rp15 | .a51 => .rp16 | _ => .rFalse
  | .a02 => fun | .endL => .rp15 | .a01 => .rp15 | .a02 => .rp15 | .a11 => .rp15 | .a12 => .rp15 | .a21 => .rp15 | .a31 => .rp15 | .a41 => .rp15 | .a51 => .rp15 | _ => .rFalse
  | .a11 => fun | .a01 => .rp36 | .a02 => .rp36 | .a11 => .rp36 | .a12 => .rp33 | .a21 => .rp33 | .a31 => .rp36 | .a41 => .rp33 | .a51 => .rp36 | _ => .rFalse
  | .a12 => fun | .endL => .rp36 | .a01 => .rp36 | .a02 => .rp33 | .a11 => .rp36 | .a12 => .rp33 | .a21 => .rp36 | .a31 => .rp36 | .a41 => .rp36 | .a51 => .rp36 | _ => .rFalse
  | .a21 => fun | .endL => .rp25 | .a01 => .rp25 | .a02 => .rp25 | .a11 => .rp25 | .a12 => .rp25 | .a21 => .rp20 | .a31 => .rp25 | .a41 => .rp20 | .a51 => .rp25 | _ => .rFalse
  | .a22 => fun | .endL => .rp20 | .a01 => .rp20 | .a02 => .rp20 | .a11 => .rp20 | .a12 => .rp20 | .a21 => .rp20 | .a31 => .rp20 | .a41 => .rp20 | .a51 => .rp20 | _ => .rFalse
  | .a31 => fun | .a01 => .rp37 | .a02 => .rp37 | .a11 => .rp37 | .a12 => .rp0 | .a21 => .rp0 | .a31 => .rp37 | .a41 => .rp0 | .a51 => .rp37 | _ => .rFalse
  | .a32 => fun | .endL => .rp37 | .a01 => .rp37 | .a02 => .rp0 | .a11 => .rp37 | .a12 => .rp0 | .a21 => .rp37 | .a31 => .rp37 | .a41 => .rp37 | .a51 => .rp37 | _ => .rFalse
  | .a41 => fun | .endL => .rp2 | .a01 => .rp2 | .a02 => .rp2 | .a11 => .rp2 | .a12 => .rp2 | .a31 => .rp2 | .a51 => .rp2 | _ => .rFalse
  | .a42 => fun _ => .rFalse
  | .a51 => fun | .a01 => .rp37 | .a02 => .rp37 | .a11 => .rp37 | .a31 => .rp37 | .a51 => .rp37 | _ => .rFalse
  | .a52 => fun | .endL => .rp37 | .a01 => .rp37 | .a11 => .rp37 | .a21 => .rp37 | .a31 => .rp37 | .a41 => .rp37 | .a51 => .rp37 | _ => .rFalse

def seenClass_mEL : AbsL → AbsL → RPred
  | .endL => fun | .endL => .rp6 | _ => .rFalse
  | .a01 => fun | .endL => .rp6 | .a01 => .rp6 | .a02 => .rp6 | .a11 => .rp6 | .a12 => .rp6 | .a21 => .rp6 | .a31 => .rp6 | .a41 => .rp6 | .a51 => .rp6 | _ => .rFalse
  | .a02 => fun | .endL => .rp6 | .a01 => .rp6 | .a02 => .rp6 | .a11 => .rp6 | .a12 => .rp6 | .a21 => .rp6 | .a31 => .rp6 | .a41 => .rp6 | .a51 => .rp6 | _ => .rFalse
  | .a11 => fun | .endL => .rp6 | .a01 => .rp6 | .a02 => .rp6 | .a11 => .rp6 | .a12 => .rp6 | .a21 => .rp6 | .a31 => .rp6 | .a41 => .rp6 | .a51 => .rp6 | _ => .rFalse
  | .a12 => fun | .endL => .rp6 | .a01 => .rp6 | .a02 => .rp6 | .a11 => .rp6 | .a12 => .rp6 | .a21 => .rp6 | .a31 => .rp6 | .a41 => .rp6 | .a51 => .rp6 | _ => .rFalse
  | .a21 => fun | .endL => .rp6 | .a01 => .rp6 | .a02 => .rp6 | .a11 => .rp6 | .a12 => .rp6 | .a21 => .rp6 | .a31 => .rp6 | .a41 => .rp6 | .a51 => .rp6 | _ => .rFalse
  | .a22 => fun _ => .rFalse
  | .a31 => fun | .endL => .rp6 | .a01 => .rp6 | .a02 => .rp6 | .a11 => .rp6 | .a12 => .rp6 | .a21 => .rp6 | .a31 => .rp6 | .a41 => .rp6 | .a51 => .rp6 | _ => .rFalse
  | .a32 => fun _ => .rFalse
  | .a41 => fun | .endL => .rp6 | .a01 => .rp6 | .a02 => .rp6 | .a11 => .rp6 | .a12 => .rp6 | .a31 => .rp6 | .a51 => .rp6 | _ => .rFalse
  | .a42 => fun _ => .rFalse
  | .a51 => fun | .endL => .rp6 | .a01 => .rp6 | .a02 => .rp6 | .a11 => .rp6 | .a12 => .rp6 | .a31 => .rp6 | .a51 => .rp6 | _ => .rFalse
  | .a52 => fun _ => .rFalse

def seenClass : SegMode → AbsL → AbsL → RPred
  | .mB0 => seenClass_mB0
  | .mB1 => seenClass_mB1
  | .mB2 => seenClass_mB2
  | .mDR => seenClass_mDR
  | .mDL => seenClass_mDL
  | .mEL => seenClass_mEL

def seenOk (m : SegMode) (l0 l1 : AbsL) (r0 r1 : AbsR) : Bool :=
  evalRPred (seenClass m l0 l1) r0 r1

def headAbsL : List LFrame → AbsL
  | [] => .endL
  | f :: _ => absLFrame f

def secondAbsL : List LFrame → AbsL
  | [] => .endL
  | _ :: rest => headAbsL rest

def headAbsR : List ℕ → AbsR
  | [] => .endR
  | r :: _ => absRTok r

def secondAbsR : List ℕ → AbsR
  | [] => .endR
  | _ :: rest => headAbsR rest

def validLChain (prev : AbsL) : List LFrame → Bool
  | [] => lAdj prev .endL
  | f :: rest => lAdj prev (absLFrame f) && validLChain (absLFrame f) rest

def validLList : List LFrame → Bool
  | [] => true
  | f :: rest => validLChain (absLFrame f) rest

def ValidSeg (s : SegState) : Prop :=
  validLList s.2.1 = true ∧
  seenOk s.1 (headAbsL s.2.1) (secondAbsL s.2.1) (headAbsR s.2.2) (secondAbsR s.2.2) = true

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  refine WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1, 1] ?_
  rintro ⟨m, L, R⟩ _
  cases m with
  | mB1 =>
    rw [evalSegmentedHalf_segsL_mB1]
    exact noFactor_111_one_of_nth0 (noFactor_111_encL L) (encL_nth_zero L)
  | mB2 =>
    rw [evalSegmentedHalf_segsL_mB2]
    exact noFactor_111_two_ones_of_nth0 (noFactor_111_encL L) (encL_nth_zero L)
  | mB0 =>
    rw [show segsL (.mB0, L, R) = [.finWord (L.map encLFrame)] from rfl,
      WordRunStack.evalSegmentedHalf_finWord_map]
    exact noFactor_111_encL L
  | mDR =>
    rw [show segsL (.mDR, L, R) = [.finWord (L.map encLFrame)] from rfl,
      WordRunStack.evalSegmentedHalf_finWord_map]
    exact noFactor_111_encL L
  | mDL =>
    rw [show segsL (.mDL, L, R) = [.finWord (L.map encLFrame)] from rfl,
      WordRunStack.evalSegmentedHalf_finWord_map]
    exact noFactor_111_encL L
  | mEL =>
    rw [show segsL (.mEL, L, R) = [.finWord (L.map encLFrame)] from rfl,
      WordRunStack.evalSegmentedHalf_finWord_map]
    exact noFactor_111_encL L

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 1]
    (fun s _ => by
      rw [evalSegmentedHalf_segsR]
      exact WordRunStack.noFactor_001_encOne s.2.2)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [segsL, segsR]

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
  | mB0 =>
    refine ⟨1, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    apply Or.inr; apply Or.inr
    simp only [evalCfg, evalSegCfg, applyView, evalSegmentedHalf_segsR, zLan]
    rw [show segsL (.mB0, L, R) = [.finWord (L.map encLFrame)] from rfl,
      WordRunStack.evalSegmentedHalf_finWord_map]
  | mB1 =>
    refine ⟨1, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    apply Or.inr; apply Or.inr
    simp only [evalCfg, evalSegCfg, applyView, evalSegmentedHalf_segsR,
      evalSegmentedHalf_segsL_mB1, zLan]
  | mB2 =>
    refine ⟨1, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    apply Or.inr; apply Or.inr
    simp only [evalCfg, evalSegCfg, applyView, evalSegmentedHalf_segsR,
      evalSegmentedHalf_segsL_mB2, zLan]
  | mDR =>
    refine ⟨3, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    apply Or.inr; apply Or.inr
    simp only [evalCfg, evalSegCfg, applyView, evalSegmentedHalf_segsR, zLan]
    rw [show segsL (.mDR, L, R) = [.finWord (L.map encLFrame)] from rfl,
      WordRunStack.evalSegmentedHalf_finWord_map]
  | mDL =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    apply Or.inr; apply Or.inl
    simp only [evalCfg, evalSegCfg, applyView, evalSegmentedHalf_segsR, zLan]
    rw [show segsL (.mDL, L, R) = [.finWord (L.map encLFrame)] from rfl,
      WordRunStack.evalSegmentedHalf_finWord_map]
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    apply Or.inr; apply Or.inl
    simp only [evalCfg, evalSegCfg, applyView, evalSegmentedHalf_segsR, zLan]
    rw [show segsL (.mEL, L, R) = [.finWord (L.map encLFrame)] from rfl,
      WordRunStack.evalSegmentedHalf_finWord_map]

/-! ## 3. Symbolic Stack Operations & Abstract Commutation Lemmas -/

def incL1 : LFrame → LFrame
  | .f1 d => .f1 (d + 1)
  | .f2 d => .f2 (d + 1)

def incL : List LFrame → List LFrame
  | [] => []
  | f :: L => incL1 f :: L

theorem zero_cons_encL_frame (f : LFrame) (L : List LFrame) :
    (0 : Fin 2) >> encL (f :: L) = encL (incL1 f :: L) := by
  cases f <;> rfl

theorem zero_cons_encL (L : List LFrame) :
    (0 : Fin 2) >> encL L = encL (incL L) := by
  cases L with
  | nil => exact z00
  | cons f L' => exact zero_cons_encL_frame f L'

theorem encL_zero_tail (L : List LFrame) : ∃ t, encL L = (0 : Fin 2) >> t := by
  cases L with
  | nil => exact ⟨default, z00.symm⟩
  | cons f L' =>
    rcases f with ⟨_ | d⟩ | ⟨_ | d⟩ <;> exact ⟨_, rfl⟩

theorem absD1Tail_cases : ∀ k : ℕ, absD1Tail k = .a41 ∨ absD1Tail k = .a51
  | 0 => Or.inl rfl
  | k + 1 => by
    rcases absD1Tail_cases k with h | h <;> simp [absD1Tail, flipL1, h]

theorem absD2Tail_cases : ∀ k : ℕ, absD2Tail k = .a42 ∨ absD2Tail k = .a52
  | 0 => Or.inl rfl
  | k + 1 => by
    rcases absD2Tail_cases k with h | h <;> simp [absD2Tail, flipL2, h]

theorem absRTail_cases : ∀ k : ℕ, absRTail k = .r4 ∨ absRTail k = .r5
  | 0 => Or.inl rfl
  | k + 1 => by
    rcases absRTail_cases k with h | h <;> simp [absRTail, flipR, h]

theorem absD1_succ (d : ℕ) : absD1 (d + 1) = absIncL (absD1 d) := by
  rcases d with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases absD1Tail_cases k with h | h <;> simp [absD1, absD1Tail, flipL1, absIncL, h]

theorem absD2_succ (d : ℕ) : absD2 (d + 1) = absIncL (absD2 d) := by
  rcases d with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases absD2Tail_cases k with h | h <;> simp [absD2, absD2Tail, flipL2, absIncL, h]

theorem absLFrame_inc (f : LFrame) : absLFrame (incL1 f) = absIncL (absLFrame f) := by
  cases f with
  | f1 d => exact absD1_succ d
  | f2 d => exact absD2_succ d

theorem headAbsL_incL (L : List LFrame) : headAbsL (incL L) = absIncL (headAbsL L) := by
  cases L with
  | nil => rfl
  | cons f _ => exact absLFrame_inc f

theorem secondAbsL_incL (L : List LFrame) : secondAbsL (incL L) = secondAbsL L := by
  cases L <;> rfl

theorem absLFrame_ne_end (f : LFrame) : absLFrame f ≠ .endL := by
  rcases f with ⟨_ | _ | _ | _ | k⟩ | ⟨_ | _ | _ | _ | k⟩
  · decide
  · decide
  · decide
  · decide
  · rcases absD1Tail_cases k with h | h <;> simp [absLFrame, absD1, h]
  · decide
  · decide
  · decide
  · decide
  · rcases absD2Tail_cases k with h | h <;> simp [absLFrame, absD2, h]

theorem absD1_is_o1 (d : ℕ) :
    absD1 d = .a01 ∨ absD1 d = .a11 ∨ absD1 d = .a21 ∨
    absD1 d = .a31 ∨ absD1 d = .a41 ∨ absD1 d = .a51 := by
  rcases d with _ | _ | _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases absD1Tail_cases k with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem absRTok_succ (r : ℕ) : absRTok (r + 1) = absIncR (absRTok r) := by
  rcases r with _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases absRTail_cases k with h | h <;> simp [absRTok, absRTail, flipR, absIncR, h]

theorem absRTok_ne_end (r : ℕ) : absRTok r ≠ .endR := by
  rcases r with _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · rcases absRTail_cases k with h | h <;> simp [absRTok, h]

theorem headAbsR_bumpO (R : List ℕ) : headAbsR (WordRunStack.bumpO R) = absIncR (headAbsR R) := by
  cases R with
  | nil => rfl
  | cons r _ => exact absRTok_succ r

theorem validLChain_head (prev : AbsL) (L : List LFrame)
    (h : validLChain prev L = true) : lAdj prev (headAbsL L) = true := by
  cases L with
  | nil => exact h
  | cons f rest =>
    simp only [validLChain, Bool.and_eq_true] at h
    exact h.1

theorem validLChain_replace_prev {prev1 prev2 : AbsL} {L : List LFrame}
    (h_adj : lAdj prev2 (headAbsL L) = true) (h_chain : validLChain prev1 L = true) :
    validLChain prev2 L = true := by
  cases L with
  | nil => exact h_adj
  | cons f rest =>
    simp only [validLChain, Bool.and_eq_true] at h_chain ⊢
    exact ⟨h_adj, h_chain.2⟩

theorem validLList_tail {f : LFrame} {L : List LFrame} (h : validLList (f :: L) = true) :
    validLList L = true := by
  cases L with
  | nil => rfl
  | cons f1 rest =>
    simp only [validLList, validLChain, Bool.and_eq_true] at h
    exact h.2

/-! ## 4. Symbolic TM Transitions & Authentic `List` Sweep (`mEL_sweep_f1Zero`) -/

theorem tm_init : (init []) [target_tm]⊢⁺ evalCfg (.mB1, [], []) :=
  ⟨1, by decide, rfl⟩

theorem tm_mB0_nil (L : List LFrame) :
    (evalCfg (.mB0, L, [])) [target_tm]⊢⁺ evalCfg (.mDL, incL L, []) := by
  rw [evalCfg, evalSegCfg, evalCfg, evalSegCfg, ← zero_cons_encL L]
  dsimp only [WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail]
  bb_steps

theorem tm_mB0_r0_nil (L : List LFrame) :
    (evalCfg (.mB0, L, [0])) [target_tm]⊢⁺ evalCfg (.mDL, incL (incL L), []) := by
  rw [evalCfg, evalSegCfg, evalCfg, evalSegCfg, ← zero_cons_encL (incL L), ← zero_cons_encL L]
  execute 1

theorem tm_mB0_r0_cons (L : List LFrame) (r1 : ℕ) (R2 : List ℕ) :
    (evalCfg (.mB0, L, 0 :: r1 :: R2)) [target_tm]⊢⁺ evalCfg (.mDL, L, (r1 + 1) :: R2) := by
  rcases encL_zero_tail L with ⟨tL, htL⟩
  rw [evalCfg, evalSegCfg, evalCfg, evalSegCfg, htL]
  dsimp only [WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mB0_rsucc (L : List LFrame) (r0 : ℕ) (R1 : List ℕ) :
    (evalCfg (.mB0, L, (r0 + 1) :: R1)) [target_tm]⊢⁺ evalCfg (.mDR, incL L, r0 :: R1) := by
  rw [evalCfg, evalSegCfg, evalCfg, evalSegCfg, ← zero_cons_encL L]
  dsimp only [WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mB1_nil (L : List LFrame) :
    (evalCfg (.mB1, L, [])) [target_tm]⊢⁺ evalCfg (.mDL, .f1 0 :: L, []) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail]
  bb_steps

theorem tm_mB1_rsucc (L : List LFrame) (r0 : ℕ) (R1 : List ℕ) :
    (evalCfg (.mB1, L, (r0 + 1) :: R1)) [target_tm]⊢⁺ evalCfg (.mDR, .f1 0 :: L, r0 :: R1) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mB2_rsucc (L : List LFrame) (r0 : ℕ) (R1 : List ℕ) :
    (evalCfg (.mB2, L, (r0 + 1) :: R1)) [target_tm]⊢⁺ evalCfg (.mDR, .f2 0 :: L, r0 :: R1) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z2Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mDR_rsucc (f : LFrame) (L1 : List LFrame) (r0 : ℕ) (R1 : List ℕ) :
    (evalCfg (.mDR, f :: L1, (r0 + 1) :: R1)) [target_tm]⊢⁺
      evalCfg (.mB0, incL1 f :: L1, r0 :: R1) := by
  rw [evalCfg, evalSegCfg, evalCfg, evalSegCfg, ← zero_cons_encL_frame f L1]
  dsimp only [WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mDR_r0_nil (f : LFrame) (L1 : List LFrame) :
    (evalCfg (.mDR, f :: L1, [0])) [target_tm]⊢⁺ evalCfg (.mB0, incL1 f :: L1, []) := by
  rw [evalCfg, evalSegCfg, evalCfg, evalSegCfg, ← zero_cons_encL_frame f L1]
  execute 1

theorem tm_mDR_f10_r0_cons (L1 : List LFrame) (r1 : ℕ) (R2 : List ℕ) :
    (evalCfg (.mDR, .f1 0 :: L1, 0 :: r1 :: R2)) [target_tm]⊢⁺
      evalCfg (.mB2, L1, (r1 + 2) :: R2) := by
  cases r1 <;>
    (dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
       WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
       WordRunStack.oneWord, WordRunStack.oWord];
     bb_steps)

theorem tm_mDR_inc_r0_cons (f : LFrame) (L1 : List LFrame) (r1 : ℕ) (R2 : List ℕ) :
    (evalCfg (.mDR, incL1 f :: L1, 0 :: r1 :: R2)) [target_tm]⊢⁺
      evalCfg (.mB1, f :: L1, (r1 + 2) :: R2) := by
  rw [evalCfg, evalSegCfg, ← zero_cons_encL_frame f L1, evalCfg, evalSegCfg]
  cases r1 <;>
    (dsimp only [WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
       WordRunStack.oneWord, WordRunStack.oWord];
     bb_steps)

theorem tm_mDR_f20_r0_0 (L1 : List LFrame) (R2 : List ℕ) :
    (evalCfg (.mDR, .f2 0 :: L1, 0 :: 0 :: R2)) [target_tm]⊢⁺
      evalCfg (.mB0, .f2 0 :: L1, 1 :: WordRunStack.bumpO R2) := by
  cases R2 <;>
    (dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z2Word,
       WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
       WordRunStack.oneWord, WordRunStack.oWord, WordRunStack.bumpO];
     bb_steps)

theorem tm_mDR_f20_r0_2 (L1 : List LFrame) (R2 : List ℕ) :
    (evalCfg (.mDR, .f2 0 :: L1, 0 :: 2 :: R2)) [target_tm]⊢⁺
      evalCfg (.mB0, .f2 0 :: L1, 1 :: 0 :: WordRunStack.bumpO R2) := by
  cases R2 <;>
    (dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z2Word,
       WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
       WordRunStack.oneWord, WordRunStack.oWord, WordRunStack.bumpO];
     bb_steps)

theorem tm_mDL_inc2 (f : LFrame) (L1 : List LFrame) (R : List ℕ) :
    (evalCfg (.mDL, incL1 (incL1 f) :: L1, R)) [target_tm]⊢⁺
      evalCfg (.mDL, f :: L1, 0 :: R) := by
  rw [evalCfg, evalSegCfg, ← zero_cons_encL_frame (incL1 f) L1,
    ← zero_cons_encL_frame f L1, evalCfg, evalSegCfg]
  rcases encL_zero_tail (f :: L1) with ⟨tL, htL⟩
  rw [htL]
  execute 2

theorem tm_mDL_f20_halt (L1 : List LFrame) (R : List ℕ) :
    ∃ cfg', ((evalCfg (.mDL, .f2 0 :: L1, R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨((1 : Fin 2) >> encL L1) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> WordRunStack.encOne R),
    ?_, by bb_halt⟩
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z2Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail]
  bb_steps

theorem tm_mDL_f11 (L1 : List LFrame) (R : List ℕ) :
    (evalCfg (.mDL, .f1 1 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mDR, L1, 0 :: 0 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mDL_f21 (L1 : List LFrame) (R : List ℕ) :
    (evalCfg (.mDL, .f2 1 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB0, .f1 0 :: L1, 1 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word, z2Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mDL_f10_nil (R : List ℕ) :
    (evalCfg (.mDL, [.f1 0], R)) [target_tm]⊢⁺ evalCfg (.mB1, [], 3 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mDL_f10_f10 (L2 : List LFrame) (R : List ℕ) :
    (evalCfg (.mDL, .f1 0 :: .f1 0 :: L2, R)) [target_tm]⊢⁺ evalCfg (.mEL, L2, 2 :: R) := by
  rcases encL_zero_tail L2 with ⟨tL, htL⟩
  dsimp only [evalCfg, evalSegCfg]
  change (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encL L2) <{{3}}
    (WordRunStack.encOne R)) [target_tm]⊢⁺
    ((encL L2) <{{4}}
      ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> WordRunStack.encOne R))
  rw [htL]
  bb_steps

theorem tm_mDL_f10_f20_halt (L2 : List LFrame) (R : List ℕ) :
    ∃ cfg', ((evalCfg (.mDL, .f1 0 :: .f2 0 :: L2, R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨((1 : Fin 2) >> encL L2) <{{4}}
    ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> WordRunStack.encOne R),
    ?_, by bb_halt⟩
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word, z2Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail]
  bb_steps

theorem tm_mDL_f10_f11 (L2 : List LFrame) (R : List ℕ) :
    (evalCfg (.mDL, .f1 0 :: .f1 1 :: L2, R)) [target_tm]⊢⁺
      evalCfg (.mB0, .f1 0 :: L2, 2 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mDL_f10_f21 (L2 : List LFrame) (R : List ℕ) :
    (evalCfg (.mDL, .f1 0 :: .f2 1 :: L2, R)) [target_tm]⊢⁺
      evalCfg (.mB0, .f2 0 :: L2, 2 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word, z2Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mDL_f10_f12 (L2 : List LFrame) (R : List ℕ) :
    (evalCfg (.mDL, .f1 0 :: .f1 2 :: L2, R)) [target_tm]⊢⁺
      evalCfg (.mB2, L2, 3 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mDL_f10_f1ge3 (d : ℕ) (L2 : List LFrame) (R : List ℕ) :
    (evalCfg (.mDL, .f1 0 :: .f1 (d + 3) :: L2, R)) [target_tm]⊢⁺
      evalCfg (.mB1, .f1 d :: L2, 3 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mEL_nil (R : List ℕ) :
    (evalCfg (.mEL, [], R)) [target_tm]⊢⁺ evalCfg (.mB1, [], 1 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mEL_f10_one (L1 : List LFrame) (R : List ℕ) :
    (evalCfg (.mEL, .f1 0 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mEL, L1, 0 :: R) := by
  rcases encL_zero_tail L1 with ⟨tL, htL⟩
  dsimp only [evalCfg, evalSegCfg]
  change (((0 : Fin 2) >> (1 : Fin 2) >> encL L1) <{{4}} (WordRunStack.encOne R)) [target_tm]⊢⁺
    ((encL L1) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> WordRunStack.encOne R))
  rw [htL]
  bb_steps

def f1ZeroList : List Unit → List LFrame
  | [] => []
  | _ :: u => .f1 0 :: f1ZeroList u

def zeroRList : List Unit → List ℕ → List ℕ
  | [], R => R
  | _ :: u, R => zeroRList u (0 :: R)

def splitF1Zero : List LFrame → List Unit × List LFrame
  | .f1 0 :: xs =>
    let p := splitF1Zero xs
    (() :: p.1, p.2)
  | xs => ([], xs)

theorem splitF1Zero_eq : ∀ xs : List LFrame,
    xs = f1ZeroList (splitF1Zero xs).1 ++ (splitF1Zero xs).2
  | [] => rfl
  | .f1 0 :: xs => by
    simp only [splitF1Zero, f1ZeroList, List.cons_append]
    exact congrArg (List.cons (.f1 0)) (splitF1Zero_eq xs)
  | .f1 (_ + 1) :: _ => rfl
  | .f2 _ :: _ => rfl

theorem mEL_sweep_f1Zero (u : List Unit) (sfx : List LFrame) (R : List ℕ) :
    (evalCfg (.mEL, .f1 0 :: (f1ZeroList u ++ sfx), R)) [target_tm]⊢⁺
      evalCfg (.mEL, sfx, zeroRList u (0 :: R)) := by
  induction u generalizing R with
  | nil => exact tm_mEL_f10_one sfx R
  | cons _ u ih =>
    exact zPpp (tm_mEL_f10_one (.f1 0 :: (f1ZeroList u ++ sfx)) R) (ih (0 :: R))

theorem tm_mEL_f20_halt (L1 : List LFrame) (R : List ℕ) :
    ∃ cfg', ((evalCfg (.mEL, .f2 0 :: L1, R)) [target_tm]⊢⁺ cfg') ∧
      (step target_tm cfg').isNone := by
  refine ⟨((1 : Fin 2) >> encL L1) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> WordRunStack.encOne R),
    ?_, by bb_halt⟩
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z2Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail]
  bb_steps

theorem tm_mEL_f11 (L1 : List LFrame) (R : List ℕ) :
    (evalCfg (.mEL, .f1 1 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB0, .f1 0 :: L1, 0 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mEL_f21 (L1 : List LFrame) (R : List ℕ) :
    (evalCfg (.mEL, .f2 1 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB0, .f2 0 :: L1, 0 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z2Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mEL_f12 (L1 : List LFrame) (R : List ℕ) :
    (evalCfg (.mEL, .f1 2 :: L1, R)) [target_tm]⊢⁺ evalCfg (.mB2, L1, 1 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

theorem tm_mEL_f1ge3 (d : ℕ) (L1 : List LFrame) (R : List ℕ) :
    (evalCfg (.mEL, .f1 (d + 3) :: L1, R)) [target_tm]⊢⁺
      evalCfg (.mB1, .f1 d :: L1, 1 :: R) := by
  dsimp only [evalCfg, evalSegCfg, encL, encLFrame, z1Word,
    WordRunStack.encOne, WordRunStack.encWords, WordRunStack.encWordsTail,
    WordRunStack.oneWord, WordRunStack.oWord]
  bb_steps

/-! ## 5. Finite Abstract `ValidSeg` Preservation Lemmas (Zero `native_decide`) -/

def evalRPredAllB2 (p : RPred) (b0 : AbsR) : Bool :=
  evalRPred p b0 .endR && evalRPred p b0 .r0 && evalRPred p b0 .r1 &&
  evalRPred p b0 .r2 && evalRPred p b0 .r3 && evalRPred p b0 .r4 && evalRPred p b0 .r5

theorem evalRPred_of_allB2 {p : RPred} {b0 b2 : AbsR}
    (h : evalRPredAllB2 p b0 = true) : evalRPred p b0 b2 = true := by
  simp only [evalRPredAllB2, Bool.and_eq_true] at h
  cases b2
  · exact h.1.1.1.1.1.1
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def validLHeadPair (a0 a1 : AbsL) : Bool :=
  match a0 with
  | .endL => a1 == .endL
  | _ => lAdj a0 a1

theorem validLHeadPair_of_validLList (L : List LFrame) (h : validLList L = true) :
    validLHeadPair (headAbsL L) (secondAbsL L) = true := by
  cases L with
  | nil => rfl
  | cons f0 rest =>
    have h_head := validLChain_head (absLFrame f0) rest h
    have h_ne := absLFrame_ne_end f0
    cases h_eq : absLFrame f0 <;> simp_all [validLHeadPair, headAbsL, secondAbsL]

theorem validLList_incL {L : List LFrame} (h : validLList L = true)
    (h_pair : validLHeadPair (absIncL (headAbsL L)) (secondAbsL L) = true) :
    validLList (incL L) = true := by
  cases L with
  | nil => rfl
  | cons f0 rest =>
    have h_ne : absIncL (absLFrame f0) ≠ .endL := by
      have := absLFrame_ne_end f0
      cases h0 : absLFrame f0 <;> simp_all [absIncL]
    have h_adj : lAdj (absIncL (absLFrame f0)) (headAbsL rest) = true := by
      cases h_inc : absIncL (absLFrame f0) <;>
        simp_all [validLHeadPair, headAbsL, secondAbsL]
    simp only [incL, validLList]
    rw [absLFrame_inc]
    exact validLChain_replace_prev h_adj h

theorem fin_mB0_nil (a0 a1 : AbsL) (hl : validLHeadPair a0 a1 = true)
    (hs : seenOk .mB0 a0 a1 .endR .endR = true) :
    validLHeadPair (absIncL a0) a1 = true ∧
      seenOk .mDL (absIncL a0) a1 .endR .endR = true := by
  cases a0 <;> cases a1 <;>
    (try (change false = true at hl; cases hl)) <;>
    (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mB0_r0_nil (a0 a1 : AbsL) (hl : validLHeadPair a0 a1 = true)
    (hs : seenOk .mB0 a0 a1 .r0 .endR = true) :
    validLHeadPair (absIncL a0) a1 = true ∧
      validLHeadPair (absIncL (absIncL a0)) a1 = true ∧
      seenOk .mDL (absIncL (absIncL a0)) a1 .endR .endR = true := by
  cases a0 <;> cases a1 <;>
    (try (change false = true at hl; cases hl)) <;>
    (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl, rfl⟩

theorem fin_mB0_r0_cons (a0 a1 : AbsL) (b1 : AbsR) (hb1 : b1 ≠ .endR)
    (hl : validLHeadPair a0 a1 = true) (hs : seenOk .mB0 a0 a1 .r0 b1 = true) :
    evalRPredAllB2 (seenClass .mDL a0 a1) (absIncR b1) = true := by
  cases a0 <;> cases a1 <;>
    (try (change false = true at hl; cases hl)) <;>
    cases b1 <;> (try exact absurd rfl hb1) <;>
    (try (change false = true at hs; cases hs)) <;>
    rfl

theorem fin_mB0_rsucc (a0 a1 : AbsL) (b0 b1 : AbsR) (hb0 : b0 ≠ .endR)
    (hl : validLHeadPair a0 a1 = true) (hs : seenOk .mB0 a0 a1 (absIncR b0) b1 = true) :
    validLHeadPair (absIncL a0) a1 = true ∧
      seenOk .mDR (absIncL a0) a1 b0 b1 = true := by
  cases a0 <;> cases a1 <;>
    (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> (try exact absurd rfl hb0) <;>
    cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mB1_nil (a0 a1 : AbsL) (hl : validLHeadPair a0 a1 = true)
    (hs : seenOk .mB1 a0 a1 .endR .endR = true) :
    lAdj .a01 a0 = true ∧ seenOk .mDL .a01 a0 .endR .endR = true := by
  cases a0 <;> cases a1 <;>
    (try (change false = true at hl; cases hl)) <;>
    (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mB1_r0_false (a0 a1 : AbsL) (b1 : AbsR)
    (hs : seenOk .mB1 a0 a1 .r0 b1 = true) : False := by
  cases a0 <;> cases a1 <;> cases b1 <;>
    (change false = true at hs; cases hs)

theorem fin_mB1_rsucc (a0 a1 : AbsL) (b0 b1 : AbsR) (hb0 : b0 ≠ .endR)
    (hl : validLHeadPair a0 a1 = true) (hs : seenOk .mB1 a0 a1 (absIncR b0) b1 = true) :
    lAdj .a01 a0 = true ∧ seenOk .mDR .a01 a0 b0 b1 = true := by
  cases a0 <;> cases a1 <;>
    (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> (try exact absurd rfl hb0) <;>
    cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mB2_nil_false (a0 a1 : AbsL) (hs : seenOk .mB2 a0 a1 .endR .endR = true) : False := by
  cases a0 <;> cases a1 <;> (change false = true at hs; cases hs)

theorem fin_mB2_r0_false (a0 a1 : AbsL) (b1 : AbsR) (hs : seenOk .mB2 a0 a1 .r0 b1 = true) : False := by
  cases a0 <;> cases a1 <;> cases b1 <;>
    (change false = true at hs; cases hs)

theorem fin_mB2_rsucc (a0 a1 : AbsL) (b0 b1 : AbsR) (hb0 : b0 ≠ .endR)
    (hl : validLHeadPair a0 a1 = true) (hs : seenOk .mB2 a0 a1 (absIncR b0) b1 = true) :
    lAdj .a02 a0 = true ∧ seenOk .mDR .a02 a0 b0 b1 = true := by
  cases a0 <;> cases a1 <;>
    (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> (try exact absurd rfl hb0) <;>
    cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mDR_Lnil_false (b0 b1 : AbsR) (hs : seenOk .mDR .endL .endL b0 b1 = true) : False := by
  cases b0 <;> cases b1 <;> (change false = true at hs; cases hs)

theorem fin_mDR_Rnil_false (a0 a1 : AbsL) (hs : seenOk .mDR a0 a1 .endR .endR = true) : False := by
  cases a0 <;> cases a1 <;> (change false = true at hs; cases hs)

theorem fin_mDR_rsucc (a0 a1 : AbsL) (b0 b1 : AbsR) (ha0 : a0 ≠ .endL) (hb0 : b0 ≠ .endR)
    (hl : lAdj a0 a1 = true) (hs : seenOk .mDR a0 a1 (absIncR b0) b1 = true) :
    lAdj (absIncL a0) a1 = true ∧ seenOk .mB0 (absIncL a0) a1 b0 b1 = true := by
  cases a0 <;> (try exact absurd rfl ha0) <;>
    cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> (try exact absurd rfl hb0) <;>
    cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mDR_r0_nil (a0 a1 : AbsL) (ha0 : a0 ≠ .endL)
    (hl : lAdj a0 a1 = true) (hs : seenOk .mDR a0 a1 .r0 .endR = true) :
    lAdj (absIncL a0) a1 = true ∧ seenOk .mB0 (absIncL a0) a1 .endR .endR = true := by
  cases a0 <;> (try exact absurd rfl ha0) <;>
    cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mDR_f10_r0_cons (a1 a2 : AbsL) (b1 : AbsR) (hb1 : b1 ≠ .endR)
    (hl1 : lAdj .a01 a1 = true) (hl2 : validLHeadPair a1 a2 = true)
    (hs : seenOk .mDR .a01 a1 .r0 b1 = true) :
    evalRPredAllB2 (seenClass .mB2 a1 a2) (absIncR (absIncR b1)) = true := by
  cases a1 <;> (try (change false = true at hl1; cases hl1)) <;>
    cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases b1 <;> (try exact absurd rfl hb1) <;>
    (try (change false = true at hs; cases hs)) <;>
    rfl

theorem fin_mDR_inc_r0_cons (a a1 : AbsL) (b1 : AbsR) (ha : a ≠ .endL) (hb1 : b1 ≠ .endR)
    (hl : lAdj (absIncL a) a1 = true) (hs : seenOk .mDR (absIncL a) a1 .r0 b1 = true) :
    lAdj a a1 = true ∧ evalRPredAllB2 (seenClass .mB1 a a1) (absIncR (absIncR b1)) = true := by
  cases a <;> (try exact absurd rfl ha) <;>
    cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    cases b1 <;> (try exact absurd rfl hb1) <;>
    (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mDR_f20_r1_cases (a1 : AbsL) (b1 : AbsR) (hb1 : b1 ≠ .endR)
    (hl : lAdj .a02 a1 = true) (hs : seenOk .mDR .a02 a1 .r0 b1 = true) :
    b1 = .r0 ∨ b1 = .r2 := by
  cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    cases b1 <;> (try exact absurd rfl hb1) <;>
    (try (change false = true at hs; cases hs)) <;>
    ((try exact Or.inl rfl) <;> exact Or.inr rfl)

theorem fin_mDR_f20_r0_0 (a1 : AbsL) (b2 : AbsR)
    (hl : lAdj .a02 a1 = true) (hs : seenOk .mDR .a02 a1 .r0 .r0 = true) :
    seenOk .mB0 .a02 a1 .r1 (absIncR b2) = true := by
  cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    (try (change false = true at hs; cases hs)) <;>
    cases b2 <;> rfl

theorem fin_mDR_f20_r0_2 (a1 : AbsL)
    (hl : lAdj .a02 a1 = true) (hs : seenOk .mDR .a02 a1 .r0 .r2 = true) :
    seenOk .mB0 .a02 a1 .r1 .r0 = true := by
  cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    (try (change false = true at hs; cases hs)) <;>
    rfl

theorem fin_mDL_Lnil_false (b0 b1 : AbsR) (hs : seenOk .mDL .endL .endL b0 b1 = true) : False := by
  cases b0 <;> cases b1 <;> (change false = true at hs; cases hs)

theorem fin_mDL_inc2 (a a1 : AbsL) (b0 b1 : AbsR) (ha : a ≠ .endL)
    (hl : lAdj (absIncL (absIncL a)) a1 = true)
    (hs : seenOk .mDL (absIncL (absIncL a)) a1 b0 b1 = true) :
    lAdj a a1 = true ∧ seenOk .mDL a a1 .r0 b0 = true := by
  cases a <;> (try exact absurd rfl ha) <;>
    cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mDL_f11 (a1 a2 : AbsL) (b0 b1 : AbsR)
    (hl1 : lAdj .a11 a1 = true) (hl2 : validLHeadPair a1 a2 = true)
    (hs : seenOk .mDL .a11 a1 b0 b1 = true) :
    seenOk .mDR a1 a2 .r0 .r0 = true := by
  cases a1 <;> (try (change false = true at hl1; cases hl1)) <;>
    cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    rfl

theorem fin_mDL_f21 (a1 : AbsL) (b0 b1 : AbsR)
    (hl : lAdj .a12 a1 = true) (hs : seenOk .mDL .a12 a1 b0 b1 = true) :
    lAdj .a01 a1 = true ∧ seenOk .mB0 .a01 a1 .r1 b0 = true := by
  cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mDL_f10_nil (b0 b1 : AbsR) (hs : seenOk .mDL .a01 .endL b0 b1 = true) :
    seenOk .mB1 .endL .endL .r3 b0 = true := by
  cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;> rfl

def mDL0101R0 (b0 : AbsR) : Bool :=
  evalRPred (seenClass .mDL .a01 .a01) b0 .endR ||
  evalRPred (seenClass .mDL .a01 .a01) b0 .r0 ||
  evalRPred (seenClass .mDL .a01 .a01) b0 .r1 ||
  evalRPred (seenClass .mDL .a01 .a01) b0 .r2 ||
  evalRPred (seenClass .mDL .a01 .a01) b0 .r3 ||
  evalRPred (seenClass .mDL .a01 .a01) b0 .r4 ||
  evalRPred (seenClass .mDL .a01 .a01) b0 .r5

theorem fin_mDL_f10_f10_r0 (b0 b1 : AbsR) (hs : seenOk .mDL .a01 .a01 b0 b1 = true) :
    mDL0101R0 b0 = true := by
  cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;> rfl

theorem fin_mDL_f10_f10 (a2 a3 : AbsL) (b0 : AbsR)
    (hl2 : lAdj .a01 a2 = true) (hl3 : validLHeadPair a2 a3 = true)
    (hr : mDL0101R0 b0 = true) :
    seenOk .mEL a2 a3 .r2 b0 = true := by
  cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases a3 <;> (try (change false = true at hl3; cases hl3)) <;>
    cases b0 <;> (try (change false = true at hr; cases hr)) <;> rfl

theorem fin_mDL_f10_f11 (a2 : AbsL) (b0 b1 : AbsR)
    (hl2 : lAdj .a11 a2 = true) (hs : seenOk .mDL .a01 .a11 b0 b1 = true) :
    lAdj .a01 a2 = true ∧ seenOk .mB0 .a01 a2 .r2 b0 = true := by
  cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mDL_f10_f21 (a2 : AbsL) (b0 b1 : AbsR)
    (hl2 : lAdj .a12 a2 = true) (hs : seenOk .mDL .a01 .a12 b0 b1 = true) :
    lAdj .a02 a2 = true ∧ seenOk .mB0 .a02 a2 .r2 b0 = true := by
  cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

def mDL0121R0 (b0 : AbsR) : Bool :=
  evalRPred (seenClass .mDL .a01 .a21) b0 .endR ||
  evalRPred (seenClass .mDL .a01 .a21) b0 .r0 ||
  evalRPred (seenClass .mDL .a01 .a21) b0 .r1 ||
  evalRPred (seenClass .mDL .a01 .a21) b0 .r2 ||
  evalRPred (seenClass .mDL .a01 .a21) b0 .r3 ||
  evalRPred (seenClass .mDL .a01 .a21) b0 .r4 ||
  evalRPred (seenClass .mDL .a01 .a21) b0 .r5

theorem fin_mDL_f10_f12_r0 (b0 b1 : AbsR) (hs : seenOk .mDL .a01 .a21 b0 b1 = true) :
    mDL0121R0 b0 = true := by
  cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;> rfl

theorem fin_mDL_f10_f12 (a2 a3 : AbsL) (b0 : AbsR)
    (hl2 : lAdj .a21 a2 = true) (hl3 : validLHeadPair a2 a3 = true)
    (hr : mDL0121R0 b0 = true) :
    seenOk .mB2 a2 a3 .r3 b0 = true := by
  cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases a3 <;> (try (change false = true at hl3; cases hl3)) <;>
    cases b0 <;> (try (change false = true at hr; cases hr)) <;> rfl

theorem fin_mDL_f10_f1ge3 (a a2 : AbsL) (b0 b1 : AbsR)
    (ha : a = .a01 ∨ a = .a11 ∨ a = .a21 ∨ a = .a31 ∨ a = .a41 ∨ a = .a51)
    (hl2 : lAdj (absIncL (absIncL (absIncL a))) a2 = true)
    (hs : seenOk .mDL .a01 (absIncL (absIncL (absIncL a))) b0 b1 = true) :
    lAdj a a2 = true ∧ seenOk .mB1 a a2 .r3 b0 = true := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mDL_f10_f2ge2_false (a : AbsL) (b0 b1 : AbsR) (ha : a ≠ .endL)
    (h2 : a = .a02 ∨ a = .a12 ∨ a = .a22 ∨ a = .a32 ∨ a = .a42 ∨ a = .a52)
    (hs : seenOk .mDL .a01 (absIncL (absIncL a)) b0 b1 = true) : False := by
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases b0 <;> cases b1 <;> (change false = true at hs; cases hs)

theorem fin_mEL_nil (b0 b1 : AbsR) (hs : seenOk .mEL .endL .endL b0 b1 = true) :
    seenOk .mB1 .endL .endL .r1 b0 = true := by
  cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;> rfl

theorem fin_mEL_f10 (a1 a2 : AbsL) (b0 b1 : AbsR)
    (hl1 : lAdj .a01 a1 = true) (hl2 : validLHeadPair a1 a2 = true)
    (hs : seenOk .mEL .a01 a1 b0 b1 = true) :
    seenOk .mEL a1 a2 .r0 b0 = true := by
  cases a1 <;> (try (change false = true at hl1; cases hl1)) <;>
    cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    rfl

theorem fin_mEL_f11 (a1 : AbsL) (b0 b1 : AbsR)
    (hl : lAdj .a11 a1 = true) (hs : seenOk .mEL .a11 a1 b0 b1 = true) :
    lAdj .a01 a1 = true ∧ seenOk .mB0 .a01 a1 .r0 b0 = true := by
  cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mEL_f21 (a1 : AbsL) (b0 b1 : AbsR)
    (hl : lAdj .a12 a1 = true) (hs : seenOk .mEL .a12 a1 b0 b1 = true) :
    lAdj .a02 a1 = true ∧ seenOk .mB0 .a02 a1 .r0 b0 = true := by
  cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mEL_f12 (a1 a2 : AbsL) (b0 b1 : AbsR)
    (hl1 : lAdj .a21 a1 = true) (hl2 : validLHeadPair a1 a2 = true)
    (hs : seenOk .mEL .a21 a1 b0 b1 = true) :
    seenOk .mB2 a1 a2 .r1 b0 = true := by
  cases a1 <;> (try (change false = true at hl1; cases hl1)) <;>
    cases a2 <;> (try (change false = true at hl2; cases hl2)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    rfl

theorem fin_mEL_f1ge3 (a a1 : AbsL) (b0 b1 : AbsR)
    (ha : a = .a01 ∨ a = .a11 ∨ a = .a21 ∨ a = .a31 ∨ a = .a41 ∨ a = .a51)
    (hl : lAdj (absIncL (absIncL (absIncL a))) a1 = true)
    (hs : seenOk .mEL (absIncL (absIncL (absIncL a))) a1 b0 b1 = true) :
    lAdj a a1 = true ∧ seenOk .mB1 a a1 .r1 b0 = true := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases a1 <;> (try (change false = true at hl; cases hl)) <;>
    cases b0 <;> cases b1 <;> (try (change false = true at hs; cases hs)) <;>
    exact ⟨rfl, rfl⟩

theorem fin_mEL_f2ge2_false (a a1 : AbsL) (b0 b1 : AbsR)
    (h2 : a = .a02 ∨ a = .a12 ∨ a = .a22 ∨ a = .a32 ∨ a = .a42 ∨ a = .a52)
    (hs : seenOk .mEL (absIncL (absIncL a)) a1 b0 b1 = true) : False := by
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases a1 <;> cases b0 <;> cases b1 <;>
    (change false = true at hs; cases hs)

theorem absD2_is_o2 (d : ℕ) :
    absD2 d = .a02 ∨ absD2 d = .a12 ∨ absD2 d = .a22 ∨
    absD2 d = .a32 ∨ absD2 d = .a42 ∨ absD2 d = .a52 := by
  rcases d with _ | _ | _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases absD2Tail_cases k with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-! ## 6. Full System Closure (`init_reaches_segmented_system`, `segmented_step_sound`) -/

theorem valid_mEL_f10_one {L1 : List LFrame} {R : List ℕ}
    (h : ValidSeg (.mEL, .f1 0 :: L1, R)) : ValidSeg (.mEL, L1, 0 :: R) := by
  rcases h with ⟨hl, hs⟩
  have hl_tail := validLList_tail hl
  have hl1 : lAdj .a01 (headAbsL L1) = true := validLChain_head .a01 L1 hl
  have hl2 := validLHeadPair_of_validLList L1 hl_tail
  exact ⟨hl_tail, fin_mEL_f10 (headAbsL L1) (secondAbsL L1) (headAbsR R) (secondAbsR R) hl1 hl2 hs⟩

theorem valid_mEL_sweep_f1Zero (u : List Unit) (sfx : List LFrame) (R : List ℕ)
    (h : ValidSeg (.mEL, .f1 0 :: (f1ZeroList u ++ sfx), R)) :
    ValidSeg (.mEL, sfx, zeroRList u (0 :: R)) := by
  induction u generalizing R with
  | nil => exact valid_mEL_f10_one h
  | cons _ u ih => exact ih (0 :: R) (valid_mEL_f10_one h)

theorem init_reaches_segmented_system :
    ∃ s₀, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀) :=
  ⟨(.mB1, [], []), ⟨rfl, rfl⟩, tm_init⟩

theorem segmented_step_sound (s : SegState) (h : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, L, R⟩
  rcases h with ⟨hl, hs⟩
  dsimp only [ValidSeg] at hs
  cases m with
  | mB0 =>
    have h_pair := validLHeadPair_of_validLList L hl
    cases R with
    | nil =>
      obtain ⟨hp', hs'⟩ := fin_mB0_nil (headAbsL L) (secondAbsL L) h_pair hs
      refine ⟨_, tm_mB0_nil L, Or.inl ⟨(.mDL, incL L, []), ⟨validLList_incL hl hp', ?_⟩, rfl⟩⟩
      simpa only [ValidSeg, headAbsL_incL, secondAbsL_incL, headAbsR, secondAbsR] using hs'
    | cons r0 R1 =>
      dsimp only [headAbsR, secondAbsR] at hs
      cases r0 with
      | zero =>
        cases R1 with
        | nil =>
          obtain ⟨hp1, hp2, hs'⟩ := fin_mB0_r0_nil (headAbsL L) (secondAbsL L) h_pair hs
          have hl1 := validLList_incL hl hp1
          have hp2' : validLHeadPair (absIncL (headAbsL (incL L))) (secondAbsL (incL L)) = true := by
            simpa only [headAbsL_incL, secondAbsL_incL] using hp2
          have hl2 := validLList_incL hl1 hp2'
          refine ⟨_, tm_mB0_r0_nil L, Or.inl ⟨(.mDL, incL (incL L), []), ⟨hl2, ?_⟩, rfl⟩⟩
          simpa only [ValidSeg, headAbsL_incL, secondAbsL_incL, headAbsR, secondAbsR] using hs'
        | cons r1 R2 =>
          dsimp only [headAbsR, secondAbsR] at hs
          have hall := fin_mB0_r0_cons (headAbsL L) (secondAbsL L) (absRTok r1)
            (absRTok_ne_end r1) h_pair hs
          have hs' : seenOk .mDL (headAbsL L) (secondAbsL L)
              (absRTok (r1 + 1)) (headAbsR R2) = true := by
            rw [absRTok_succ]
            exact evalRPred_of_allB2 hall
          exact ⟨_, tm_mB0_r0_cons L r1 R2, Or.inl ⟨(.mDL, L, (r1 + 1) :: R2), ⟨hl, hs'⟩, rfl⟩⟩
      | succ r0 =>
        have hs_in : seenOk .mB0 (headAbsL L) (secondAbsL L)
            (absIncR (absRTok r0)) (headAbsR R1) = true := by
          rwa [← absRTok_succ]
        obtain ⟨hp', hs'⟩ := fin_mB0_rsucc (headAbsL L) (secondAbsL L)
          (absRTok r0) (headAbsR R1) (absRTok_ne_end r0) h_pair hs_in
        refine ⟨_, tm_mB0_rsucc L r0 R1, Or.inl ⟨(.mDR, incL L, r0 :: R1),
          ⟨validLList_incL hl hp', ?_⟩, rfl⟩⟩
        simpa only [ValidSeg, headAbsL_incL, secondAbsL_incL, headAbsR, secondAbsR] using hs'
  | mB1 =>
    have h_pair := validLHeadPair_of_validLList L hl
    cases R with
    | nil =>
      obtain ⟨hadj, hs'⟩ := fin_mB1_nil (headAbsL L) (secondAbsL L) h_pair hs
      have hl' : validLList (.f1 0 :: L) = true := by
        cases L with
        | nil => exact hadj
        | cons f rest => exact Bool.and_eq_true_iff.mpr ⟨hadj, hl⟩
      exact ⟨_, tm_mB1_nil L, Or.inl ⟨(.mDL, .f1 0 :: L, []), ⟨hl', hs'⟩, rfl⟩⟩
    | cons r0 R1 =>
      dsimp only [headAbsR, secondAbsR] at hs
      cases r0 with
      | zero => exact False.elim (fin_mB1_r0_false (headAbsL L) (secondAbsL L) (headAbsR R1) hs)
      | succ r0 =>
        have hs_in : seenOk .mB1 (headAbsL L) (secondAbsL L)
            (absIncR (absRTok r0)) (headAbsR R1) = true := by
          rwa [← absRTok_succ]
        obtain ⟨hadj, hs'⟩ := fin_mB1_rsucc (headAbsL L) (secondAbsL L)
          (absRTok r0) (headAbsR R1) (absRTok_ne_end r0) h_pair hs_in
        have hl' : validLList (.f1 0 :: L) = true := by
          cases L with
          | nil => exact hadj
          | cons f rest => exact Bool.and_eq_true_iff.mpr ⟨hadj, hl⟩
        exact ⟨_, tm_mB1_rsucc L r0 R1, Or.inl ⟨(.mDR, .f1 0 :: L, r0 :: R1), ⟨hl', hs'⟩, rfl⟩⟩
  | mB2 =>
    have h_pair := validLHeadPair_of_validLList L hl
    cases R with
    | nil => exact False.elim (fin_mB2_nil_false (headAbsL L) (secondAbsL L) hs)
    | cons r0 R1 =>
      dsimp only [headAbsR, secondAbsR] at hs
      cases r0 with
      | zero => exact False.elim (fin_mB2_r0_false (headAbsL L) (secondAbsL L) (headAbsR R1) hs)
      | succ r0 =>
        have hs_in : seenOk .mB2 (headAbsL L) (secondAbsL L)
            (absIncR (absRTok r0)) (headAbsR R1) = true := by
          rwa [← absRTok_succ]
        obtain ⟨hadj, hs'⟩ := fin_mB2_rsucc (headAbsL L) (secondAbsL L)
          (absRTok r0) (headAbsR R1) (absRTok_ne_end r0) h_pair hs_in
        have hl' : validLList (.f2 0 :: L) = true := by
          cases L with
          | nil => exact hadj
          | cons f rest => exact Bool.and_eq_true_iff.mpr ⟨hadj, hl⟩
        exact ⟨_, tm_mB2_rsucc L r0 R1, Or.inl ⟨(.mDR, .f2 0 :: L, r0 :: R1), ⟨hl', hs'⟩, rfl⟩⟩
  | mDR =>
    cases L with
    | nil => exact False.elim (fin_mDR_Lnil_false (headAbsR R) (secondAbsR R) hs)
    | cons f L1 =>
      dsimp only [headAbsL, secondAbsL] at hs
      have hl_head := validLChain_head (absLFrame f) L1 hl
      cases R with
      | nil => exact False.elim (fin_mDR_Rnil_false (absLFrame f) (headAbsL L1) hs)
      | cons r0 R1 =>
        dsimp only [headAbsR, secondAbsR] at hs
        cases r0 with
        | succ r0 =>
          have hs_in : seenOk .mDR (absLFrame f) (headAbsL L1)
              (absIncR (absRTok r0)) (headAbsR R1) = true := by
            rwa [← absRTok_succ]
          obtain ⟨hadj, hs'⟩ := fin_mDR_rsucc (absLFrame f) (headAbsL L1)
            (absRTok r0) (headAbsR R1) (absLFrame_ne_end f) (absRTok_ne_end r0) hl_head hs_in
          have hl' : validLList (incL1 f :: L1) = true := by
            simp only [validLList]
            rw [absLFrame_inc]
            exact validLChain_replace_prev hadj hl
          refine ⟨_, tm_mDR_rsucc f L1 r0 R1, Or.inl ⟨(.mB0, incL1 f :: L1, r0 :: R1),
            ⟨hl', ?_⟩, rfl⟩⟩
          simpa only [ValidSeg, headAbsL, secondAbsL, headAbsR, secondAbsR, absLFrame_inc] using hs'
        | zero =>
          cases R1 with
          | nil =>
            obtain ⟨hadj, hs'⟩ := fin_mDR_r0_nil (absLFrame f) (headAbsL L1)
              (absLFrame_ne_end f) hl_head hs
            have hl' : validLList (incL1 f :: L1) = true := by
              simp only [validLList]
              rw [absLFrame_inc]
              exact validLChain_replace_prev hadj hl
            refine ⟨_, tm_mDR_r0_nil f L1, Or.inl ⟨(.mB0, incL1 f :: L1, []), ⟨hl', ?_⟩, rfl⟩⟩
            simpa only [ValidSeg, headAbsL, secondAbsL, headAbsR, secondAbsR, absLFrame_inc] using hs'
          | cons r1 R2 =>
            dsimp only [headAbsR, secondAbsR] at hs
            rcases f with ⟨_ | d⟩ | ⟨_ | d⟩
            · have hl_tail := validLList_tail hl
              have hl2 := validLHeadPair_of_validLList L1 hl_tail
              have hall := fin_mDR_f10_r0_cons (headAbsL L1) (secondAbsL L1)
                (absRTok r1) (absRTok_ne_end r1) hl_head hl2 hs
              have hs' : seenOk .mB2 (headAbsL L1) (secondAbsL L1)
                  (absRTok (r1 + 2)) (headAbsR R2) = true := by
                rw [show r1 + 2 = (r1 + 1) + 1 from rfl, absRTok_succ, absRTok_succ]
                exact evalRPred_of_allB2 hall
              exact ⟨_, tm_mDR_f10_r0_cons L1 r1 R2,
                Or.inl ⟨(.mB2, L1, (r1 + 2) :: R2), ⟨hl_tail, hs'⟩, rfl⟩⟩
            · rw [show LFrame.f1 (d + 1) = incL1 (.f1 d) from rfl] at hl_head hs ⊢
              rw [absLFrame_inc] at hl_head hs
              obtain ⟨hadj, hall⟩ := fin_mDR_inc_r0_cons (absLFrame (.f1 d)) (headAbsL L1)
                (absRTok r1) (absLFrame_ne_end (.f1 d)) (absRTok_ne_end r1) hl_head hs
              have hl' := validLChain_replace_prev hadj hl
              have hs' : seenOk .mB1 (absLFrame (.f1 d)) (headAbsL L1)
                  (absRTok (r1 + 2)) (headAbsR R2) = true := by
                rw [show r1 + 2 = (r1 + 1) + 1 from rfl, absRTok_succ, absRTok_succ]
                exact evalRPred_of_allB2 hall
              exact ⟨_, tm_mDR_inc_r0_cons (.f1 d) L1 r1 R2,
                Or.inl ⟨(.mB1, .f1 d :: L1, (r1 + 2) :: R2), ⟨hl', hs'⟩, rfl⟩⟩
            · have hb1 := fin_mDR_f20_r1_cases (headAbsL L1) (absRTok r1)
                (absRTok_ne_end r1) hl_head hs
              rcases r1 with _ | _ | _ | _ | k
              · have hs' := fin_mDR_f20_r0_0 (headAbsL L1) (headAbsR R2) hl_head hs
                refine ⟨_, tm_mDR_f20_r0_0 L1 R2,
                  Or.inl ⟨(.mB0, .f2 0 :: L1, 1 :: WordRunStack.bumpO R2), ⟨hl, ?_⟩, rfl⟩⟩
                change seenOk .mB0 .a02 (headAbsL L1) .r1 (headAbsR (WordRunStack.bumpO R2)) = true
                rwa [headAbsR_bumpO]
              · rcases hb1 with h | h <;> simp [absRTok] at h
              · have hs' := fin_mDR_f20_r0_2 (headAbsL L1) hl_head hs
                exact ⟨_, tm_mDR_f20_r0_2 L1 R2,
                  Or.inl ⟨(.mB0, .f2 0 :: L1, 1 :: 0 :: WordRunStack.bumpO R2), ⟨hl, hs'⟩, rfl⟩⟩
              · rcases hb1 with h | h <;> simp [absRTok] at h
              · rcases absRTail_cases k with hk | hk <;>
                  (rw [show absRTok (k + 4) = absRTail k from rfl, hk] at hb1;
                   rcases hb1 with h | h <;> simp at h)
            · rw [show LFrame.f2 (d + 1) = incL1 (.f2 d) from rfl] at hl_head hs ⊢
              rw [absLFrame_inc] at hl_head hs
              obtain ⟨hadj, hall⟩ := fin_mDR_inc_r0_cons (absLFrame (.f2 d)) (headAbsL L1)
                (absRTok r1) (absLFrame_ne_end (.f2 d)) (absRTok_ne_end r1) hl_head hs
              have hl' := validLChain_replace_prev hadj hl
              have hs' : seenOk .mB1 (absLFrame (.f2 d)) (headAbsL L1)
                  (absRTok (r1 + 2)) (headAbsR R2) = true := by
                rw [show r1 + 2 = (r1 + 1) + 1 from rfl, absRTok_succ, absRTok_succ]
                exact evalRPred_of_allB2 hall
              exact ⟨_, tm_mDR_inc_r0_cons (.f2 d) L1 r1 R2,
                Or.inl ⟨(.mB1, .f2 d :: L1, (r1 + 2) :: R2), ⟨hl', hs'⟩, rfl⟩⟩
  | mDL =>
    cases L with
    | nil => exact False.elim (fin_mDL_Lnil_false (headAbsR R) (secondAbsR R) hs)
    | cons f L1 =>
      dsimp only [headAbsL, secondAbsL] at hs
      have hl_head := validLChain_head (absLFrame f) L1 hl
      rcases f with ⟨_ | _ | d⟩ | ⟨_ | _ | d⟩
      · cases L1 with
        | nil =>
          have hs' := fin_mDL_f10_nil (headAbsR R) (secondAbsR R) hs
          exact ⟨_, tm_mDL_f10_nil R, Or.inl ⟨(.mB1, [], 3 :: R), ⟨rfl, hs'⟩, rfl⟩⟩
        | cons f1 L2 =>
          dsimp only [headAbsL, secondAbsL] at hs
          have hl_tail1 := validLList_tail hl
          have hl_tail2 := validLList_tail hl_tail1
          have hl2 := validLChain_head (absLFrame f1) L2 hl_tail1
          rcases f1 with ⟨_ | _ | _ | d1⟩ | ⟨_ | _ | d1⟩
          · have hl3 := validLHeadPair_of_validLList L2 hl_tail2
            have hr0 := fin_mDL_f10_f10_r0 (headAbsR R) (secondAbsR R) hs
            have hs' := fin_mDL_f10_f10 (headAbsL L2) (secondAbsL L2) (headAbsR R) hl2 hl3 hr0
            exact ⟨_, tm_mDL_f10_f10 L2 R, Or.inl ⟨(.mEL, L2, 2 :: R), ⟨hl_tail2, hs'⟩, rfl⟩⟩
          · obtain ⟨hadj, hs'⟩ := fin_mDL_f10_f11 (headAbsL L2) (headAbsR R) (secondAbsR R) hl2 hs
            have hl' := validLChain_replace_prev hadj hl_tail1
            exact ⟨_, tm_mDL_f10_f11 L2 R,
              Or.inl ⟨(.mB0, .f1 0 :: L2, 2 :: R), ⟨hl', hs'⟩, rfl⟩⟩
          · have hl3 := validLHeadPair_of_validLList L2 hl_tail2
            have hr0 := fin_mDL_f10_f12_r0 (headAbsR R) (secondAbsR R) hs
            have hs' := fin_mDL_f10_f12 (headAbsL L2) (secondAbsL L2) (headAbsR R) hl2 hl3 hr0
            exact ⟨_, tm_mDL_f10_f12 L2 R, Or.inl ⟨(.mB2, L2, 3 :: R), ⟨hl_tail2, hs'⟩, rfl⟩⟩
          · have h_inc3 : absLFrame (.f1 (d1 + 3)) = absIncL (absIncL (absIncL (absD1 d1))) := by
              change absD1 (((d1 + 1) + 1) + 1) = _
              rw [absD1_succ, absD1_succ, absD1_succ]
            rw [h_inc3] at hl2
            have hs_in : seenOk .mDL .a01 (absIncL (absIncL (absIncL (absD1 d1))))
                (headAbsR R) (secondAbsR R) = true := by
              rwa [← h_inc3]
            obtain ⟨hadj, hs'⟩ := fin_mDL_f10_f1ge3 (absD1 d1) (headAbsL L2)
              (headAbsR R) (secondAbsR R) (absD1_is_o1 d1) hl2 hs_in
            have hl' := validLChain_replace_prev hadj hl_tail1
            exact ⟨_, tm_mDL_f10_f1ge3 d1 L2 R,
              Or.inl ⟨(.mB1, .f1 d1 :: L2, 3 :: R), ⟨hl', hs'⟩, rfl⟩⟩
          · obtain ⟨cfg_h, hstep, hnone⟩ := tm_mDL_f10_f20_halt L2 R
            exact ⟨cfg_h, hstep, Or.inr hnone⟩
          · obtain ⟨hadj, hs'⟩ := fin_mDL_f10_f21 (headAbsL L2) (headAbsR R) (secondAbsR R) hl2 hs
            have hl' := validLChain_replace_prev hadj hl_tail1
            exact ⟨_, tm_mDL_f10_f21 L2 R,
              Or.inl ⟨(.mB0, .f2 0 :: L2, 2 :: R), ⟨hl', hs'⟩, rfl⟩⟩
          · have h_inc2 : absLFrame (.f2 (d1 + 2)) = absIncL (absIncL (absD2 d1)) := by
              change absD2 ((d1 + 1) + 1) = _
              rw [absD2_succ, absD2_succ]
            have hs_in : seenOk .mDL .a01 (absIncL (absIncL (absD2 d1)))
                (headAbsR R) (secondAbsR R) = true := by
              rwa [← h_inc2]
            exact False.elim (fin_mDL_f10_f2ge2_false (absD2 d1) (headAbsR R) (secondAbsR R)
              (absLFrame_ne_end (.f2 d1)) (absD2_is_o2 d1) hs_in)
      · have hl_tail := validLList_tail hl
        have hl2 := validLHeadPair_of_validLList L1 hl_tail
        have hs' := fin_mDL_f11 (headAbsL L1) (secondAbsL L1) (headAbsR R) (secondAbsR R)
          hl_head hl2 hs
        exact ⟨_, tm_mDL_f11 L1 R, Or.inl ⟨(.mDR, L1, 0 :: 0 :: R), ⟨hl_tail, hs'⟩, rfl⟩⟩
      · rw [show LFrame.f1 (d + 2) = incL1 (incL1 (.f1 d)) from rfl] at hl_head hs ⊢
        rw [absLFrame_inc, absLFrame_inc] at hl_head hs
        obtain ⟨hadj, hs'⟩ := fin_mDL_inc2 (absLFrame (.f1 d)) (headAbsL L1)
          (headAbsR R) (secondAbsR R) (absLFrame_ne_end (.f1 d)) hl_head hs
        have hl' := validLChain_replace_prev hadj hl
        exact ⟨_, tm_mDL_inc2 (.f1 d) L1 R,
          Or.inl ⟨(.mDL, .f1 d :: L1, 0 :: R), ⟨hl', hs'⟩, rfl⟩⟩
      · obtain ⟨cfg_h, hstep, hnone⟩ := tm_mDL_f20_halt L1 R
        exact ⟨cfg_h, hstep, Or.inr hnone⟩
      · obtain ⟨hadj, hs'⟩ := fin_mDL_f21 (headAbsL L1) (headAbsR R) (secondAbsR R) hl_head hs
        have hl' := validLChain_replace_prev hadj hl
        exact ⟨_, tm_mDL_f21 L1 R, Or.inl ⟨(.mB0, .f1 0 :: L1, 1 :: R), ⟨hl', hs'⟩, rfl⟩⟩
      · rw [show LFrame.f2 (d + 2) = incL1 (incL1 (.f2 d)) from rfl] at hl_head hs ⊢
        rw [absLFrame_inc, absLFrame_inc] at hl_head hs
        obtain ⟨hadj, hs'⟩ := fin_mDL_inc2 (absLFrame (.f2 d)) (headAbsL L1)
          (headAbsR R) (secondAbsR R) (absLFrame_ne_end (.f2 d)) hl_head hs
        have hl' := validLChain_replace_prev hadj hl
        exact ⟨_, tm_mDL_inc2 (.f2 d) L1 R,
          Or.inl ⟨(.mDL, .f2 d :: L1, 0 :: R), ⟨hl', hs'⟩, rfl⟩⟩
  | mEL =>
    cases L with
    | nil =>
      have hs' := fin_mEL_nil (headAbsR R) (secondAbsR R) hs
      exact ⟨_, tm_mEL_nil R, Or.inl ⟨(.mB1, [], 1 :: R), ⟨rfl, hs'⟩, rfl⟩⟩
    | cons f L1 =>
      dsimp only [headAbsL, secondAbsL] at hs
      have hl_head := validLChain_head (absLFrame f) L1 hl
      rcases f with ⟨_ | _ | _ | d⟩ | ⟨_ | _ | d⟩
      · let u := (splitF1Zero L1).1
        let sfx := (splitF1Zero L1).2
        have h_split := splitF1Zero_eq L1
        have h_in : ValidSeg (.mEL, .f1 0 :: (f1ZeroList u ++ sfx), R) := by
          rw [← h_split]
          exact ⟨hl, hs⟩
        have h_valid := valid_mEL_sweep_f1Zero u sfx R h_in
        have h_step : (evalCfg (.mEL, .f1 0 :: L1, R)) [target_tm]⊢⁺
            evalCfg (.mEL, sfx, zeroRList u (0 :: R)) := by
          rw [h_split]
          exact mEL_sweep_f1Zero u sfx R
        exact ⟨_, h_step, Or.inl ⟨(.mEL, sfx, zeroRList u (0 :: R)), h_valid, rfl⟩⟩
      · obtain ⟨hadj, hs'⟩ := fin_mEL_f11 (headAbsL L1) (headAbsR R) (secondAbsR R) hl_head hs
        have hl' := validLChain_replace_prev hadj hl
        exact ⟨_, tm_mEL_f11 L1 R, Or.inl ⟨(.mB0, .f1 0 :: L1, 0 :: R), ⟨hl', hs'⟩, rfl⟩⟩
      · have hl_tail := validLList_tail hl
        have hl2 := validLHeadPair_of_validLList L1 hl_tail
        have hs' := fin_mEL_f12 (headAbsL L1) (secondAbsL L1) (headAbsR R) (secondAbsR R)
          hl_head hl2 hs
        exact ⟨_, tm_mEL_f12 L1 R, Or.inl ⟨(.mB2, L1, 1 :: R), ⟨hl_tail, hs'⟩, rfl⟩⟩
      · have h_inc3 : absLFrame (.f1 (d + 3)) = absIncL (absIncL (absIncL (absD1 d))) := by
          change absD1 (((d + 1) + 1) + 1) = _
          rw [absD1_succ, absD1_succ, absD1_succ]
        rw [h_inc3] at hl_head hs
        obtain ⟨hadj, hs'⟩ := fin_mEL_f1ge3 (absD1 d) (headAbsL L1)
          (headAbsR R) (secondAbsR R) (absD1_is_o1 d) hl_head hs
        have hl' := validLChain_replace_prev hadj hl
        exact ⟨_, tm_mEL_f1ge3 d L1 R, Or.inl ⟨(.mB1, .f1 d :: L1, 1 :: R), ⟨hl', hs'⟩, rfl⟩⟩
      · obtain ⟨cfg_h, hstep, hnone⟩ := tm_mEL_f20_halt L1 R
        exact ⟨cfg_h, hstep, Or.inr hnone⟩
      · obtain ⟨hadj, hs'⟩ := fin_mEL_f21 (headAbsL L1) (headAbsR R) (secondAbsR R) hl_head hs
        have hl' := validLChain_replace_prev hadj hl
        exact ⟨_, tm_mEL_f21 L1 R, Or.inl ⟨(.mB0, .f2 0 :: L1, 0 :: R), ⟨hl', hs'⟩, rfl⟩⟩
      · have h_inc2 : absLFrame (.f2 (d + 2)) = absIncL (absIncL (absD2 d)) := by
          change absD2 ((d + 1) + 1) = _
          rw [absD2_succ, absD2_succ]
        rw [h_inc2] at hs
        exact False.elim (fin_mEL_f2ge2_false (absD2 d) (headAbsL L1)
          (headAbsR R) (secondAbsR R) (absD2_is_o2 d) hs)

theorem segmented_system_closed (s : SegState) (h : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s h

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
    ⟨[.mB0, .mB1, .mB2, .mDR, .mDL, .mEL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LFHHH_1LA0LE
