/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import Mathlib.Tactic.Ring

/-!
# Busy Beaver Machine `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1200000

/-! ### 1. Pure Machine-Independent Guarded List-Counter System (`sys`) -/

inductive ListCounterMode
  | mBR
  | mCR
  | mEL
  deriving DecidableEq, Repr

inductive TokL
  | L0111
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R0001
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim _ := []
  body
    | .L0111 => [0, 1, 1, 1]
    | .L0    => [0]
    | .L1    => [1]
  sfx _ := []
  stride _ := 1
  offset _ := 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim _ := []
  body
    | .R0001 => [0, 0, 0, 1]
    | .R0    => [0]
    | .R1    => [1]
  sfx _ := []
  stride _ := 1
  offset _ := 1

def validA_tail : List (TokL × ℕ) → Bool
  | [] => true
  | (t1, d1) :: rest =>
      match rest with
      | [] =>
          match t1 with
          | .L0 => false
          | .L1 => decide (d1 ≤ 2)
          | .L0111 => true
      | (t2, d2) :: _ =>
          (match t1 with
           | .L1 => decide (d1 ≤ 2) && decide (t2 ≠ .L1)
           | .L0111 => decide (t2 = .L0)
           | .L0 =>
               match t2 with
               | .L1 => decide (d2 ≤ 1) && decide (d1 % 2 = 0)
               | .L0111 => decide (d1 % 2 = 1)
               | .L0 => false) &&
          validA_tail rest

def validA_mode (m : ListCounterMode) (A : List (TokL × ℕ)) : Bool :=
  match m with
  | .mBR =>
      match A with
      | [] => false
      | (.L0111, _) :: _ => false
      | (.L1, d) :: rest => validA_tail ((.L1, d) :: rest)
      | (.L0, d) :: rest =>
          match rest with
          | (.L1, d2) :: r2 => decide (d2 ≤ 1) && decide (d % 2 = 1) && validA_tail ((.L1, d2) :: r2)
          | (.L0111, d2) :: r2 => decide (d % 2 = 0) && validA_tail ((.L0111, d2) :: r2)
          | _ => false
  | .mCR =>
      match A with
      | [] => false
      | (.L1, _) :: _ => false
      | _ => validA_tail A
  | .mEL =>
      match A with
      | [] => true
      | (.L1, d) :: rest => decide (d ≤ 1) && validA_tail ((.L1, d) :: rest)
      | _ => validA_tail A

def validB : List (TokR × ℕ) → Bool
  | [] => true
  | (t1, d1) :: rest =>
      match rest with
      | [] =>
          match t1 with
          | .R0 => false
          | .R1 => true
          | .R0001 => true
      | (t2, _) :: _ =>
          decide (t1 ≠ t2) &&
          (match t1, t2 with
           | .R0, .R1 => decide (d1 ≤ 1)
           | _, _ => true) &&
          validB rest

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validA_mode s.mode s.L && validB s.R

@[inline] def mkState (m : ListCounterMode) (a : List (TokL × ℕ)) (b : List (TokR × ℕ)) :
    GLCState ListCounterMode TokL TokR := ⟨m, a, b⟩

def pushA1 (n : ℕ) (A : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => A
  | n' + 1 =>
      match A with
      | (.L1, d) :: rest => (.L1, d + n' + 1) :: rest
      | _ => (.L1, n') :: A

def pushA0111 (n : ℕ) (A : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => A
  | n' + 1 =>
      match A with
      | (.L0111, d) :: rest => (.L0111, d + n' + 1) :: rest
      | _ => (.L0111, n') :: A

def pushA0 (n : ℕ) (A : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => A
  | n' + 1 =>
      match A with
      | [] => []
      | (.L0, d) :: rest => (.L0, d + n' + 1) :: rest
      | (.L1, 2) :: rest =>
          let A2 := pushA0111 1 rest
          match n' with
          | 0 => A2
          | m + 1 => (.L0, m) :: A2
      | rest => (.L0, n') :: rest

def rep10A : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, A => A
  | m + 1, A => (.L1, 0) :: (.L0, 0) :: rep10A m A

def pushB1 (n : ℕ) (B : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => B
  | n' + 1 =>
      match B with
      | (.R1, d) :: rest => (.R1, d + n' + 1) :: rest
      | _ => (.R1, n') :: B

def pushB0001 (n : ℕ) (B : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => B
  | n' + 1 =>
      match B with
      | (.R0001, d) :: rest => (.R0001, d + n' + 1) :: rest
      | _ => (.R0001, n') :: B

def pushB0_raw (m : ℕ) (B : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match m with
  | 0 => B
  | m' + 1 =>
      match B with
      | [] => []
      | (.R0, d) :: rest => (.R0, d + m' + 1) :: rest
      | (.R0001, d) :: rest => (.R0, m') :: (.R0001, d) :: rest
      | (.R1, d) :: rest =>
          match m' with
          | 0 => (.R0, 0) :: (.R1, d) :: rest
          | 1 => (.R0, 1) :: (.R1, d) :: rest
          | 2 =>
              let after := match d with | 0 => rest | d' + 1 => (.R1, d') :: rest
              pushB0001 1 after
          | k + 3 =>
              let after := match d with | 0 => rest | d' + 1 => (.R1, d') :: rest
              (.R0, k) :: pushB0001 1 after

def pushB0 (n : ℕ) (B : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => B
  | n' + 1 =>
      match B with
      | [] => []
      | (.R0, d) :: rest => pushB0_raw (n' + 1 + d + 1) rest
      | _ => pushB0_raw (n' + 1) B

def pushB_01 (B : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R0, 0) :: pushB1 1 B

def pushB_0100 (k : ℕ) (B : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match k with
  | 0 => B
  | k' + 1 => pushB_01 (pushB0001 k' (pushB0 2 B))

def rep10B : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, B => B
  | m + 1, B => (.R1, 0) :: (.R0, 0) :: rep10B m B

def cSweepZeroB (m dL : ℕ) (B_tail : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match m with
  | 0 => (.R0, 0) :: (.R1, 0) :: (.R0001, dL) :: pushB1 1 B_tail
  | 1 => (.R0, 0) :: (.R1, 0) :: (.R0001, dL) :: pushB1 1 B_tail
  | m' + 2 =>
      (.R0, 0) :: (.R1, 0) :: (.R0001, dL - 1) :: (.R0, 1) ::
        rep10B m' ((.R1, 0) :: (.R0, 1) :: pushB1 2 B_tail)

def cSweepNil (A : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match A with
  | (.L0111, 0) :: rest => some (mkState .mEL ((.L1, 1) :: rest) [(.R0, 1), (.R1, 1)])
  | (.L0111, d + 1) :: rest =>
      some (mkState .mCR ((.L0, 0) :: rep10A 1 ((.L1, 1) :: (.L0111, d) :: rest)) [])
  | (.L0, d) :: (.L1, 0) :: rest2 =>
      some (mkState .mEL rest2 [(.R0, 1), (.R1, d + 1)])
  | (.L0, d) :: (.L1, d2 + 1) :: rest2 =>
      some (mkState .mEL ((.L1, d2) :: rest2) [(.R0, 1), (.R1, d + 1)])
  | (.L0, d) :: (.L0111, 0) :: rest2 =>
      some (mkState .mEL ((.L1, 1) :: rest2) [(.R0, 1), (.R1, d + 2)])
  | (.L0, d) :: (.L0111, d2 + 1) :: rest2 =>
      some (mkState .mCR ((.L0, 0) :: rep10A ((d + 3) / 2) ((.L1, 1) :: (.L0111, d2) :: rest2)) [])
  | _ => none

def cSweepR01 (A : List (TokL × ℕ)) (B_tail : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match A with
  | (.L0111, 0) :: rest =>
      some (mkState .mEL ((.L1, 1) :: rest) ((.R0, 1) :: pushB1 2 B_tail))
  | (.L0111, d + 1) :: rest =>
      some (mkState .mCR ((.L0, 0) :: rep10A 1 ((.L1, 1) :: (.L0111, d) :: rest)) ((.R0, 0) :: B_tail))
  | (.L0, d) :: (.L1, 0) :: rest2 =>
      some (mkState .mEL rest2 ((.R0, 1) :: pushB1 (d + 2) B_tail))
  | (.L0, d) :: (.L1, d2 + 1) :: rest2 =>
      some (mkState .mEL ((.L1, d2) :: rest2) ((.R0, 1) :: pushB1 (d + 2) B_tail))
  | (.L0, d) :: (.L0111, 0) :: rest2 =>
      some (mkState .mEL ((.L1, 1) :: rest2) ((.R0, 1) :: pushB1 (d + 3) B_tail))
  | (.L0, d) :: (.L0111, d2 + 1) :: rest2 =>
      some (mkState .mCR ((.L0, 0) :: rep10A ((d + 3) / 2) ((.L1, 1) :: (.L0111, d2) :: rest2)) ((.R0, 0) :: B_tail))
  | _ => none

def cSweepZero (A : List (TokL × ℕ)) (B_tail : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match A with
  | (.L0111, 0) :: rest =>
      some (mkState .mEL ((.L1, 1) :: rest) ((.R0, 1) :: (.R1, 1) :: pushB0 1 B_tail))
  | (.L0111, d + 1) :: rest =>
      some (mkState .mEL rest (cSweepZeroB 1 (d + 1) B_tail))
  | (.L0, d) :: (.L1, 0) :: rest2 =>
      some (mkState .mEL rest2 ((.R0, 1) :: (.R1, d + 1) :: pushB0 1 B_tail))
  | (.L0, d) :: (.L1, d2 + 1) :: rest2 =>
      some (mkState .mEL ((.L1, d2) :: rest2) ((.R0, 1) :: (.R1, d + 1) :: pushB0 1 B_tail))
  | (.L0, d) :: (.L0111, 0) :: rest2 =>
      some (mkState .mEL ((.L1, 1) :: rest2) ((.R0, 1) :: (.R1, d + 2) :: pushB0 1 B_tail))
  | (.L0, d) :: (.L0111, d2 + 1) :: rest2 =>
      some (mkState .mEL rest2 (cSweepZeroB ((d + 3) / 2) (d2 + 1) B_tail))
  | _ => none

def stepB_B0001_aux (A1 : List (TokL × ℕ)) (d : ℕ) (Bs : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  let B_rem := match d with | 0 => Bs | d' + 1 => (.R0001, d') :: Bs
  match A1 with
  | (.L0111, 0) :: rest =>
      some (mkState .mEL ((.L1, 1) :: rest) ((.R0, 1) :: pushB1 3 B_rem))
  | (.L0111, dA + 1) :: rest =>
      let A_mid := (.L0, 0) :: rep10A 1 ((.L1, 1) :: (.L0111, dA) :: rest)
      let A_out := match d with | 0 => A_mid | d' + 1 => (.L0111, d') :: A_mid
      some (mkState .mCR A_out (pushB_01 Bs))
  | (.L0, dA) :: (.L1, 0) :: rest2 =>
      some (mkState .mEL rest2 ((.R0, 1) :: pushB1 (dA + 3) B_rem))
  | (.L0, dA) :: (.L1, d2 + 1) :: rest2 =>
      some (mkState .mEL ((.L1, d2) :: rest2) ((.R0, 1) :: pushB1 (dA + 3) B_rem))
  | (.L0, dA) :: (.L0111, 0) :: rest2 =>
      some (mkState .mEL ((.L1, 1) :: rest2) ((.R0, 1) :: pushB1 (dA + 4) B_rem))
  | (.L0, dA) :: (.L0111, d2 + 1) :: rest2 =>
      let A_mid := (.L0, 0) :: rep10A ((dA + 3) / 2) ((.L1, 1) :: (.L0111, d2) :: rest2)
      let A_out := match d with | 0 => A_mid | d' + 1 => (.L0111, d') :: A_mid
      some (mkState .mCR A_out (pushB_01 Bs))
  | _ => none

def stepB_B1_0 (A : List (TokL × ℕ)) (Bs : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match Bs with
  | [] => some (mkState .mBR (pushA0 2 A) [])
  | (.R0, 0) :: Bs2 => some (mkState .mBR (pushA0 2 A) Bs2)
  | (.R0, 1) :: Bs2 => some (mkState .mBR (pushA0 2 A) ((.R0, 0) :: Bs2))
  | (.R0, 2) :: Bs2 => some (mkState .mCR (pushA0 3 A) ((.R0, 0) :: Bs2))
  | (.R0, 3) :: Bs2 => cSweepR01 (pushA0 3 A) Bs2
  | (.R0, 4) :: Bs2 => cSweepZero (pushA0 3 A) Bs2
  | (.R0, d2' + 5) :: Bs2 => cSweepZero (pushA0 3 A) ((.R0, d2') :: Bs2)
  | (.R0001, 0) :: Bs2 => some (mkState .mBR (pushA0 2 A) ((.R0, 1) :: pushB1 1 Bs2))
  | (.R0001, d2' + 1) :: Bs2 =>
      some (mkState .mCR (pushA0111 (d2' + 1) (pushA0 3 A)) (pushB_01 Bs2))
  | (.R1, _) :: _ => none

def stepB (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match B with
  | [] => some (mkState .mCR (pushA0 1 A) [])
  | (.R0, 0) :: Bs => some (mkState .mCR (pushA0 1 A) Bs)
  | (.R0, 1) :: Bs => some (mkState .mCR (pushA0 1 A) ((.R0, 0) :: Bs))
  | (.R0, 2) :: Bs => cSweepR01 (pushA0 1 A) Bs
  | (.R0, 3) :: Bs => cSweepZero (pushA0 1 A) Bs
  | (.R0, d' + 4) :: Bs => cSweepZero (pushA0 1 A) ((.R0, d') :: Bs)
  | (.R0001, d) :: Bs => stepB_B0001_aux (pushA0 1 A) d Bs
  | (.R1, 0) :: Bs => stepB_B1_0 A Bs
  | (.R1, _ + 1) :: _ => none

def stepC_B0_0_B1_0 (A : List (TokL × ℕ)) (Bs2 : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match Bs2 with
  | [] => some (mkState .mCR (pushA0111 1 A) [])
  | (.R0001, d3) :: Bs3 => some (mkState .mCR (pushA0111 (d3 + 1) A) (pushB_01 Bs3))
  | (.R0, 0) :: Bs3 => some (mkState .mBR (pushA1 3 A) Bs3)
  | (.R0, 1) :: Bs3 => some (mkState .mCR (pushA0111 1 A) Bs3)
  | (.R0, 2) :: Bs3 => some (mkState .mCR (pushA0111 1 A) ((.R0, 0) :: Bs3))
  | (.R0, 3) :: Bs3 => cSweepR01 (pushA0111 1 A) Bs3
  | (.R0, 4) :: Bs3 => cSweepZero (pushA0111 1 A) Bs3
  | (.R0, d3' + 5) :: Bs3 => cSweepZero (pushA0111 1 A) ((.R0, d3') :: Bs3)
  | (.R1, _) :: _ => none

def stepC_B0_0 (A : List (TokL × ℕ)) (Bs : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match Bs with
  | (.R0001, 0) :: Bs2 => cSweepZero A (pushB_01 Bs2)
  | (.R0001, d2' + 1) :: Bs2 => cSweepZero A (pushB_01 ((.R0001, d2') :: Bs2))
  | (.R1, 0) :: Bs2 => stepC_B0_0_B1_0 A Bs2
  | (.R1, 1) :: Bs2 => some (mkState .mEL (pushA1 1 A) (pushB0 2 Bs2))
  | (.R1, d2' + 2) :: Bs2 => some (mkState .mEL (pushA1 1 A) (pushB0 2 ((.R1, d2') :: Bs2)))
  | _ => none

def stepC (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match B with
  | [] => cSweepNil A
  | (.R1, 0) :: Bs => some (mkState .mEL A (pushB0 1 Bs))
  | (.R1, d' + 1) :: Bs => some (mkState .mEL A (pushB0 1 ((.R1, d') :: Bs)))
  | (.R0001, 0) :: Bs => cSweepZero A (pushB1 1 Bs)
  | (.R0001, d' + 1) :: Bs => cSweepZero A (pushB1 1 ((.R0001, d') :: Bs))
  | (.R0, 0) :: Bs => stepC_B0_0 A Bs
  | (.R0, 1) :: Bs => cSweepR01 A Bs
  | (.R0, 2) :: Bs => cSweepZero A Bs
  | (.R0, d' + 3) :: Bs => cSweepZero A ((.R0, d') :: Bs)

def el00_B0 (A_rem : List (TokL × ℕ)) (d : ℕ) (Bs : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match d with
  | 0 => some (mkState .mBR (pushA1 3 A_rem) Bs)
  | 1 => some (mkState .mBR (pushA1 3 A_rem) ((.R0, 0) :: Bs))
  | 2 =>
      match Bs with
      | (.R0001, 0) :: Bs2 =>
          some (mkState .mBR (pushA1 1 A_rem)
            ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 0) :: pushB1 1 Bs2))
      | (.R0001, d2' + 1) :: Bs2 =>
          some (mkState .mBR (pushA1 1 A_rem)
            ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 0) :: pushB1 1 ((.R0001, d2') :: Bs2)))
      | _ => none
  | 3 =>
      match Bs with
      | (.R0001, 0) :: Bs2 =>
          some (mkState .mBR (pushA1 1 A_rem)
            ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 1) :: pushB1 1 Bs2))
      | (.R0001, d2' + 1) :: Bs2 =>
          some (mkState .mBR (pushA1 1 A_rem)
            ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 1) :: pushB1 1 ((.R0001, d2') :: Bs2)))
      | _ => none
  | 4 => some (mkState .mBR (pushA1 1 A_rem) ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushB1 2 Bs))
  | d' + 5 =>
      some (mkState .mBR (pushA1 1 A_rem)
        ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushB1 2 ((.R0, d') :: Bs)))

def el00 (A_rem : List (TokL × ℕ)) (B : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match B with
  | [] => some (mkState .mBR (pushA1 3 A_rem) [])
  | (.R0, d) :: Bs => el00_B0 A_rem d Bs
  | (.R0001, d) :: Bs => some (mkState .mCR (pushA0111 (d + 1) A_rem) (pushB_01 Bs))
  | (.R1, 0) :: [] => none
  | (.R1, 0) :: b2 :: Bs => some (mkState .mBR (pushA1 1 A_rem) (pushB0 2 (b2 :: Bs)))
  | (.R1, d' + 1) :: Bs => some (mkState .mBR (pushA1 1 A_rem) (pushB0 2 ((.R1, d') :: Bs)))

def stepE (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match A with
  | [] =>
      match B with
      | [(.R1, 0)] => some (mkState .mBR [(.L1, 0)] [])
      | _ => el00 [] B
  | (.L1, d) :: As => some (mkState .mBR ((.L1, d) :: As) B)
  | (.L0111, d) :: As => some (mkState .mEL As (pushB_0100 (d + 1) B))
  | (.L0, 0) :: As =>
      match As with
      | (.L1, 0) :: As2 => some (mkState .mEL As2 (pushB_01 B))
      | (.L1, d2' + 1) :: As2 => some (mkState .mEL ((.L1, d2') :: As2) (pushB_01 B))
      | _ => none
  | (.L0, 1) :: As =>
      match B with
      | [(.R1, 0)] => some (mkState .mBR (pushA1 1 As) [])
      | _ => el00 As B
  | (.L0, 2) :: As =>
      match B with
      | [(.R1, 0)] => some (mkState .mBR (pushA1 1 ((.L0, 0) :: As)) [])
      | _ => el00 ((.L0, 0) :: As) B
  | (.L0, 3) :: As =>
      match B with
      | [(.R1, 0)] => some (mkState .mBR (pushA1 1 ((.L0, 1) :: As)) [])
      | _ => el00 ((.L0, 1) :: As) B
  | (.L0, d' + 4) :: As =>
      match B with
      | [(.R1, 0)] => some (mkState .mBR (pushA1 3 ((.L0, d') :: As)) [(.R0, 0), (.R1, 1)])
      | _ => el00 ((.L0, d' + 2) :: As) B

def stepMacro (s : GLCState ListCounterMode TokL TokR) : Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mBR => stepB s.L s.R
  | .mCR => stepC s.L s.R
  | .mEL => stepE s.L s.R

def startState : GLCState ListCounterMode TokL TokR :=
  mkState .mBR [(.L1, 0)] []

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

/-! ### 2. Oriented Mode Decoding & Static Structural Audits -/

def modeIsRight : ListCounterMode → Bool
  | .mBR => true
  | .mCR => true
  | .mEL => false

def modePfxL : ListCounterMode → List (Fin 2) := fun _ => []
def modePfxR : ListCounterMode → List (Fin 2) := fun _ => []

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mBR => encCounterHalf specL s.L {{1}}> encCounterHalf specR s.R
  | .mCR => encCounterHalf specL s.L {{2}}> encCounterHalf specR s.R
  | .mEL => encCounterHalf specL s.L <{{4}} encCounterHalf specR s.R

def cfgR (q : Fin 6) (a b : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := a {{q}}> b
def cfgL (q : Fin 6) (a b : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := a <{{q}} b

theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mBR, .mCR, .mEL], by decide, by decide, by decide, fun m => by cases m <;> decide⟩

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L0111, .L0, .L1], [.R0001, .R0, .R1],
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> decide,
    fun t => by cases t <;> decide⟩

theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by intro t; cases t <;> decide
theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by intro t; cases t <;> decide

theorem audit_oriented_modes :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mBR => exact ⟨by decide, by decide, 1, fun _ _ => rfl⟩
  | mCR => exact ⟨by decide, by decide, 2, fun _ _ => rfl⟩
  | mEL => exact ⟨by decide, by decide, 4, fun _ _ => rfl⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨0, fun s _ => ?_⟩
  cases hm : s.mode <;> simp [evalListCounterCfg, hm]

/-! ### 3. ListBlank, HPow, and multiStep Micro-Lemmas -/

private theorem head_default : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem tail_default : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem default_nth (n : ℕ) : (default : ListBlank (Fin 2)).nth n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [ListBlank.nth_succ, tail_default]; exact ih

private theorem cons_zero_default : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
  apply ListBlank.ext
  intro n
  cases n with
  | zero => rw [ListBlank.nth_zero, ListBlank.head_cons]; rfl
  | succ k => rw [ListBlank.nth_succ, ListBlank.tail_cons, default_nth, default_nth]

private theorem append_nil_lb (t : ListBlank (Fin 2)) : ([] : List (Fin 2)) +> t = t := rfl

private theorem append_cons_lb (a : Fin 2) (l : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a :: l) +> t = a >> (l +> t) := rfl

private theorem list_repeat_add (w : List (Fin 2)) (a b : ℕ) :
    (w ^ (a + b)) = (w ^ a) ++ (w ^ b) := by
  induction a with
  | zero => simp [List.replicate, HPow.hPow]
  | succ k ih =>
      rw [Nat.succ_add]
      show w ++ (w ^ (k + b)) = (w ++ (w ^ k)) ++ (w ^ b)
      rw [ih, List.append_assoc]

private theorem list_repeat_succ (w : List (Fin 2)) (n : ℕ) :
    (w ^ (n + 1)) = w ++ (w ^ n) := rfl

private theorem list_repeat_zero (w : List (Fin 2)) : (w ^ (0 : ℕ)) = [] := rfl

private theorem list_repeat_one (w : List (Fin 2)) : (w ^ (1 : ℕ)) = w := by
  show w ++ [] = w; simp

private theorem list_repeat_succ_right (w : List (Fin 2)) (n : ℕ) :
    (w ^ (n + 1)) = (w ^ n) ++ w := by
  rw [list_repeat_add w n 1, list_repeat_one]

private theorem list_repeat_length (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_repeat_zero]
  | succ k ih =>
      show (w ++ (w ^ k)).length = (k + 1) * w.length
      rw [List.length_append, ih]; ring

private theorem append_repeat_add (w : List (Fin 2)) (a b : ℕ) (t : ListBlank (Fin 2)) :
    (w ^ (a + b)) +> t = (w ^ a) +> ((w ^ b) +> t) := by
  rw [list_repeat_add, ListBlank.append_assoc]

private theorem repeat_mul_two_ones (m : ℕ) :
    ([1] : List (Fin 2)) ^ (2 * m) = ([1, 1] : List (Fin 2)) ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have h1 : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h1, list_repeat_add, ih]; rfl

private theorem shift_01_0001 (d : ℕ) :
    ([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ d) =
      (([0, 1, 0, 0] : List (Fin 2)) ^ d) ++ [0, 1] := by
  induction d with
  | zero => rfl
  | succ k ih =>
      calc ([0, 1] : List (Fin 2)) ++ ([0, 0, 0, 1] ++ (([0, 0, 0, 1] : List (Fin 2)) ^ k))
          = [0, 1, 0, 0] ++ ([0, 1] ++ (([0, 0, 0, 1] : List (Fin 2)) ^ k)) := by rfl
        _ = [0, 1, 0, 0] ++ ((([0, 1, 0, 0] : List (Fin 2)) ^ k) ++ [0, 1]) := by rw [ih]
        _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ (k + 1)) ++ [0, 1]) := by
              rw [list_repeat_succ, List.append_assoc]

private theorem shift_01_10 (m : ℕ) :
    ([0, 1, 0] : List (Fin 2)) ++ (([0, 1] : List (Fin 2)) ^ m) ++ [0, 0, 1, 1] =
      [0, 1, 0, 0] ++ (([1, 0] : List (Fin 2)) ^ m) ++ [0, 1, 1] := by
  have h1 : ∀ k : ℕ, ([0] : List (Fin 2)) ++ (([1, 0] : List (Fin 2)) ^ k) =
      (([0, 1] : List (Fin 2)) ^ k) ++ [0] := by
    intro k; induction k with
    | zero => rfl
    | succ j ih =>
        calc ([0] : List (Fin 2)) ++ ([1, 0] ++ (([1, 0] : List (Fin 2)) ^ j))
            = [0, 1] ++ ([0] ++ (([1, 0] : List (Fin 2)) ^ j)) := rfl
          _ = [0, 1] ++ ((([0, 1] : List (Fin 2)) ^ j) ++ [0]) := by rw [ih]
          _ = (([0, 1] : List (Fin 2)) ^ (j + 1)) ++ [0] := by rw [list_repeat_succ, List.append_assoc]
  have h0 : ([0, 1, 0, 0] : List (Fin 2)) ++ (([1, 0] : List (Fin 2)) ^ m) =
      [0, 1, 0] ++ ([0] ++ (([1, 0] : List (Fin 2)) ^ m)) := rfl
  rw [h0, h1 m]
  simp only [List.append_assoc]; rfl

private theorem cons_inj {a : Fin 2} {t₁ t₂ : ListBlank (Fin 2)} (h : a >> t₁ = a >> t₂) :
    t₁ = t₂ := by
  have ht := congrArg ListBlank.tail h
  simpa [ListBlank.tail_cons] using ht

private theorem head_eq_of_eq {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b := by
  have hh := congrArg ListBlank.head h
  simpa [ListBlank.head_cons] using hh

private theorem lb_append_nth (l : List (Fin 2)) (t : ListBlank (Fin 2)) (i : ℕ) :
    (l +> t).nth i = if h : i < l.length then l[i] else t.nth (i - l.length) := by
  induction l generalizing i with
  | nil => simp [append_nil_lb]
  | cons a as ih =>
      cases i with
      | zero => simp [append_cons_lb, ListBlank.nth_zero, ListBlank.head_cons]
      | succ k =>
          simp only [append_cons_lb, ListBlank.nth_succ, ListBlank.tail_cons, ih,
                     List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
          split_ifs with hlt <;> simp

private theorem lb_cons_nth_zero (a : Fin 2) (t : ListBlank (Fin 2)) : (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]

private theorem lb_cons_nth_succ (a : Fin 2) (t : ListBlank (Fin 2)) (n : ℕ) :
    (a >> t).nth (n + 1) = t.nth n := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem lb_repeat_zeros_nth (k : ℕ) (t : ListBlank (Fin 2)) (i : ℕ) :
    ((([0] : List (Fin 2)) ^ k) +> t).nth i = if i < k then 0 else t.nth (i - k) := by
  induction k generalizing i with
  | zero => simp [list_repeat_zero, append_nil_lb]
  | succ m ih =>
      rw [list_repeat_succ, ListBlank.append_assoc]
      cases i with
      | zero => simp [append_cons_lb, append_nil_lb, lb_cons_nth_zero]
      | succ j =>
          simp only [append_cons_lb, append_nil_lb, lb_cons_nth_succ, ih]
          split_ifs with h1 h2
          · rfl
          · omega
          · omega
          · congr 1; omega

private theorem lb_repeat_ones_nth (k : ℕ) (t : ListBlank (Fin 2)) (i : ℕ) :
    ((([1] : List (Fin 2)) ^ k) +> t).nth i = if i < k then 1 else t.nth (i - k) := by
  induction k generalizing i with
  | zero => simp [list_repeat_zero, append_nil_lb]
  | succ m ih =>
      rw [list_repeat_succ, ListBlank.append_assoc]
      cases i with
      | zero => simp [append_cons_lb, append_nil_lb, lb_cons_nth_zero]
      | succ j =>
          simp only [append_cons_lb, append_nil_lb, lb_cons_nth_succ, ih]
          split_ifs with h1 h2
          · rfl
          · omega
          · omega
          · congr 1; omega

private theorem append_repeat_inj (w : List (Fin 2)) (n : ℕ) {t₁ t₂ : ListBlank (Fin 2)}
    (h : (w ^ n) +> t₁ = (w ^ n) +> t₂) : t₁ = t₂ := by
  have hall : ∀ (l : List (Fin 2)) {x y : ListBlank (Fin 2)}, l +> x = l +> y → x = y := by
    intro l
    induction l with
    | nil => intro _ _ hx; exact hx
    | cons c cs ih => intro _ _ hx; exact ih (cons_inj hx)
  exact hall (w ^ n) h

private theorem mstep_0 (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c := rfl

private theorem multiStep_succ (c : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm c (n + 1) = (multiStep target_tm c n).bind (step target_tm) := by
  simp [multiStep, Function.iterate_succ_apply']

private theorem multiStep_add (c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)) (a b : ℕ)
    (h₁ : multiStep target_tm c₁ a = some c₂)
    (h₂ : multiStep target_tm c₂ b = some c₃) :
    multiStep target_tm c₁ (a + b) = some c₃ := by
  induction b generalizing c₃ with
  | zero =>
      simp [multiStep] at h₂
      simpa [h₂] using h₁
  | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega, multiStep_succ]
      rw [multiStep_succ] at h₂
      cases hm : multiStep target_tm c₂ k with
      | none => rw [hm] at h₂; simp at h₂
      | some cm =>
          rw [hm] at h₂
          rw [ih cm hm]
          exact h₂

private theorem multiStep_one_of_step {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm c₁ = some c₂) : multiStep target_tm c₁ 1 = some c₂ := h

private theorem mstep_cons {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h1 : step target_tm c₁ = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (n + 1) = some c₃ := by
  rw [show n + 1 = 1 + n by omega]
  exact multiStep_add c₁ c₂ c₃ 1 n (multiStep_one_of_step h1) h2

private theorem iter_add {State : Type*} (f : State → Option State) :
    ∀ a b (s₁ s₂ s₃ : State),
      iterGuardedMacro f a s₁ = some s₂ →
      iterGuardedMacro f b s₂ = some s₃ →
      iterGuardedMacro f (a + b) s₁ = some s₃
  | 0, _, _, _, _, h1, h2 => by
      simp only [iterGuardedMacro, Option.some.injEq] at h1
      subst h1; simpa using h2
  | a + 1, b, s₁, s₂, s₃, h1, h2 => by
      rw [show (a + 1) + b = (a + b) + 1 by omega]
      simp only [iterGuardedMacro] at h1 ⊢
      cases hs : f s₁ with
      | none => rw [hs] at h1; simp at h1
      | some sm =>
          rw [hs] at h1
          exact iter_add f a b sm s₂ s₃ h1 h2

/-! ### 4. Encoding & Bit-Length Primitives -/

private theorem encA_nil : encCounterHalf specL [] = default := rfl
private theorem encB_nil : encCounterHalf specR [] = default := rfl

private theorem encA_cons_A0111 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0111, d) :: rest) =
      (([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encA_cons_A0 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: rest) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encA_cons_A1 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: rest) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encB_cons_B0001 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0001, d) :: rest) =
      (([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encB_cons_B0 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d) :: rest) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encB_cons_B1 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: rest) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem bitLen_A0111 (d : ℕ) : recordBitLen specL (.L0111, d) = 4 * (d + 1) := by
  simp [recordBitLen, evalCounterRecord, specL, list_repeat_length]; ring

private theorem bitLen_A0 (d : ℕ) : recordBitLen specL (.L0, d) = d + 1 := by
  simp [recordBitLen, evalCounterRecord, specL, list_repeat_length]

private theorem bitLen_A1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  simp [recordBitLen, evalCounterRecord, specL, list_repeat_length]

private theorem bitLen_B0001 (d : ℕ) : recordBitLen specR (.R0001, d) = 4 * (d + 1) := by
  simp [recordBitLen, evalCounterRecord, specR, list_repeat_length]; ring

private theorem bitLen_B0 (d : ℕ) : recordBitLen specR (.R0, d) = d + 1 := by
  simp [recordBitLen, evalCounterRecord, specR, list_repeat_length]

private theorem bitLen_B1 (d : ℕ) : recordBitLen specR (.R1, d) = d + 1 := by
  simp [recordBitLen, evalCounterRecord, specR, list_repeat_length]

private theorem sbl_append {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) :
    stackRecordBitLen spec (u ++ v) = stackRecordBitLen spec u + stackRecordBitLen spec v := by
  induction u with
  | nil => simp [stackRecordBitLen]
  | cons r rs ih => simp [stackRecordBitLen, ih]; omega

/-! ### 5. Canonicality (`MergedCounterSide`, `AnchoredCounterSide`), Injectivity & `IsTrulyNowhereDenseFamily` -/

private def validA_any : List (TokL × ℕ) → Bool
  | [] => true
  | (t1, d1) :: rest =>
      match rest with
      | [] =>
          match t1 with
          | .L0 => false
          | .L1 => decide (d1 ≤ 2)
          | .L0111 => true
      | (t2, d2) :: _ =>
          (match t1 with
           | .L1 => decide (d1 ≤ 2) && decide (t2 ≠ .L1)
           | .L0111 => decide (t2 = .L0)
           | .L0 =>
               match t2 with
               | .L1 => decide (d2 ≤ 1)
               | .L0111 => true
               | .L0 => false) &&
          validA_any rest

private theorem validA_any_of_validA_tail : ∀ A : List (TokL × ℕ),
    validA_tail A = true → validA_any A = true
  | [], _ => rfl
  | [(.L0, _)], h => by simp [validA_tail] at h
  | [(.L1, d)], h => h
  | [(.L0111, _)], _ => rfl
  | (.L1, d1) :: (t2, d2) :: rest, h => by
      simp only [validA_tail, Bool.and_eq_true] at h
      simp only [validA_any, Bool.and_eq_true]
      exact ⟨h.1, validA_any_of_validA_tail ((t2, d2) :: rest) h.2⟩
  | (.L0111, d1) :: (t2, d2) :: rest, h => by
      simp only [validA_tail, Bool.and_eq_true] at h
      simp only [validA_any, Bool.and_eq_true]
      exact ⟨h.1, validA_any_of_validA_tail ((t2, d2) :: rest) h.2⟩
  | (.L0, d1) :: (t2, d2) :: rest, h => by
      cases t2 with
      | L0 => simp [validA_tail] at h
      | L1 =>
          simp only [validA_tail, Bool.and_eq_true] at h
          simp only [validA_any, Bool.and_eq_true]
          exact ⟨h.1.1, validA_any_of_validA_tail ((.L1, d2) :: rest) h.2⟩
      | L0111 =>
          simp only [validA_tail, Bool.and_eq_true] at h
          simp only [validA_any, Bool.true_and]
          exact validA_any_of_validA_tail ((.L0111, d2) :: rest) h.2

private theorem validA_any_of_validA_mode (m : ListCounterMode) (A : List (TokL × ℕ))
    (h : validA_mode m A = true) : validA_any A = true := by
  cases m with
  | mBR =>
      cases A with
      | nil => simp [validA_mode] at h
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L0111 => simp [validA_mode] at h
          | L1 => exact validA_any_of_validA_tail _ h
          | L0 =>
              cases rest with
              | nil => simp [validA_mode] at h
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | L0 => simp [validA_mode] at h
                  | L1 =>
                      simp only [validA_mode, Bool.and_eq_true] at h
                      simp only [validA_any, Bool.and_eq_true]
                      exact ⟨h.1.1, validA_any_of_validA_tail _ h.2⟩
                  | L0111 =>
                      simp only [validA_mode, Bool.and_eq_true] at h
                      simp only [validA_any, Bool.true_and]
                      exact validA_any_of_validA_tail _ h.2
  | mCR =>
      cases A with
      | nil => simp [validA_mode] at h
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 => simp [validA_mode] at h
          | L0 | L0111 => exact validA_any_of_validA_tail _ h
  | mEL =>
      cases A with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [validA_mode, Bool.and_eq_true] at h
              exact validA_any_of_validA_tail _ h.2
          | L0 | L0111 => exact validA_any_of_validA_tail _ h

private theorem validA_any_tail {r : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validA_any (r :: rest) = true) : validA_any rest = true := by
  cases rest with
  | nil => rfl
  | cons p2 r2 =>
      rcases r with ⟨t1, d1⟩; rcases p2 with ⟨t2, d2⟩
      cases t1 with
      | L1 => simp only [validA_any, Bool.and_eq_true] at h; exact h.2
      | L0111 => simp only [validA_any, Bool.and_eq_true] at h; exact h.2
      | L0 =>
          cases t2 with
          | L0 => simp [validA_any] at h
          | L1 => simp only [validA_any, Bool.and_eq_true] at h; exact h.2
          | L0111 => simp only [validA_any, Bool.true_and] at h; exact h

private theorem validA_tail_tail {r : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validA_tail (r :: rest) = true) : validA_tail rest = true := by
  cases rest with
  | nil => rfl
  | cons p2 r2 =>
      rcases r with ⟨t1, d1⟩; rcases p2 with ⟨t2, d2⟩
      cases t1 with
      | L1 => simp only [validA_tail, Bool.and_eq_true] at h; exact h.2
      | L0111 => simp only [validA_tail, Bool.and_eq_true] at h; exact h.2
      | L0 =>
          cases t2 with
          | L0 => simp [validA_tail] at h
          | L1 => simp only [validA_tail, Bool.and_eq_true] at h; exact h.2
          | L0111 => simp only [validA_tail, Bool.and_eq_true] at h; exact h.2

private theorem validB_tail {r : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : validB (r :: rest) = true) : validB rest = true := by
  cases rest with
  | nil => rfl
  | cons p2 r2 =>
      rcases r with ⟨t1, d1⟩; rcases p2 with ⟨t2, d2⟩
      simp only [validB, Bool.and_eq_true] at h; exact h.2

private theorem tokA_comm_iff (t1 t2 : TokL) :
    specL.body t1 ++ specL.body t2 = specL.body t2 ++ specL.body t1 → t1 = t2 := by
  cases t1 <;> cases t2 <;> decide

private theorem tokB_comm_iff (t1 t2 : TokR) :
    specR.body t1 ++ specR.body t2 = specR.body t2 ++ specR.body t1 → t1 = t2 := by
  cases t1 <;> cases t2 <;> decide

private theorem mergedA_of_validA_any : ∀ A : List (TokL × ℕ),
    validA_any A = true → MergedCounterSide specL A
  | [], _ => trivial
  | [(t, _)], _ => by cases t <;> simp [MergedCounterSide, specL]
  | (t1, d1) :: (t2, d2) :: rest, h => by
      have hne : t1 ≠ t2 := by
        cases t1 <;> cases t2 <;> simp [validA_any] at h ⊢
      have ih := mergedA_of_validA_any ((t2, d2) :: rest) (validA_any_tail h)
      refine ⟨by cases t1 <;> simp [specL], by cases t1 <;> simp [specL], ?_, ?_, ih⟩
      · intro hbad
        have heq : t1 = t2 := by
          have hb := hbad.2.2.2.2.2
          cases t1 <;> cases t2 <;> simp [specL] at hb <;> rfl
        exact hne heq
      · cases rest with
        | nil => trivial
        | cons p3 r3 =>
            intro hcomm
            exact hne (tokA_comm_iff t1 t2 hcomm.2.2.2.2.2.2.1)

private theorem mergedB_of_validB : ∀ B : List (TokR × ℕ),
    validB B = true → MergedCounterSide specR B
  | [], _ => trivial
  | [(t, _)], _ => by cases t <;> simp [MergedCounterSide, specR]
  | (t1, d1) :: (t2, d2) :: rest, h => by
      have hne : t1 ≠ t2 := by
        simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
      have ih := mergedB_of_validB ((t2, d2) :: rest) (validB_tail h)
      refine ⟨by cases t1 <;> simp [specR], by cases t1 <;> simp [specR], ?_, ?_, ih⟩
      · intro hbad
        have heq : t1 = t2 := by
          have hb := hbad.2.2.2.2.2
          cases t1 <;> cases t2 <;> simp [specR] at hb <;> rfl
        exact hne heq
      · cases rest with
        | nil => trivial
        | cons p3 r3 =>
            intro hcomm
            exact hne (tokB_comm_iff t1 t2 hcomm.2.2.2.2.2.2.1)

private theorem anchoredA_of_validA_any : ∀ A : List (TokL × ℕ),
    validA_any A = true → AnchoredCounterSide specL A
  | [], _ => trivial
  | [(.L0, _)], h => by simp [validA_any] at h
  | [(.L1, d)], _ => ⟨1, by simp [evalCounterRecord, specL, list_repeat_succ], by decide⟩
  | [(.L0111, d)], _ => ⟨1, by simp [evalCounterRecord, specL, list_repeat_succ], by decide⟩
  | _ :: r2 :: rest, h => anchoredA_of_validA_any (r2 :: rest) (validA_any_tail h)

private theorem anchoredB_of_validB : ∀ B : List (TokR × ℕ),
    validB B = true → AnchoredCounterSide specR B
  | [], _ => trivial
  | [(.R0, _)], h => by simp [validB] at h
  | [(.R1, d)], _ => ⟨1, by simp [evalCounterRecord, specR, list_repeat_succ], by decide⟩
  | [(.R0001, d)], _ => ⟨1, by simp [evalCounterRecord, specR, list_repeat_succ], by decide⟩
  | _ :: r2 :: rest, h => anchoredB_of_validB (r2 :: rest) (validB_tail h)

theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hs
  simp only [sys, validState, Bool.and_eq_true] at hs
  obtain ⟨hA, hB⟩ := hs
  refine ⟨mergedA_of_validA_any s.L (validA_any_of_validA_mode s.mode s.L hA),
          mergedB_of_validB s.R hB,
          anchoredA_of_validA_any s.L (validA_any_of_validA_mode s.mode s.L hA),
          anchoredB_of_validB s.R hB⟩

-- Head bit & non-blank helpers for injectivity
private theorem encA_ne_default : ∀ A : List (TokL × ℕ),
    validA_any A = true → A ≠ [] → encCounterHalf specL A ≠ default
  | [], _, hne => absurd rfl hne
  | [(.L0, _)], h, _ => by simp [validA_any] at h
  | [(.L1, d)], _, _ => by
      intro heq
      have h0 := congrArg (fun t => t.nth 0) heq
      rw [encA_cons_A1, lb_repeat_ones_nth, default_nth] at h0
      simp at h0
  | [(.L0111, d)], _, _ => by
      intro heq
      have h1 := congrArg (fun t => t.nth 1) heq
      rw [encA_cons_A0111, list_repeat_succ, ListBlank.append_assoc, default_nth] at h1
      simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero] at h1
  | (t1, d1) :: (t2, d2) :: rest, h, _ => by
      cases t1 with
      | L1 =>
          intro heq
          have h0 := congrArg (fun t => t.nth 0) heq
          rw [encA_cons_A1, lb_repeat_ones_nth, default_nth] at h0; simp at h0
      | L0111 =>
          intro heq
          have h1 := congrArg (fun t => t.nth 1) heq
          rw [encA_cons_A0111, list_repeat_succ, ListBlank.append_assoc, default_nth] at h1
          simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero] at h1
      | L0 =>
          intro heq
          have ih := encA_ne_default ((t2, d2) :: rest) (validA_any_tail h) (by simp)
          rw [encA_cons_A0] at heq
          have hzeros : ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
            intro n; induction n with
            | zero => rfl
            | succ k hk => rw [list_repeat_succ, ListBlank.append_assoc, hk]; exact cons_zero_default
          rw [← hzeros (d1 + 1)] at heq
          exact ih (append_repeat_inj [0] (d1 + 1) heq)

private theorem encA_head_zero_if_ne_A1 {A : List (TokL × ℕ)}
    (hne : ∀ d rest, A ≠ (.L1, d) :: rest) :
    (encCounterHalf specL A).head = 0 := by
  cases A with
  | nil => rfl
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hne d rest)
      | L0 => rw [encA_cons_A0, list_repeat_succ, ListBlank.append_assoc]; exact ListBlank.head_cons _ _
      | L0111 => rw [encA_cons_A0111, list_repeat_succ, ListBlank.append_assoc]; exact ListBlank.head_cons _ _

private theorem after_A0_not_111 {d0 : ℕ} {rest : List (TokL × ℕ)}
    (hv : validA_any ((.L0, d0) :: rest) = true) {t : ListBlank (Fin 2)}
    (heq : encCounterHalf specL rest = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t) : False := by
  cases rest with
  | nil => simp [validA_any] at hv
  | cons p r =>
      rcases p with ⟨t2, d2⟩
      cases t2 with
      | L0 => simp [validA_any] at hv
      | L0111 =>
          rw [encA_cons_A0111, list_repeat_succ, ListBlank.append_assoc] at heq
          have h0 := head_eq_of_eq heq; simp at h0
      | L1 =>
          simp only [validA_any, Bool.and_eq_true, decide_eq_true_eq] at hv
          have hd2 : d2 ≤ 1 := hv.1
          have hr : validA_any ((.L1, d2) :: r) = true := hv.2
          have hne_r : ∀ d' r', r ≠ (.L1, d') :: r' := by
            intro d' r' hEq; subst hEq; simp [validA_any] at hr
          have hz := encA_head_zero_if_ne_A1 hne_r
          match d2, hd2 with
          | 0, _ =>
              rw [encA_cons_A1, list_repeat_one, append_cons_lb, append_nil_lb] at heq
              have h1 := congrArg ListBlank.head (cons_inj heq)
              rw [ListBlank.head_cons, hz] at h1; simp at h1
          | 1, _ =>
              rw [encA_cons_A1, list_repeat_succ, list_repeat_one, ListBlank.append_assoc,
                  append_cons_lb, append_nil_lb, append_cons_lb, append_nil_lb] at heq
              have h2 := congrArg ListBlank.head (cons_inj (cons_inj heq))
              rw [ListBlank.head_cons, hz] at h2; simp at h2
          | _ + 2, hd2 => omega

private theorem encA_inj : ∀ {A₁ A₂ : List (TokL × ℕ)},
    validA_any A₁ = true → validA_any A₂ = true →
    encCounterHalf specL A₁ = encCounterHalf specL A₂ → A₁ = A₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, h2, heq => absurd heq.symm (encA_ne_default (r :: rs) h2 (by simp))
  | r :: rs, [], h1, _, heq => absurd heq (encA_ne_default (r :: rs) h1 (by simp))
  | (t1, d1) :: r1, (t2, d2) :: r2, h1, h2, heq => by
      cases t1 with
      | L1 =>
          cases t2 with
          | L0 =>
              rw [encA_cons_A1, encA_cons_A0, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have := head_eq_of_eq heq; simp at this
          | L0111 =>
              rw [encA_cons_A1, encA_cons_A0111, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have := head_eq_of_eq heq; simp at this
          | L1 =>
              have hne1 : ∀ d' r', r1 ≠ (.L1, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validA_any] at h1
              have hne2 : ∀ d' r', r2 ≠ (.L1, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validA_any] at h2
              rcases lt_trichotomy d1 d2 with hlt | heqd | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encA_cons_A1, encA_cons_A1,
                    show d1 + k + 1 + 1 = (d1 + 1) + (k + 1) by omega,
                    append_repeat_add [1] (d1 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [1] (d1 + 1) heq
                rw [list_repeat_succ, ListBlank.append_assoc, append_cons_lb, append_nil_lb] at hc
                have hh := congrArg ListBlank.head hc
                rw [encA_head_zero_if_ne_A1 hne1, ListBlank.head_cons] at hh; simp at hh
              · subst heqd
                rw [encA_cons_A1, encA_cons_A1] at heq
                have hc := append_repeat_inj [1] (d1 + 1) heq
                congr 1; exact encA_inj (validA_any_tail h1) (validA_any_tail h2) hc
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encA_cons_A1, encA_cons_A1,
                    show d2 + k + 1 + 1 = (d2 + 1) + (k + 1) by omega,
                    append_repeat_add [1] (d2 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [1] (d2 + 1) heq
                rw [list_repeat_succ, ListBlank.append_assoc, append_cons_lb, append_nil_lb] at hc
                have hh := congrArg ListBlank.head hc
                rw [ListBlank.head_cons, encA_head_zero_if_ne_A1 hne2] at hh; simp at hh
      | L0 =>
          cases t2 with
          | L1 =>
              rw [encA_cons_A0, encA_cons_A1, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have := head_eq_of_eq heq; simp at this
          | L0111 =>
              rw [encA_cons_A0, encA_cons_A0111, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have hc := cons_inj heq
              cases d1 with
              | zero =>
                  exact absurd hc (after_A0_not_111 h1)
              | succ d1' =>
                  rw [list_repeat_succ, ListBlank.append_assoc] at hc
                  have := head_eq_of_eq hc; simp at this
          | L0 =>
              rcases lt_trichotomy d1 d2 with hlt | heqd | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encA_cons_A0, encA_cons_A0,
                    show d1 + k + 1 + 1 = (d1 + 1) + (k + 1) by omega,
                    append_repeat_add [0] (d1 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [0] (d1 + 1) heq
                cases r1 with
                | nil => simp [validA_any] at h1
                | cons p1 r1' =>
                    rcases p1 with ⟨tp1, dp1⟩
                    cases tp1 with
                    | L0 => simp [validA_any] at h1
                    | L1 =>
                        rw [encA_cons_A1, list_repeat_succ, list_repeat_succ,
                            ListBlank.append_assoc, ListBlank.append_assoc] at hc
                        have := head_eq_of_eq hc; simp at this
                    | L0111 =>
                        rw [encA_cons_A0111, list_repeat_succ, list_repeat_succ,
                            ListBlank.append_assoc, ListBlank.append_assoc] at hc
                        have hc2 := cons_inj hc
                        cases k with
                        | zero => exact absurd hc2.symm (after_A0_not_111 h2)
                        | succ k' =>
                            rw [list_repeat_succ, ListBlank.append_assoc] at hc2
                            have := head_eq_of_eq hc2; simp at this
              · subst heqd
                rw [encA_cons_A0, encA_cons_A0] at heq
                have hc := append_repeat_inj [0] (d1 + 1) heq
                congr 1; exact encA_inj (validA_any_tail h1) (validA_any_tail h2) hc
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encA_cons_A0, encA_cons_A0,
                    show d2 + k + 1 + 1 = (d2 + 1) + (k + 1) by omega,
                    append_repeat_add [0] (d2 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [0] (d2 + 1) heq
                cases r2 with
                | nil => simp [validA_any] at h2
                | cons p2 r2' =>
                    rcases p2 with ⟨tp2, dp2⟩
                    cases tp2 with
                    | L0 => simp [validA_any] at h2
                    | L1 =>
                        rw [encA_cons_A1, list_repeat_succ, list_repeat_succ,
                            ListBlank.append_assoc, ListBlank.append_assoc] at hc
                        have := head_eq_of_eq hc; simp at this
                    | L0111 =>
                        rw [encA_cons_A0111, list_repeat_succ, list_repeat_succ,
                            ListBlank.append_assoc, ListBlank.append_assoc] at hc
                        have hc2 := cons_inj hc
                        cases k with
                        | zero => exact absurd hc2 (after_A0_not_111 h1)
                        | succ k' =>
                            rw [list_repeat_succ, ListBlank.append_assoc] at hc2
                            have := head_eq_of_eq hc2; simp at this
      | L0111 =>
          cases t2 with
          | L1 =>
              rw [encA_cons_A0111, encA_cons_A1, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have := head_eq_of_eq heq; simp at this
          | L0 =>
              rw [encA_cons_A0111, encA_cons_A0, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have hc := cons_inj heq
              cases d2 with
              | zero => exact absurd hc.symm (after_A0_not_111 h2)
              | succ d2' =>
                  rw [list_repeat_succ, ListBlank.append_assoc] at hc
                  have := head_eq_of_eq hc; simp at this
          | L0111 =>
              rcases lt_trichotomy d1 d2 with hlt | heqd | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encA_cons_A0111, encA_cons_A0111,
                    show d1 + k + 1 + 1 = (d1 + 1) + (k + 1) by omega,
                    append_repeat_add [0, 1, 1, 1] (d1 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [0, 1, 1, 1] (d1 + 1) heq
                rw [list_repeat_succ, ListBlank.append_assoc] at hc
                cases r1 with
                | nil =>
                    have h1' := congrArg (fun t => t.nth 1) hc
                    simp [encA_nil, default_nth, head_default, tail_default, append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero] at h1'
                | cons p1 r1' =>
                    rcases p1 with ⟨tp1, dp1⟩
                    cases tp1 with
                    | L1 | L0111 => simp [validA_any] at h1
                    | L0 =>
                        rw [encA_cons_A0, list_repeat_succ, ListBlank.append_assoc] at hc
                        have hc2 := cons_inj hc
                        cases dp1 with
                        | zero => exact absurd hc2 (after_A0_not_111 (validA_any_tail h1))
                        | succ dp1' =>
                            rw [list_repeat_succ, ListBlank.append_assoc] at hc2
                            have := head_eq_of_eq hc2; simp at this
              · subst heqd
                rw [encA_cons_A0111, encA_cons_A0111] at heq
                have hc := append_repeat_inj [0, 1, 1, 1] (d1 + 1) heq
                congr 1; exact encA_inj (validA_any_tail h1) (validA_any_tail h2) hc
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encA_cons_A0111, encA_cons_A0111,
                    show d2 + k + 1 + 1 = (d2 + 1) + (k + 1) by omega,
                    append_repeat_add [0, 1, 1, 1] (d2 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [0, 1, 1, 1] (d2 + 1) heq
                rw [list_repeat_succ, ListBlank.append_assoc] at hc
                cases r2 with
                | nil =>
                    have h1' := congrArg (fun t => t.nth 1) hc
                    simp [encA_nil, default_nth, head_default, tail_default, append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero] at h1'
                | cons p2 r2' =>
                    rcases p2 with ⟨tp2, dp2⟩
                    cases tp2 with
                    | L1 | L0111 => simp [validA_any] at h2
                    | L0 =>
                        rw [encA_cons_A0, list_repeat_succ, ListBlank.append_assoc] at hc
                        have hc2 := cons_inj hc
                        cases dp2 with
                        | zero => exact absurd hc2.symm (after_A0_not_111 (validA_any_tail h2))
                        | succ dp2' =>
                            rw [list_repeat_succ, ListBlank.append_assoc] at hc2
                            have := head_eq_of_eq hc2; simp at this

private theorem encB_ne_default : ∀ B : List (TokR × ℕ),
    validB B = true → B ≠ [] → encCounterHalf specR B ≠ default
  | [], _, hne => absurd rfl hne
  | [(.R0, _)], h, _ => by simp [validB] at h
  | [(.R1, d)], _, _ => by
      intro heq
      have h0 := congrArg (fun t => t.nth 0) heq
      rw [encB_cons_B1, lb_repeat_ones_nth, default_nth] at h0; simp at h0
  | [(.R0001, d)], _, _ => by
      intro heq
      have h3 := congrArg (fun t => t.nth 3) heq
      rw [encB_cons_B0001, list_repeat_succ, ListBlank.append_assoc, default_nth] at h3
      simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero] at h3
  | (t1, d1) :: (t2, d2) :: rest, h, _ => by
      cases t1 with
      | R1 =>
          intro heq
          have h0 := congrArg (fun t => t.nth 0) heq
          rw [encB_cons_B1, lb_repeat_ones_nth, default_nth] at h0; simp at h0
      | R0001 =>
          intro heq
          have h3 := congrArg (fun t => t.nth 3) heq
          rw [encB_cons_B0001, list_repeat_succ, ListBlank.append_assoc, default_nth] at h3
          simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero] at h3
      | R0 =>
          intro heq
          have ih := encB_ne_default ((t2, d2) :: rest) (validB_tail h) (by simp)
          rw [encB_cons_B0] at heq
          have hzeros : ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
            intro n; induction n with
            | zero => rfl
            | succ k hk => rw [list_repeat_succ, ListBlank.append_assoc, hk]; exact cons_zero_default
          rw [← hzeros (d1 + 1)] at heq
          exact ih (append_repeat_inj [0] (d1 + 1) heq)

private theorem encB_head_zero_if_ne_B1 {B : List (TokR × ℕ)}
    (hne : ∀ d rest, B ≠ (.R1, d) :: rest) :
    (encCounterHalf specR B).head = 0 := by
  cases B with
  | nil => rfl
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (hne d rest)
      | R0 => rw [encB_cons_B0, list_repeat_succ, ListBlank.append_assoc]; exact ListBlank.head_cons _ _
      | R0001 => rw [encB_cons_B0001, list_repeat_succ, ListBlank.append_assoc]; exact ListBlank.head_cons _ _

private theorem encB_B0_ne_0001 {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validB ((.R0, d) :: rest) = true) {t : ListBlank (Fin 2)}
    (heq : encCounterHalf specR ((.R0, d) :: rest) = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) : False := by
  cases rest with
  | nil => simp [validB] at hv
  | cons p r =>
      rcases p with ⟨t2, d2⟩
      cases t2 with
      | R0 => simp [validB] at hv
      | R1 =>
          simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hv
          have hd : d ≤ 1 := hv.1.2
          rw [encB_cons_B0, encB_cons_B1] at heq
          match d, hd with
          | 0, _ =>
              have h1 := congrArg (fun x => x.nth 1) heq
              rw [show ([0] : List (Fin 2)) ^ (0 + 1) = [0] from rfl, append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_repeat_ones_nth] at h1
              simp [lb_cons_nth_succ, lb_cons_nth_zero] at h1
          | 1, _ =>
              have h2 := congrArg (fun x => x.nth 2) heq
              rw [show ([0] : List (Fin 2)) ^ (1 + 1) = [0, 0] from rfl, append_cons_lb, append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_succ, lb_repeat_ones_nth] at h2
              simp [lb_cons_nth_succ, lb_cons_nth_zero] at h2
          | _ + 2, hd => omega
      | R0001 =>
          rw [encB_cons_B0, encB_cons_B0001] at heq
          have h3 := congrArg (fun x => x.nth 3) heq
          rw [lb_repeat_zeros_nth] at h3
          split_ifs at h3 with hlt
          · simp [lb_cons_nth_succ, lb_cons_nth_zero] at h3
          · have : 3 - (d + 1) < 3 := by omega
            have hl3 : (encCounterHalf specR ((.R0001, d2) :: r)).nth (3 - (d + 1)) = 0 := by
              rw [encB_cons_B0001, list_repeat_succ, ListBlank.append_assoc]
              have hk : 3 - (d + 1) = 0 ∨ 3 - (d + 1) = 1 ∨ 3 - (d + 1) = 2 := by omega
              rcases hk with h0 | h1 | h2
              · rw [h0]; simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero]
              · rw [h1]; simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero]
              · rw [h2]; simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero]
            rw [← encB_cons_B0001] at h3
            rw [hl3] at h3
            simp [lb_cons_nth_succ, lb_cons_nth_zero] at h3

private theorem encB_inj : ∀ {B₁ B₂ : List (TokR × ℕ)},
    validB B₁ = true → validB B₂ = true →
    encCounterHalf specR B₁ = encCounterHalf specR B₂ → B₁ = B₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, h2, heq => absurd heq.symm (encB_ne_default (r :: rs) h2 (by simp))
  | r :: rs, [], h1, _, heq => absurd heq (encB_ne_default (r :: rs) h1 (by simp))
  | (t1, d1) :: r1, (t2, d2) :: r2, h1, h2, heq => by
      cases t1 with
      | R1 =>
          cases t2 with
          | R0 =>
              rw [encB_cons_B1, encB_cons_B0, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have := head_eq_of_eq heq; simp at this
          | R0001 =>
              rw [encB_cons_B1, encB_cons_B0001, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have := head_eq_of_eq heq; simp at this
          | R1 =>
              have hne1 : ∀ d' r', r1 ≠ (.R1, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validB] at h1
              have hne2 : ∀ d' r', r2 ≠ (.R1, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validB] at h2
              rcases lt_trichotomy d1 d2 with hlt | heqd | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encB_cons_B1, encB_cons_B1,
                    show d1 + k + 1 + 1 = (d1 + 1) + (k + 1) by omega,
                    append_repeat_add [1] (d1 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [1] (d1 + 1) heq
                rw [list_repeat_succ, ListBlank.append_assoc, append_cons_lb, append_nil_lb] at hc
                have hh := congrArg ListBlank.head hc
                rw [encB_head_zero_if_ne_B1 hne1, ListBlank.head_cons] at hh; simp at hh
              · subst heqd
                rw [encB_cons_B1, encB_cons_B1] at heq
                have hc := append_repeat_inj [1] (d1 + 1) heq
                congr 1; exact encB_inj (validB_tail h1) (validB_tail h2) hc
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encB_cons_B1, encB_cons_B1,
                    show d2 + k + 1 + 1 = (d2 + 1) + (k + 1) by omega,
                    append_repeat_add [1] (d2 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [1] (d2 + 1) heq
                rw [list_repeat_succ, ListBlank.append_assoc, append_cons_lb, append_nil_lb] at hc
                have hh := congrArg ListBlank.head hc
                rw [ListBlank.head_cons, encB_head_zero_if_ne_B1 hne2] at hh; simp at hh
      | R0 =>
          cases t2 with
          | R1 =>
              rw [encB_cons_B0, encB_cons_B1, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have := head_eq_of_eq heq; simp at this
          | R0001 =>
              rw [encB_cons_B0001, list_repeat_succ, ListBlank.append_assoc] at heq
              exact absurd heq (encB_B0_ne_0001 h1)
          | R0 =>
              rcases lt_trichotomy d1 d2 with hlt | heqd | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encB_cons_B0, encB_cons_B0,
                    show d1 + k + 1 + 1 = (d1 + 1) + (k + 1) by omega,
                    append_repeat_add [0] (d1 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [0] (d1 + 1) heq
                cases r1 with
                | nil => simp [validB] at h1
                | cons p1 r1' =>
                    rcases p1 with ⟨tp1, dp1⟩
                    cases tp1 with
                    | R0 => simp [validB] at h1
                    | R1 =>
                        rw [encB_cons_B1, list_repeat_succ, list_repeat_succ,
                            ListBlank.append_assoc, ListBlank.append_assoc] at hc
                        have := head_eq_of_eq hc; simp at this
                    | R0001 =>
                        rw [← encB_cons_B0 k r2] at hc
                        rw [encB_cons_B0001, list_repeat_succ, ListBlank.append_assoc] at hc
                        have hvk : validB ((.R0, k) :: r2) = true := by
                          cases r2 with
                          | nil => simp [validB] at h2
                          | cons p2 r2' =>
                              rcases p2 with ⟨tp2, dp2⟩
                              simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
                              refine ⟨⟨h2.1.1, ?_⟩, h2.2⟩
                              cases tp2 with
                              | R0 => simp at h2
                              | R1 => simp only [decide_eq_true_eq] at h2 ⊢; omega
                              | R0001 => simp
                        exact absurd hc.symm (encB_B0_ne_0001 hvk)
              · subst heqd
                rw [encB_cons_B0, encB_cons_B0] at heq
                have hc := append_repeat_inj [0] (d1 + 1) heq
                congr 1; exact encB_inj (validB_tail h1) (validB_tail h2) hc
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encB_cons_B0, encB_cons_B0,
                    show d2 + k + 1 + 1 = (d2 + 1) + (k + 1) by omega,
                    append_repeat_add [0] (d2 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [0] (d2 + 1) heq
                cases r2 with
                | nil => simp [validB] at h2
                | cons p2 r2' =>
                    rcases p2 with ⟨tp2, dp2⟩
                    cases tp2 with
                    | R0 => simp [validB] at h2
                    | R1 =>
                        rw [encB_cons_B1, list_repeat_succ, list_repeat_succ,
                            ListBlank.append_assoc, ListBlank.append_assoc] at hc
                        have := head_eq_of_eq hc; simp at this
                    | R0001 =>
                        rw [← encB_cons_B0 k r1] at hc
                        rw [encB_cons_B0001, list_repeat_succ, ListBlank.append_assoc] at hc
                        have hvk : validB ((.R0, k) :: r1) = true := by
                          cases r1 with
                          | nil => simp [validB] at h1
                          | cons p1 r1' =>
                              rcases p1 with ⟨tp1, dp1⟩
                              simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
                              refine ⟨⟨h1.1.1, ?_⟩, h1.2⟩
                              cases tp1 with
                              | R0 => simp at h1
                              | R1 => simp only [decide_eq_true_eq] at h1 ⊢; omega
                              | R0001 => simp
                        exact absurd hc (encB_B0_ne_0001 hvk)
      | R0001 =>
          cases t2 with
          | R1 =>
              rw [encB_cons_B0001, encB_cons_B1, list_repeat_succ, list_repeat_succ,
                  ListBlank.append_assoc, ListBlank.append_assoc] at heq
              have := head_eq_of_eq heq; simp at this
          | R0 =>
              rw [encB_cons_B0001, list_repeat_succ, ListBlank.append_assoc] at heq
              exact absurd heq.symm (encB_B0_ne_0001 h2)
          | R0001 =>
              rcases lt_trichotomy d1 d2 with hlt | heqd | hgt
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
                rw [hk, encB_cons_B0001, encB_cons_B0001,
                    show d1 + k + 1 + 1 = (d1 + 1) + (k + 1) by omega,
                    append_repeat_add [0, 0, 0, 1] (d1 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [0, 0, 0, 1] (d1 + 1) heq
                rw [list_repeat_succ, ListBlank.append_assoc] at hc
                cases r1 with
                | nil =>
                    have h3 := congrArg (fun x => x.nth 3) hc
                    simp [encB_nil, default_nth, head_default, tail_default, append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero] at h3
                | cons p1 r1' =>
                    rcases p1 with ⟨tp1, dp1⟩
                    cases tp1 with
                    | R0001 => simp [validB] at h1
                    | R1 =>
                        rw [encB_cons_B1, list_repeat_succ, ListBlank.append_assoc] at hc
                        have := head_eq_of_eq hc; simp at this
                    | R0 => exact absurd hc (encB_B0_ne_0001 (validB_tail h1))
              · subst heqd
                rw [encB_cons_B0001, encB_cons_B0001] at heq
                have hc := append_repeat_inj [0, 0, 0, 1] (d1 + 1) heq
                congr 1; exact encB_inj (validB_tail h1) (validB_tail h2) hc
              · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
                rw [hk, encB_cons_B0001, encB_cons_B0001,
                    show d2 + k + 1 + 1 = (d2 + 1) + (k + 1) by omega,
                    append_repeat_add [0, 0, 0, 1] (d2 + 1) (k + 1)] at heq
                have hc := append_repeat_inj [0, 0, 0, 1] (d2 + 1) heq
                rw [list_repeat_succ, ListBlank.append_assoc] at hc
                cases r2 with
                | nil =>
                    have h3 := congrArg (fun x => x.nth 3) hc
                    simp [encB_nil, default_nth, head_default, tail_default, append_cons_lb, append_nil_lb, lb_cons_nth_succ, lb_cons_nth_zero] at h3
                | cons p2 r2' =>
                    rcases p2 with ⟨tp2, dp2⟩
                    cases tp2 with
                    | R0001 => simp [validB] at h2
                    | R1 =>
                        rw [encB_cons_B1, list_repeat_succ, ListBlank.append_assoc] at hc
                        have := head_eq_of_eq hc; simp at this
                    | R0 => exact absurd hc.symm (encB_B0_ne_0001 (validB_tail h2))

theorem evalListCounterCfg_inj :
    ∀ s₁ s₂, sys.validState s₁ = true → sys.validState s₂ = true →
      evalListCounterCfg s₁ = evalListCounterCfg s₂ → s₁ = s₂ := by
  intro s₁ s₂ h₁ h₂ heq
  simp only [sys, validState, Bool.and_eq_true] at h₁ h₂
  obtain ⟨hA₁, hB₁⟩ := h₁
  obtain ⟨hA₂, hB₂⟩ := h₂
  have hm : s₁.mode = s₂.mode := by
    have hq := congrArg Cfg.q heq
    cases hm1 : s₁.mode <;> cases hm2 : s₂.mode <;>
      simp [evalListCounterCfg, hm1, hm2] at hq <;> rfl
  have ⟨hL_enc, hR_enc⟩ :
      encCounterHalf specL s₁.L = encCounterHalf specL s₂.L ∧
      encCounterHalf specR s₁.R = encCounterHalf specR s₂.R := by
    cases hm1 : s₁.mode <;> rw [hm1] at hm <;>
      simp only [evalListCounterCfg, hm1, ← hm] at heq
    ·
        have h1 : encCounterHalf specL s₁.L = encCounterHalf specL s₂.L := by
          have := congrArg (fun c => c.tape.left) heq; exact this
        have h2 : encCounterHalf specR s₁.R = encCounterHalf specR s₂.R := by
          apply ListBlank.ext; intro n; cases n with
          | zero => rw [ListBlank.nth_zero, ListBlank.nth_zero]; exact congrArg (fun c => c.tape.head) heq
          | succ k => rw [ListBlank.nth_succ, ListBlank.nth_succ]; exact congrArg (fun c => c.tape.right.nth k) heq
        exact ⟨h1, h2⟩
    ·
        have h1 : encCounterHalf specL s₁.L = encCounterHalf specL s₂.L := by
          have := congrArg (fun c => c.tape.left) heq; exact this
        have h2 : encCounterHalf specR s₁.R = encCounterHalf specR s₂.R := by
          apply ListBlank.ext; intro n; cases n with
          | zero => rw [ListBlank.nth_zero, ListBlank.nth_zero]; exact congrArg (fun c => c.tape.head) heq
          | succ k => rw [ListBlank.nth_succ, ListBlank.nth_succ]; exact congrArg (fun c => c.tape.right.nth k) heq
        exact ⟨h1, h2⟩
    ·
        have h2 : encCounterHalf specR s₁.R = encCounterHalf specR s₂.R := by
          have := congrArg (fun c => c.tape.right) heq; exact this
        have h1 : encCounterHalf specL s₁.L = encCounterHalf specL s₂.L := by
          apply ListBlank.ext; intro n; cases n with
          | zero => rw [ListBlank.nth_zero, ListBlank.nth_zero]; exact congrArg (fun c => c.tape.head) heq
          | succ k => rw [ListBlank.nth_succ, ListBlank.nth_succ]; exact congrArg (fun c => c.tape.left.nth k) heq
        exact ⟨h1, h2⟩
  have hL : s₁.L = s₂.L := encA_inj (validA_any_of_validA_mode s₁.mode s₁.L hA₁) (validA_any_of_validA_mode s₂.mode s₂.L hA₂) hL_enc
  have hR : s₁.R = s₂.R := encB_inj hB₁ hB₂ hR_enc
  cases s₁; cases s₂; simp only at hm hL hR; subst hm hL hR; rfl

private theorem no_four_ones_A0111_rep : ∀ (k : ℕ) (t : ListBlank (Fin 2)),
    t.nth 0 = 0 →
    (∀ i : ℕ, ¬ (t.nth i = 1 ∧ t.nth (i + 1) = 1 ∧ t.nth (i + 2) = 1 ∧ t.nth (i + 3) = 1)) →
    ∀ i : ℕ, ¬ (((([0, 1, 1, 1] : List (Fin 2)) ^ k) +> t).nth i = 1 ∧
                 ((([0, 1, 1, 1] : List (Fin 2)) ^ k) +> t).nth (i + 1) = 1 ∧
                 ((([0, 1, 1, 1] : List (Fin 2)) ^ k) +> t).nth (i + 2) = 1 ∧
                 ((([0, 1, 1, 1] : List (Fin 2)) ^ k) +> t).nth (i + 3) = 1)
  | 0, t, _, ht, i => ht i
  | k + 1, t, ht0, ht, i => by
      have hnext0 : ((([0, 1, 1, 1] : List (Fin 2)) ^ k) +> t).nth 0 = 0 := by
        cases k with
        | zero => exact ht0
        | succ k' => rw [list_repeat_succ, ListBlank.append_assoc]; exact lb_cons_nth_zero _ _
      rw [list_repeat_succ, ListBlank.append_assoc]
      intro ⟨h0, h1, h2, h3⟩
      match i with
      | 0 => simp [append_cons_lb, append_nil_lb, lb_cons_nth_zero] at h0
      | 1 =>
          simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ] at h3
          rw [ListBlank.nth_zero] at hnext0; rw [hnext0] at h3; simp at h3
      | 2 =>
          simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ] at h2
          rw [ListBlank.nth_zero] at hnext0; rw [hnext0] at h2; simp at h2
      | 3 =>
          simp [append_cons_lb, append_nil_lb, lb_cons_nth_succ] at h1
          rw [ListBlank.nth_zero] at hnext0; rw [hnext0] at h1; simp at h1
      | j + 4 =>
          simp only [append_cons_lb, append_nil_lb, lb_cons_nth_succ] at h0 h1 h2 h3
          exact no_four_ones_A0111_rep k t ht0 ht j ⟨h0, h1, h2, h3⟩

private theorem no_four_ones_A : ∀ (A : List (TokL × ℕ)), validA_any A = true →
    ∀ i : ℕ, ¬ ((encCounterHalf specL A).nth i = 1 ∧
                 (encCounterHalf specL A).nth (i + 1) = 1 ∧
                 (encCounterHalf specL A).nth (i + 2) = 1 ∧
                 (encCounterHalf specL A).nth (i + 3) = 1)
  | [], _, i => by
      intro ⟨h0, _⟩; rw [encA_nil, default_nth] at h0; simp at h0
  | (.L0, d) :: rest, hv, i => by
      rw [encA_cons_A0]
      intro ⟨h0, h1, h2, h3⟩
      rw [lb_repeat_zeros_nth] at h0 h1 h2 h3
      by_cases hlt : i < d + 1
      · simp [hlt] at h0
      · have hge : d + 1 ≤ i := by omega
        have hi0 : ¬ (i < d + 1) := by omega
        have hi1 : ¬ (i + 1 < d + 1) := by omega
        have hi2 : ¬ (i + 2 < d + 1) := by omega
        have hi3 : ¬ (i + 3 < d + 1) := by omega
        simp only [hi0, hi1, hi2, hi3, ↓reduceIte] at h0 h1 h2 h3
        rw [show i + 1 - (d + 1) = (i - (d + 1)) + 1 by omega] at h1
        rw [show i + 2 - (d + 1) = (i - (d + 1)) + 2 by omega] at h2
        rw [show i + 3 - (d + 1) = (i - (d + 1)) + 3 by omega] at h3
        exact no_four_ones_A rest (validA_any_tail hv) (i - (d + 1)) ⟨h0, h1, h2, h3⟩
  | (.L0111, d) :: rest, hv, i => by
      rw [encA_cons_A0111]
      have hne : ∀ d' r', rest ≠ (.L1, d') :: r' := by
        intro d' r' hEq; subst hEq; simp [validA_any] at hv
      have hr0 : (encCounterHalf specL rest).nth 0 = 0 := by
        rw [ListBlank.nth_zero]; exact encA_head_zero_if_ne_A1 hne
      exact no_four_ones_A0111_rep (d + 1) (encCounterHalf specL rest) hr0
        (no_four_ones_A rest (validA_any_tail hv)) i
  | (.L1, d) :: rest, hv, i => by
      have hd : d ≤ 2 := by
        cases rest with
        | nil => simp [validA_any] at hv; exact hv
        | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simp only [validA_any, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1
      have hne : ∀ d' r', rest ≠ (.L1, d') :: r' := by
        intro d' r' hEq; subst hEq; simp [validA_any] at hv
      have hr0 : (encCounterHalf specL rest).nth 0 = 0 := by
        rw [ListBlank.nth_zero]; exact encA_head_zero_if_ne_A1 hne
      rw [encA_cons_A1]
      intro ⟨h0, h1, h2, h3⟩
      rw [lb_repeat_ones_nth] at h0 h1 h2 h3
      by_cases hge : d + 1 ≤ i
      · have hi0 : ¬ (i < d + 1) := by omega
        have hi1 : ¬ (i + 1 < d + 1) := by omega
        have hi2 : ¬ (i + 2 < d + 1) := by omega
        have hi3 : ¬ (i + 3 < d + 1) := by omega
        simp only [hi0, hi1, hi2, hi3, ↓reduceIte] at h0 h1 h2 h3
        rw [show i + 1 - (d + 1) = (i - (d + 1)) + 1 by omega] at h1
        rw [show i + 2 - (d + 1) = (i - (d + 1)) + 2 by omega] at h2
        rw [show i + 3 - (d + 1) = (i - (d + 1)) + 3 by omega] at h3
        exact no_four_ones_A rest (validA_any_tail hv) (i - (d + 1)) ⟨h0, h1, h2, h3⟩
      · have hlt : i ≤ d := by omega
        have hcase : d + 1 = i + 1 ∨ d + 1 = i + 2 ∨ d + 1 = i + 3 := by omega
        rcases hcase with hEq | hEq | hEq
        · have : ¬ (i + 1 < d + 1) := by omega
          simp only [this, ↓reduceIte, show i + 1 - (d + 1) = 0 by omega, hr0] at h1; simp at h1
        · have : ¬ (i + 2 < d + 1) := by omega
          simp only [this, ↓reduceIte, show i + 2 - (d + 1) = 0 by omega, hr0] at h2; simp at h2
        · have : ¬ (i + 3 < d + 1) := by omega
          simp only [this, ↓reduceIte, show i + 3 - (d + 1) = 0 by omega, hr0] at h3; simp at h3

theorem left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => sys.validState s = true)
      (fun s => encCounterHalf sys.specL s.L) := by
  intro _ _ n
  refine ⟨[1, 1, 1, 1], by decide, fun s' hs' ⟨_, hmatch⟩ => ?_⟩
  simp only [sys, validState, Bool.and_eq_true] at hs'
  have h0 : (encCounterHalf specL s'.L).nth n = 1 := hmatch 0 (by decide)
  have h1 : (encCounterHalf specL s'.L).nth (n + 1) = 1 := hmatch 1 (by decide)
  have h2 : (encCounterHalf specL s'.L).nth (n + 2) = 1 := hmatch 2 (by decide)
  have h3 : (encCounterHalf specL s'.L).nth (n + 3) = 1 := hmatch 3 (by decide)
  exact no_four_ones_A s'.L (validA_any_of_validA_mode s'.mode _ hs'.1) n ⟨h0, h1, h2, h3⟩

/-! ### 6. Encoding, Bit-Length, Validity, and CounterHalfUpdate Algebra -/

private theorem zeros_append_default (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ k ih => rw [list_repeat_succ, ListBlank.append_assoc, ih]; exact cons_zero_default

-- ---- Side A (`TokL`): encoding ----

private theorem encA_pushA1 (n : ℕ) (A : List (TokL × ℕ)) :
    encCounterHalf specL (pushA1 n A) = (([1] : List (Fin 2)) ^ n) +> encCounterHalf specL A := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases A with
      | nil => simp [pushA1, encA_cons_A1]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushA1, encA_cons_A1]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, append_repeat_add [1]]
          | L0 | L0111 => simp [pushA1, encA_cons_A1]

private theorem encA_pushA0111 (n : ℕ) (A : List (TokL × ℕ)) :
    encCounterHalf specL (pushA0111 n A) = (([0, 1, 1, 1] : List (Fin 2)) ^ n) +> encCounterHalf specL A := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases A with
      | nil => simp [pushA0111, encA_cons_A0111]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L0111 =>
              simp only [pushA0111, encA_cons_A0111]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, append_repeat_add [0, 1, 1, 1]]
          | L0 | L1 => simp [pushA0111, encA_cons_A0111]

private theorem encA_pushA0 (n : ℕ) (A : List (TokL × ℕ)) :
    encCounterHalf specL (pushA0 n A) = (([0] : List (Fin 2)) ^ n) +> encCounterHalf specL A := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases A with
      | nil => simp only [pushA0, encA_nil]; exact (zeros_append_default (n' + 1)).symm
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L0 =>
              simp only [pushA0, encA_cons_A0]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, append_repeat_add [0]]
          | L0111 => simp [pushA0, encA_cons_A0]
          | L1 =>
              match d with
              | 0 | 1 | _ + 3 => simp [pushA0, encA_cons_A0]
              | 2 =>
                  cases n' with
                  | zero =>
                      have hp : pushA0 1 ((.L1, 2) :: rest) = pushA0111 1 rest := rfl
                      rw [hp, encA_pushA0111, encA_cons_A1]
                      rfl
                  | succ m =>
                      have hp : pushA0 (m + 2) ((.L1, 2) :: rest) = (.L0, m) :: pushA0111 1 rest := rfl
                      rw [hp, encA_cons_A0, encA_pushA0111, encA_cons_A1,
                          show m + 1 + 1 = (m + 1) + 1 by omega, append_repeat_add [0] (m + 1) 1]
                      rfl

private theorem encA_rep10A (m : ℕ) (A : List (TokL × ℕ)) :
    encCounterHalf specL (rep10A m A) = (([1, 0] : List (Fin 2)) ^ m) +> encCounterHalf specL A := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [rep10A, encA_cons_A1, encA_cons_A0, ih, list_repeat_succ, ListBlank.append_assoc]
      rfl

-- ---- Side A (`TokL`): bit length ----

private theorem sbl_pushA1 (n : ℕ) (A : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushA1 n A) = stackRecordBitLen specL A + n := by
  cases n with
  | zero => simp [pushA1]
  | succ n' =>
      cases A with
      | nil => simp [pushA1, stackRecordBitLen, bitLen_A1]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t <;> simp [pushA1, stackRecordBitLen, bitLen_A1, bitLen_A0, bitLen_A0111] <;> omega

private theorem sbl_pushA0111 (n : ℕ) (A : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushA0111 n A) = stackRecordBitLen specL A + 4 * n := by
  cases n with
  | zero => simp [pushA0111]
  | succ n' =>
      cases A with
      | nil => simp [pushA0111, stackRecordBitLen, bitLen_A0111]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t <;> simp [pushA0111, stackRecordBitLen, bitLen_A0111, bitLen_A0, bitLen_A1] <;> omega

private theorem sbl_pushA0 (n : ℕ) {A : List (TokL × ℕ)} (hne : A ≠ []) :
    stackRecordBitLen specL (pushA0 n A) = stackRecordBitLen specL A + n := by
  cases n with
  | zero => simp [pushA0]
  | succ n' =>
      cases A with
      | nil => exact absurd rfl hne
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L0 => simp [pushA0, stackRecordBitLen, bitLen_A0]; omega
          | L0111 => simp [pushA0, stackRecordBitLen, bitLen_A0]; omega
          | L1 =>
              match d with
              | 0 | 1 | _ + 3 => simp [pushA0, stackRecordBitLen, bitLen_A0, bitLen_A1]; omega
              | 2 =>
                  cases n' with
                  | zero =>
                      have hp : pushA0 1 ((.L1, 2) :: rest) = pushA0111 1 rest := rfl
                      rw [hp, sbl_pushA0111]
                      simp [stackRecordBitLen, bitLen_A1]; omega
                  | succ m =>
                      have hp : pushA0 (m + 2) ((.L1, 2) :: rest) = (.L0, m) :: pushA0111 1 rest := rfl
                      rw [hp]
                      simp [stackRecordBitLen, bitLen_A0, bitLen_A1, sbl_pushA0111]; omega

private theorem sbl_rep10A (m : ℕ) (A : List (TokL × ℕ)) :
    stackRecordBitLen specL (rep10A m A) = 2 * m + stackRecordBitLen specL A := by
  induction m with
  | zero => simp [rep10A]
  | succ k ih =>
      simp only [rep10A, stackRecordBitLen, bitLen_A1, bitLen_A0, ih]
      omega

-- ---- Side A (`TokL`): validity ----

private theorem validA_mode_B_ne_nil {A : List (TokL × ℕ)} (h : validA_mode .mBR A = true) : A ≠ [] := by
  intro heq; subst heq; simp [validA_mode] at h

private theorem validA_pushA0111_tail (n : ℕ) {A : List (TokL × ℕ)}
    (h : validA_tail A = true) (hne1 : ∀ d r, A ≠ (.L1, d) :: r) :
    validA_tail (pushA0111 n A) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
      cases A with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 => exact absurd rfl (hne1 d rest)
          | L0111 =>
              cases rest with
              | nil => rfl
              | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simpa [pushA0111, validA_tail] using h
          | L0 =>
              exact h

private theorem validA_pushA0111_C (n : ℕ) {A : List (TokL × ℕ)}
    (h : validA_tail A = true) (hne1 : ∀ d r, A ≠ (.L1, d) :: r) :
    validA_mode .mCR (pushA0111 (n + 1) A) = true := by
  have ht := validA_pushA0111_tail (n + 1) h hne1
  cases A with
  | nil => exact ht
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hne1 d rest)
      | L0111 | L0 => simpa [pushA0111, validA_mode] using ht

private theorem validA_pushA0_1 {A : List (TokL × ℕ)} (h : validA_mode .mBR A = true) :
    validA_mode .mCR (pushA0 1 A) = true := by
  cases A with
  | nil => simp [validA_mode] at h
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0111 => simp [validA_mode] at h
      | L0 =>
          cases rest with
          | nil => simp [validA_mode] at h
          | cons p2 r2 =>
              rcases p2 with ⟨t2, d2⟩
              cases t2 with
              | L0 => simp [validA_mode] at h
              | L1 =>
                  simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq] at h
                  simp only [pushA0, validA_mode, validA_tail, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨h.1.1, by omega⟩, h.2⟩
              | L0111 =>
                  simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq] at h
                  simp only [pushA0, validA_mode, validA_tail, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by omega, h.2⟩
      | L1 =>
          have hvt : validA_tail ((.L1, d) :: rest) = true := h
          match d with
          | 0 => exact hvt
          | 1 => exact hvt
          | 2 =>
              have hne1 : ∀ d' r', rest ≠ (.L1, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validA_tail] at hvt
              exact validA_pushA0111_C 0 (validA_tail_tail hvt) hne1
          | _ + 3 =>
              cases rest with
              | nil => simp [validA_tail] at hvt
              | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simp [validA_tail] at hvt

private theorem validA_pushA0_2 {A : List (TokL × ℕ)} (h : validA_mode .mBR A = true) :
    validA_mode .mBR (pushA0 2 A) = true := by
  cases A with
  | nil => simp [validA_mode] at h
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0111 => simp [validA_mode] at h
      | L0 =>
          cases rest with
          | nil => simp [validA_mode] at h
          | cons p2 r2 =>
              rcases p2 with ⟨t2, d2⟩
              cases t2 with
              | L0 => simp [validA_mode] at h
              | L1 =>
                  simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq] at h
                  simp only [pushA0, validA_mode, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨h.1.1, by omega⟩, h.2⟩
              | L0111 =>
                  simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq] at h
                  simp only [pushA0, validA_mode, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by omega, h.2⟩
      | L1 =>
          have hvt : validA_tail ((.L1, d) :: rest) = true := h
          match d with
          | 0 => exact hvt
          | 1 => exact hvt
          | 2 =>
              have hne1 : ∀ d' r', rest ≠ (.L1, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validA_tail] at hvt
              have h2 := validA_pushA0111_tail 1 (validA_tail_tail hvt) hne1
              cases rest with
              | nil => simp [pushA0, pushA0111, validA_mode, validA_tail]
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => exact absurd rfl (hne1 d2 r2)
                  | L0111 =>
                      dsimp only [pushA0, pushA0111] at h2 ⊢
                      simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨by decide, h2⟩
                  | L0 =>
                      dsimp only [pushA0, pushA0111] at h2 ⊢
                      simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨by decide, h2⟩
          | _ + 3 =>
              cases rest with
              | nil => simp [validA_tail] at hvt
              | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simp [validA_tail] at hvt

private theorem validA_pushA0_3 {A : List (TokL × ℕ)} (h : validA_mode .mBR A = true) :
    validA_mode .mCR (pushA0 3 A) = true := by
  cases A with
  | nil => simp [validA_mode] at h
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0111 => simp [validA_mode] at h
      | L0 =>
          cases rest with
          | nil => simp [validA_mode] at h
          | cons p2 r2 =>
              rcases p2 with ⟨t2, d2⟩
              cases t2 with
              | L0 => simp [validA_mode] at h
              | L1 =>
                  simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq] at h
                  simp only [pushA0, validA_mode, validA_tail, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨h.1.1, by omega⟩, h.2⟩
              | L0111 =>
                  simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq] at h
                  simp only [pushA0, validA_mode, validA_tail, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by omega, h.2⟩
      | L1 =>
          have hvt : validA_tail ((.L1, d) :: rest) = true := h
          match d with
          | 0 => exact hvt
          | 1 => exact hvt
          | 2 =>
              have hne1 : ∀ d' r', rest ≠ (.L1, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validA_tail] at hvt
              have h2 := validA_pushA0111_tail 1 (validA_tail_tail hvt) hne1
              cases rest with
              | nil => simp [pushA0, pushA0111, validA_mode, validA_tail]
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => exact absurd rfl (hne1 d2 r2)
                  | L0111 =>
                      have hp : pushA0 3 ((.L1, 2) :: (.L0111, d2) :: r2) = (.L0, 1) :: (.L0111, d2 + 1) :: r2 := rfl
                      rw [hp]; dsimp only [pushA0111] at h2
                      exact h2
                  | L0 =>
                      have hp : pushA0 3 ((.L1, 2) :: (.L0, d2) :: r2) = (.L0, 1) :: (.L0111, 0) :: (.L0, d2) :: r2 := rfl
                      rw [hp]; dsimp only [pushA0111] at h2
                      exact h2
          | _ + 3 =>
              cases rest with
              | nil => simp [validA_tail] at hvt
              | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simp [validA_tail] at hvt

private theorem validA_pushA1_3 {A : List (TokL × ℕ)}
    (h : validA_tail A = true) (hne1 : ∀ d r, A ≠ (.L1, d) :: r) :
    validA_mode .mBR (pushA1 3 A) = true := by
  cases A with
  | nil => rfl
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hne1 d rest)
      | L0 | L0111 =>
          simp only [pushA1, validA_mode, validA_tail, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by decide, by decide⟩, h⟩

private theorem validA_pushA1_1 {A : List (TokL × ℕ)}
    (h : validA_tail A = true) (hne1 : ∀ d r, A ≠ (.L1, d) :: r) :
    validA_mode .mBR (pushA1 1 A) = true ∧ validA_mode .mEL (pushA1 1 A) = true := by
  cases A with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hne1 d rest)
      | L0 =>
          have hv : validA_tail ((.L1, 0) :: (.L0, d) :: rest) = true := h
          exact ⟨hv, hv⟩
      | L0111 =>
          have hv : validA_tail ((.L1, 0) :: (.L0111, d) :: rest) = true := h
          exact ⟨hv, hv⟩

private theorem validA_rep10A_C (m : ℕ) {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validA_tail ((.L0111, d) :: rest) = true) :
    validA_mode .mCR ((.L0, 0) :: rep10A m ((.L1, 1) :: (.L0111, d) :: rest)) = true := by
  have hbase : validA_tail ((.L1, 1) :: (.L0111, d) :: rest) = true := by
    simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by decide, by decide⟩, h⟩
  have hrep : ∀ k : ℕ, validA_tail (rep10A k ((.L1, 1) :: (.L0111, d) :: rest)) = true ∧
      (∃ d1 rs, rep10A k ((.L1, 1) :: (.L0111, d) :: rest) = (.L1, d1) :: rs ∧ d1 ≤ 1) := by
    intro k
    induction k with
    | zero => exact ⟨hbase, 1, _, rfl, by decide⟩
    | succ j ih =>
        obtain ⟨hvt, d1, rs, heq, hd1⟩ := ih
        refine ⟨?_, 0, _, rfl, by decide⟩
        simp only [rep10A, heq] at hvt ⊢
        simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by decide, by decide⟩, ⟨⟨hd1, by decide⟩, hvt⟩⟩
  obtain ⟨hvt, d1, rs, heq, hd1⟩ := hrep m
  simp only [heq, validA_mode, validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hvt ⊢
  exact ⟨⟨hd1, by decide⟩, hvt⟩

-- ---- Side B (`TokR`): encoding ----

private theorem encB_pushB1 (n : ℕ) (B : List (TokR × ℕ)) :
    encCounterHalf specR (pushB1 n B) = (([1] : List (Fin 2)) ^ n) +> encCounterHalf specR B := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases B with
      | nil => simp [pushB1, encB_cons_B1]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R1 =>
              simp only [pushB1, encB_cons_B1]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, append_repeat_add [1]]
          | R0 | R0001 => simp [pushB1, encB_cons_B1]

private theorem encB_pushB0001 (n : ℕ) (B : List (TokR × ℕ)) :
    encCounterHalf specR (pushB0001 n B) = (([0, 0, 0, 1] : List (Fin 2)) ^ n) +> encCounterHalf specR B := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases B with
      | nil => simp [pushB0001, encB_cons_B0001]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0001 =>
              simp only [pushB0001, encB_cons_B0001]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, append_repeat_add [0, 0, 0, 1]]
          | R0 | R1 => simp [pushB0001, encB_cons_B0001]

private theorem encB_pushB0_raw (m : ℕ) (B : List (TokR × ℕ)) :
    encCounterHalf specR (pushB0_raw m B) = (([0] : List (Fin 2)) ^ m) +> encCounterHalf specR B := by
  cases m with
  | zero => rfl
  | succ m' =>
      cases B with
      | nil => simp only [pushB0_raw, encB_nil]; exact (zeros_append_default (m' + 1)).symm
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0 =>
              simp only [pushB0_raw, encB_cons_B0]
              rw [show d + m' + 1 + 1 = (m' + 1) + (d + 1) by omega, append_repeat_add [0]]
          | R0001 => simp [pushB0_raw, encB_cons_B0]
          | R1 =>
              match m' with
              | 0 => simp [pushB0_raw, encB_cons_B0]
              | 1 => simp [pushB0_raw, encB_cons_B0]
              | 2 =>
                  cases d with
                  | zero =>
                      dsimp only [pushB0_raw]
                      rw [encB_pushB0001, encB_cons_B1]; rfl
                  | succ d' =>
                      dsimp only [pushB0_raw]
                      rw [encB_pushB0001, encB_cons_B1, encB_cons_B1,
                          show (d' + 1 + 1 : ℕ) = 1 + (d' + 1) by omega, append_repeat_add [1] 1 (d' + 1)]
                      rfl
              | k + 3 =>
                  cases d with
                  | zero =>
                      dsimp only [pushB0_raw]
                      rw [encB_cons_B0, encB_pushB0001, encB_cons_B1,
                          show (k + 3 + 1 : ℕ) = (k + 1) + 3 by omega, append_repeat_add [0] (k + 1) 3]
                      rfl
                  | succ d' =>
                      dsimp only [pushB0_raw]
                      rw [encB_cons_B0, encB_pushB0001, encB_cons_B1, encB_cons_B1,
                          show (k + 3 + 1 : ℕ) = (k + 1) + 3 by omega, append_repeat_add [0] (k + 1) 3,
                          show (d' + 1 + 1 : ℕ) = 1 + (d' + 1) by omega, append_repeat_add [1] 1 (d' + 1)]
                      rfl

private theorem encB_pushB0 (n : ℕ) (B : List (TokR × ℕ)) :
    encCounterHalf specR (pushB0 n B) = (([0] : List (Fin 2)) ^ n) +> encCounterHalf specR B := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases B with
      | nil => simp only [pushB0, encB_nil]; exact (zeros_append_default (n' + 1)).symm
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0 =>
              dsimp only [pushB0]
              rw [encB_pushB0_raw, encB_cons_B0,
                  show (n' + 1 + d + 1 : ℕ) = (n' + 1) + (d + 1) by omega,
                  append_repeat_add [0] (n' + 1) (d + 1)]
          | R0001 => dsimp only [pushB0]; exact encB_pushB0_raw (n' + 1) _
          | R1 => dsimp only [pushB0]; exact encB_pushB0_raw (n' + 1) _

private theorem encB_pushB_01 (B : List (TokR × ℕ)) :
    encCounterHalf specR (pushB_01 B) = (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR B := by
  dsimp only [pushB_01]; rw [encB_cons_B0, encB_pushB1]; rfl

private theorem encB_pushB_0100 (k : ℕ) (B : List (TokR × ℕ)) :
    encCounterHalf specR (pushB_0100 k B) = (([0, 1, 0, 0] : List (Fin 2)) ^ k) +> encCounterHalf specR B := by
  cases k with
  | zero => rfl
  | succ k' =>
      dsimp only [pushB_0100]
      rw [encB_pushB_01, encB_pushB0001, encB_pushB0]
      have hsh := shift_01_0001 k'
      calc (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ k') +> ((([0] : List (Fin 2)) ^ 2) +> encCounterHalf specR B))
          = (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ k')) +> ((([0] : List (Fin 2)) ^ 2) +> encCounterHalf specR B) := by
              rw [ListBlank.append_assoc]; rfl
        _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ k') ++ [0, 1]) +> ((([0] : List (Fin 2)) ^ 2) +> encCounterHalf specR B) := by rw [hsh]
        _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ k') ++ [0, 1, 0, 0]) +> encCounterHalf specR B := by
              rw [ListBlank.append_assoc, ListBlank.append_assoc]; rfl
        _ = (([0, 1, 0, 0] : List (Fin 2)) ^ (k' + 1)) +> encCounterHalf specR B := by
              rw [list_repeat_succ_right [0, 1, 0, 0] k']

private theorem encB_rep10B (m : ℕ) (B : List (TokR × ℕ)) :
    encCounterHalf specR (rep10B m B) = (([1, 0] : List (Fin 2)) ^ m) +> encCounterHalf specR B := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [rep10B, encB_cons_B1, encB_cons_B0, ih, list_repeat_succ, ListBlank.append_assoc]
      rfl

private theorem encB_cSweepZeroB (m dL : ℕ) (hm : 1 ≤ m) (hdL : 1 ≤ dL) (B_tail : List (TokR × ℕ)) :
    encCounterHalf specR (cSweepZeroB m dL B_tail) =
      (([0, 1, 0, 0] : List (Fin 2)) ^ (dL + 1)) +> ((([1, 0] : List (Fin 2)) ^ (m - 1)) +>
        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR B_tail)) := by
  match m with
  | 0 => omega
  | 1 =>
      dsimp only [cSweepZeroB]
      rw [encB_cons_B0, encB_cons_B1, encB_cons_B0001, encB_pushB1]
      have hsh := shift_01_0001 (dL + 1)
      calc (([0] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ 1) +> ((([0, 0, 0, 1] : List (Fin 2)) ^ (dL + 1)) +> ((([1] : List (Fin 2)) ^ 1) +> encCounterHalf specR B_tail)))
          = (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ (dL + 1))) +> ((1 : Fin 2) >> encCounterHalf specR B_tail) := by
              rw [ListBlank.append_assoc]; rfl
        _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ (dL + 1)) ++ [0, 1]) +> ((1 : Fin 2) >> encCounterHalf specR B_tail) := by rw [hsh]
        _ = (([0, 1, 0, 0] : List (Fin 2)) ^ (dL + 1)) +> ((([1, 0] : List (Fin 2)) ^ (1 - 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR B_tail)) := by
              rw [ListBlank.append_assoc]; rfl
  | m' + 2 =>
      dsimp only [cSweepZeroB]
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hdL
      rw [show d' + 1 - 1 = d' by omega, show m' + 2 - 1 = m' + 1 by omega]
      rw [encB_cons_B0, encB_cons_B1, encB_cons_B0001, encB_cons_B0, encB_rep10B, encB_cons_B1, encB_cons_B0, encB_pushB1]
      have hsh := shift_01_0001 (d' + 1)
      have hl : (([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 2)) = (([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) ++ [0, 1, 0, 0] :=
        list_repeat_succ_right [0, 1, 0, 0] (d' + 1)
      have hr : (([1, 0] : List (Fin 2)) ^ (m' + 1)) = (([1, 0] : List (Fin 2)) ^ m') ++ [1, 0] :=
        list_repeat_succ_right [1, 0] m'
      calc (([0] : List (Fin 2)) ^ 1) +> ((([1] : List (Fin 2)) ^ 1) +> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +>
              ((([0] : List (Fin 2)) ^ 2) +> ((([1, 0] : List (Fin 2)) ^ m') +>
                ((([1] : List (Fin 2)) ^ 1) +> ((([0] : List (Fin 2)) ^ 2) +> ((([1] : List (Fin 2)) ^ 2) +> encCounterHalf specR B_tail)))))))
          = (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1))) +>
              ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m') +>
                ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR B_tail))) := by
              rw [ListBlank.append_assoc]; rfl
        _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) ++ [0, 1]) +>
              ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m') +>
                ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR B_tail))) := by rw [hsh]
        _ = (([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 2)) +> ((([1, 0] : List (Fin 2)) ^ (m' + 1)) +>
              ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR B_tail)) := by
              rw [hl, hr, ListBlank.append_assoc, ListBlank.append_assoc, ListBlank.append_assoc]; rfl

-- ---- Side B (`TokR`): bit length ----

private theorem sbl_pushB1 (n : ℕ) (B : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushB1 n B) = stackRecordBitLen specR B + n := by
  cases n with
  | zero => simp [pushB1]
  | succ n' =>
      cases B with
      | nil => simp [pushB1, stackRecordBitLen, bitLen_B1]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t <;> simp [pushB1, stackRecordBitLen, bitLen_B1, bitLen_B0, bitLen_B0001] <;> omega

private theorem sbl_pushB0001 (n : ℕ) (B : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushB0001 n B) = stackRecordBitLen specR B + 4 * n := by
  cases n with
  | zero => simp [pushB0001]
  | succ n' =>
      cases B with
      | nil => simp [pushB0001, stackRecordBitLen, bitLen_B0001]
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t <;> simp [pushB0001, stackRecordBitLen, bitLen_B0001, bitLen_B0, bitLen_B1] <;> omega

private theorem sbl_pushB0_raw (m : ℕ) {B : List (TokR × ℕ)} (hne : B ≠ []) :
    stackRecordBitLen specR (pushB0_raw m B) = stackRecordBitLen specR B + m := by
  cases m with
  | zero => simp [pushB0_raw]
  | succ m' =>
      cases B with
      | nil => exact absurd rfl hne
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0 => simp [pushB0_raw, stackRecordBitLen, bitLen_B0]; omega
          | R0001 => simp [pushB0_raw, stackRecordBitLen, bitLen_B0]; omega
          | R1 =>
              match m' with
              | 0 | 1 => simp [pushB0_raw, stackRecordBitLen, bitLen_B0, bitLen_B1]; omega
              | 2 =>
                  cases d <;> simp [pushB0_raw, sbl_pushB0001, stackRecordBitLen, bitLen_B1] <;> omega
              | k + 3 =>
                  cases d <;> simp [pushB0_raw, sbl_pushB0001, stackRecordBitLen, bitLen_B0, bitLen_B1] <;> omega

private theorem sbl_pushB0 (n : ℕ) {B : List (TokR × ℕ)} (hv : validB B = true) (hne : B ≠ []) :
    stackRecordBitLen specR (pushB0 n B) = stackRecordBitLen specR B + n := by
  cases n with
  | zero => simp [pushB0]
  | succ n' =>
      cases B with
      | nil => exact absurd rfl hne
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0 =>
              have hrne : rest ≠ [] := by intro hEq; subst hEq; simp [validB] at hv
              dsimp only [pushB0]
              rw [sbl_pushB0_raw _ hrne]
              simp [stackRecordBitLen, bitLen_B0]; omega
          | R0001 => dsimp only [pushB0]; exact sbl_pushB0_raw (n' + 1) (by simp)
          | R1 => dsimp only [pushB0]; exact sbl_pushB0_raw (n' + 1) (by simp)

private theorem sbl_pushB_01 (B : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushB_01 B) = stackRecordBitLen specR B + 2 := by
  simp [pushB_01, stackRecordBitLen, bitLen_B0, sbl_pushB1]; omega

private theorem sbl_rep10B (m : ℕ) (B : List (TokR × ℕ)) :
    stackRecordBitLen specR (rep10B m B) = 2 * m + stackRecordBitLen specR B := by
  induction m with
  | zero => simp [rep10B]
  | succ k ih => simp [rep10B, stackRecordBitLen, bitLen_B1, bitLen_B0, ih]; omega

-- ---- Side B (`TokR`): validity ----

private theorem validB_pushB1 (n : ℕ) {B : List (TokR × ℕ)} (hv : validB B = true) :
    validB (pushB1 n B) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases B with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R1 =>
              cases rest with | nil => rfl | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simpa [pushB1, validB] using hv
          | R0 =>
              simp only [pushB1, validB, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hv⟩
          | R0001 =>
              simp only [pushB1, validB, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hv⟩

private theorem validB_pushB0001 (n : ℕ) {B : List (TokR × ℕ)} (hv : validB B = true) :
    validB (pushB0001 n B) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases B with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0001 =>
              cases rest with | nil => rfl | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simpa [pushB0001, validB] using hv
          | R0 =>
              simp only [pushB0001, validB, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hv⟩
          | R1 =>
              simp only [pushB0001, validB, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hv⟩

private theorem validB_pushB0_raw (m : ℕ) {B : List (TokR × ℕ)}
    (hv : validB B = true) (hne0 : ∀ d r, B ≠ (.R0, d) :: r) :
    validB (pushB0_raw m B) = true := by
  cases m with
  | zero => exact hv
  | succ m' =>
      cases B with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0 => exact absurd rfl (hne0 d rest)
          | R0001 =>
              simp only [pushB0_raw, validB, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by decide, trivial⟩, hv⟩
          | R1 =>
              match m' with
              | 0 | 1 =>
                  simp only [pushB0_raw, validB, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨by decide, by decide⟩, hv⟩
              | 2 =>
                  cases d with
                  | zero => exact validB_pushB0001 1 (validB_tail hv)
                  | succ d' =>
                      have hrem : validB ((.R1, d') :: rest) = true := by
                        cases rest with | nil => rfl | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simpa [validB] using hv
                      exact validB_pushB0001 1 hrem
              | k + 3 =>
                  have hsub : ∀ after : List (TokR × ℕ), validB after = true →
                      validB ((.R0, k) :: pushB0001 1 after) = true := by
                    intro after ha
                    have hp := validB_pushB0001 1 ha
                    cases after with
                    | nil => simp [pushB0001, validB]
                    | cons q rs =>
                        rcases q with ⟨tq, dq⟩
                        cases tq <;> simp only [pushB0001, validB, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;>
                          exact ⟨⟨by decide, trivial⟩, hp⟩
                  cases d with
                  | zero => exact hsub rest (validB_tail hv)
                  | succ d' =>
                      have hrem : validB ((.R1, d') :: rest) = true := by
                        cases rest with | nil => rfl | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simpa [validB] using hv
                      exact hsub ((.R1, d') :: rest) hrem

private theorem validB_pushB0 (n : ℕ) {B : List (TokR × ℕ)} (hv : validB B = true) :
    validB (pushB0 n B) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases B with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0 =>
              have hne0 : ∀ d' r', rest ≠ (.R0, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validB] at hv
              exact validB_pushB0_raw (n' + 1 + d + 1) (validB_tail hv) hne0
          | R0001 =>
              exact validB_pushB0_raw (n' + 1) hv (by intro d' r' hEq; cases hEq)
          | R1 =>
              exact validB_pushB0_raw (n' + 1) hv (by intro d' r' hEq; cases hEq)

private theorem validB_pushB_01 {B : List (TokR × ℕ)} (hv : validB B = true) :
    validB (pushB_01 B) = true := by
  have h1 := validB_pushB1 1 hv
  cases B with
  | nil => simp [pushB_01, pushB1, validB]
  | cons p rest =>
      rcases p with ⟨t, d⟩
      cases t <;> simp only [pushB_01, pushB1, validB, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢ <;>
        exact ⟨⟨by decide, by decide⟩, h1⟩

private theorem validB_pushB_0100 (k : ℕ) {B : List (TokR × ℕ)} (hv : validB B = true) :
    validB (pushB_0100 k B) = true := by
  cases k with
  | zero => exact hv
  | succ k' => exact validB_pushB_01 (validB_pushB0001 k' (validB_pushB0 2 hv))

private theorem validB_cSweepZeroB (m dL : ℕ) {B_tail : List (TokR × ℕ)} (hv : validB B_tail = true) :
    validB (cSweepZeroB m dL B_tail) = true := by
  have hpush1 : validB (pushB1 1 B_tail) = true := validB_pushB1 1 hv
  have hpush2 : validB (pushB1 2 B_tail) = true := validB_pushB1 2 hv
  have hstarts1 : ∀ n, 1 ≤ n → ∃ d1 r1, pushB1 n B_tail = (.R1, d1) :: r1 := by
    intro n hn; cases n with
    | zero => omega
    | succ n' =>
        cases B_tail with
        | nil => exact ⟨n', [], rfl⟩
        | cons p rs => rcases p with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩
  match m with
  | 0 | 1 =>
      obtain ⟨d1, r1, hEq⟩ := hstarts1 1 (by decide)
      dsimp only [cSweepZeroB]
      rw [hEq] at hpush1 ⊢
      simp only [validB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by decide, by decide⟩, ⟨⟨by decide, trivial⟩, ⟨⟨by decide, trivial⟩, hpush1⟩⟩⟩
  | m' + 2 =>
      obtain ⟨d1, r1, hEq⟩ := hstarts1 2 (by decide)
      have hbase : validB ((.R1, 0) :: (.R0, 1) :: pushB1 2 B_tail) = true := by
        rw [hEq] at hpush2 ⊢
        simp only [validB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by decide, trivial⟩, ⟨⟨by decide, by decide⟩, hpush2⟩⟩
      have hrep : ∀ k : ℕ, validB (rep10B k ((.R1, 0) :: (.R0, 1) :: pushB1 2 B_tail)) = true ∧
          ∃ rs, rep10B k ((.R1, 0) :: (.R0, 1) :: pushB1 2 B_tail) = (.R1, 0) :: rs := by
        intro k
        induction k with
        | zero => exact ⟨hbase, _, rfl⟩
        | succ j ih =>
            obtain ⟨hvj, rs, hEqj⟩ := ih
            refine ⟨?_, _, rfl⟩
            simp only [rep10B, hEqj] at hvj ⊢
            simp only [validB, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨by decide, trivial⟩, ⟨⟨by decide, by decide⟩, hvj⟩⟩
      obtain ⟨hvm, rs, hEqm⟩ := hrep m'
      dsimp only [cSweepZeroB]
      rw [hEqm] at hvm ⊢
      simp only [validB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by decide, by decide⟩, ⟨⟨by decide, trivial⟩, ⟨⟨by decide, trivial⟩, ⟨⟨by decide, by decide⟩, hvm⟩⟩⟩⟩

-- ---- CounterHalfUpdate Composition Helpers ----

private theorem chu_refl {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    CounterHalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem chu_prefix {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest)
      (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem chu_pref_pushA1 (u v : List (TokL × ℕ)) (n : ℕ) (hn : 1 ≤ n) (rest : List (TokL × ℕ)) :
    CounterHalfUpdate specL (u ++ rest) (v ++ pushA1 n rest)
      (stackRecordBitLen specL u) (stackRecordBitLen specL v + n) false := by
  cases n with
  | zero => omega
  | succ n' =>
      cases rest with
      | nil =>
          refine Or.inl ⟨u, v ++ [(.L1, n')], [], by simp, by simp [pushA1], rfl, ?_, rfl⟩
          rw [sbl_append]; simp [stackRecordBitLen, bitLen_A1]
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 =>
              refine Or.inr ⟨u, v, .L1, d, d + n' + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega
              · dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega
              · exact (decide_eq_false (by omega)).symm
          | L0 =>
              refine Or.inl ⟨u, v ++ [(.L1, n')], (.L0, d) :: rs, rfl, by simp [pushA1], rfl, ?_, rfl⟩
              rw [sbl_append]; simp [stackRecordBitLen, bitLen_A1]
          | L0111 =>
              refine Or.inl ⟨u, v ++ [(.L1, n')], (.L0111, d) :: rs, rfl, by simp [pushA1], rfl, ?_, rfl⟩
              rw [sbl_append]; simp [stackRecordBitLen, bitLen_A1]

private theorem chu_pref_pushA0111 (u v : List (TokL × ℕ)) (n : ℕ) (hn : 1 ≤ n) (rest : List (TokL × ℕ)) :
    CounterHalfUpdate specL (u ++ rest) (v ++ pushA0111 n rest)
      (stackRecordBitLen specL u) (stackRecordBitLen specL v + 4 * n) false := by
  cases n with
  | zero => omega
  | succ n' =>
      cases rest with
      | nil =>
          refine Or.inl ⟨u, v ++ [(.L0111, n')], [], by simp, by simp [pushA0111], rfl, ?_, rfl⟩
          rw [sbl_append]; simp [stackRecordBitLen, bitLen_A0111]
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t with
          | L0111 =>
              refine Or.inr ⟨u, v, .L0111, d, d + n' + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega
              · dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega
              · exact (decide_eq_false (by omega)).symm
          | L0 =>
              refine Or.inl ⟨u, v ++ [(.L0111, n')], (.L0, d) :: rs, rfl, by simp [pushA0111], rfl, ?_, rfl⟩
              rw [sbl_append]; simp [stackRecordBitLen, bitLen_A0111]
          | L1 =>
              refine Or.inl ⟨u, v ++ [(.L0111, n')], (.L1, d) :: rs, rfl, by simp [pushA0111], rfl, ?_, rfl⟩
              rw [sbl_append]; simp [stackRecordBitLen, bitLen_A0111]

private theorem chu_pushA0 (n : ℕ) (hn : 1 ≤ n) (A : List (TokL × ℕ)) :
    ∃ rd wr, CounterHalfUpdate specL A (pushA0 n A) rd wr false ∧ rd ≤ 3 ∧ wr ≤ n + 3 := by
  cases n with
  | zero => omega
  | succ n' =>
      cases A with
      | nil => exact ⟨0, 0, chu_refl _ [], by omega, by omega⟩
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | L0 =>
              refine ⟨0, n' + 1, Or.inr ⟨[], [], .L0, d, d + n' + 1, rest, rfl, rfl, by decide,
                (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                (decide_eq_false (by omega)).symm⟩, by omega, by omega⟩
          | L0111 =>
              exact ⟨0, n' + 1,
                Or.inl ⟨[], [(.L0, n')], (.L0111, d) :: rest, rfl, rfl, rfl, by simp [stackRecordBitLen, bitLen_A0], rfl⟩,
                by omega, by omega⟩
          | L1 =>
              match d with
              | 0 | 1 | _ + 3 =>
                  exact ⟨0, n' + 1,
                    Or.inl ⟨[], [(.L0, n')], (.L1, _) :: rest, rfl, rfl, rfl, by simp [stackRecordBitLen, bitLen_A0], rfl⟩,
                    by omega, by omega⟩
              | 2 =>
                  cases n' with
                  | zero =>
                      have h1 := chu_pref_pushA0111 [(.L1, 2)] [] 1 (by decide) rest
                      simp only [stackRecordBitLen, bitLen_A1] at h1
                      exact ⟨3, 4, h1, by omega, by omega⟩
                  | succ m =>
                      have h1 := chu_pref_pushA0111 [(.L1, 2)] [(.L0, m)] 1 (by decide) rest
                      simp only [stackRecordBitLen, bitLen_A1, bitLen_A0] at h1
                      exact ⟨3, m + 1 + 4, h1, by omega, by omega⟩

private theorem chu_pref_pushB1 (u v : List (TokR × ℕ)) (n : ℕ) (hn : 1 ≤ n) (rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR (u ++ rest) (v ++ pushB1 n rest)
      (stackRecordBitLen specR u) (stackRecordBitLen specR v + n) false := by
  cases n with
  | zero => omega
  | succ n' =>
      cases rest with
      | nil =>
          refine Or.inl ⟨u, v ++ [(.R1, n')], [], by simp, by simp [pushB1], rfl, ?_, rfl⟩
          rw [sbl_append]; simp [stackRecordBitLen, bitLen_B1]
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t with
          | R1 =>
              refine Or.inr ⟨u, v, .R1, d, d + n' + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega
              · dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega
              · exact (decide_eq_false (by omega)).symm
          | R0 =>
              refine Or.inl ⟨u, v ++ [(.R1, n')], (.R0, d) :: rs, rfl, by simp [pushB1], rfl, ?_, rfl⟩
              rw [sbl_append]; simp [stackRecordBitLen, bitLen_B1]
          | R0001 =>
              refine Or.inl ⟨u, v ++ [(.R1, n')], (.R0001, d) :: rs, rfl, by simp [pushB1], rfl, ?_, rfl⟩
              rw [sbl_append]; simp [stackRecordBitLen, bitLen_B1]

private theorem chu_pref_pushB0001 (u v : List (TokR × ℕ)) (n : ℕ) (hn : 1 ≤ n) (rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR (u ++ rest) (v ++ pushB0001 n rest)
      (stackRecordBitLen specR u) (stackRecordBitLen specR v + 4 * n) false := by
  cases n with
  | zero => omega
  | succ n' =>
      cases rest with
      | nil =>
          refine Or.inl ⟨u, v ++ [(.R0001, n')], [], by simp, by simp [pushB0001], rfl, ?_, rfl⟩
          rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0001]
      | cons p rs =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0001 =>
              refine Or.inr ⟨u, v, .R0001, d, d + n' + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega
              · dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega
              · exact (decide_eq_false (by omega)).symm
          | R0 =>
              refine Or.inl ⟨u, v ++ [(.R0001, n')], (.R0, d) :: rs, rfl, by simp [pushB0001], rfl, ?_, rfl⟩
              rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0001]
          | R1 =>
              refine Or.inl ⟨u, v ++ [(.R0001, n')], (.R1, d) :: rs, rfl, by simp [pushB0001], rfl, ?_, rfl⟩
              rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0001]

private theorem chu_pushB0_peel (u v : List (TokR × ℕ)) (n : ℕ) (hn : 1 ≤ n)
    (B : List (TokR × ℕ)) (hv : validB B = true) :
    ∃ rd wr peel,
      CounterHalfUpdate specR (u ++ B) (v ++ pushB0 n B) rd wr peel ∧
      rd ≤ stackRecordBitLen specR u + 3 ∧
      wr ≤ stackRecordBitLen specR v + n + 3 ∧
      (peel = true → B ≠ [] ∧ stackRecordBitLen specR B < stackRecordBitLen specR (pushB0 n B)) := by
  cases n with
  | zero => omega
  | succ n' =>
      cases B with
      | nil =>
          refine ⟨stackRecordBitLen specR u, stackRecordBitLen specR v, false,
            chu_prefix specR u v [], by omega, by omega, by simp⟩
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0001 =>
              refine ⟨stackRecordBitLen specR u, stackRecordBitLen specR v + (n' + 1), false,
                Or.inl ⟨u, v ++ [(.R0, n')], (.R0001, d) :: rest, rfl, by simp [pushB0, pushB0_raw], rfl,
                  by rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0], rfl⟩,
                by omega, by omega, by simp⟩
          | R1 =>
              match n' with
              | 0 =>
                  refine ⟨stackRecordBitLen specR u, stackRecordBitLen specR v + 1, false,
                    Or.inl ⟨u, v ++ [(.R0, 0)], (.R1, d) :: rest, rfl, by simp [pushB0, pushB0_raw], rfl,
                      by rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0], rfl⟩,
                    by omega, by omega, by simp⟩
              | 1 =>
                  refine ⟨stackRecordBitLen specR u, stackRecordBitLen specR v + 2, false,
                    Or.inl ⟨u, v ++ [(.R0, 1)], (.R1, d) :: rest, rfl, by simp [pushB0, pushB0_raw], rfl,
                      by rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0], rfl⟩,
                    by omega, by omega, by simp⟩
              | 2 =>
                  cases d with
                  | zero =>
                      have hc := chu_pref_pushB0001 (u ++ [(.R1, 0)]) v 1 (by decide) rest
                      rw [sbl_append] at hc; simp only [stackRecordBitLen, bitLen_B1] at hc
                      refine ⟨stackRecordBitLen specR u + 1, stackRecordBitLen specR v + 4, false,
                        by simpa [pushB0, pushB0_raw, List.append_assoc] using hc,
                        by omega, by omega, by simp⟩
                  | succ d' =>
                      have hgr : stackRecordBitLen specR ((.R1, d' + 1) :: rest) <
                          stackRecordBitLen specR (pushB0 3 ((.R1, d' + 1) :: rest)) := by
                        rw [sbl_pushB0 3 hv (by simp)]; omega
                      refine ⟨stackRecordBitLen specR u + 1, stackRecordBitLen specR v + 4,
                        decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                        Or.inr ⟨u, v ++ [(.R0001, 0)], .R1, d' + 1, d', rest, rfl,
                          by simp [pushB0, pushB0_raw, pushB0001, List.append_assoc], by decide,
                          (by dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                          (by rw [sbl_append]; simp only [stackRecordBitLen, bitLen_B0001]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                          rfl⟩, by omega, by omega, fun _ => ⟨by simp, hgr⟩⟩
              | k + 3 =>
                  cases d with
                  | zero =>
                      have hc := chu_pref_pushB0001 (u ++ [(.R1, 0)]) (v ++ [(.R0, k)]) 1 (by decide) rest
                      rw [sbl_append, sbl_append] at hc; simp only [stackRecordBitLen, bitLen_B1, bitLen_B0] at hc
                      refine ⟨stackRecordBitLen specR u + 1, stackRecordBitLen specR v + (k + 1) + 4, false,
                        by simpa [pushB0, pushB0_raw, List.append_assoc] using hc,
                        by omega, by omega, by simp⟩
                  | succ d' =>
                      have hgr : stackRecordBitLen specR ((.R1, d' + 1) :: rest) <
                          stackRecordBitLen specR (pushB0 (k + 4) ((.R1, d' + 1) :: rest)) := by
                        rw [sbl_pushB0 (k + 4) hv (by simp)]; omega
                      refine ⟨stackRecordBitLen specR u + 1, stackRecordBitLen specR v + (k + 1) + 4,
                        decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                        Or.inr ⟨u, v ++ [(.R0, k), (.R0001, 0)], .R1, d' + 1, d', rest, rfl,
                          by simp [pushB0, pushB0_raw, pushB0001, List.append_assoc], by decide,
                          (by dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                          (by rw [sbl_append]; simp only [stackRecordBitLen, bitLen_B0, bitLen_B0001]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                          rfl⟩, by omega, by omega, fun _ => ⟨by simp, hgr⟩⟩
          | R0 =>
              cases rest with
              | nil => simp [validB] at hv
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | R0 => simp [validB] at hv
                  | R0001 =>
                      have hm_eq : pushB0 (n' + 1) ((.R0, d) :: (.R0001, d2) :: r2) =
                          (.R0, d + n' + 1) :: (.R0001, d2) :: r2 := by
                        simp [pushB0, pushB0_raw]; omega
                      refine ⟨stackRecordBitLen specR u, stackRecordBitLen specR v + (n' + 1), false,
                        Or.inr ⟨u, v, .R0, d, d + n' + 1, (.R0001, d2) :: r2, rfl, by rw [hm_eq], by decide,
                          (by dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                          (by dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                          (decide_eq_false (by omega)).symm⟩,
                        by omega, by omega, by simp⟩
                  | R1 =>
                      have hd : d ≤ 1 := by
                        simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
                      have hgr : stackRecordBitLen specR ((.R0, d) :: (.R1, d2) :: r2) <
                          stackRecordBitLen specR (pushB0 (n' + 1) ((.R0, d) :: (.R1, d2) :: r2)) := by
                        rw [sbl_pushB0 (n' + 1) hv (by simp)]; omega
                      set tot := n' + 1 + d + 1
                      have htot : tot ≥ 2 := by omega
                      match hm : tot - 1 with
                      | 0 => omega
                      | 1 =>
                          have h1 : tot = 2 := by omega
                          have hpush : pushB0 (n' + 1) ((.R0, d) :: (.R1, d2) :: r2) = (.R0, 1) :: (.R1, d2) :: r2 := by
                            dsimp only [pushB0]; rw [show n' + 1 + d + 1 = 2 by omega]; rfl
                          refine ⟨stackRecordBitLen specR u + (d + 1), stackRecordBitLen specR v + 2, false,
                            Or.inl ⟨u ++ [(.R0, d)], v ++ [(.R0, 1)], (.R1, d2) :: r2,
                              by simp [List.append_assoc], by rw [hpush]; simp [List.append_assoc],
                              by rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0],
                              by rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0], rfl⟩,
                            by omega, by omega, by simp⟩
                      | 2 =>
                          have hpush : pushB0 (n' + 1) ((.R0, d) :: (.R1, d2) :: r2) =
                              pushB0001 1 (match (generalizing := false) d2 with | 0 => r2 | d2' + 1 => (.R1, d2') :: r2) := by
                            dsimp only [pushB0]; rw [show n' + 1 + d + 1 = 3 by omega]; rfl
                          cases d2 with
                          | zero =>
                              have hc := chu_pref_pushB0001 (u ++ [(.R0, d), (.R1, 0)]) v 1 (by decide) r2
                              rw [sbl_append] at hc; simp only [stackRecordBitLen, bitLen_B0, bitLen_B1] at hc
                              refine ⟨stackRecordBitLen specR u + (d + 1 + 1), stackRecordBitLen specR v + 4, false,
                                by rw [hpush]; simpa [List.append_assoc] using hc,
                                by omega, by omega, by simp⟩
                          | succ d2' =>
                              refine ⟨stackRecordBitLen specR u + (d + 1) + 1, stackRecordBitLen specR v + 4,
                                decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1),
                                Or.inr ⟨u ++ [(.R0, d)], v ++ [(.R0001, 0)], .R1, d2' + 1, d2', r2,
                                  by simp [List.append_assoc],
                                  by rw [hpush]; simp [pushB0001, List.append_assoc], by decide,
                                  (by rw [sbl_append]; simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                  (by rw [sbl_append]; simp only [stackRecordBitLen, bitLen_B0001]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                  rfl⟩,
                                by omega, by omega, fun _ => ⟨by simp, hgr⟩⟩
                      | k + 3 =>
                          have hpush : pushB0 (n' + 1) ((.R0, d) :: (.R1, d2) :: r2) =
                              (.R0, k) :: pushB0001 1 (match (generalizing := false) d2 with | 0 => r2 | d2' + 1 => (.R1, d2') :: r2) := by
                            dsimp only [pushB0]; rw [show n' + 1 + d + 1 = k + 4 by omega]; rfl
                          cases d2 with
                          | zero =>
                              have hc := chu_pref_pushB0001 (u ++ [(.R0, d), (.R1, 0)]) (v ++ [(.R0, k)]) 1 (by decide) r2
                              rw [sbl_append, sbl_append] at hc; simp only [stackRecordBitLen, bitLen_B0, bitLen_B1] at hc
                              refine ⟨stackRecordBitLen specR u + (d + 1 + 1), stackRecordBitLen specR v + (k + 1) + 4, false,
                                by rw [hpush]; simpa [List.append_assoc] using hc,
                                by omega, by omega, by simp⟩
                          | succ d2' =>
                              refine ⟨stackRecordBitLen specR u + (d + 1) + 1, stackRecordBitLen specR v + (k + 1) + 4,
                                decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1),
                                Or.inr ⟨u ++ [(.R0, d)], v ++ [(.R0, k), (.R0001, 0)], .R1, d2' + 1, d2', r2,
                                  by simp [List.append_assoc],
                                  by rw [hpush]; simp [pushB0001, List.append_assoc], by decide,
                                  (by rw [sbl_append]; simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                  (by rw [sbl_append]; simp only [stackRecordBitLen, bitLen_B0, bitLen_B0001]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                  rfl⟩,
                                by omega, by omega, fun _ => ⟨by simp, hgr⟩⟩

private theorem chu_pushB_0100 (k : ℕ) (hk : 1 ≤ k) (B : List (TokR × ℕ)) (hv : validB B = true) :
    ∃ rd wr peel,
      CounterHalfUpdate specR B (pushB_0100 k B) rd wr peel ∧
      rd ≤ 3 ∧ wr ≤ 4 * k + 3 ∧
      stackRecordBitLen specR B < stackRecordBitLen specR (pushB_0100 k B) := by
  cases k with
  | zero => omega
  | succ k' =>
      have hgrow : stackRecordBitLen specR B < stackRecordBitLen specR (pushB_0100 (k' + 1) B) := by
        dsimp only [pushB_0100]
        rw [sbl_pushB_01, sbl_pushB0001]
        cases B with
        | nil => simp [pushB0, stackRecordBitLen]
        | cons _ _ => rw [sbl_pushB0 2 hv (by simp)]; omega
      cases B with
      | nil =>
          cases k' with
          | zero =>
              refine ⟨0, 2, false, Or.inl ⟨[], [(.R0, 0), (.R1, 0)], [], rfl, rfl, rfl,
                by simp [stackRecordBitLen, bitLen_B0, bitLen_B1], rfl⟩, by omega, by omega, hgrow⟩
          | succ k'' =>
              refine ⟨0, 2 + 4 * (k'' + 1), false,
                Or.inl ⟨[], [(.R0, 0), (.R1, 0), (.R0001, k'')], [], rfl,
                  by simp [pushB_0100, pushB0, pushB0001, pushB_01, pushB1], rfl,
                  by simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega, rfl⟩,
                by omega, by omega, hgrow⟩
      | cons p rest =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0001 =>
              dsimp only [pushB_0100, pushB0, pushB0_raw]
              cases k' with
              | zero =>
                  refine ⟨0, 4, false, Or.inl ⟨[], [(.R0, 0), (.R1, 0), (.R0, 1)], (.R0001, d) :: rest,
                    rfl, by simp [pushB0001, pushB_01, pushB1], rfl,
                    by simp [stackRecordBitLen, bitLen_B0, bitLen_B1], rfl⟩, by omega, by omega, hgrow⟩
              | succ k'' =>
                  refine ⟨0, 4 * (k'' + 2), false,
                    Or.inl ⟨[], [(.R0, 0), (.R1, 0), (.R0001, k''), (.R0, 1)], (.R0001, d) :: rest,
                      rfl, by simp [pushB0001, pushB_01, pushB1], rfl,
                      by simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega, rfl⟩,
                    by omega, by omega, hgrow⟩
          | R1 =>
              dsimp only [pushB_0100, pushB0, pushB0_raw]
              cases k' with
              | zero =>
                  refine ⟨0, 4, false, Or.inl ⟨[], [(.R0, 0), (.R1, 0), (.R0, 1)], (.R1, d) :: rest,
                    rfl, by simp [pushB0001, pushB_01, pushB1], rfl,
                    by simp [stackRecordBitLen, bitLen_B0, bitLen_B1], rfl⟩, by omega, by omega, hgrow⟩
              | succ k'' =>
                  refine ⟨0, 4 * (k'' + 2), false,
                    Or.inl ⟨[], [(.R0, 0), (.R1, 0), (.R0001, k''), (.R0, 1)], (.R1, d) :: rest,
                      rfl, by simp [pushB0001, pushB_01, pushB1], rfl,
                      by simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega, rfl⟩,
                    by omega, by omega, hgrow⟩
          | R0 =>
              cases rest with
              | nil => simp [validB] at hv
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | R0 => simp [validB] at hv
                  | R0001 =>
                      have hp : pushB0 2 ((.R0, d) :: (.R0001, d2) :: r2) = (.R0, d + 2) :: (.R0001, d2) :: r2 := by
                        simp [pushB0, pushB0_raw]; omega
                      cases k' with
                      | zero =>
                          refine ⟨0, 4, false,
                            Or.inr ⟨[], [(.R0, 0), (.R1, 0)], .R0, d, d + 2, (.R0001, d2) :: r2,
                              rfl, by simp [pushB_0100, hp, pushB0001, pushB_01, pushB1], by decide,
                              (by simp only [stackRecordBitLen]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                              (by simp only [stackRecordBitLen, bitLen_B0, bitLen_B1]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                              (decide_eq_false (by omega)).symm⟩,
                            by omega, by omega, hgrow⟩
                      | succ k'' =>
                          refine ⟨0, 4 * (k'' + 2), false,
                            Or.inr ⟨[], [(.R0, 0), (.R1, 0), (.R0001, k'')], .R0, d, d + 2, (.R0001, d2) :: r2,
                              rfl, by simp [pushB_0100, hp, pushB0001, pushB_01, pushB1], by decide,
                              (by simp only [stackRecordBitLen]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                              (by simp only [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                              (decide_eq_false (by omega)).symm⟩,
                            by omega, by omega, hgrow⟩
                  | R1 =>
                      have hd : d ≤ 1 := by
                        simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
                      match d, hd with
                      | _ + 2, hd => omega
                      | 0, _ =>
                        -- d = 0: 0 ++ 00 = 000 ++ 1 -> merges into B0001!
                        have hp : pushB0 2 ((.R0, 0) :: (.R1, d2) :: r2) =
                            pushB0001 1 (match (generalizing := false) d2 with | 0 => r2 | d2' + 1 => (.R1, d2') :: r2) := rfl
                        cases d2 with
                        | zero =>
                            have hEq : pushB_0100 (k' + 1) ((.R0, 0) :: (.R1, 0) :: r2) =
                                [(.R0, 0), (.R1, 0)] ++ pushB0001 (k' + 1) r2 := by
                              dsimp only [pushB_0100]; rw [hp]
                              cases k' with
                              | zero =>
                                  cases r2 with
                                  | nil => rfl
                                  | cons q rs => rcases q with ⟨tq, dq⟩; cases tq <;> rfl
                              | succ k'' =>
                                  cases r2 with
                                  | nil => simp [pushB0001, pushB_01, pushB1]
                                  | cons q rs =>
                                      rcases q with ⟨tq, dq⟩
                                      cases tq with
                                      | R0001 => simp [pushB0001, pushB_01, pushB1]; omega
                                      | R0 => simp [pushB0001, pushB_01, pushB1]
                                      | R1 => simp [pushB0001, pushB_01, pushB1]
                            have hc := chu_pref_pushB0001 [(.R0, 0), (.R1, 0)] [(.R0, 0), (.R1, 0)] (k' + 1) (by omega) r2
                            rw [hEq]
                            simp only [stackRecordBitLen, bitLen_B0, bitLen_B1] at hc
                            exact ⟨2, 2 + 4 * (k' + 1), false, hc, by omega, by omega, by rw [← hEq]; exact hgrow⟩
                        | succ d2' =>
                            have hEq : pushB_0100 (k' + 1) ((.R0, 0) :: (.R1, d2' + 1) :: r2) =
                                [(.R0, 0), (.R1, 0), (.R0001, k')] ++ (.R1, d2') :: r2 := by
                              dsimp only [pushB_0100]; rw [hp]
                              cases k' <;> simp [pushB0001, pushB_01, pushB1]
                            refine ⟨2, 2 + 4 * (k' + 1), decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1),
                              Or.inr ⟨[(.R0, 0)], [(.R0, 0), (.R1, 0), (.R0001, k')], .R1, d2' + 1, d2', r2,
                                rfl, by rw [hEq], by decide,
                                (by simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                (by simp only [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                rfl⟩, by omega, by omega, hgrow⟩
                      | 1, _ =>
                        -- d = 1: 00 ++ 00 = 0000 ++ 1 -> (.B0, 0) :: pushB0001 1 (...)!
                        have hp : pushB0 2 ((.R0, 1) :: (.R1, d2) :: r2) =
                            (.R0, 0) :: pushB0001 1 (match (generalizing := false) d2 with | 0 => r2 | d2' + 1 => (.R1, d2') :: r2) := rfl
                        cases d2 with
                        | zero =>
                            cases k' with
                            | zero =>
                                have hc := chu_pref_pushB0001 [(.R0, 1), (.R1, 0)] [(.R0, 0), (.R1, 0), (.R0, 0)] 1 (by decide) r2
                                simp only [stackRecordBitLen, bitLen_B0, bitLen_B1] at hc
                                refine ⟨3, 7, false, ?_, by omega, by omega, hgrow⟩
                                simpa only [pushB_0100, hp, pushB0001, pushB_01, pushB1, List.cons_append, List.nil_append] using hc
                            | succ k'' =>
                                have hc := chu_pref_pushB0001 [(.R0, 1), (.R1, 0)] [(.R0, 0), (.R1, 0), (.R0001, k''), (.R0, 0)] 1 (by decide) r2
                                simp only [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001] at hc
                                refine ⟨3, 3 + 4 * (k'' + 1) + 4, false, ?_, by omega, by omega, hgrow⟩
                                convert hc using 1
                                · rfl
                                · dsimp only [pushB_0100]; rw [hp]; simp [pushB0001, pushB_01, pushB1]
                                · omega
                        | succ d2' =>
                            cases k' with
                            | zero =>
                                refine ⟨3, 7, decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1),
                                  Or.inr ⟨[(.R0, 1)], [(.R0, 0), (.R1, 0), (.R0, 0), (.R0001, 0)], .R1, d2' + 1, d2', r2,
                                    rfl, by dsimp only [pushB_0100]; rw [hp]; simp [pushB0001, pushB_01, pushB1], by decide,
                                    (by simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                    (by simp only [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                    rfl⟩, by omega, by omega, hgrow⟩
                            | succ k'' =>
                                refine ⟨3, 3 + 4 * (k'' + 2), decide (d2' < d2' + 1 ∧ 2 ≤ d2' + 1),
                                  Or.inr ⟨[(.R0, 1)], [(.R0, 0), (.R1, 0), (.R0001, k''), (.R0, 0), (.R0001, 0)], .R1, d2' + 1, d2', r2,
                                    rfl, by dsimp only [pushB_0100]; rw [hp]; simp [pushB0001, pushB_01, pushB1], by decide,
                                    (by simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                    (by simp only [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                                    rfl⟩, by omega, by omega, hgrow⟩

/-! ### 7. Raw TM Transitions, Micro-Lemmas, and Public Inductive Sweeps -/

private theorem rawR_A0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 0 L ((0 : Fin 2) >> R)) = some (cfgR 1 ((1 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_A0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 0 ((0 : Fin 2) >> L) R) = some (cfgR 1 ((1 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_A1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 0 L ((1 : Fin 2) >> R)) = some (cfgL 2 L ((0 : Fin 2) >> R)) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_A1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 0 ((1 : Fin 2) >> L) R) = some (cfgL 2 L ((0 : Fin 2) >> R)) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_B0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 1 L ((0 : Fin 2) >> R)) = some (cfgR 2 ((0 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_B0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 1 ((0 : Fin 2) >> L) R) = some (cfgR 2 ((0 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_B1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 1 L ((1 : Fin 2) >> R)) = some (cfgR 5 ((0 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_B1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 1 ((1 : Fin 2) >> L) R) = some (cfgR 5 ((0 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_C0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 2 L ((0 : Fin 2) >> R)) = some (cfgR 3 ((1 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_C0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 2 ((0 : Fin 2) >> L) R) = some (cfgR 3 ((1 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_C1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 2 L ((1 : Fin 2) >> R)) = some (cfgL 4 L ((0 : Fin 2) >> R)) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_C1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 2 ((1 : Fin 2) >> L) R) = some (cfgL 4 L ((0 : Fin 2) >> R)) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_D0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 3 L ((0 : Fin 2) >> R)) = some (cfgL 0 L ((1 : Fin 2) >> R)) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_D0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 3 ((0 : Fin 2) >> L) R) = some (cfgL 0 L ((1 : Fin 2) >> R)) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_D1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 3 L ((1 : Fin 2) >> R)) = some (cfgR 0 ((1 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_D1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 3 ((1 : Fin 2) >> L) R) = some (cfgR 0 ((1 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_E0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 4 L ((0 : Fin 2) >> R)) = some (cfgL 2 L ((1 : Fin 2) >> R)) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_E0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 4 ((0 : Fin 2) >> L) R) = some (cfgL 2 L ((1 : Fin 2) >> R)) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_E1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 4 L ((1 : Fin 2) >> R)) = some (cfgR 1 ((1 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_E1 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 4 ((1 : Fin 2) >> L) R) = some (cfgR 1 ((1 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawR_F0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgR 5 L ((0 : Fin 2) >> R)) = some (cfgR 1 ((0 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem rawL_F0 (L R : ListBlank (Fin 2)) :
    step target_tm (cfgL 5 ((0 : Fin 2) >> L) R) = some (cfgR 1 ((0 : Fin 2) >> L) R) := by
  dsimp only [cfgR, cfgL]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
private theorem halt_F1_R (L R : ListBlank (Fin 2)) :
    (step target_tm (cfgR 5 L ((1 : Fin 2) >> R))).isNone = true := by
  dsimp only [cfgR]; rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl

private theorem step_B_0 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 1 L ((0 : Fin 2) >> R)) 1 = some (cfgR 2 ((0 : Fin 2) >> L) R) :=
  mstep_cons (rawR_B0 L R) (mstep_0 _)

private theorem step_B_10 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 1 L ((1 : Fin 2) >> (0 : Fin 2) >> R)) 2 = some (cfgR 1 ((0 : Fin 2) >> (0 : Fin 2) >> L) R) :=
  mstep_cons (rawR_B1 L ((0 : Fin 2) >> R)) (mstep_cons (rawR_F0 ((0 : Fin 2) >> L) R) (mstep_0 _))

private theorem step_B_100 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 1 L ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 3 = some (cfgR 2 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) R) :=
  mstep_cons (rawR_B1 L ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_F0 ((0 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((0 : Fin 2) >> (0 : Fin 2) >> L) R) (mstep_0 _)))

private theorem step_C_1 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 2 L ((1 : Fin 2) >> R)) 1 = some (cfgL 4 L ((0 : Fin 2) >> R)) :=
  mstep_cons (rawR_C1 L R) (mstep_0 _)

private theorem step_C_011 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 2 L ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 4 = some (cfgL 4 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) :=
  mstep_cons (rawR_C0 L ((1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawR_A1 ((1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_cons (rawL_C1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_0 _))))

private theorem step_C_010 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 2 L ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 3 = some (cfgR 1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) :=
  mstep_cons (rawR_C0 L ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawR_A0 ((1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_0 _)))

private theorem step_C_0100 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 2 L ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 4 = some (cfgR 2 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) :=
  mstep_cons (rawR_C0 L ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_A0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_0 _))))

private theorem step_C_00_start (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 2 L ((0 : Fin 2) >> (0 : Fin 2) >> R)) 3 = some (cfgL 2 L ((0 : Fin 2) >> (1 : Fin 2) >> R)) :=
  mstep_cons (rawR_C0 L ((0 : Fin 2) >> R)) (mstep_cons (rawR_D0 ((1 : Fin 2) >> L) R) (mstep_cons (rawL_A1 L ((1 : Fin 2) >> R)) (mstep_0 _)))

private theorem step_CL_0 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 2 ((0 : Fin 2) >> L) ((0 : Fin 2) >> R)) 3 = some (cfgL 2 L ((0 : Fin 2) >> (1 : Fin 2) >> R)) :=
  mstep_cons (rawL_C0 L ((0 : Fin 2) >> R)) (mstep_cons (rawR_D0 ((1 : Fin 2) >> L) R) (mstep_cons (rawL_A1 L ((1 : Fin 2) >> R)) (mstep_0 _)))

private theorem step_CL_1 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 2 ((1 : Fin 2) >> L) R) 1 = some (cfgL 4 L ((0 : Fin 2) >> R)) :=
  mstep_cons (rawL_C1 L R) (mstep_0 _)

private theorem step_EL_1 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((1 : Fin 2) >> L) R) 1 = some (cfgR 1 ((1 : Fin 2) >> L) R) :=
  mstep_cons (rawL_E1 L R) (mstep_0 _)

private theorem step_EL_01 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((0 : Fin 2) >> (1 : Fin 2) >> L) R) 2 = some (cfgL 4 L ((0 : Fin 2) >> (1 : Fin 2) >> R)) :=
  mstep_cons (rawL_E0 ((1 : Fin 2) >> L) R) (mstep_cons (rawL_C1 L ((1 : Fin 2) >> R)) (mstep_0 _))

private theorem step_EL_011 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) 7 = some (cfgL 4 L ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) :=
  mstep_cons (rawL_E0 ((1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_cons (rawL_C1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawL_E1 L ((0 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawR_C1 ((0 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_cons (rawL_E0 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawL_C1 L ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_0 _)))))))

private theorem step_EL_0111 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) 12 = some (cfgL 4 L ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) :=
  mstep_cons (rawL_E0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_cons (rawL_C1 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawL_E1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawR_C1 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_cons (rawL_E0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawL_C1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_E1 L ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_C1 ((0 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawL_E0 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_C1 L ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_0 _))))))))))))

private theorem step_EL_00_0 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> R)) 4 = some (cfgR 1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) :=
  mstep_cons (rawL_E0 ((0 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawL_C0 L ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawR_A0 ((1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_0 _))))

private theorem step_EL_00_1 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> R)) 6 = some (cfgR 1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) :=
  mstep_cons (rawL_E0 ((0 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawL_C0 L ((1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawR_A1 ((1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_cons (rawL_C1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawL_E1 L ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_0 _))))))

private theorem step_EL_00_00000 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) 30 = some (cfgR 1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) :=
  mstep_cons (rawL_E0 ((0 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_C0 L ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_A0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_C0 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_D0 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawL_A1 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_C0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_D0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_A1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_C1 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_E1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_C0 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_A1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawL_C1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_E1 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_C0 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawR_D0 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_cons (rawL_A1 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawL_C0 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_D0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawL_A1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawL_C1 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawL_E0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawL_C1 ((1 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawL_E1 L ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_0 _))))))))))))))))))))))))))))))

private theorem step_EL_0011_one (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) 6 = some (cfgL 4 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) :=
  mstep_cons (rawL_E1 L ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_C0 ((0 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawR_A1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) R) (mstep_cons (rawL_C1 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_0 _))))))

private theorem step_EL_1_0 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((1 : Fin 2) >> L) ((0 : Fin 2) >> R)) 2 = some (cfgR 2 ((0 : Fin 2) >> (1 : Fin 2) >> L) R) :=
  mstep_cons (rawL_E1 L ((0 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> L) R) (mstep_0 _))

private theorem step_EL_0000_10 (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)) 18 = some (cfgR 1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) :=
  mstep_cons (rawL_E0 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_C0 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_A1 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawL_C1 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawL_E1 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_B0 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> R)) (mstep_cons (rawR_C0 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> R)) (mstep_cons (rawR_D0 ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) R) (mstep_cons (rawL_A1 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawL_C0 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_D0 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> R)) (mstep_cons (rawL_A1 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawL_C1 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawL_E0 ((0 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawL_C0 L ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_D1 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_cons (rawR_A0 ((1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) (mstep_0 _))))))))))))))))))

private theorem step_EL_0000_1_nil (L : ListBlank (Fin 2)) :
    multiStep target_tm (cfgL 4 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) ((1 : Fin 2) >> default)) 18 =
      some (cfgR 1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default)) := by
  have h := step_EL_0000_10 L default
  rw [cons_zero_default] at h
  exact h

theorem sweep_C_0100 : ∀ (n : ℕ) (L R : ListBlank (Fin 2)),
    multiStep target_tm (cfgR 2 L ((([0, 1, 0, 0] : List (Fin 2)) ^ n) +> R)) (4 * n) =
      some (cfgR 2 ((([0, 1, 1, 1] : List (Fin 2)) ^ n) +> L) R)
  | 0, _, _ => rfl
  | n + 1, L, R => by
      have h1 : 4 * (n + 1) = 4 + 4 * n := by omega
      rw [h1, list_repeat_succ, ListBlank.append_assoc]
      have ha := step_C_0100 L ((([0, 1, 0, 0] : List (Fin 2)) ^ n) +> R)
      have hb := sweep_C_0100 n ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) R
      have hc := multiStep_add _ _ _ 4 (4 * n) ha hb
      have hcomm : (([0, 1, 1, 1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) =
          (([0, 1, 1, 1] : List (Fin 2)) ^ (n + 1)) +> L := by
        have : ([0, 1, 1, 1] : List (Fin 2)) ^ (n + 1) =
            (([0, 1, 1, 1] : List (Fin 2)) ^ n) ++ [0, 1, 1, 1] := list_repeat_succ_right [0, 1, 1, 1] n
        rw [this, ListBlank.append_assoc]; rfl
      rw [hcomm] at hc; exact hc

theorem sweep_EL_0111 : ∀ (n : ℕ) (L R : ListBlank (Fin 2)),
    multiStep target_tm (cfgL 4 ((([0, 1, 1, 1] : List (Fin 2)) ^ n) +> L) R) (12 * n) =
      some (cfgL 4 L ((([0, 1, 0, 0] : List (Fin 2)) ^ n) +> R))
  | 0, _, _ => rfl
  | n + 1, L, R => by
      have h1 : 12 * (n + 1) = 12 + 12 * n := by omega
      rw [h1, list_repeat_succ, ListBlank.append_assoc]
      have ha := step_EL_0111 ((([0, 1, 1, 1] : List (Fin 2)) ^ n) +> L) R
      have hb := sweep_EL_0111 n L ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R)
      have hc := multiStep_add _ _ _ 12 (12 * n) ha hb
      have hcomm : (([0, 1, 0, 0] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R) =
          (([0, 1, 0, 0] : List (Fin 2)) ^ (n + 1)) +> R := by
        have : ([0, 1, 0, 0] : List (Fin 2)) ^ (n + 1) =
            (([0, 1, 0, 0] : List (Fin 2)) ^ n) ++ [0, 1, 0, 0] := list_repeat_succ_right [0, 1, 0, 0] n
        rw [this, ListBlank.append_assoc]; rfl
      rw [hcomm] at hc; exact hc

theorem sweep_EL_01 : ∀ (n : ℕ) (L R : ListBlank (Fin 2)),
    multiStep target_tm (cfgL 4 ((([0, 1] : List (Fin 2)) ^ n) +> L) R) (2 * n) =
      some (cfgL 4 L ((([0, 1] : List (Fin 2)) ^ n) +> R))
  | 0, _, _ => rfl
  | n + 1, L, R => by
      have h1 : 2 * (n + 1) = 2 + 2 * n := by omega
      rw [h1, list_repeat_succ, ListBlank.append_assoc]
      have ha := step_EL_01 ((([0, 1] : List (Fin 2)) ^ n) +> L) R
      have hb := sweep_EL_01 n L ((0 : Fin 2) >> (1 : Fin 2) >> R)
      have hc := multiStep_add _ _ _ 2 (2 * n) ha hb
      have hcomm : (([0, 1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> (1 : Fin 2) >> R) =
          (([0, 1] : List (Fin 2)) ^ (n + 1)) +> R := by
        have : ([0, 1] : List (Fin 2)) ^ (n + 1) = (([0, 1] : List (Fin 2)) ^ n) ++ [0, 1] := list_repeat_succ_right [0, 1] n
        rw [this, ListBlank.append_assoc]; rfl
      rw [hcomm] at hc; exact hc

theorem sweep_CL_0 : ∀ (z : ℕ) (L R : ListBlank (Fin 2)),
    multiStep target_tm (cfgL 2 ((([0] : List (Fin 2)) ^ z) +> L) ((0 : Fin 2) >> R)) (3 * z) =
      some (cfgL 2 L ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ z) +> R)))
  | 0, _, _ => rfl
  | z + 1, L, R => by
      have h1 : 3 * (z + 1) = 3 + 3 * z := by omega
      rw [h1, list_repeat_succ, ListBlank.append_assoc]
      have ha := step_CL_0 ((([0] : List (Fin 2)) ^ z) +> L) R
      have hb := sweep_CL_0 z L ((1 : Fin 2) >> R)
      have hc := multiStep_add _ _ _ 3 (3 * z) ha hb
      have hcomm : (([1] : List (Fin 2)) ^ z) +> ((1 : Fin 2) >> R) = (([1] : List (Fin 2)) ^ (z + 1)) +> R := by
        have : ([1] : List (Fin 2)) ^ (z + 1) = (([1] : List (Fin 2)) ^ z) ++ [1] := list_repeat_succ_right [1] z
        rw [this, ListBlank.append_assoc]; rfl
      rw [hcomm] at hc; exact hc

theorem sweep_CR_00 (z : ℕ) (L R : ListBlank (Fin 2)) :
    multiStep target_tm (cfgR 2 ((([0] : List (Fin 2)) ^ z) +> ((1 : Fin 2) >> L)) ((0 : Fin 2) >> (0 : Fin 2) >> R)) (3 * z + 4) =
      some (cfgL 4 L ((0 : Fin 2) >> (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (z + 1)) +> R))) := by
  have h1 := step_C_00_start ((([0] : List (Fin 2)) ^ z) +> ((1 : Fin 2) >> L)) R
  have h2 := sweep_CL_0 z ((1 : Fin 2) >> L) ((1 : Fin 2) >> R)
  have h3 := step_CL_1 L ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ z) +> ((1 : Fin 2) >> R)))
  have h12 := multiStep_add _ _ _ 3 (3 * z) h1 h2
  have h123 := multiStep_add _ _ _ (3 + 3 * z) 1 h12 h3
  have hcomm : (([1] : List (Fin 2)) ^ z) +> ((1 : Fin 2) >> R) = (([1] : List (Fin 2)) ^ (z + 1)) +> R := by
    have : ([1] : List (Fin 2)) ^ (z + 1) = (([1] : List (Fin 2)) ^ z) ++ [1] := list_repeat_succ_right [1] z
    rw [this, ListBlank.append_assoc]; rfl
  rw [hcomm, show 3 + 3 * z + 1 = 3 * z + 4 by omega] at h123
  exact h123

theorem sweep_EL_0011 : ∀ (m : ℕ) (L R : ListBlank (Fin 2)),
    multiStep target_tm (cfgL 4 ((1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ m) +> R))) (6 * m) =
      some (cfgL 4 ((([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> L)) ((0 : Fin 2) >> (0 : Fin 2) >> R))
  | 0, _, _ => rfl
  | m + 1, L, R => by
      have h1 : 6 * (m + 1) = 6 + 6 * m := by omega
      rw [h1, list_repeat_succ, ListBlank.append_assoc]
      have ha := step_EL_0011_one L ((([1, 1] : List (Fin 2)) ^ m) +> R)
      have hb := sweep_EL_0011 m ((0 : Fin 2) >> (1 : Fin 2) >> L) R
      have hc := multiStep_add _ _ _ 6 (6 * m) ha hb
      have hcomm : (([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) =
          (([1, 0] : List (Fin 2)) ^ (m + 1)) +> ((1 : Fin 2) >> L) := by
        have : ([1, 0] : List (Fin 2)) ^ (m + 1) = (([1, 0] : List (Fin 2)) ^ m) ++ [1, 0] := list_repeat_succ_right [1, 0] m
        rw [this, ListBlank.append_assoc]; rfl
      rw [hcomm] at hc; exact hc

theorem sweep_CR_k1 (m : ℕ) (hm : 1 ≤ m) (L R : ListBlank (Fin 2)) :
    multiStep target_tm
      (cfgR 2 ((([0] : List (Fin 2)) ^ (2 * m - 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L))
                 ((0 : Fin 2) >> (0 : Fin 2) >> R))
      (12 * m + 3) =
      some (cfgR 2 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (1 : Fin 2) >> L)))
                 ((0 : Fin 2) >> R)) := by
  have h1 := sweep_CR_00 (2 * m - 1) ((1 : Fin 2) >> (1 : Fin 2) >> L) R
  rw [show 2 * m - 1 + 1 = 2 * m by omega, repeat_mul_two_ones] at h1
  have h2 := sweep_EL_0011 m ((1 : Fin 2) >> L) R
  have h12 := multiStep_add _ _ _ (3 * (2 * m - 1) + 4) (6 * m) h1 h2
  have h3 := step_EL_1_0
    (match m with
     | 0 => (1 : Fin 2) >> L
     | k + 1 => (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (1 : Fin 2) >> L)))
    ((0 : Fin 2) >> R)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have heq : (([1, 0] : List (Fin 2)) ^ (k + 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> L) =
      (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (1 : Fin 2) >> L)) := by
    rw [list_repeat_succ, ListBlank.append_assoc]; rfl
  dsimp only at h3
  rw [heq] at h12
  have h123 := multiStep_add _ _ _ (3 * (2 * (k + 1) - 1) + 4 + 6 * (k + 1)) 2 h12 h3
  rw [← heq, show 3 * (2 * (k + 1) - 1) + 4 + 6 * (k + 1) + 2 = 12 * (k + 1) + 3 by omega] at h123
  exact h123

theorem sweep_CR_after_k1 (m : ℕ) (hm : 1 ≤ m) (L R : ListBlank (Fin 2)) :
    multiStep target_tm
      (cfgR 2 ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (1 : Fin 2) >> L)))
                 ((0 : Fin 2) >> (0 : Fin 2) >> R))
      (2 * m + 12) =
      some (cfgL 4 L
                 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                   ((([1, 0] : List (Fin 2)) ^ (m - 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hhead : (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> L)) =
      (([0] : List (Fin 2)) ^ 1) +> ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L))) := by
    have hshift : ∀ j : ℕ, ([0] : List (Fin 2)) ++ (([1, 0] : List (Fin 2)) ^ j) = (([0, 1] : List (Fin 2)) ^ j) ++ [0] := by
      intro j; induction j with
      | zero => rfl
      | succ r ih =>
          calc ([0] : List (Fin 2)) ++ ([1, 0] ++ (([1, 0] : List (Fin 2)) ^ r))
              = [0, 1] ++ ([0] ++ (([1, 0] : List (Fin 2)) ^ r)) := rfl
            _ = [0, 1] ++ ((([0, 1] : List (Fin 2)) ^ r) ++ [0]) := by rw [ih]
            _ = (([0, 1] : List (Fin 2)) ^ (r + 1)) ++ [0] := by rw [list_repeat_succ, List.append_assoc]
    calc (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> L))
        = (0 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ++ (([1, 0] : List (Fin 2)) ^ k)) +> ((1 : Fin 2) >> (1 : Fin 2) >> L)) := by
            rw [list_repeat_succ, ListBlank.append_assoc]; rfl
      _ = (0 : Fin 2) >> (1 : Fin 2) >> (((([0, 1] : List (Fin 2)) ^ k) ++ [0]) +> ((1 : Fin 2) >> (1 : Fin 2) >> L)) := by rw [hshift k]
      _ = (([0] : List (Fin 2)) ^ 1) +> ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L))) := by
            rw [ListBlank.append_assoc]; rfl
  have h1 := sweep_CR_00 1 ((([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)) R
  have h2 := sweep_EL_01 k ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)
  have h3 := step_EL_011 L ((([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))
  have h12 := multiStep_add _ _ _ 7 (2 * k) h1 h2
  have h123 := multiStep_add _ _ _ (7 + 2 * k) 7 h12 h3
  rw [← hhead] at h123
  have hR : (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := by
    have hs := shift_01_10 k
    calc (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))
        = (([0, 1, 0] : List (Fin 2)) ++ (([0, 1] : List (Fin 2)) ^ k) ++ [0, 0, 1, 1]) +> R := by
            rw [ListBlank.append_assoc, ListBlank.append_assoc]; rfl
      _ = ([0, 1, 0, 0] ++ (([1, 0] : List (Fin 2)) ^ k) ++ [0, 1, 1]) +> R := by rw [hs]
      _ = (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := by
            rw [ListBlank.append_assoc, ListBlank.append_assoc]; rfl
  rw [hR, show 7 + 2 * k + 7 = 2 * (k + 1) + 12 by omega] at h123
  simpa only [show k + 1 - 1 = k by omega] using h123

theorem sweep_CR_full_zero (m dL : ℕ) (hm : 1 ≤ m) (L R : ListBlank (Fin 2)) :
    multiStep target_tm
      (cfgR 2 ((([0] : List (Fin 2)) ^ (2 * m - 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 1] : List (Fin 2)) ^ dL) +> L)))
                 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> R))
      (14 * m + 12 * dL + 15) =
      some (cfgL 4 L
                 ((([0, 1, 0, 0] : List (Fin 2)) ^ (dL + 1)) +> ((([1, 0] : List (Fin 2)) ^ (m - 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)))) := by
  have h1 := sweep_CR_k1 m hm ((([0, 1, 1, 1] : List (Fin 2)) ^ dL) +> L) ((0 : Fin 2) >> R)
  have h2 := sweep_CR_after_k1 m hm ((([0, 1, 1, 1] : List (Fin 2)) ^ dL) +> L) R
  have h3 := sweep_EL_0111 dL L
    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
      ((([1, 0] : List (Fin 2)) ^ (m - 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)))
  have h12 := multiStep_add _ _ _ (12 * m + 3) (2 * m + 12) h1 h2
  have h123 := multiStep_add _ _ _ (12 * m + 3 + (2 * m + 12)) (12 * dL) h12 h3
  have hcomm : (([0, 1, 0, 0] : List (Fin 2)) ^ dL) +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
      ((([1, 0] : List (Fin 2)) ^ (m - 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) =
      (([0, 1, 0, 0] : List (Fin 2)) ^ (dL + 1)) +> ((([1, 0] : List (Fin 2)) ^ (m - 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := by
    have : ([0, 1, 0, 0] : List (Fin 2)) ^ (dL + 1) = (([0, 1, 0, 0] : List (Fin 2)) ^ dL) ++ [0, 1, 0, 0] := list_repeat_succ_right [0, 1, 0, 0] dL
    rw [this, ListBlank.append_assoc]; rfl
  rw [hcomm, show 12 * m + 3 + (2 * m + 12) + 12 * dL = 14 * m + 12 * dL + 15 by omega] at h123
  exact h123

/-! ### 8. Unconditional Direction Checkers & Mirror-Symmetric `mk_prog_*` Constructors -/

private def dirCheckB (q : Fin 6) (b : Fin 2) : Bool :=
  match target_tm q b with
  | none => true
  | some (q', a) =>
      match q' with
      | some qv => if qv = 1 then match a.dir with | Dir.right => true | Dir.left => false else true
      | none => true

private def dirCheckE (q : Fin 6) (b : Fin 2) : Bool :=
  match target_tm q b with
  | none => true
  | some (q', a) =>
      match q' with
      | some qv => if qv = 4 then match a.dir with | Dir.left => true | Dir.right => false else true
      | none => true

private theorem dirCheckB_all : ∀ (q : Fin 6) (b : Fin 2), dirCheckB q b = true := by decide
private theorem dirCheckE_all : ∀ (q : Fin 6) (b : Fin 2), dirCheckE q b = true := by decide

private theorem step_to_B_dir (qv : Fin 6) (Tp : Tape (Fin 2)) (c' : Cfg (Fin 2) (Fin 6))
    (hm : step target_tm ⟨some qv, Tp⟩ = some c') (hq : c'.q = some 1) :
    glcStepMoveDir target_tm ⟨some qv, Tp⟩ = some Dir.right := by
  rcases Tp with ⟨hd, l, r⟩
  have hc := dirCheckB_all qv hd
  dsimp only [step, glcStepMoveDir] at hm ⊢
  dsimp only [dirCheckB] at hc
  cases ht : target_tm qv hd with
  | none => rw [ht] at hm; simp at hm
  | some val =>
      rcases val with ⟨q', a⟩
      rw [ht] at hc hm
      simp only [Option.map_some, Option.some.injEq] at hm ⊢
      subst hm
      cases hq' : q' with
      | none => simp [hq'] at hq
      | some qval =>
          simp only [hq', Option.some.injEq] at hq
          subst hq
          simp only [hq', ↓reduceIte] at hc
          cases hd' : a.dir with
          | right => rfl
          | left => simp [hd'] at hc

private theorem step_to_E_dir (qv : Fin 6) (Tp : Tape (Fin 2)) (c' : Cfg (Fin 2) (Fin 6))
    (hm : step target_tm ⟨some qv, Tp⟩ = some c') (hq : c'.q = some 4) :
    glcStepMoveDir target_tm ⟨some qv, Tp⟩ = some Dir.left := by
  rcases Tp with ⟨hd, l, r⟩
  have hc := dirCheckE_all qv hd
  dsimp only [step, glcStepMoveDir] at hm ⊢
  dsimp only [dirCheckE] at hc
  cases ht : target_tm qv hd with
  | none => rw [ht] at hm; simp at hm
  | some val =>
      rcases val with ⟨q', a⟩
      rw [ht] at hc hm
      simp only [Option.map_some, Option.some.injEq] at hm ⊢
      subst hm
      cases hq' : q' with
      | none => simp [hq'] at hq
      | some qval =>
          simp only [hq', Option.some.injEq] at hq
          subst hq
          simp only [hq', ↓reduceIte] at hc
          cases hd' : a.dir with
          | left => rfl
          | right => simp [hd'] at hc

private theorem final_dir_to_B {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hm : multiStep target_tm c k = some c') (hq : c'.q = some 1) :
    GLCFinalStepDir target_tm c k Dir.right := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold GLCFinalStepDir
  rw [show k' + 1 - 1 = k' by omega]
  rw [multiStep_succ] at hm
  cases hp : multiStep target_tm c k' with
  | none => rw [hp] at hm; simp at hm
  | some cp =>
      rw [hp] at hm
      cases cp with | mk qp Tp =>
        cases qp with
        | none => simp [step] at hm
        | some qv => exact ⟨⟨some qv, Tp⟩, rfl, step_to_B_dir qv Tp c' hm hq⟩

private theorem final_dir_to_E {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hm : multiStep target_tm c k = some c') (hq : c'.q = some 4) :
    GLCFinalStepDir target_tm c k Dir.left := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold GLCFinalStepDir
  rw [show k' + 1 - 1 = k' by omega]
  rw [multiStep_succ] at hm
  cases hp : multiStep target_tm c k' with
  | none => rw [hp] at hm; simp at hm
  | some cp =>
      rw [hp] at hm
      cases cp with | mk qp Tp =>
        cases qp with
        | none => simp [step] at hm
        | some qv => exact ⟨⟨some qv, Tp⟩, rfl, step_to_E_dir qv Tp c' hm hq⟩

private theorem move_dir_B0 (L R : ListBlank (Fin 2)) :
    glcStepMoveDir target_tm (cfgR 1 L ((0 : Fin 2) >> R)) = some Dir.right := by
  dsimp only [cfgR, glcStepMoveDir]
  rw [ListBlank.head_cons]; rfl

private theorem final_dir_el00_B0001 (d : ℕ) (L R : ListBlank (Fin 2)) :
    GLCFinalStepDir target_tm
      (cfgL 4 ((0 : Fin 2) >> (0 : Fin 2) >> L) ((([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> R))
      (5 + 4 * d) Dir.right := by
  have h4 := step_EL_00_0 L ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ d) +> R))
  cases d with
  | zero =>
      refine ⟨cfgR 1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ 0) +> R)),
              ?_, move_dir_B0 _ _⟩
      exact h4
  | succ d' =>
      have h1 := step_B_0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
        ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> R))
      have h5 := multiStep_add _ _ _ 4 1 h4 h1
      have hsh : (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> R) =
          (([0, 1, 0, 0] : List (Fin 2)) ^ d') +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((0 : Fin 2) >> (1 : Fin 2) >> R)) := by
        have hs := shift_01_0001 (d' + 1)
        have hcat : (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1))) +> R =
            ((([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) ++ [0, 1]) +> R := by rw [hs]
        have hl : ([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1) = (([0, 1, 0, 0] : List (Fin 2)) ^ d') ++ [0, 1, 0, 0] := list_repeat_succ_right [0, 1, 0, 0] d'
        rw [hl] at hcat
        simpa only [ListBlank.append_assoc, append_cons_lb, append_nil_lb] using hcat
      conv at h5 => rhs; rw [hsh]
      have hsw := sweep_C_0100 d' ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((0 : Fin 2) >> (1 : Fin 2) >> R))
      have h5sw := multiStep_add _ _ _ 5 (4 * d') h5 hsw
      have h3 := step_C_010 ((([0, 1, 1, 1] : List (Fin 2)) ^ d') +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L))
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)
      have hall := multiStep_add _ _ _ (5 + 4 * d') 3 h5sw h3
      refine ⟨cfgR 1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 1] : List (Fin 2)) ^ d') +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)))
                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R), ?_, move_dir_B0 _ _⟩
      rw [show 5 + 4 * (d' + 1) - 1 = 5 + 4 * d' + 3 by omega, list_repeat_succ, ListBlank.append_assoc]
      exact hall


private theorem mk_prog_RR
    {m m' : ListCounterMode} (hm : m = .mBR ∨ m = .mCR) (hm' : m' = .mBR ∨ m' = .mCR)
    {a a' : List (TokL × ℕ)} {b b' : List (TokR × ℕ)} {k rdA wrA rdB wrB : ℕ} {peelA : Bool}
    (hk : 1 ≤ k)
    (hA : CounterHalfUpdate specL a a' rdA wrA peelA)
    (hB : CounterHalfUpdate specR b b' rdB wrB false)
    (hrd : rdA + rdB ≤ k + 16)
    (hwr : wrA + wrB ≤ k + 16)
    (hgrowA : a' = [] ∨ stackRecordBitLen specL a ≤ stackRecordBitLen specL a')
    (hpeelA : peelA = true → stackRecordBitLen specL a < stackRecordBitLen specL a') :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR (mkState m a b) (mkState m' a' b') k := by
  have hr0 : modeIsRight m = true := by rcases hm with rfl | rfl <;> rfl
  have hr1 : modeIsRight m' = true := by rcases hm' with rfl | rfl <;> rfl
  refine ⟨⟨hk, rdA, wrA, rdB, wrB, peelA, false, hA, hB, hrd, hwr,
    by simp, ?_, ?_, by simp⟩, by simp [mkState, hr0, hr1], by simp [mkState, hr0, hr1]⟩
  · intro _; simp only [mkState, hr0, ↓reduceIte, modePfxL, glcEffCushionLen]
    refine ⟨?_, by simp⟩
    rcases hgrowA with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · intro hp; left; simp only [mkState, modePfxL, glcEffCushionLen]; have := hpeelA hp; omega

private theorem mk_prog_EE
    {a a' : List (TokL × ℕ)} {b b' : List (TokR × ℕ)} {k rdA wrA rdB wrB : ℕ} {peelB : Bool}
    (hk : 1 ≤ k)
    (hA : CounterHalfUpdate specL a a' rdA wrA false)
    (hB : CounterHalfUpdate specR b b' rdB wrB peelB)
    (hrd : rdA + rdB ≤ k + 16)
    (hwr : wrA + wrB ≤ k + 16)
    (hgrowB : b' = [] ∨ stackRecordBitLen specR b ≤ stackRecordBitLen specR b')
    (hpeelB : peelB = true → stackRecordBitLen specR b < stackRecordBitLen specR b') :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR (mkState .mEL a b) (mkState .mEL a' b') k := by
  refine ⟨⟨hk, rdA, wrA, rdB, wrB, false, peelB, hA, hB, hrd, hwr,
    by simp, ?_, by simp, ?_⟩, by simp [mkState, modeIsRight], by simp [mkState, modeIsRight]⟩
  · intro _; simp only [mkState, modeIsRight, Bool.false_eq_true, ↓reduceIte, modePfxR, glcEffCushionLen]
    refine ⟨?_, by simp⟩
    rcases hgrowB with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · intro hp; left; simp only [mkState, modePfxR, glcEffCushionLen]; have := hpeelB hp; omega

private theorem mk_prog_RE
    {m : ListCounterMode} (hm_m : m = .mBR ∨ m = .mCR)
    {a a' : List (TokL × ℕ)} {b b' : List (TokR × ℕ)} {k rdA wrA rdB wrB : ℕ} {peelB : Bool}
    (hk : 1 ≤ k)
    (hm : multiStep target_tm (evalListCounterCfg (mkState m a b)) k = some (evalListCounterCfg (mkState .mEL a' b')))
    (hA : CounterHalfUpdate specL a a' rdA wrA false)
    (hB : CounterHalfUpdate specR b b' rdB wrB peelB)
    (hrd : rdA + rdB ≤ k + 16)
    (hwr : wrA + wrB ≤ k + 16)
    (hpeelB : peelB = true → stackRecordBitLen specR b < stackRecordBitLen specR b' ∨
        stackRecordBitLen specL a + stackRecordBitLen specR b ≤ stackRecordBitLen specL a' + stackRecordBitLen specR b') :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR (mkState m a b) (mkState .mEL a' b') k := by
  rcases hm_m with rfl | rfl <;> (
    refine ⟨⟨hk, rdA, wrA, rdB, wrB, false, peelB, hA, hB, hrd, hwr,
      by simp, by simp [mkState, modeIsRight], by simp, ?_⟩,
      fun _ _ => final_dir_to_E hk hm rfl, by simp [mkState, modeIsRight]⟩
    intro hp
    simp only [mkState, modePfxL, modePfxR, glcEffCushionLen, modeIsRight]
    rcases hpeelB hp with hlt | htot
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by simp, by simp, by omega⟩)

private theorem mk_prog_EB
    {a a' : List (TokL × ℕ)} {b b' : List (TokR × ℕ)} {k rdA wrA rdB wrB : ℕ} {peelA peelB : Bool}
    (hk : 1 ≤ k)
    (hm : multiStep target_tm (evalListCounterCfg (mkState .mEL a b)) k = some (evalListCounterCfg (mkState .mBR a' b')))
    (hA : CounterHalfUpdate specL a a' rdA wrA peelA)
    (hB : CounterHalfUpdate specR b b' rdB wrB peelB)
    (hrd : rdA + rdB ≤ k + 16)
    (hwr : wrA + wrB ≤ k + 16)
    (hpeelB : peelB = true → stackRecordBitLen specR b < stackRecordBitLen specR b')
    (hpeelA : peelA = true → stackRecordBitLen specL a < stackRecordBitLen specL a' ∨
        stackRecordBitLen specL a + stackRecordBitLen specR b ≤ stackRecordBitLen specL a' + stackRecordBitLen specR b') :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR (mkState .mEL a b) (mkState .mBR a' b') k := by
  refine ⟨⟨hk, rdA, wrA, rdB, wrB, peelA, peelB, hA, hB, hrd, hwr,
    ?_, by simp [mkState, modeIsRight], ?_, ?_⟩,
    by simp [mkState, modeIsRight], fun _ _ => final_dir_to_B hk hm rfl⟩
  · rintro ⟨_, hpb, hnb⟩
    simp only [mkState, modePfxR, glcEffCushionLen] at hnb
    have := hpeelB hpb; omega
  · intro hp
    simp only [mkState, modePfxL, modePfxR, glcEffCushionLen, modeIsRight]
    rcases hpeelA hp with hlt | htot
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by simp, by simp, by omega⟩
  · intro hp; left; simp only [mkState, modePfxR, glcEffCushionLen]; have := hpeelB hp; omega

private theorem mk_prog_EC
    {a a' : List (TokL × ℕ)} {b b' : List (TokR × ℕ)} {k rdA wrA rdB wrB : ℕ} {peelA : Bool}
    (hk : 1 ≤ k)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg (mkState .mEL a b)) k Dir.right)
    (hA : CounterHalfUpdate specL a a' rdA wrA peelA)
    (hB : CounterHalfUpdate specR b b' rdB wrB false)
    (hrd : rdA + rdB ≤ k + 16)
    (hwr : wrA + wrB ≤ k + 16)
    (hpeelA : peelA = true → stackRecordBitLen specL a < stackRecordBitLen specL a') :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR (mkState .mEL a b) (mkState .mCR a' b') k := by
  refine ⟨⟨hk, rdA, wrA, rdB, wrB, peelA, false, hA, hB, hrd, hwr,
    by simp, by simp [mkState, modeIsRight], ?_, by simp⟩,
    by simp [mkState, modeIsRight], fun _ _ => hdir⟩
  intro hp; left; simp only [mkState, modePfxL, glcEffCushionLen]; have := hpeelA hp; omega

/-! ### 9a. Shared `cSweep` Core & Lifting Lemmas, `step_sound_mB`, `step_sound_mC` -/

private theorem eval_mkState_B (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) :
    evalListCounterCfg (mkState .mBR A B) = cfgR 1 (encCounterHalf specL A) (encCounterHalf specR B) := rfl

private theorem eval_mkState_C (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) :
    evalListCounterCfg (mkState .mCR A B) = cfgR 2 (encCounterHalf specL A) (encCounterHalf specR B) := rfl

private theorem eval_mkState_E (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) :
    evalListCounterCfg (mkState .mEL A B) = cfgL 4 (encCounterHalf specL A) (encCounterHalf specR B) := rfl

private theorem valid_mkState (m : ListCounterMode) (A : List (TokL × ℕ)) (B : List (TokR × ℕ))
    (hA : validA_mode m A = true) (hB : validB B = true) :
    sys.validState (mkState m A B) = true := by
  simp [sys, validState, mkState, hA, hB]

private def rep10A_list : ℕ → List (TokL × ℕ)
  | 0 => []
  | m + 1 => (.L1, 0) :: (.L0, 0) :: rep10A_list m

private theorem rep10A_eq_append (m : ℕ) (base : List (TokL × ℕ)) :
    rep10A m base = rep10A_list m ++ base := by
  induction m with
  | zero => rfl
  | succ k ih => simp [rep10A, rep10A_list, ih]

private theorem sbl_rep10A_list (m : ℕ) : stackRecordBitLen specL (rep10A_list m) = 2 * m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [rep10A_list, stackRecordBitLen, bitLen_A1, bitLen_A0, ih]; omega

private def rep10B_list : ℕ → List (TokR × ℕ)
  | 0 => []
  | m + 1 => (.R1, 0) :: (.R0, 0) :: rep10B_list m

private theorem rep10B_eq_append (m : ℕ) (base : List (TokR × ℕ)) :
    rep10B m base = rep10B_list m ++ base := by
  induction m with
  | zero => rfl
  | succ k ih => simp [rep10B, rep10B_list, ih]

private theorem sbl_rep10B_list (m : ℕ) : stackRecordBitLen specR (rep10B_list m) = 2 * m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [rep10B_list, stackRecordBitLen, bitLen_B1, bitLen_B0, ih]; omega

private theorem sbl_cSweepZeroB (m dL : ℕ) (hm : 1 ≤ m) (hdL : 1 ≤ dL) (B_tail : List (TokR × ℕ)) :
    stackRecordBitLen specR (cSweepZeroB m dL B_tail) =
      2 * m + 4 * dL + 5 + stackRecordBitLen specR B_tail := by
  match m with
  | 0 => omega
  | 1 =>
      simp only [cSweepZeroB, stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001, sbl_pushB1]
      omega
  | m' + 2 =>
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hdL
      simp only [cSweepZeroB, show d' + 1 - 1 = d' by omega, stackRecordBitLen, bitLen_B0, bitLen_B1,
                 bitLen_B0001, sbl_rep10B, sbl_pushB1]
      omega

private theorem chu_B0_drop (u v : List (TokR × ℕ)) (c d : ℕ) (Bs : List (TokR × ℕ)) :
    ∃ peel, CounterHalfUpdate specR (u ++ (.R0, d + c) :: Bs) (v ++ (.R0, d) :: Bs)
      (stackRecordBitLen specR u + c) (stackRecordBitLen specR v) peel := by
  refine ⟨decide (d < d + c ∧ 2 ≤ d + c), Or.inr ⟨u, v, .R0, d + c, d, Bs, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
  · dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega
  · dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega

private theorem chu_B0001_drop (u v : List (TokR × ℕ)) (d : ℕ) (Bs : List (TokR × ℕ)) :
    ∃ peel, CounterHalfUpdate specR (u ++ (.R0001, d + 1) :: Bs) (v ++ (.R0001, d) :: Bs)
      (stackRecordBitLen specR u + 4) (stackRecordBitLen specR v) peel := by
  refine ⟨decide (d < d + 1 ∧ 2 ≤ d + 1), Or.inr ⟨u, v, .R0001, d + 1, d, Bs, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
  · dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega
  · dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega

private theorem chu_cSweepZeroB_pfx (u : List (TokR × ℕ)) (m dL : ℕ) (hm : 1 ≤ m) (hdL : 1 ≤ dL)
    (B_tail : List (TokR × ℕ)) :
    CounterHalfUpdate specR (u ++ B_tail) (cSweepZeroB m dL B_tail)
      (stackRecordBitLen specR u) (2 * m + 4 * dL + 5) false := by
  match m with
  | 0 => omega
  | 1 =>
      have hc := chu_pref_pushB1 u [(.R0, 0), (.R1, 0), (.R0001, dL)] 1 (by decide) B_tail
      rw [show stackRecordBitLen specR [(.R0, 0), (.R1, 0), (.R0001, dL)] + 1 = 2 * 1 + 4 * dL + 5 by
        simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega] at hc
      exact hc
  | m' + 2 =>
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hdL
      let pfx := [(.R0, 0), (.R1, 0), (.R0001, d'), (.R0, 1)] ++ rep10B_list m' ++ [(.R1, 0), (.R0, 1)]
      have heq : cSweepZeroB (m' + 2) (d' + 1) B_tail = pfx ++ pushB1 2 B_tail := by
        dsimp only [cSweepZeroB, pfx]
        rw [show d' + 1 - 1 = d' by omega, rep10B_eq_append]
        simp [List.append_assoc]
      have hsbl : stackRecordBitLen specR pfx + 2 = 2 * (m' + 2) + 4 * (d' + 1) + 5 := by
        dsimp only [pfx]; rw [sbl_append, sbl_append, sbl_rep10B_list]
        simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega
      have hc := chu_pref_pushB1 u pfx 2 (by decide) B_tail
      rw [← heq, hsbl] at hc
      exact hc

-- Helper: `cSweepZeroB m dL ((.B0, d) :: Bs)` splits as `v ++ (.B0, d) :: Bs`!
private theorem cSweepZeroB_cons_B0 (m dL : ℕ) (hm : 1 ≤ m) (hdL : 1 ≤ dL) (d : ℕ) (Bs : List (TokR × ℕ)) :
    ∃ v, cSweepZeroB m dL ((.R0, d) :: Bs) = v ++ (.R0, d) :: Bs ∧
      stackRecordBitLen specR v = 2 * m + 4 * dL + 5 := by
  match m with
  | 0 => omega
  | 1 =>
      refine ⟨[(.R0, 0), (.R1, 0), (.R0001, dL), (.R1, 0)], rfl, ?_⟩
      simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega
  | m' + 2 =>
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hdL
      let v := [(.R0, 0), (.R1, 0), (.R0001, d'), (.R0, 1)] ++ rep10B_list m' ++ [(.R1, 0), (.R0, 1), (.R1, 1)]
      refine ⟨v, ?_, ?_⟩
      · dsimp only [cSweepZeroB, v]; rw [show d' + 1 - 1 = d' by omega, rep10B_eq_append]; simp [pushB1, List.append_assoc]
      · dsimp only [v]; rw [sbl_append, sbl_append, sbl_rep10B_list]
        simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega

private theorem cSweepZeroB_cons_B1_0 (m dL : ℕ) (hm : 1 ≤ m) (hdL : 1 ≤ dL) (rest : List (TokR × ℕ)) :
    ∃ v, cSweepZeroB m dL ((.R1, 0) :: rest) = v ++ rest ∧
      stackRecordBitLen specR v = 2 * m + 4 * dL + 6 := by
  match m with
  | 0 => omega
  | 1 =>
      refine ⟨[(.R0, 0), (.R1, 0), (.R0001, dL), (.R1, 1)], rfl, ?_⟩
      simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega
  | m' + 2 =>
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hdL
      let v := [(.R0, 0), (.R1, 0), (.R0001, d'), (.R0, 1)] ++ rep10B_list m' ++ [(.R1, 0), (.R0, 1), (.R1, 2)]
      refine ⟨v, ?_, ?_⟩
      · dsimp only [cSweepZeroB, v]; rw [show d' + 1 - 1 = d' by omega, rep10B_eq_append]; simp [pushB1, List.append_assoc]
      · dsimp only [v]; rw [sbl_append, sbl_append, sbl_rep10B_list]
        simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega

-- Decompose any valid `mC` A-stack into its 6 canonical forms!
private inductive CSweepCases (A : List (TokL × ℕ)) : Type
  | a0111_0 (rest : List (TokL × ℕ))
      (heq : A = (.L0111, 0) :: rest)
      (hvt : validA_tail rest = true)
      (hne1 : ∀ d r, rest ≠ (.L1, d) :: r)
  | a0111_s (d : ℕ) (rest : List (TokL × ℕ))
      (heq : A = (.L0111, d + 1) :: rest)
      (hv_dec : validA_tail ((.L0111, d) :: rest) = true)
      (hvt : validA_tail rest = true)
  | a0_a1_0 (d : ℕ) (rest : List (TokL × ℕ))
      (heq : A = (.L0, d) :: (.L1, 0) :: rest)
      (heven : d % 2 = 0)
      (hvt : validA_tail rest = true)
      (hne1 : ∀ d' r', rest ≠ (.L1, d') :: r')
  | a0_a1_1 (d : ℕ) (rest : List (TokL × ℕ))
      (heq : A = (.L0, d) :: (.L1, 1) :: rest)
      (heven : d % 2 = 0)
      (hvt : validA_tail ((.L1, 0) :: rest) = true)
  | a0_a0111_0 (d : ℕ) (rest : List (TokL × ℕ))
      (heq : A = (.L0, d) :: (.L0111, 0) :: rest)
      (hodd : d % 2 = 1)
      (hvt : validA_tail rest = true)
      (hne1 : ∀ d' r', rest ≠ (.L1, d') :: r')
  | a0_a0111_s (d d2 : ℕ) (rest : List (TokL × ℕ))
      (heq : A = (.L0, d) :: (.L0111, d2 + 1) :: rest)
      (hodd : d % 2 = 1)
      (hv_dec : validA_tail ((.L0111, d2) :: rest) = true)
      (hvt : validA_tail rest = true)

private theorem validA_tail_of_mC_early {A : List (TokL × ℕ)} (h : validA_mode .mCR A = true) :
    validA_tail A = true := by
  cases A with
  | nil => simp [validA_mode] at h
  | cons p rs => rcases p with ⟨t, d⟩; cases t with | L1 => simp [validA_mode] at h | _ => exact h

private def decompose_mC (A : List (TokL × ℕ)) (h : validA_mode .mCR A = true) : CSweepCases A :=
  let h_t : validA_tail A = true := validA_tail_of_mC_early h
  match A, h, h_t with
  | [], h, _ => absurd h (by simp [validA_mode])
  | (.L1, _) :: _, h, _ => absurd h (by simp [validA_mode])
  | (.L0111, 0) :: rest, h, h_t =>
      .a0111_0 rest rfl (validA_tail_tail h_t) (by
        intro d' r' hEq; subst hEq; simp [validA_mode, validA_tail] at h)
  | (.L0111, d + 1) :: rest, h, h_t =>
      .a0111_s d rest rfl
        (by cases rest with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validA_tail] using h_t)
        (validA_tail_tail h_t)
  | (.L0, d) :: [], h, _ => absurd h (by simp [validA_mode, validA_tail])
  | (.L0, d) :: (.L0, _) :: _, h, _ => absurd h (by simp [validA_mode, validA_tail])
  | (.L0, d) :: (.L1, 0) :: rest, h, h_t =>
      .a0_a1_0 d rest rfl
        (by simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at h_t; exact h_t.1.2)
        (validA_tail_tail (validA_tail_tail h_t))
        (by intro d' r' hEq; subst hEq; have ht := validA_tail_tail h_t; simp [validA_tail] at ht)
  | (.L0, d) :: (.L1, 1) :: rest, h, h_t =>
      .a0_a1_1 d rest rfl
        (by simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at h_t; exact h_t.1.2)
        (by have ht := validA_tail_tail h_t
            cases rest with
            | nil => rfl
            | cons p r =>
                rcases p with ⟨tp, dp⟩
                simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
                exact ⟨⟨by decide, ht.1.2⟩, ht.2⟩)
  | (.L0, d) :: (.L1, _ + 2) :: _, h, _ =>
      absurd h (by simp [validA_mode, validA_tail])
  | (.L0, d) :: (.L0111, 0) :: rest, h, h_t =>
      .a0_a0111_0 d rest rfl
        (by simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at h_t; exact h_t.1)
        (validA_tail_tail (validA_tail_tail h_t))
        (by intro d' r' hEq; subst hEq; have ht := validA_tail_tail h_t; simp [validA_tail] at ht)
  | (.L0, d) :: (.L0111, d2 + 1) :: rest, h, h_t =>
      .a0_a0111_s d d2 rest rfl
        (by simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at h_t; exact h_t.1)
        (by have ht := validA_tail_tail h_t
            cases rest with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validA_tail] using ht)
        (validA_tail_tail (validA_tail_tail h_t))

private theorem validA_mode_E_of_tail {A : List (TokL × ℕ)} (h : validA_tail A = true)
    (h1 : ∀ d r, A = (.L1, d) :: r → d ≤ 1) : validA_mode .mEL A = true := by
  cases A with
  | nil => rfl
  | cons p rs =>
      rcases p with ⟨t, d⟩
      cases t with
      | L1 => simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1 d rs rfl, h⟩
      | L0 | L0111 => exact h

private theorem validA_mode_E_cons_A1_1 {rest : List (TokL × ℕ)}
    (hvt : validA_tail rest = true) (hne1 : ∀ d r, rest ≠ (.L1, d) :: r) :
    validA_mode .mEL ((.L1, 1) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons p r =>
      rcases p with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hne1 d r)
      | L0 => exact hvt
      | L0111 => exact hvt

private theorem validA_tail_of_mC {A : List (TokL × ℕ)} (h : validA_mode .mCR A = true) :
    validA_tail A = true := by
  cases A with
  | nil => simp [validA_mode] at h
  | cons p rs => rcases p with ⟨t, d⟩; cases t with | L1 => simp [validA_mode] at h | _ => exact h

private theorem ne_A1_of_mC {A : List (TokL × ℕ)} (h : validA_mode .mCR A = true) :
    ∀ d r, A ≠ (.L1, d) :: r := by
  intro d r hEq; subst hEq; simp [validA_mode] at h

private theorem lift_chu_pushA0_pfx (n : ℕ) (hn : n = 1 ∨ n = 3)
    {A : List (TokL × ℕ)} (hvA : validA_mode .mBR A = true)
    (u v rest : List (TokL × ℕ)) (hneq : u ≠ [])
    (hnoA0 : ∀ d, u ≠ [(.L0, d)])
    (hEq : pushA0 n A = u ++ rest) :
    ∃ rdA, CounterHalfUpdate specL A (v ++ rest) rdA (stackRecordBitLen specL v) false ∧
      rdA + n = stackRecordBitLen specL u := by
  cases A with
  | nil => simp [validA_mode] at hvA
  | cons p rs =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0111 => simp [validA_mode] at hvA
      | L0 =>
          have hp : pushA0 n ((.L0, d) :: rs) = (.L0, d + n) :: rs := by rcases hn with rfl | rfl <;> rfl
          rw [hp] at hEq
          cases u with
          | nil => exact absurd rfl hneq
          | cons u0 us =>
              simp only [List.cons_append, List.cons.injEq] at hEq
              obtain ⟨rfl, hrs⟩ := hEq
              refine ⟨stackRecordBitLen specL ((.L0, d) :: us),
                Or.inl ⟨(.L0, d) :: us, v, rest, by simp [hrs], rfl, rfl, rfl, rfl⟩,
                by simp [stackRecordBitLen, bitLen_A0]; omega⟩
      | L1 =>
          have hd : d ≤ 2 := by
            cases rs with
            | nil => simp [validA_mode, validA_tail] at hvA; exact hvA
            | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simp only [validA_mode, validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hvA; exact hvA.1.1
          match d, hd with
          | _ + 3, hd => omega
          | 0, _ =>
            have hp : pushA0 n ((.L1, 0) :: rs) = (.L0, n - 1) :: (.L1, 0) :: rs := by rcases hn with rfl | rfl <;> rfl
            rw [hp] at hEq
            cases u with
            | nil => exact absurd rfl hneq
            | cons u0 us =>
                simp only [List.cons_append, List.cons.injEq] at hEq
                obtain ⟨rfl, hrs⟩ := hEq
                refine ⟨stackRecordBitLen specL us,
                  Or.inl ⟨us, v, rest, hrs, rfl, rfl, rfl, rfl⟩,
                  by simp [stackRecordBitLen, bitLen_A0]; rcases hn with rfl | rfl <;> omega⟩
          | 1, _ =>
            have hp : pushA0 n ((.L1, 1) :: rs) = (.L0, n - 1) :: (.L1, 1) :: rs := by rcases hn with rfl | rfl <;> rfl
            rw [hp] at hEq
            cases u with
            | nil => exact absurd rfl hneq
            | cons u0 us =>
                simp only [List.cons_append, List.cons.injEq] at hEq
                obtain ⟨rfl, hrs⟩ := hEq
                refine ⟨stackRecordBitLen specL us,
                  Or.inl ⟨us, v, rest, hrs, rfl, rfl, rfl, rfl⟩,
                  by simp [stackRecordBitLen, bitLen_A0]; rcases hn with rfl | rfl <;> omega⟩
          | 2, _ =>
            rcases hn with rfl | rfl
            · cases rs with
              | nil =>
                  dsimp only [pushA0, pushA0111] at hEq
                  cases u with
                  | nil => exact absurd rfl hneq
                  | cons u0 us =>
                      simp only [List.cons_append, List.cons.injEq] at hEq
                      obtain ⟨rfl, hrs⟩ := hEq
                      cases us with
                      | cons _ _ => simp at hrs
                      | nil =>
                          cases rest with
                          | cons _ _ => simp at hrs
                          | nil =>
                              refine ⟨3, Or.inl ⟨[(.L1, 2)], v, [], rfl, by simp, by simp [stackRecordBitLen, bitLen_A1], rfl, rfl⟩,
                                by simp [stackRecordBitLen, bitLen_A0111]⟩
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => simp [validA_mode, validA_tail] at hvA
                  | L0 =>
                      dsimp only [pushA0, pushA0111] at hEq
                      cases u with
                      | nil => exact absurd rfl hneq
                      | cons u0 us =>
                          simp only [List.cons_append, List.cons.injEq] at hEq
                          obtain ⟨rfl, hrs⟩ := hEq
                          refine ⟨stackRecordBitLen specL ((.L1, 2) :: us),
                            Or.inl ⟨(.L1, 2) :: us, v, rest, by simp [hrs], rfl, rfl, rfl, rfl⟩,
                            by simp [stackRecordBitLen, bitLen_A1, bitLen_A0111]; omega⟩
                  | L0111 =>
                      dsimp only [pushA0, pushA0111] at hEq
                      cases u with
                      | nil => exact absurd rfl hneq
                      | cons u0 us =>
                          simp only [List.cons_append, List.cons.injEq] at hEq
                          obtain ⟨rfl, hrs⟩ := hEq
                          refine ⟨stackRecordBitLen specL ((.L1, 2) :: (.L0111, d2) :: us),
                            Or.inl ⟨(.L1, 2) :: (.L0111, d2) :: us, v, rest, by simp [hrs], rfl, rfl, rfl, rfl⟩,
                            by simp [stackRecordBitLen, bitLen_A1, bitLen_A0111]; omega⟩
            · cases u with
              | nil => exact absurd rfl hneq
              | cons u0 us =>
                  cases us with
                  | nil =>
                      dsimp only [pushA0] at hEq
                      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
                      exact absurd (show [u0] = [(.L0, 1)] by rw [hEq.1]) (hnoA0 1)
                  | cons u1 us' =>
                      cases rs with
                      | nil =>
                          dsimp only [pushA0, pushA0111] at hEq
                          simp only [List.cons_append, List.cons.injEq] at hEq
                          obtain ⟨rfl, rfl, hrs⟩ := hEq
                          cases us' with
                          | cons _ _ => simp at hrs
                          | nil =>
                              cases rest with
                              | cons _ _ => simp at hrs
                              | nil =>
                                  refine ⟨3, Or.inl ⟨[(.L1, 2)], v, [], rfl, by simp, by simp [stackRecordBitLen, bitLen_A1], rfl, rfl⟩,
                                    by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111]⟩
                      | cons p2 r2 =>
                          rcases p2 with ⟨t2, d2⟩
                          cases t2 with
                          | L1 => simp [validA_mode, validA_tail] at hvA
                          | L0 =>
                              dsimp only [pushA0, pushA0111] at hEq
                              simp only [List.cons_append, List.cons.injEq] at hEq
                              obtain ⟨rfl, rfl, hrs⟩ := hEq
                              refine ⟨stackRecordBitLen specL ((.L1, 2) :: us'),
                                Or.inl ⟨(.L1, 2) :: us', v, rest, by simp [hrs], rfl, rfl, rfl, rfl⟩,
                                by simp [stackRecordBitLen, bitLen_A0, bitLen_A1, bitLen_A0111]; omega⟩
                          | L0111 =>
                              dsimp only [pushA0, pushA0111] at hEq
                              simp only [List.cons_append, List.cons.injEq] at hEq
                              obtain ⟨rfl, rfl, hrs⟩ := hEq
                              refine ⟨stackRecordBitLen specL ((.L1, 2) :: (.L0111, d2) :: us'),
                                Or.inl ⟨(.L1, 2) :: (.L0111, d2) :: us', v, rest, by simp [hrs], rfl, rfl, rfl, rfl⟩,
                                by simp [stackRecordBitLen, bitLen_A0, bitLen_A1, bitLen_A0111]; omega⟩

private theorem lift_chu_pushA0111_pfx {A : List (TokL × ℕ)}
    (u v rest : List (TokL × ℕ)) (hneq : u ≠ []) (hEq : pushA0111 1 A = u ++ rest) :
    ∃ rdA, CounterHalfUpdate specL A (v ++ rest) rdA (stackRecordBitLen specL v) false ∧
      rdA + 4 = stackRecordBitLen specL u := by
  cases A with
  | nil =>
      dsimp only [pushA0111] at hEq
      cases u with
      | nil => exact absurd rfl hneq
      | cons u0 us =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          obtain ⟨rfl, hrs⟩ := hEq
          cases us with
          | cons _ _ => simp at hrs
          | nil =>
              cases rest with
              | cons _ _ => simp at hrs
              | nil =>
                  exact ⟨0, Or.inl ⟨[], v, [], rfl, by simp, rfl, rfl, rfl⟩, by simp [stackRecordBitLen, bitLen_A0111]⟩
  | cons p rs =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0111 =>
          dsimp only [pushA0111] at hEq
          cases u with
          | nil => exact absurd rfl hneq
          | cons u0 us =>
              simp only [List.cons_append, List.cons.injEq] at hEq
              obtain ⟨rfl, hrs⟩ := hEq
              refine ⟨stackRecordBitLen specL ((.L0111, d) :: us),
                Or.inl ⟨(.L0111, d) :: us, v, rest, by simp [hrs], rfl, rfl, rfl, rfl⟩,
                by simp [stackRecordBitLen, bitLen_A0111]; omega⟩
      | L0 | L1 =>
          dsimp only [pushA0111] at hEq
          cases u with
          | nil => exact absurd rfl hneq
          | cons u0 us =>
              simp only [List.cons_append, List.cons.injEq] at hEq
              obtain ⟨rfl, hrs⟩ := hEq
              refine ⟨stackRecordBitLen specL us,
                Or.inl ⟨us, v, rest, hrs, rfl, rfl, rfl, rfl⟩,
                by simp [stackRecordBitLen, bitLen_A0111]; omega⟩

private theorem lift_chu_pushA0_a0111 (n : ℕ) (hn : n = 1 ∨ n = 3)
    {A : List (TokL × ℕ)} (hvA : validA_mode .mBR A = true)
    (u v : List (TokL × ℕ)) (d2 : ℕ) (rest : List (TokL × ℕ))
    (hu : u = [] ∨ ∃ dA, u = [(.L0, dA)])
    (hEq : pushA0 n A = u ++ (.L0111, d2 + 1) :: rest) :
    ∃ rdA peelA,
      CounterHalfUpdate specL A (v ++ (.L0111, d2) :: rest) rdA (stackRecordBitLen specL v) peelA ∧
      rdA ≤ stackRecordBitLen specL u + 4 := by
  cases A with
  | nil => simp [validA_mode] at hvA
  | cons p rs =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0111 => simp [validA_mode] at hvA
      | L0 =>
          have hp : pushA0 n ((.L0, d) :: rs) = (.L0, d + n) :: rs := by rcases hn with rfl | rfl <;> rfl
          rw [hp] at hEq
          rcases hu with rfl | ⟨dA, rfl⟩
          · simp at hEq
          · simp only [List.singleton_append, List.cons.injEq] at hEq
            obtain ⟨h1, rfl⟩ := hEq
            have hd_eq : d + n = dA := by injection h1
            refine ⟨stackRecordBitLen specL [(.L0, d)] + 4, decide (d2 < d2 + 1 ∧ 2 ≤ d2 + 1),
              Or.inr ⟨[(.L0, d)], v, .L0111, d2 + 1, d2, rest, rfl, rfl, by decide,
                (by dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                (by dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩,
              by simp [stackRecordBitLen, bitLen_A0]; omega⟩
      | L1 =>
          have hd : d ≤ 2 := by
            cases rs with
            | nil => simp [validA_mode, validA_tail] at hvA; exact hvA
            | cons p2 r2 => rcases p2 with ⟨t2, d2⟩; simp only [validA_mode, validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hvA; exact hvA.1.1
          match d, hd with
          | _ + 3, hd => omega
          | 0, _ =>
            have hp : pushA0 n ((.L1, 0) :: rs) = (.L0, n - 1) :: (.L1, 0) :: rs := by rcases hn with rfl | rfl <;> rfl
            rw [hp] at hEq; rcases hu with rfl | ⟨dA, rfl⟩ <;> simp at hEq
          | 1, _ =>
            have hp : pushA0 n ((.L1, 1) :: rs) = (.L0, n - 1) :: (.L1, 1) :: rs := by rcases hn with rfl | rfl <;> rfl
            rw [hp] at hEq; rcases hu with rfl | ⟨dA, rfl⟩ <;> simp at hEq
          | 2, _ =>
            rcases hn with rfl | rfl
            · cases rs with
              | nil => dsimp only [pushA0, pushA0111] at hEq; rcases hu with rfl | ⟨dA, rfl⟩ <;> simp at hEq
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, dt2⟩
                  cases t2 with
                  | L1 => simp [validA_mode, validA_tail] at hvA
                  | L0 => dsimp only [pushA0, pushA0111] at hEq; rcases hu with rfl | ⟨dA, rfl⟩ <;> simp at hEq
                  | L0111 =>
                      dsimp only [pushA0, pushA0111] at hEq
                      rcases hu with rfl | ⟨dA, rfl⟩
                      · simp only [List.nil_append, List.cons.injEq] at hEq
                        obtain ⟨h1, rfl⟩ := hEq
                        have : dt2 = d2 := by injection h1 with _ h2; omega
                        subst this
                        exact ⟨3, false, Or.inl ⟨[(.L1, 2)], v, (.L0111, dt2) :: r2, rfl, rfl,
                          by simp [stackRecordBitLen, bitLen_A1], rfl, rfl⟩, by simp [stackRecordBitLen]⟩
                      · simp at hEq
            · cases rs with
              | nil => dsimp only [pushA0, pushA0111] at hEq; rcases hu with rfl | ⟨dA, rfl⟩ <;> simp at hEq
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, dt2⟩
                  cases t2 with
                  | L1 => simp [validA_mode, validA_tail] at hvA
                  | L0 => dsimp only [pushA0, pushA0111] at hEq; rcases hu with rfl | ⟨dA, rfl⟩ <;> simp at hEq
                  | L0111 =>
                      dsimp only [pushA0, pushA0111] at hEq
                      rcases hu with rfl | ⟨dA, rfl⟩
                      · simp at hEq
                      · simp only [List.singleton_append, List.cons.injEq] at hEq
                        obtain ⟨_, h2, rfl⟩ := hEq
                        have : dt2 = d2 := by injection h2 with _ h3; omega
                        subst this
                        exact ⟨3, false, Or.inl ⟨[(.L1, 2)], v, (.L0111, dt2) :: r2, rfl, rfl,
                          by simp [stackRecordBitLen, bitLen_A1], rfl, rfl⟩, by simp [stackRecordBitLen, bitLen_A0]⟩

private theorem lift_chu_pushA0111_a0111 {A : List (TokL × ℕ)}
    (u v : List (TokL × ℕ)) (d2 : ℕ) (rest : List (TokL × ℕ))
    (hu : u = [] ∨ ∃ dA, u = [(.L0, dA)])
    (hEq : pushA0111 1 A = u ++ (.L0111, d2 + 1) :: rest) :
    ∃ rdA peelA,
      CounterHalfUpdate specL A (v ++ (.L0111, d2) :: rest) rdA (stackRecordBitLen specL v) peelA ∧
      rdA ≤ stackRecordBitLen specL u + 4 := by
  cases A with
  | nil => dsimp only [pushA0111] at hEq; rcases hu with rfl | ⟨dA, rfl⟩ <;> simp at hEq
  | cons p rs =>
      rcases p with ⟨t, d⟩
      cases t with
      | L0 | L1 => dsimp only [pushA0111] at hEq; rcases hu with rfl | ⟨dA, rfl⟩ <;> simp at hEq
      | L0111 =>
          dsimp only [pushA0111] at hEq
          rcases hu with rfl | ⟨dA, rfl⟩
          · simp only [List.nil_append, List.cons.injEq] at hEq
            obtain ⟨h1, rfl⟩ := hEq
            have : d = d2 := by injection h1 with _ h2; omega
            subst this
            exact ⟨0, false, Or.inl ⟨[], v, (.L0111, d) :: rs, rfl, rfl, rfl, rfl, rfl⟩, by omega⟩
          · simp at hEq

-- ---- Core 1: `step_sound_cSweepNil` ----
private theorem step_sound_cSweepNil (A : List (TokL × ℕ)) (hA : validA_mode .mCR A = true)
    {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepNil A = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState .mCR A []) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState .mCR A [])) k_step = some (evalListCounterCfg s') := by
  have h00 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
    rw [cons_zero_default, cons_zero_default]
  cases decompose_mC A hA with
  | a0111_0 rest heq hvt hne1 =>
      subst heq; simp only [cSweepNil, Option.some.injEq] at hs; subst hs
      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR ((.L0111, 0) :: rest) [])) 7 =
          some (evalListCounterCfg (mkState .mEL ((.L1, 1) :: rest) [(.R0, 1), (.R1, 1)])) := by
        rw [eval_mkState_C, eval_mkState_E, encA_cons_A0111, encA_cons_A1, encB_nil,
            encB_cons_B0, encB_cons_B1, encB_nil]
        conv_lhs => rw [h00]
        exact
          sweep_CR_00 1 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) default
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_cons_A1_1 hvt hne1) rfl, 7, ?_, hm⟩
      exact mk_prog_RE (Or.inr rfl) (by decide) hm
        (chu_prefix specL [(.L0111, 0)] [(.L1, 1)] rest)
        (chu_prefix specR [] [(.R0, 1), (.R1, 1)] [])
        (by simp [stackRecordBitLen, bitLen_A0111])
        (by simp [stackRecordBitLen, bitLen_A1, bitLen_B0, bitLen_B1])
        (by simp)
  | a0111_s d rest heq hv_dec hvt =>
      subst heq; simp only [cSweepNil, Option.some.injEq] at hs; subst hs
      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR ((.L0111, d + 1) :: rest) [])) 15 =
          some (evalListCounterCfg (mkState .mCR ((.L0, 0) :: rep10A 1 ((.L1, 1) :: (.L0111, d) :: rest)) [])) := by
        rw [eval_mkState_C, eval_mkState_C, encA_cons_A0111, encB_nil]
        rw [list_repeat_succ [0, 1, 1, 1] (d + 1), ListBlank.append_assoc, ← encA_cons_A0111 d rest]
        have hsw := sweep_CR_k1 1 (by decide) (encCounterHalf specL ((.L0111, d) :: rest)) default
        conv_lhs => rw [h00]
        rw [cons_zero_default] at hsw
        have hL : (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 1) +> ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d) :: rest))) =
            encCounterHalf specL ((.L0, 0) :: rep10A 1 ((.L1, 1) :: (.L0111, d) :: rest)) := by
          rw [encA_cons_A0, encA_rep10A, encA_cons_A1]; rfl
        rw [hL] at hsw; exact hsw
      refine ⟨valid_mkState .mCR _ _ (validA_rep10A_C 1 hv_dec) rfl, 15, ?_, hm⟩
      have hchuA : CounterHalfUpdate specL ((.L0111, d + 1) :: rest)
          ((.L0, 0) :: rep10A 1 ((.L1, 1) :: (.L0111, d) :: rest))
          4 5 (decide (d < d + 1 ∧ 2 ≤ d + 1)) := by
        refine Or.inr ⟨[], [(.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1)], .L0111, d + 1, d, rest, rfl, rfl, by decide,
          (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
          (by simp only [stackRecordBitLen, bitLen_A0, bitLen_A1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
      exact mk_prog_RR (Or.inr rfl) (Or.inr rfl) (by decide) hchuA (chu_refl specR [])
        (by decide) (by decide)
        (Or.inr (by simp [rep10A, stackRecordBitLen, bitLen_A0, bitLen_A1, bitLen_A0111]; omega))
        (fun _ => by simp [rep10A, stackRecordBitLen, bitLen_A0, bitLen_A1, bitLen_A0111]; omega)
  | a0_a1_0 d rest heq heven hvt hne1 =>
      subst heq; simp only [cSweepNil, Option.some.injEq] at hs; subst hs
      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR ((.L0, d) :: (.L1, 0) :: rest) [])) (3 * (d + 1) + 4) =
          some (evalListCounterCfg (mkState .mEL rest [(.R0, 1), (.R1, d + 1)])) := by
        rw [eval_mkState_C, eval_mkState_E, encA_cons_A0, encA_cons_A1, encB_nil,
            encB_cons_B0, encB_cons_B1, encB_nil]
        conv_lhs => rw [h00]
        exact
          sweep_CR_00 (d + 1) (encCounterHalf specL rest) default
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hvt (fun d' r' hEq => absurd hEq (hne1 d' r'))) rfl,
              3 * (d + 1) + 4, ?_, hm⟩
      exact mk_prog_RE (Or.inr rfl) (by omega) hm
        (chu_prefix specL [(.L0, d), (.L1, 0)] [] rest)
        (chu_prefix specR [] [(.R0, 1), (.R1, d + 1)] [])
        (by simp [stackRecordBitLen, bitLen_A0, bitLen_A1]; omega)
        (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega)
        (by simp)
  | a0_a1_1 d rest heq heven hvt =>
      subst heq; simp only [cSweepNil, Option.some.injEq] at hs; subst hs
      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR ((.L0, d) :: (.L1, 1) :: rest) [])) (3 * (d + 1) + 4) =
          some (evalListCounterCfg (mkState .mEL ((.L1, 0) :: rest) [(.R0, 1), (.R1, d + 1)])) := by
        rw [eval_mkState_C, eval_mkState_E, encA_cons_A0, encA_cons_A1, encA_cons_A1, encB_nil,
            encB_cons_B0, encB_cons_B1, encB_nil]
        conv_lhs => rw [h00]
        exact sweep_CR_00 (d + 1) ((1 : Fin 2) >> encCounterHalf specL rest) default
      refine ⟨valid_mkState .mEL _ _ (by simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, hvt⟩) rfl,
              3 * (d + 1) + 4, ?_, hm⟩
      exact mk_prog_RE (Or.inr rfl) (by omega) hm
        (chu_prefix specL [(.L0, d), (.L1, 1)] [(.L1, 0)] rest)
        (chu_prefix specR [] [(.R0, 1), (.R1, d + 1)] [])
        (by simp [stackRecordBitLen, bitLen_A0, bitLen_A1]; omega)
        (by simp [stackRecordBitLen, bitLen_A1, bitLen_B0, bitLen_B1]; omega)
        (by simp)
  | a0_a0111_0 d rest heq hodd hvt hne1 =>
      subst heq; simp only [cSweepNil, Option.some.injEq] at hs; subst hs
      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR ((.L0, d) :: (.L0111, 0) :: rest) [])) (3 * (d + 2) + 4) =
          some (evalListCounterCfg (mkState .mEL ((.L1, 1) :: rest) [(.R0, 1), (.R1, d + 2)])) := by
        rw [eval_mkState_C, eval_mkState_E, encA_cons_A0, encA_cons_A0111, encA_cons_A1, encB_nil,
            encB_cons_B0, encB_cons_B1, encB_nil]
        conv_lhs => rw [h00]
        have hcat : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) =
            (([0] : List (Fin 2)) ^ (d + 2)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) := by
          have : ([0] : List (Fin 2)) ^ (d + 2) = (([0] : List (Fin 2)) ^ (d + 1)) ++ [0] := list_repeat_succ_right [0] (d + 1)
          rw [this, ListBlank.append_assoc]; rfl
        rw [list_repeat_one, append_cons_lb, append_cons_lb, append_cons_lb, append_cons_lb, append_nil_lb, hcat]
        exact sweep_CR_00 (d + 2) ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) default
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_cons_A1_1 hvt hne1) rfl, 3 * (d + 2) + 4, ?_, hm⟩
      exact mk_prog_RE (Or.inr rfl) (by omega) hm
        (chu_prefix specL [(.L0, d), (.L0111, 0)] [(.L1, 1)] rest)
        (chu_prefix specR [] [(.R0, 1), (.R1, d + 2)] [])
        (by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111]; omega)
        (by simp [stackRecordBitLen, bitLen_A1, bitLen_B0, bitLen_B1]; omega)
        (by simp)
  | a0_a0111_s d d2 rest heq hodd hv_dec hvt =>
      subst heq; simp only [cSweepNil, Option.some.injEq] at hs; subst hs
      set m := (d + 3) / 2
      have hm_ge : 1 ≤ m := by omega
      have h2m : 2 * m - 1 = d + 2 := by omega
      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR ((.L0, d) :: (.L0111, d2 + 1) :: rest) [])) (12 * m + 3) =
          some (evalListCounterCfg (mkState .mCR ((.L0, 0) :: rep10A m ((.L1, 1) :: (.L0111, d2) :: rest)) [])) := by
        rw [eval_mkState_C, eval_mkState_C, encA_cons_A0, encA_cons_A0111, encB_nil]
        rw [list_repeat_succ [0, 1, 1, 1] (d2 + 1), ListBlank.append_assoc, ← encA_cons_A0111 d2 rest]
        have hcat : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest)) =
            (([0] : List (Fin 2)) ^ (2 * m - 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest)) := by
          rw [h2m]
          have : ([0] : List (Fin 2)) ^ (d + 2) = (([0] : List (Fin 2)) ^ (d + 1)) ++ [0] := list_repeat_succ_right [0] (d + 1)
          rw [this, ListBlank.append_assoc]; rfl
        rw [append_cons_lb, append_cons_lb, append_cons_lb, append_cons_lb, append_nil_lb, hcat]
        conv_lhs => rw [h00]
        have hsw := sweep_CR_k1 m hm_ge (encCounterHalf specL ((.L0111, d2) :: rest)) default
        rw [cons_zero_default] at hsw
        have hL : (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest))) =
            encCounterHalf specL ((.L0, 0) :: rep10A m ((.L1, 1) :: (.L0111, d2) :: rest)) := by
          rw [encA_cons_A0, encA_rep10A, encA_cons_A1]; rfl
        rw [hL] at hsw; exact hsw
      refine ⟨valid_mkState .mCR _ _ (validA_rep10A_C m hv_dec) rfl, 12 * m + 3, ?_, hm⟩
      have hv_eq : (.L0, 0) :: rep10A m ((.L1, 1) :: (.L0111, d2) :: rest) =
          ((.L0, 0) :: (rep10A_list m ++ [(.L1, 1)])) ++ (.L0111, d2) :: rest := by
        rw [rep10A_eq_append]; simp [List.append_assoc]
      have hchuA : CounterHalfUpdate specL ((.L0, d) :: (.L0111, d2 + 1) :: rest)
          ((.L0, 0) :: rep10A m ((.L1, 1) :: (.L0111, d2) :: rest))
          (d + 5) (2 * m + 3) (decide (d2 < d2 + 1 ∧ 2 ≤ d2 + 1)) := by
        refine Or.inr ⟨[(.L0, d)], (.L0, 0) :: (rep10A_list m ++ [(.L1, 1)]), .L0111, d2 + 1, d2, rest,
          rfl, hv_eq, by decide,
          (by simp only [stackRecordBitLen, bitLen_A0]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
          (by simp only [stackRecordBitLen, bitLen_A0, sbl_append, sbl_rep10A_list, bitLen_A1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
          rfl⟩
      exact mk_prog_RR (Or.inr rfl) (Or.inr rfl) (by omega) hchuA (chu_refl specR [])
        (by omega) (by omega)
        (Or.inr (by simp [stackRecordBitLen, sbl_rep10A, bitLen_A0, bitLen_A1, bitLen_A0111]; omega))
        (fun _ => by simp [stackRecordBitLen, sbl_rep10A, bitLen_A0, bitLen_A1, bitLen_A0111]; omega)

-- ---- Core 2: `core_cSweepR01` ----
private theorem core_cSweepR01 (A1 : List (TokL × ℕ)) (B_tail : List (TokR × ℕ))
    (hA : validA_mode .mCR A1 = true) (hB : validB B_tail = true)
    (hne0 : ∀ d r, B_tail ≠ (.R0, d) :: r) (hne_nil : B_tail ≠ [])
    {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepR01 A1 B_tail = some s') :
    sys.validState s' = true ∧
    ((∃ z uA vA rest,
        s' = mkState .mEL (vA ++ rest) ((.R0, 1) :: pushB1 (z + 1) B_tail) ∧
        1 ≤ z ∧ A1 = uA ++ rest ∧ uA ≠ [] ∧ (∀ d, uA ≠ [(.L0, d)]) ∧
        stackRecordBitLen specL uA ≤ z + 4 ∧ stackRecordBitLen specL vA ≤ 2 ∧
        stackRecordBitLen specL (vA ++ rest) + (z + 1) = stackRecordBitLen specL A1 ∧
        multiStep target_tm (cfgR 2 (encCounterHalf specL A1) ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR B_tail)) (3 * z + 4) =
          some (evalListCounterCfg s')) ∨
     (∃ m d2 rest uA vA,
        s' = mkState .mCR (vA ++ (.L0111, d2) :: rest) ((.R0, 0) :: B_tail) ∧
        1 ≤ m ∧ (uA = [] ∨ ∃ dA, uA = [(.L0, dA)]) ∧
        A1 = uA ++ (.L0111, d2 + 1) :: rest ∧
        stackRecordBitLen specL uA + 4 = 2 * m + 2 ∧
        stackRecordBitLen specL vA = 2 * m + 3 ∧
        multiStep target_tm (cfgR 2 (encCounterHalf specL A1) ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR B_tail)) (12 * m + 3) =
          some (evalListCounterCfg s'))) := by
  have hB0 : validB ((.R0, 0) :: B_tail) = true := by
    cases B_tail with
    | nil => exact absurd rfl hne_nil
    | cons p rs =>
        rcases p with ⟨tb, db⟩
        cases tb with
        | R0 => exact absurd rfl (hne0 db rs)
        | R1 => exact hB
        | R0001 => exact hB
  have hB_push : ∀ n, 1 ≤ n → validB ((.R0, 1) :: pushB1 n B_tail) = true := by
    intro n hn
    have hp := validB_pushB1 n hB
    cases n with
    | zero => omega
    | succ n' =>
        cases B_tail with
        | nil => simp [pushB1, validB]
        | cons p rs =>
            rcases p with ⟨tb, db⟩
            cases tb <;> simp only [pushB1, validB, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;>
              exact ⟨⟨by decide, by decide⟩, hp⟩
  cases decompose_mC A1 hA with
  | a0111_0 rest heq hvt hne1 =>
      subst heq; simp only [cSweepR01, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_cons_A1_1 hvt hne1) (hB_push 2 (by decide)), Or.inl ?_⟩
      refine ⟨1, [(.L0111, 0)], [(.L1, 1)], rest, rfl, by decide, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0111], by simp [stackRecordBitLen, bitLen_A1],
        by simp [stackRecordBitLen, bitLen_A0111, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0111, encA_cons_A1, encB_cons_B0, encB_pushB1]
      exact
        sweep_CR_00 1 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) (encCounterHalf specR B_tail)
  | a0111_s d rest heq hv_dec hvt =>
      subst heq; simp only [cSweepR01, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mCR _ _ (validA_rep10A_C 1 hv_dec) hB0, Or.inr ?_⟩
      refine ⟨1, d, rest, [], [(.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1)], rfl, by decide, Or.inl rfl, rfl,
        by simp [stackRecordBitLen], by simp [stackRecordBitLen, bitLen_A0, bitLen_A1], ?_⟩
      rw [eval_mkState_C, encA_cons_A0111, list_repeat_succ [0, 1, 1, 1] (d + 1), ListBlank.append_assoc,
          ← encA_cons_A0111 d rest]
      have hsw := sweep_CR_k1 1 (by decide) (encCounterHalf specL ((.L0111, d) :: rest)) (encCounterHalf specR B_tail)
      have hL : (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 1) +> ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d) :: rest))) =
          encCounterHalf specL ((.L0, 0) :: rep10A 1 ((.L1, 1) :: (.L0111, d) :: rest)) := by
        rw [encA_cons_A0, encA_rep10A, encA_cons_A1]; rfl
      have hR : (0 : Fin 2) >> encCounterHalf specR B_tail = encCounterHalf specR ((.R0, 0) :: B_tail) := by
        rw [encB_cons_B0]; rfl
      rw [hL, hR] at hsw; exact hsw
  | a0_a1_0 d rest heq heven hvt hne1 =>
      subst heq; simp only [cSweepR01, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hvt (fun d' r' hEq => absurd hEq (hne1 d' r'))) (hB_push (d + 2) (by omega)), Or.inl ?_⟩
      refine ⟨d + 1, [(.L0, d), (.L1, 0)], [], rest, rfl, by omega, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A1], by simp [stackRecordBitLen],
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0, encA_cons_A1, encB_cons_B0, encB_pushB1]
      exact
        sweep_CR_00 (d + 1) (encCounterHalf specL rest) (encCounterHalf specR B_tail)
  | a0_a1_1 d rest heq heven hvt =>
      subst heq; simp only [cSweepR01, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mEL _ _ (by simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, hvt⟩) (hB_push (d + 2) (by omega)), Or.inl ?_⟩
      refine ⟨d + 1, [(.L0, d), (.L1, 1)], [(.L1, 0)], rest, rfl, by omega, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A1], by simp [stackRecordBitLen, bitLen_A1],
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0, encA_cons_A1, encA_cons_A1, encB_cons_B0, encB_pushB1]
      exact sweep_CR_00 (d + 1) ((1 : Fin 2) >> encCounterHalf specL rest) (encCounterHalf specR B_tail)
  | a0_a0111_0 d rest heq hodd hvt hne1 =>
      subst heq; simp only [cSweepR01, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_cons_A1_1 hvt hne1) (hB_push (d + 3) (by omega)), Or.inl ?_⟩
      refine ⟨d + 2, [(.L0, d), (.L0111, 0)], [(.L1, 1)], rest, rfl, by omega, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111], by simp [stackRecordBitLen, bitLen_A1],
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0, encA_cons_A0111, encA_cons_A1, encB_cons_B0, encB_pushB1]
      have hcat : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) =
          (([0] : List (Fin 2)) ^ (d + 2)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) := by
        have : ([0] : List (Fin 2)) ^ (d + 2) = (([0] : List (Fin 2)) ^ (d + 1)) ++ [0] := list_repeat_succ_right [0] (d + 1)
        rw [this, ListBlank.append_assoc]; rfl
      rw [list_repeat_one, append_cons_lb, append_cons_lb, append_cons_lb, append_cons_lb, append_nil_lb, hcat]
      exact sweep_CR_00 (d + 2) ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) (encCounterHalf specR B_tail)
  | a0_a0111_s d d2 rest heq hodd hv_dec hvt =>
      subst heq; simp only [cSweepR01, Option.some.injEq] at hs; subst hs
      set m := (d + 3) / 2
      have hm_ge : 1 ≤ m := by omega
      have h2m : 2 * m - 1 = d + 2 := by omega
      have hv_eq : (.L0, 0) :: rep10A m ((.L1, 1) :: (.L0111, d2) :: rest) =
          ((.L0, 0) :: (rep10A_list m ++ [(.L1, 1)])) ++ (.L0111, d2) :: rest := by
        rw [rep10A_eq_append]; simp [List.append_assoc]
      refine ⟨valid_mkState .mCR _ _ (validA_rep10A_C m hv_dec) hB0, Or.inr ?_⟩
      refine ⟨m, d2, rest, [(.L0, d)], (.L0, 0) :: (rep10A_list m ++ [(.L1, 1)]),
        by rw [← hv_eq], hm_ge, Or.inr ⟨d, rfl⟩, rfl,
        by simp [stackRecordBitLen, bitLen_A0]; omega,
        by simp [stackRecordBitLen, bitLen_A0, sbl_append, sbl_rep10A_list, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_C, encA_cons_A0, encA_cons_A0111, list_repeat_succ [0, 1, 1, 1] (d2 + 1),
          ListBlank.append_assoc, ← encA_cons_A0111 d2 rest]
      have hcat : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest)) =
          (([0] : List (Fin 2)) ^ (2 * m - 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest)) := by
        rw [h2m]
        have : ([0] : List (Fin 2)) ^ (d + 2) = (([0] : List (Fin 2)) ^ (d + 1)) ++ [0] := list_repeat_succ_right [0] (d + 1)
        rw [this, ListBlank.append_assoc]; rfl
      rw [append_cons_lb, append_cons_lb, append_cons_lb, append_cons_lb, append_nil_lb, hcat]
      have hsw := sweep_CR_k1 m hm_ge (encCounterHalf specL ((.L0111, d2) :: rest)) (encCounterHalf specR B_tail)
      have hL : (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest))) =
          encCounterHalf specL ((.L0, 0) :: rep10A m ((.L1, 1) :: (.L0111, d2) :: rest)) := by
        rw [encA_cons_A0, encA_rep10A, encA_cons_A1]; rfl
      have hR : (0 : Fin 2) >> encCounterHalf specR B_tail = encCounterHalf specR ((.R0, 0) :: B_tail) := by
        rw [encB_cons_B0]; rfl
      rw [hL, hR] at hsw; exact hsw

-- ---- Core 3: `core_cSweepZero` (with exact bit conservation!) ----
private theorem validB_z_pushB0 {B_tail : List (TokR × ℕ)} (hv : validB B_tail = true) (hne : B_tail ≠ []) (z : ℕ) :
    validB ((.R0, 1) :: (.R1, z) :: pushB0 1 B_tail) = true := by
  have hp := validB_pushB0 1 hv
  have hne1 : ∀ d r, pushB0 1 B_tail ≠ (.R1, d) :: r := by
    intro d r hEq
    cases B_tail with
    | nil => exact absurd rfl hne
    | cons p rs =>
        rcases p with ⟨tb, db⟩
        cases tb with
        | R0001 | R1 => simp [pushB0, pushB0_raw] at hEq
        | R0 =>
            cases rs with
            | nil => simp [validB] at hv
            | cons p2 r2 =>
                rcases p2 with ⟨t2, d2⟩
                cases t2 with
                | R0 => simp [validB] at hv
                | R0001 => simp [pushB0, pushB0_raw] at hEq
                | R1 =>
                    have hdb : db ≤ 1 := by simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
                    match db, hdb with
                    | _ + 2, hdb => omega
                    | 0, _ => simp [pushB0, pushB0_raw] at hEq
                    | 1, _ =>
                      cases d2 with
                      | zero =>
                          cases r2 with
                          | nil => simp [pushB0, pushB0_raw, pushB0001] at hEq
                          | cons q rs' => rcases q with ⟨tq, dq⟩; cases tq <;> simp [pushB0, pushB0_raw, pushB0001] at hEq
                      | succ _ => simp [pushB0, pushB0_raw, pushB0001] at hEq
  cases h : pushB0 1 B_tail with
  | nil =>
      exfalso
      cases B_tail with
      | nil => exact hne rfl
      | cons p rs =>
          rcases p with ⟨tb, db⟩
          cases tb with
          | R0001 | R1 => simp [pushB0, pushB0_raw] at h
          | R0 =>
              cases rs with
              | nil => simp [validB] at hv
              | cons p2 r2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | R0 => simp [validB] at hv
                  | R0001 => simp [pushB0, pushB0_raw] at h
                  | R1 =>
                      have hdb : db ≤ 1 := by simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.2
                      match db, hdb with
                      | _ + 2, hdb => omega
                      | 0, _ => simp [pushB0, pushB0_raw] at h
                      | 1, _ =>
                        cases d2 with
                        | zero =>
                            cases r2 with
                            | nil => simp [pushB0, pushB0_raw, pushB0001] at h
                            | cons q rs' => rcases q with ⟨tq, dq⟩; cases tq <;> simp [pushB0, pushB0_raw, pushB0001] at h
                        | succ _ => simp [pushB0, pushB0_raw, pushB0001] at h
  | cons p rs =>
      rcases p with ⟨tp, dp⟩
      cases tp with
      | R1 => exact absurd h (hne1 dp rs)
      | R0 => rw [h] at hp; exact hp
      | R0001 => rw [h] at hp; exact hp

private theorem core_cSweepZero (A1 : List (TokL × ℕ)) (B_tail : List (TokR × ℕ))
    (hA : validA_mode .mCR A1 = true) (hB : validB B_tail = true) (hne_nil : B_tail ≠ [])
    {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepZero A1 B_tail = some s') :
    sys.validState s' = true ∧
    ((∃ z uA vA rest,
        s' = mkState .mEL (vA ++ rest) ((.R0, 1) :: (.R1, z) :: pushB0 1 B_tail) ∧
        1 ≤ z ∧ A1 = uA ++ rest ∧ uA ≠ [] ∧ (∀ d, uA ≠ [(.L0, d)]) ∧
        stackRecordBitLen specL uA ≤ z + 4 ∧ stackRecordBitLen specL vA ≤ 2 ∧
        stackRecordBitLen specL (vA ++ rest) + (z + 1) = stackRecordBitLen specL A1 ∧
        multiStep target_tm (cfgR 2 (encCounterHalf specL A1) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR B_tail)) (3 * z + 4) =
          some (evalListCounterCfg s')) ∨
     (∃ m dL uA rest,
        s' = mkState .mEL rest (cSweepZeroB m dL B_tail) ∧
        1 ≤ m ∧ 1 ≤ dL ∧ A1 = uA ++ rest ∧ uA ≠ [] ∧ (∀ d, uA ≠ [(.L0, d)]) ∧
        stackRecordBitLen specL uA = 2 * m + 4 * dL + 2 ∧
        stackRecordBitLen specL rest + (2 * m + 4 * dL + 2) = stackRecordBitLen specL A1 ∧
        multiStep target_tm (cfgR 2 (encCounterHalf specL A1) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR B_tail)) (14 * m + 12 * dL + 15) =
          some (evalListCounterCfg s'))) := by
  cases decompose_mC A1 hA with
  | a0111_0 rest heq hvt hne1 =>
      subst heq; simp only [cSweepZero, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_cons_A1_1 hvt hne1) (validB_z_pushB0 hB hne_nil 1), Or.inl ?_⟩
      refine ⟨1, [(.L0111, 0)], [(.L1, 1)], rest, rfl, by decide, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0111], by simp [stackRecordBitLen, bitLen_A1],
        by simp [stackRecordBitLen, bitLen_A0111, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0111, encA_cons_A1, encB_cons_B0, encB_cons_B1, encB_pushB0]
      exact
        sweep_CR_00 1 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) ((0 : Fin 2) >> encCounterHalf specR B_tail)
  | a0111_s d rest heq hv_dec hvt =>
      subst heq; simp only [cSweepZero, Option.some.injEq] at hs; subst hs
      have hne1 : ∀ d' r', rest ≠ (.L1, d') :: r' := by
        intro d' r' hEq; subst hEq; simp [validA_tail] at hv_dec
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hvt (fun d' r' hEq => absurd hEq (hne1 d' r'))) (validB_cSweepZeroB 1 (d + 1) hB), Or.inr ?_⟩
      refine ⟨1, d + 1, [(.L0111, d + 1)], rest, rfl, by decide, by omega, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0111]; omega,
        by simp [stackRecordBitLen, bitLen_A0111]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0111, list_repeat_succ [0, 1, 1, 1] (d + 1), ListBlank.append_assoc,
          encB_cSweepZeroB 1 (d + 1) (by decide) (by omega) B_tail]
      exact sweep_CR_full_zero 1 (d + 1) (by decide) (encCounterHalf specL rest) (encCounterHalf specR B_tail)
  | a0_a1_0 d rest heq heven hvt hne1 =>
      subst heq; simp only [cSweepZero, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hvt (fun d' r' hEq => absurd hEq (hne1 d' r'))) (validB_z_pushB0 hB hne_nil (d + 1)), Or.inl ?_⟩
      refine ⟨d + 1, [(.L0, d), (.L1, 0)], [], rest, rfl, by omega, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A1], by simp [stackRecordBitLen],
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0, encA_cons_A1, encB_cons_B0, encB_cons_B1, encB_pushB0]
      exact
        sweep_CR_00 (d + 1) (encCounterHalf specL rest) ((0 : Fin 2) >> encCounterHalf specR B_tail)
  | a0_a1_1 d rest heq heven hvt =>
      subst heq; simp only [cSweepZero, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mEL _ _ (by simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, hvt⟩) (validB_z_pushB0 hB hne_nil (d + 1)), Or.inl ?_⟩
      refine ⟨d + 1, [(.L0, d), (.L1, 1)], [(.L1, 0)], rest, rfl, by omega, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A1], by simp [stackRecordBitLen, bitLen_A1],
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0, encA_cons_A1, encA_cons_A1, encB_cons_B0, encB_cons_B1, encB_pushB0]
      exact sweep_CR_00 (d + 1) ((1 : Fin 2) >> encCounterHalf specL rest) ((0 : Fin 2) >> encCounterHalf specR B_tail)
  | a0_a0111_0 d rest heq hodd hvt hne1 =>
      subst heq; simp only [cSweepZero, Option.some.injEq] at hs; subst hs
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_cons_A1_1 hvt hne1) (validB_z_pushB0 hB hne_nil (d + 2)), Or.inl ?_⟩
      refine ⟨d + 2, [(.L0, d), (.L0111, 0)], [(.L1, 1)], rest, rfl, by omega, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111], by simp [stackRecordBitLen, bitLen_A1],
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111, bitLen_A1]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0, encA_cons_A0111, encA_cons_A1, encB_cons_B0, encB_cons_B1, encB_pushB0]
      have hcat : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) =
          (([0] : List (Fin 2)) ^ (d + 2)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) := by
        have : ([0] : List (Fin 2)) ^ (d + 2) = (([0] : List (Fin 2)) ^ (d + 1)) ++ [0] := list_repeat_succ_right [0] (d + 1)
        rw [this, ListBlank.append_assoc]; rfl
      rw [list_repeat_one, append_cons_lb, append_cons_lb, append_cons_lb, append_cons_lb, append_nil_lb, hcat]
      exact sweep_CR_00 (d + 2) ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) ((0 : Fin 2) >> encCounterHalf specR B_tail)
  | a0_a0111_s d d2 rest heq hodd hv_dec hvt =>
      subst heq; simp only [cSweepZero, Option.some.injEq] at hs; subst hs
      set m := (d + 3) / 2
      have hm_ge : 1 ≤ m := by omega
      have h2m : 2 * m - 1 = d + 2 := by omega
      have hne1 : ∀ d' r', rest ≠ (.L1, d') :: r' := by
        intro d' r' hEq; subst hEq; simp [validA_tail] at hv_dec
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hvt (fun d' r' hEq => absurd hEq (hne1 d' r'))) (validB_cSweepZeroB m (d2 + 1) hB), Or.inr ?_⟩
      refine ⟨m, d2 + 1, [(.L0, d), (.L0111, d2 + 1)], rest, rfl, hm_ge, by omega, rfl, by simp, by simp,
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111]; omega,
        by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111]; omega, ?_⟩
      rw [eval_mkState_E, encA_cons_A0, encA_cons_A0111, list_repeat_succ [0, 1, 1, 1] (d2 + 1), ListBlank.append_assoc,
          encB_cSweepZeroB m (d2 + 1) hm_ge (by omega) B_tail]
      have hcat : (([0] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 1] : List (Fin 2)) ^ (d2 + 1)) +> encCounterHalf specL rest)) =
          (([0] : List (Fin 2)) ^ (2 * m - 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1, 1] : List (Fin 2)) ^ (d2 + 1)) +> encCounterHalf specL rest)) := by
        rw [h2m]
        have : ([0] : List (Fin 2)) ^ (d + 2) = (([0] : List (Fin 2)) ^ (d + 1)) ++ [0] := list_repeat_succ_right [0] (d + 1)
        rw [this, ListBlank.append_assoc]; rfl
      rw [append_cons_lb, append_cons_lb, append_cons_lb, append_cons_lb, append_nil_lb, hcat]
      exact sweep_CR_full_zero m (d2 + 1) hm_ge (encCounterHalf specL rest) (encCounterHalf specR B_tail)

-- Helper to lift `core_cSweepR01` across arbitrary `(m_src, A, B, k0, shift)` where `shift ∈ {0, 1, 3, 4}`!
private theorem finish_cSweepR01
    {m_src : ListCounterMode} (hm_src : m_src = .mBR ∨ m_src = .mCR)
    {A A1 : List (TokL × ℕ)} {uB B_tail : List (TokR × ℕ)} {k0 shift : ℕ}
    (hshift : (A1 = A ∧ shift = 0) ∨ (validA_mode .mBR A = true ∧ A1 = pushA0 1 A ∧ shift = 1) ∨
              (validA_mode .mBR A = true ∧ A1 = pushA0 3 A ∧ shift = 3) ∨
              (A1 = pushA0111 1 A ∧ shift = 4))
    (hpre : multiStep target_tm (evalListCounterCfg (mkState m_src A (uB ++ B_tail))) k0 =
        some (cfgR 2 (encCounterHalf specL A1) ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR B_tail)))
    (hA1 : validA_mode .mCR A1 = true)
    (hBt : validB B_tail = true) (hne0 : ∀ d r, B_tail ≠ (.R0, d) :: r) (hne_nil : B_tail ≠ [])
    (huB : stackRecordBitLen specR uB = shift + 2)
    {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepR01 A1 B_tail = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState m_src A (uB ++ B_tail)) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState m_src A (uB ++ B_tail))) k_step = some (evalListCounterCfg s') := by
  have hsblA1 : stackRecordBitLen specL A1 = stackRecordBitLen specL A + shift := by
    rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · exact sbl_pushA0 1 (validA_mode_B_ne_nil hvA)
    · exact sbl_pushA0 3 (validA_mode_B_ne_nil hvA)
    · exact sbl_pushA0111 1 A
  obtain ⟨hv', hcore⟩ := core_cSweepR01 A1 B_tail hA1 hBt hne0 hne_nil hs
  rcases hcore with ⟨z, uA, vA, rest, rfl, hz, hA1eq, hune, hnoA0, huA, hvA_le, hcons, hm2⟩ |
                    ⟨m, d2, rest, uA, vA, rfl, hm_ge, hu_shape, hA1eq, huA, hvA_eq, hm2⟩
  · have hm := multiStep_add _ _ _ k0 (3 * z + 4) hpre hm2
    have ⟨rdA, hchuA, hrdA⟩ : ∃ rdA, CounterHalfUpdate specL A (vA ++ rest) rdA (stackRecordBitLen specL vA) false ∧
        rdA + shift = stackRecordBitLen specL uA := by
      rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨stackRecordBitLen specL uA, by rw [hA1eq]; exact chu_prefix specL uA vA rest, by omega⟩
      · exact lift_chu_pushA0_pfx 1 (Or.inl rfl) hvA uA vA rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0_pfx 3 (Or.inr rfl) hvA uA vA rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0111_pfx uA vA rest hune hA1eq
    have hchuB := chu_pref_pushB1 uB [(.R0, 1)] (z + 1) (by omega) B_tail
    refine ⟨hv', k0 + (3 * z + 4), ?_, hm⟩
    exact mk_prog_RE hm_src (by omega) hm hchuA hchuB
      (by omega)
      (by simp only [stackRecordBitLen, bitLen_B0] at hchuB ⊢; omega)
      (by simp)
  · have hm := multiStep_add _ _ _ k0 (12 * m + 3) hpre hm2
    have ⟨rdA, peelA, hchuA, hrdA⟩ : ∃ rdA peelA,
        CounterHalfUpdate specL A (vA ++ (.L0111, d2) :: rest) rdA (stackRecordBitLen specL vA) peelA ∧
        rdA ≤ stackRecordBitLen specL uA + 4 := by
      rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨stackRecordBitLen specL uA + 4, decide (d2 < d2 + 1 ∧ 2 ≤ d2 + 1),
          Or.inr ⟨uA, vA, .L0111, d2 + 1, d2, rest, hA1eq, rfl, by decide,
            (by dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
            (by dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩, by omega⟩
      · exact lift_chu_pushA0_a0111 1 (Or.inl rfl) hvA uA vA d2 rest hu_shape hA1eq
      · exact lift_chu_pushA0_a0111 3 (Or.inr rfl) hvA uA vA d2 rest hu_shape hA1eq
      · exact lift_chu_pushA0111_a0111 uA vA d2 rest hu_shape hA1eq
    have hgrow : stackRecordBitLen specL A < stackRecordBitLen specL (vA ++ (.L0111, d2) :: rest) := by
      have h1 : stackRecordBitLen specL A1 = stackRecordBitLen specL uA + 4 * (d2 + 2) + stackRecordBitLen specL rest := by
        rw [hA1eq, sbl_append]; simp [stackRecordBitLen, bitLen_A0111]; omega
      have h2 : stackRecordBitLen specL (vA ++ (.L0111, d2) :: rest) =
          stackRecordBitLen specL vA + 4 * (d2 + 1) + stackRecordBitLen specL rest := by
        rw [sbl_append]; simp [stackRecordBitLen, bitLen_A0111]; omega
      omega
    have hchuB := chu_prefix specR uB [(.R0, 0)] B_tail
    refine ⟨hv', k0 + (12 * m + 3), ?_, hm⟩
    exact mk_prog_RR hm_src (Or.inr rfl) (by omega) hchuA hchuB
      (by omega) (by simp only [stackRecordBitLen, bitLen_B0]; omega)
      (Or.inr (by omega)) (fun _ => hgrow)

-- Helper to lift `core_cSweepZero` when `B = uB ++ B_tail` (`B_tail` exact suffix)!
private theorem finish_cSweepZero_exact
    {m_src : ListCounterMode} (hm_src : m_src = .mBR ∨ m_src = .mCR)
    {A A1 : List (TokL × ℕ)} {uB B_tail : List (TokR × ℕ)} {k0 shift : ℕ}
    (hshift : (A1 = A ∧ shift = 0) ∨ (validA_mode .mBR A = true ∧ A1 = pushA0 1 A ∧ shift = 1) ∨
              (validA_mode .mBR A = true ∧ A1 = pushA0 3 A ∧ shift = 3) ∨
              (A1 = pushA0111 1 A ∧ shift = 4))
    (hpre : multiStep target_tm (evalListCounterCfg (mkState m_src A (uB ++ B_tail))) k0 =
        some (cfgR 2 (encCounterHalf specL A1) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR B_tail)))
    (hA1 : validA_mode .mCR A1 = true) (hBt : validB B_tail = true) (hne_nil : B_tail ≠ [])
    (huB : stackRecordBitLen specR uB = shift + 3)
    {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepZero A1 B_tail = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState m_src A (uB ++ B_tail)) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState m_src A (uB ++ B_tail))) k_step = some (evalListCounterCfg s') := by
  have hsblA1 : stackRecordBitLen specL A1 = stackRecordBitLen specL A + shift := by
    rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · exact sbl_pushA0 1 (validA_mode_B_ne_nil hvA)
    · exact sbl_pushA0 3 (validA_mode_B_ne_nil hvA)
    · exact sbl_pushA0111 1 A
  obtain ⟨hv', hcore⟩ := core_cSweepZero A1 B_tail hA1 hBt hne_nil hs
  rcases hcore with ⟨z, uA, vA, rest, rfl, hz, hA1eq, hune, hnoA0, huA, hvA_le, hcons, hm2⟩ |
                    ⟨m, dL, uA, rest, rfl, hm_ge, hdL_ge, hA1eq, hune, hnoA0, huA, hcons, hm2⟩
  · have hm := multiStep_add _ _ _ k0 (3 * z + 4) hpre hm2
    have ⟨rdA, hchuA, hrdA⟩ : ∃ rdA, CounterHalfUpdate specL A (vA ++ rest) rdA (stackRecordBitLen specL vA) false ∧
        rdA + shift = stackRecordBitLen specL uA := by
      rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨stackRecordBitLen specL uA, by rw [hA1eq]; exact chu_prefix specL uA vA rest, by omega⟩
      · exact lift_chu_pushA0_pfx 1 (Or.inl rfl) hvA uA vA rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0_pfx 3 (Or.inr rfl) hvA uA vA rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0111_pfx uA vA rest hune hA1eq
    obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, _⟩ :=
      chu_pushB0_peel uB [(.R0, 1), (.R1, z)] 1 (by decide) B_tail hBt
    have hsblB' : stackRecordBitLen specR ((.R0, 1) :: (.R1, z) :: pushB0 1 B_tail) =
        stackRecordBitLen specR (uB ++ B_tail) - shift + z + 1 := by
      rw [sbl_append]; simp only [stackRecordBitLen, bitLen_B0, bitLen_B1, sbl_pushB0 1 hBt hne_nil]; omega
    refine ⟨hv', k0 + (3 * z + 4), ?_, hm⟩
    exact mk_prog_RE hm_src (by omega) hm hchuA hchuB
      (by omega) (by simp only [stackRecordBitLen, bitLen_B0, bitLen_B1] at hwrB; omega)
      (fun _ => Or.inr (by rw [sbl_append] at hsblB' ⊢; omega))
  · have hm := multiStep_add _ _ _ k0 (14 * m + 12 * dL + 15) hpre hm2
    have ⟨rdA, hchuA, hrdA⟩ : ∃ rdA, CounterHalfUpdate specL A ([] ++ rest) rdA (stackRecordBitLen specL []) false ∧
        rdA + shift = stackRecordBitLen specL uA := by
      rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨stackRecordBitLen specL uA, by rw [hA1eq]; exact chu_prefix specL uA [] rest, by omega⟩
      · exact lift_chu_pushA0_pfx 1 (Or.inl rfl) hvA uA [] rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0_pfx 3 (Or.inr rfl) hvA uA [] rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0111_pfx uA [] rest hune hA1eq
    have hchuB := chu_cSweepZeroB_pfx uB m dL hm_ge hdL_ge B_tail
    refine ⟨hv', k0 + (14 * m + 12 * dL + 15), ?_, hm⟩
    exact mk_prog_RE hm_src (by omega) hm hchuA hchuB (by omega) (by simp [stackRecordBitLen]; omega) (by simp)

-- Helper to lift `core_cSweepZero` when `B = uB ++ (.B0, d + c) :: Bs` (`c = shift + 3`) and `B_tail = (.B0, d) :: Bs`!
private theorem finish_cSweepZero_B0drop
    {m_src : ListCounterMode} (hm_src : m_src = .mBR ∨ m_src = .mCR)
    {A A1 : List (TokL × ℕ)} {uB Bs : List (TokR × ℕ)} {k0 shift c d : ℕ}
    (hshift : (A1 = A ∧ shift = 0) ∨ (validA_mode .mBR A = true ∧ A1 = pushA0 1 A ∧ shift = 1) ∨
              (validA_mode .mBR A = true ∧ A1 = pushA0 3 A ∧ shift = 3) ∨
              (A1 = pushA0111 1 A ∧ shift = 4))
    (hc_ge : 3 ≤ c) (hc_eq : stackRecordBitLen specR uB + c = shift + 3)
    (hBs_0001 : ∃ d2 r2, Bs = (.R0001, d2) :: r2)
    (hpre : multiStep target_tm (evalListCounterCfg (mkState m_src A (uB ++ (.R0, d + c) :: Bs))) k0 =
        some (cfgR 2 (encCounterHalf specL A1) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R0, d) :: Bs))))
    (hA1 : validA_mode .mCR A1 = true) (hBt : validB ((.R0, d) :: Bs) = true)
    {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepZero A1 ((.R0, d) :: Bs) = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState m_src A (uB ++ (.R0, d + c) :: Bs)) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState m_src A (uB ++ (.R0, d + c) :: Bs))) k_step = some (evalListCounterCfg s') := by
  have hsblA1 : stackRecordBitLen specL A1 = stackRecordBitLen specL A + shift := by
    rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · exact sbl_pushA0 1 (validA_mode_B_ne_nil hvA)
    · exact sbl_pushA0 3 (validA_mode_B_ne_nil hvA)
    · exact sbl_pushA0111 1 A
  obtain ⟨hv', hcore⟩ := core_cSweepZero A1 ((.R0, d) :: Bs) hA1 hBt (by simp) hs
  rcases hcore with ⟨z, uA, vA, rest, rfl, hz, hA1eq, hune, hnoA0, huA, hvA_le, hcons, hm2⟩ |
                    ⟨m, dL, uA, rest, rfl, hm_ge, hdL_ge, hA1eq, hune, hnoA0, huA, hcons, hm2⟩
  · have hm := multiStep_add _ _ _ k0 (3 * z + 4) hpre hm2
    have ⟨rdA, hchuA, hrdA⟩ : ∃ rdA, CounterHalfUpdate specL A (vA ++ rest) rdA (stackRecordBitLen specL vA) false ∧
        rdA + shift = stackRecordBitLen specL uA := by
      rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨stackRecordBitLen specL uA, by rw [hA1eq]; exact chu_prefix specL uA vA rest, by omega⟩
      · exact lift_chu_pushA0_pfx 1 (Or.inl rfl) hvA uA vA rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0_pfx 3 (Or.inr rfl) hvA uA vA rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0111_pfx uA vA rest hune hA1eq
    obtain ⟨d2, r2, rfl⟩ := hBs_0001
    have hp1 : pushB0 1 ((.R0, d) :: (.R0001, d2) :: r2) = (.R0, d + 1) :: (.R0001, d2) :: r2 := by
      simp [pushB0, pushB0_raw]; omega
    obtain ⟨peelB, hchuB⟩ := chu_B0_drop uB [(.R0, 1), (.R1, z)] (c - 1) (d + 1) ((.R0001, d2) :: r2)
    rw [show d + 1 + (c - 1) = d + c by omega] at hchuB
    rw [hp1] at hm hv' ⊢
    refine ⟨hv', k0 + (3 * z + 4), ?_, hm⟩
    exact mk_prog_RE hm_src (by omega) hm hchuA hchuB
      (by omega) (by simp only [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega)
      (fun _ => Or.inr (by rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega))
  · have hm := multiStep_add _ _ _ k0 (14 * m + 12 * dL + 15) hpre hm2
    have ⟨rdA, hchuA, hrdA⟩ : ∃ rdA, CounterHalfUpdate specL A ([] ++ rest) rdA (stackRecordBitLen specL []) false ∧
        rdA + shift = stackRecordBitLen specL uA := by
      rcases hshift with ⟨rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨hvA, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨stackRecordBitLen specL uA, by rw [hA1eq]; exact chu_prefix specL uA [] rest, by omega⟩
      · exact lift_chu_pushA0_pfx 1 (Or.inl rfl) hvA uA [] rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0_pfx 3 (Or.inr rfl) hvA uA [] rest hune hnoA0 hA1eq
      · exact lift_chu_pushA0111_pfx uA [] rest hune hA1eq
    obtain ⟨vB, hvB_eq, hvB_sbl⟩ := cSweepZeroB_cons_B0 m dL hm_ge hdL_ge d Bs
    obtain ⟨peelB, hchuB⟩ := chu_B0_drop uB vB c d Bs
    rw [← hvB_eq] at hchuB
    refine ⟨hv', k0 + (14 * m + 12 * dL + 15), ?_, hm⟩
    exact mk_prog_RE hm_src (by omega) hm hchuA hchuB
      (by omega) (by simp [stackRecordBitLen, hvB_sbl]; omega)
      (fun _ => Or.inr (by rw [sbl_cSweepZeroB m dL hm_ge hdL_ge, sbl_append]; simp [stackRecordBitLen, bitLen_B0]; omega))

private theorem validB_B0_tail_is_B0001 {d : ℕ} {Bs : List (TokR × ℕ)}
    (hv : validB ((.R0, d) :: Bs) = true) (hd : 2 ≤ d) :
    ∃ d2 r2, Bs = (.R0001, d2) :: r2 := by
  cases Bs with
  | nil => simp [validB] at hv
  | cons p r =>
      rcases p with ⟨t, d2⟩
      cases t with
      | R0 => simp [validB] at hv
      | R1 => simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hv; omega
      | R0001 => exact ⟨d2, r, rfl⟩

-- ---- Standalone `step_sound_mB_B0001` ----
private def decB0001 (d : ℕ) (Bs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match d with | 0 => Bs | d' + 1 => (.R0001, d') :: Bs

private def prepA0111 (d : ℕ) (A_mid : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with | 0 => A_mid | d' + 1 => (.L0111, d') :: A_mid

private theorem step_sound_mB_B0001 (A : List (TokL × ℕ)) (d : ℕ) (Bs : List (TokR × ℕ))
    (hA : validA_mode .mBR A = true) (hB : validB ((.R0001, d) :: Bs) = true)
    {s' : GLCState ListCounterMode TokL TokR} (hs : stepB_B0001_aux (pushA0 1 A) d Bs = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState .mBR A ((.R0001, d) :: Bs)) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R0001, d) :: Bs))) k_step = some (evalListCounterCfg s') := by
  have hA1 : validA_mode .mCR (pushA0 1 A) = true := validA_pushA0_1 hA
  have hBrem_v : validB (decB0001 d Bs) = true := by
    cases d with
    | zero => exact validB_tail hB
    | succ d' => exact hB
  have hpre1 : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R0001, d) :: Bs))) 1 =
      some (cfgR 2 (encCounterHalf specL (pushA0 1 A))
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) := by
    rw [eval_mkState_B, encB_cons_B0001, list_repeat_succ [0, 0, 0, 1] d, ListBlank.append_assoc, encA_pushA0]
    have hrem : (([0, 0, 0, 1] : List (Fin 2)) ^ d) +> encCounterHalf specR Bs =
        encCounterHalf specR (decB0001 d Bs) := by
      cases d with
      | zero => rfl
      | succ d' => dsimp only [decB0001]; rw [encB_cons_B0001]
    rw [hrem]; exact step_B_0 (encCounterHalf specL A) _
  have hB_push : ∀ n, 1 ≤ n → validB ((.R0, 1) :: pushB1 n (decB0001 d Bs)) = true := by
    intro n hn
    have hp := validB_pushB1 n hBrem_v
    cases n with
    | zero => omega
    | succ n' =>
        cases hrem : (decB0001 d Bs) with
        | nil => rfl
        | cons p rs =>
            rw [hrem] at hp; rcases p with ⟨tb, db⟩
            cases tb <;> exact hp
  have hchuB_to_E : ∀ z, 1 ≤ z → ∃ rdB wrB peelB,
      CounterHalfUpdate specR ((.R0001, d) :: Bs)
        ((.R0, 1) :: pushB1 (z + 2) (decB0001 d Bs)) rdB wrB peelB ∧
      rdB = 4 ∧ wrB = z + 4 ∧
      stackRecordBitLen specR ((.R0001, d) :: Bs) <
        stackRecordBitLen specR ((.R0, 1) :: pushB1 (z + 2) (decB0001 d Bs)) := by
    intro z hz
    cases d with
    | zero =>
        dsimp only [decB0001]
        have hc := chu_pref_pushB1 [(.R0001, 0)] [(.R0, 1)] (z + 2) (by omega) Bs
        simp only [stackRecordBitLen, bitLen_B0001, bitLen_B0] at hc
        exact ⟨4, z + 4, false, by simpa [show 2 + (z + 2) = z + 4 by omega] using hc, rfl, rfl,
          by simp [stackRecordBitLen, bitLen_B0001, bitLen_B0, sbl_pushB1]; omega⟩
    | succ d' =>
        dsimp only [decB0001]
        obtain ⟨peelB, hc⟩ := chu_B0001_drop [] [(.R0, 1), (.R1, z + 1)] d' Bs
        simp only [List.nil_append, stackRecordBitLen, bitLen_B0, bitLen_B1] at hc
        refine ⟨4, z + 4, peelB, by simpa [pushB1, show 2 + (z + 1 + 1) = z + 4 by omega] using hc, rfl, rfl, ?_⟩
        simp [stackRecordBitLen, bitLen_B0, bitLen_B0001, sbl_pushB1]; omega
  cases hd_m : decompose_mC (pushA0 1 A) hA1 with
  | a0111_0 rest heq hvt hne1 =>
      simp only [heq, stepB_B0001_aux, Option.some.injEq] at hs; subst hs
      have h2 : multiStep target_tm (cfgR 2 (encCounterHalf specL (pushA0 1 A))
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) 7 =
          some (evalListCounterCfg (mkState .mEL ((.L1, 1) :: rest) ((.R0, 1) :: pushB1 3 (decB0001 d Bs)))) := by
        rw [heq, eval_mkState_E, encA_cons_A0111, encA_cons_A1, encB_cons_B0, encB_pushB1]
        have h1s : (([1] : List (Fin 2)) ^ 2) +> ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs)) =
            (([1] : List (Fin 2)) ^ 3) +> encCounterHalf specR (decB0001 d Bs) := rfl
        have := sweep_CR_00 1 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))
        rw [h1s] at this; exact this
      have hm := multiStep_add _ _ _ 1 7 hpre1 h2
      obtain ⟨rdA, hchuA, hrdA⟩ := lift_chu_pushA0_pfx 1 (Or.inl rfl) hA [(.L0111, 0)] [(.L1, 1)] rest (by simp) (by simp) heq
      obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, hgrB⟩ := hchuB_to_E 1 (by decide)
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_cons_A1_1 hvt hne1) (hB_push 3 (by decide)), 8, ?_, hm⟩
      exact mk_prog_RE (Or.inl rfl) (by decide) hm hchuA hchuB
        (by simp [stackRecordBitLen, bitLen_A0111] at hrdA; omega)
        (by simp [stackRecordBitLen, bitLen_A1]; omega) (fun _ => Or.inl hgrB)
  | a0111_s dA rest heq hv_dec hvt =>
      simp only [heq, stepB_B0001_aux, Option.some.injEq] at hs; subst hs
      let A_mid := (.L0, 0) :: rep10A 1 ((.L1, 1) :: (.L0111, dA) :: rest)
      have hv_mid : validA_mode .mCR A_mid = true := validA_rep10A_C 1 hv_dec
      have hv_out : validA_mode .mCR (prepA0111 d A_mid) = true := by
        cases d with
        | zero => exact hv_mid
        | succ d' => exact hv_mid
      have hmid : multiStep target_tm (cfgR 2 (encCounterHalf specL (pushA0 1 A))
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) 15 =
          some (cfgR 2 (encCounterHalf specL A_mid)
            ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) := by
        rw [heq, encA_cons_A0111, list_repeat_succ [0, 1, 1, 1] (dA + 1), ListBlank.append_assoc, ← encA_cons_A0111 dA rest]
        have hsw := sweep_CR_k1 1 (by decide) (encCounterHalf specL ((.L0111, dA) :: rest))
          ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))
        have hL : (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ 1) +> ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, dA) :: rest))) =
            encCounterHalf specL A_mid := by dsimp only [A_mid]; rw [encA_cons_A0, encA_rep10A, encA_cons_A1]; rfl
        rw [hL] at hsw; exact hsw
      have hm12 := multiStep_add _ _ _ 1 15 hpre1 hmid
      have hsw : multiStep target_tm (cfgR 2 (encCounterHalf specL A_mid)
          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) (4 * d) =
          some (evalListCounterCfg (mkState .mCR (prepA0111 d A_mid) (pushB_01 Bs))) := by
        cases d with
        | zero => rw [eval_mkState_C, encB_pushB_01]; rfl
        | succ d' =>
            dsimp only [decB0001, prepA0111]
            rw [eval_mkState_C, encB_pushB_01, encB_cons_B0001, encA_cons_A0111]
            have hsh : (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR Bs) =
                (([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs) := by
              have := shift_01_0001 (d' + 1)
              calc (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR Bs)
                  = (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1))) +> encCounterHalf specR Bs := by rw [ListBlank.append_assoc]; rfl
                _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) ++ [0, 1]) +> encCounterHalf specR Bs := by rw [this]
                _ = (([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs) := by rw [ListBlank.append_assoc]; rfl
            rw [hsh]; exact sweep_C_0100 (d' + 1) _ _
      have hm := multiStep_add _ _ _ 16 (4 * d) hm12 hsw
      let v_out : List (TokL × ℕ) := (match (generalizing := false) d with | 0 => [] | d' + 1 => [(.L0111, d')]) ++ [(.L0, 0), (.L1, 0), (.L0, 0), (.L1, 1)]
      have hv_out_eq : (prepA0111 d A_mid) = v_out ++ (.L0111, dA) :: rest := by
        cases d <;> rfl
      have hv_sbl : stackRecordBitLen specL v_out = 4 * d + 5 := by
        cases d <;> simp [v_out, stackRecordBitLen, bitLen_A0111, bitLen_A0, bitLen_A1]
      obtain ⟨rdA, peelA, hchuA, hrdA⟩ := lift_chu_pushA0_a0111 1 (Or.inl rfl) hA [] v_out dA rest (Or.inl rfl) heq
      rw [← hv_out_eq] at hchuA
      have hchuB := chu_pref_pushB1 [(.R0001, d)] [(.R0, 0)] 1 (by decide) Bs
      have hsblA1 : stackRecordBitLen specL (pushA0 1 A) = stackRecordBitLen specL A + 1 := sbl_pushA0 1 (validA_mode_B_ne_nil hA)
      have hgrA : stackRecordBitLen specL A < stackRecordBitLen specL (prepA0111 d A_mid) := by
        rw [hv_out_eq, sbl_append, hv_sbl]; rw [heq] at hsblA1
        simp only [stackRecordBitLen, bitLen_A0111] at hsblA1 ⊢; omega
      refine ⟨valid_mkState .mCR _ _ hv_out (validB_pushB_01 (validB_tail hB)), 16 + 4 * d, ?_, hm⟩
      exact mk_prog_RR (Or.inl rfl) (Or.inr rfl) (by omega) hchuA hchuB
        (by simp only [stackRecordBitLen, bitLen_B0001] at hrdA ⊢; omega)
        (by simp only [stackRecordBitLen, bitLen_B0, hv_sbl]; omega)
        (Or.inr (Nat.le_of_lt hgrA)) (fun _ => hgrA)
  | a0_a1_0 dA rest heq heven hvt hne1 =>
      simp only [heq, stepB_B0001_aux, Option.some.injEq] at hs; subst hs
      have h2 : multiStep target_tm (cfgR 2 (encCounterHalf specL (pushA0 1 A))
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) (3 * (dA + 1) + 4) =
          some (evalListCounterCfg (mkState .mEL rest ((.R0, 1) :: pushB1 (dA + 3) (decB0001 d Bs)))) := by
        rw [heq, eval_mkState_E, encA_cons_A0, encA_cons_A1, encB_cons_B0, encB_pushB1]
        have h1s : (([1] : List (Fin 2)) ^ (dA + 2)) +> ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs)) =
            (([1] : List (Fin 2)) ^ (dA + 3)) +> encCounterHalf specR (decB0001 d Bs) := by
          have : ([1] : List (Fin 2)) ^ (dA + 3) = (([1] : List (Fin 2)) ^ (dA + 2)) ++ [1] := list_repeat_succ_right [1] (dA + 2)
          rw [this, ListBlank.append_assoc]; rfl
        have := sweep_CR_00 (dA + 1) (encCounterHalf specL rest) ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))
        rw [h1s] at this; exact this
      have hm := multiStep_add _ _ _ 1 (3 * (dA + 1) + 4) hpre1 h2
      obtain ⟨rdA, hchuA, hrdA⟩ := lift_chu_pushA0_pfx 1 (Or.inl rfl) hA [(.L0, dA), (.L1, 0)] [] rest (by simp) (by simp) heq
      obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, hgrB⟩ := hchuB_to_E (dA + 1) (by omega)
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hvt (fun d' r' hEq => absurd hEq (hne1 d' r'))) (hB_push (dA + 3) (by omega)), 1 + (3 * (dA + 1) + 4), ?_, hm⟩
      exact mk_prog_RE (Or.inl rfl) (by omega) hm hchuA hchuB
        (by simp [stackRecordBitLen, bitLen_A0, bitLen_A1] at hrdA; omega)
        (by simp [stackRecordBitLen]; omega) (fun _ => Or.inl hgrB)
  | a0_a1_1 dA rest heq heven hvt =>
      simp only [heq, stepB_B0001_aux, Option.some.injEq] at hs; subst hs
      have h2 : multiStep target_tm (cfgR 2 (encCounterHalf specL (pushA0 1 A))
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) (3 * (dA + 1) + 4) =
          some (evalListCounterCfg (mkState .mEL ((.L1, 0) :: rest) ((.R0, 1) :: pushB1 (dA + 3) (decB0001 d Bs)))) := by
        rw [heq, eval_mkState_E, encA_cons_A0, encA_cons_A1, encA_cons_A1, encB_cons_B0, encB_pushB1]
        have h1s : (([1] : List (Fin 2)) ^ (dA + 2)) +> ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs)) =
            (([1] : List (Fin 2)) ^ (dA + 3)) +> encCounterHalf specR (decB0001 d Bs) := by
          have : ([1] : List (Fin 2)) ^ (dA + 3) = (([1] : List (Fin 2)) ^ (dA + 2)) ++ [1] := list_repeat_succ_right [1] (dA + 2)
          rw [this, ListBlank.append_assoc]; rfl
        have := sweep_CR_00 (dA + 1) ((1 : Fin 2) >> encCounterHalf specL rest) ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))
        rw [h1s] at this; exact this
      have hm := multiStep_add _ _ _ 1 (3 * (dA + 1) + 4) hpre1 h2
      obtain ⟨rdA, hchuA, hrdA⟩ := lift_chu_pushA0_pfx 1 (Or.inl rfl) hA [(.L0, dA), (.L1, 1)] [(.L1, 0)] rest (by simp) (by simp) heq
      obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, hgrB⟩ := hchuB_to_E (dA + 1) (by omega)
      refine ⟨valid_mkState .mEL _ _ (by simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, hvt⟩) (hB_push (dA + 3) (by omega)), 1 + (3 * (dA + 1) + 4), ?_, hm⟩
      exact mk_prog_RE (Or.inl rfl) (by omega) hm hchuA hchuB
        (by simp [stackRecordBitLen, bitLen_A0, bitLen_A1] at hrdA; omega)
        (by simp [stackRecordBitLen, bitLen_A1]; omega) (fun _ => Or.inl hgrB)
  | a0_a0111_0 dA rest heq hodd hvt hne1 =>
      simp only [heq, stepB_B0001_aux, Option.some.injEq] at hs; subst hs
      have h2 : multiStep target_tm (cfgR 2 (encCounterHalf specL (pushA0 1 A))
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) (3 * (dA + 2) + 4) =
          some (evalListCounterCfg (mkState .mEL ((.L1, 1) :: rest) ((.R0, 1) :: pushB1 (dA + 4) (decB0001 d Bs)))) := by
        rw [heq, eval_mkState_E, encA_cons_A0, encA_cons_A0111, encA_cons_A1, encB_cons_B0, encB_pushB1]
        have hcat : (([0] : List (Fin 2)) ^ (dA + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) =
            (([0] : List (Fin 2)) ^ (dA + 2)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) := by
          have : ([0] : List (Fin 2)) ^ (dA + 2) = (([0] : List (Fin 2)) ^ (dA + 1)) ++ [0] := list_repeat_succ_right [0] (dA + 1)
          rw [this, ListBlank.append_assoc]; rfl
        have h1s : (([1] : List (Fin 2)) ^ (dA + 3)) +> ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs)) =
            (([1] : List (Fin 2)) ^ (dA + 4)) +> encCounterHalf specR (decB0001 d Bs) := by
          have : ([1] : List (Fin 2)) ^ (dA + 4) = (([1] : List (Fin 2)) ^ (dA + 3)) ++ [1] := list_repeat_succ_right [1] (dA + 3)
          rw [this, ListBlank.append_assoc]; rfl
        rw [list_repeat_one, append_cons_lb, append_cons_lb, append_cons_lb, append_cons_lb, append_nil_lb, hcat]
        have := sweep_CR_00 (dA + 2) ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest) ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))
        rw [h1s] at this; exact this
      have hm := multiStep_add _ _ _ 1 (3 * (dA + 2) + 4) hpre1 h2
      obtain ⟨rdA, hchuA, hrdA⟩ := lift_chu_pushA0_pfx 1 (Or.inl rfl) hA [(.L0, dA), (.L0111, 0)] [(.L1, 1)] rest (by simp) (by simp) heq
      obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, hgrB⟩ := hchuB_to_E (dA + 2) (by omega)
      refine ⟨valid_mkState .mEL _ _ (validA_mode_E_cons_A1_1 hvt hne1) (hB_push (dA + 4) (by omega)), 1 + (3 * (dA + 2) + 4), ?_, hm⟩
      exact mk_prog_RE (Or.inl rfl) (by omega) hm hchuA hchuB
        (by simp [stackRecordBitLen, bitLen_A0, bitLen_A0111] at hrdA; omega)
        (by simp [stackRecordBitLen, bitLen_A1]; omega) (fun _ => Or.inl hgrB)
  | a0_a0111_s dA d2 rest heq hodd hv_dec hvt =>
      simp only [heq, stepB_B0001_aux, Option.some.injEq] at hs; subst hs
      set m := (dA + 3) / 2
      have hm_ge : 1 ≤ m := by omega
      have h2m : 2 * m - 1 = dA + 2 := by omega
      let A_mid := (.L0, 0) :: rep10A m ((.L1, 1) :: (.L0111, d2) :: rest)
      have hv_mid : validA_mode .mCR A_mid = true := validA_rep10A_C m hv_dec
      have hv_out : validA_mode .mCR (prepA0111 d A_mid) = true := by
        cases d with
        | zero => exact hv_mid
        | succ d' => exact hv_mid
      have hmid : multiStep target_tm (cfgR 2 (encCounterHalf specL (pushA0 1 A))
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) (12 * m + 3) =
          some (cfgR 2 (encCounterHalf specL A_mid)
            ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) := by
        rw [heq, encA_cons_A0, encA_cons_A0111, list_repeat_succ [0, 1, 1, 1] (d2 + 1), ListBlank.append_assoc, ← encA_cons_A0111 d2 rest]
        have hcat : (([0] : List (Fin 2)) ^ (dA + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest)) =
            (([0] : List (Fin 2)) ^ (2 * m - 1)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest)) := by
          rw [h2m]
          have : ([0] : List (Fin 2)) ^ (dA + 2) = (([0] : List (Fin 2)) ^ (dA + 1)) ++ [0] := list_repeat_succ_right [0] (dA + 1)
          rw [this, ListBlank.append_assoc]; rfl
        rw [append_cons_lb, append_cons_lb, append_cons_lb, append_cons_lb, append_nil_lb, hcat]
        have hsw := sweep_CR_k1 m hm_ge (encCounterHalf specL ((.L0111, d2) :: rest))
          ((1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))
        have hL : (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL ((.L0111, d2) :: rest))) =
            encCounterHalf specL A_mid := by dsimp only [A_mid]; rw [encA_cons_A0, encA_rep10A, encA_cons_A1]; rfl
        rw [hL] at hsw; exact hsw
      have hm12 := multiStep_add _ _ _ 1 (12 * m + 3) hpre1 hmid
      have hsw : multiStep target_tm (cfgR 2 (encCounterHalf specL A_mid)
          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decB0001 d Bs))) (4 * d) =
          some (evalListCounterCfg (mkState .mCR (prepA0111 d A_mid) (pushB_01 Bs))) := by
        cases d with
        | zero => rw [eval_mkState_C, encB_pushB_01]; rfl
        | succ d' =>
            dsimp only [decB0001, prepA0111]
            rw [eval_mkState_C, encB_pushB_01, encB_cons_B0001, encA_cons_A0111]
            have hsh : (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR Bs) =
                (([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs) := by
              have := shift_01_0001 (d' + 1)
              calc (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR Bs)
                  = (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ (d' + 1))) +> encCounterHalf specR Bs := by rw [ListBlank.append_assoc]; rfl
                _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) ++ [0, 1]) +> encCounterHalf specR Bs := by rw [this]
                _ = (([0, 1, 0, 0] : List (Fin 2)) ^ (d' + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs) := by rw [ListBlank.append_assoc]; rfl
            rw [hsh]; exact sweep_C_0100 (d' + 1) _ _
      have hm := multiStep_add _ _ _ (1 + (12 * m + 3)) (4 * d) hm12 hsw
      let v_out : List (TokL × ℕ) := (match (generalizing := false) d with | 0 => [] | d' + 1 => [(.L0111, d')]) ++ (.L0, 0) :: (rep10A_list m ++ [(.L1, 1)])
      have hv_out_eq : (prepA0111 d A_mid) = v_out ++ (.L0111, d2) :: rest := by
        cases d <;> simp [prepA0111, v_out, A_mid, rep10A_eq_append, List.append_assoc]
      have hv_sbl : stackRecordBitLen specL v_out = 4 * d + (2 * m + 3) := by
        cases d <;> simp [v_out, sbl_append, stackRecordBitLen, bitLen_A0111, bitLen_A0, bitLen_A1, sbl_rep10A_list] <;> omega
      obtain ⟨rdA, peelA, hchuA, hrdA⟩ := lift_chu_pushA0_a0111 1 (Or.inl rfl) hA [(.L0, dA)] v_out d2 rest (Or.inr ⟨dA, rfl⟩) heq
      rw [← hv_out_eq] at hchuA
      have hchuB := chu_pref_pushB1 [(.R0001, d)] [(.R0, 0)] 1 (by decide) Bs
      have hsblA1 : stackRecordBitLen specL (pushA0 1 A) = stackRecordBitLen specL A + 1 := sbl_pushA0 1 (validA_mode_B_ne_nil hA)
      have hgrA : stackRecordBitLen specL A < stackRecordBitLen specL (prepA0111 d A_mid) := by
        rw [hv_out_eq, sbl_append, hv_sbl]; rw [heq] at hsblA1
        simp only [stackRecordBitLen, bitLen_A0, bitLen_A0111] at hsblA1 ⊢; omega
      refine ⟨valid_mkState .mCR _ _ hv_out (validB_pushB_01 (validB_tail hB)), 1 + (12 * m + 3) + 4 * d, ?_, hm⟩
      exact mk_prog_RR (Or.inl rfl) (Or.inr rfl) (by omega) hchuA hchuB
        (by simp only [stackRecordBitLen, bitLen_A0, bitLen_B0001] at hrdA ⊢; omega)
        (by simp only [stackRecordBitLen, bitLen_B0, hv_sbl]; omega)
        (Or.inr (Nat.le_of_lt hgrA)) (fun _ => hgrA)

-- ---- Standalone `step_sound_mB` ----
theorem step_sound_mB (A : List (TokL × ℕ)) (B : List (TokR × ℕ))
    (hA : validA_mode .mBR A = true) (hB : validB B = true)
    {s' : GLCState ListCounterMode TokL TokR} (hs : stepB A B = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState .mBR A B) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState .mBR A B)) k_step = some (evalListCounterCfg s') := by
  have hAne : A ≠ [] := validA_mode_B_ne_nil hA
  cases B with
  | nil =>
      simp only [stepB, Option.some.injEq] at hs; subst hs
      have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A [])) 1 =
          some (evalListCounterCfg (mkState .mCR (pushA0 1 A) [])) := by
        rw [eval_mkState_B, eval_mkState_C, encB_nil, encA_pushA0]
        conv_lhs => rw [show (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default from cons_zero_default.symm]
        exact step_B_0 (encCounterHalf specL A) default
      obtain ⟨rdA, wrA, hchuA, hrdA, hwrA⟩ := chu_pushA0 1 (by decide) A
      refine ⟨valid_mkState .mCR _ _ (validA_pushA0_1 hA) rfl, 1, ?_, hm⟩
      exact mk_prog_RR (Or.inl rfl) (Or.inr rfl) (by decide) hchuA (chu_refl specR [])
        (by omega) (by omega) (Or.inr (by rw [sbl_pushA0 1 hAne]; omega)) (by simp)
  | cons p Bs =>
      rcases p with ⟨t, d⟩
      cases t with
      | R0001 => exact step_sound_mB_B0001 A d Bs hA hB hs
      | R0 =>
          have hBt : validB Bs = true := validB_tail hB
          have hBsne : Bs ≠ [] := by intro hEq; subst hEq; simp [validB] at hB
          have hne0 : ∀ d' r', Bs ≠ (.R0, d') :: r' := by intro d' r' hEq; subst hEq; simp [validB] at hB
          match d with
          | 0 =>
              simp only [stepB, Option.some.injEq] at hs; subst hs
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R0, 0) :: Bs))) 1 =
                  some (evalListCounterCfg (mkState .mCR (pushA0 1 A) Bs)) := by
                rw [eval_mkState_B, eval_mkState_C, encB_cons_B0, encA_pushA0]
                exact step_B_0 (encCounterHalf specL A) (encCounterHalf specR Bs)
              obtain ⟨rdA, wrA, hchuA, hrdA, hwrA⟩ := chu_pushA0 1 (by decide) A
              refine ⟨valid_mkState .mCR _ _ (validA_pushA0_1 hA) hBt, 1, ?_, hm⟩
              exact mk_prog_RR (Or.inl rfl) (Or.inr rfl) (by decide) hchuA (chu_prefix specR [(.R0, 0)] [] Bs)
                (by simp [stackRecordBitLen, bitLen_B0]; omega) (by simp [stackRecordBitLen]; omega)
                (Or.inr (by rw [sbl_pushA0 1 hAne]; omega)) (by simp)
          | 1 =>
              simp only [stepB, Option.some.injEq] at hs; subst hs
              have hvB' : validB ((.R0, 0) :: Bs) = true := by
                cases Bs with
                | nil => exact absurd rfl hBsne
                | cons p2 r2 =>
                    rcases p2 with ⟨t2, d2⟩
                    cases t2 with
                    | R0 => exact absurd rfl (hne0 d2 r2)
                    | R1 => simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hB ⊢; exact ⟨⟨by decide, by decide⟩, hB.2⟩
                    | R0001 => simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hB ⊢; exact ⟨⟨by decide, trivial⟩, hB.2⟩
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R0, 1) :: Bs))) 1 =
                  some (evalListCounterCfg (mkState .mCR (pushA0 1 A) ((.R0, 0) :: Bs))) := by
                rw [eval_mkState_B, eval_mkState_C, encB_cons_B0, encB_cons_B0, encA_pushA0]
                exact step_B_0 (encCounterHalf specL A) ((0 : Fin 2) >> encCounterHalf specR Bs)
              obtain ⟨rdA, wrA, hchuA, hrdA, hwrA⟩ := chu_pushA0 1 (by decide) A
              refine ⟨valid_mkState .mCR _ _ (validA_pushA0_1 hA) hvB', 1, ?_, hm⟩
              exact mk_prog_RR (Or.inl rfl) (Or.inr rfl) (by decide) hchuA (chu_prefix specR [(.R0, 1)] [(.R0, 0)] Bs)
                (by simp [stackRecordBitLen, bitLen_B0]; omega) (by simp [stackRecordBitLen, bitLen_B0]; omega)
                (Or.inr (by rw [sbl_pushA0 1 hAne]; omega)) (by simp)
          | 2 =>
              have hpre : multiStep target_tm (evalListCounterCfg (mkState .mBR A ([(.R0, 2)] ++ Bs))) 1 =
                  some (cfgR 2 (encCounterHalf specL (pushA0 1 A)) ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Bs)) := by
                rw [eval_mkState_B, List.singleton_append, encB_cons_B0, encA_pushA0]
                exact step_B_0 (encCounterHalf specL A) _
              exact finish_cSweepR01 (Or.inl rfl) (Or.inr (Or.inl ⟨hA, rfl, rfl⟩)) hpre (validA_pushA0_1 hA) hBt hne0 hBsne
                (by simp [stackRecordBitLen, bitLen_B0]) hs
          | 3 =>
              have hpre : multiStep target_tm (evalListCounterCfg (mkState .mBR A ([(.R0, 3)] ++ Bs))) 1 =
                  some (cfgR 2 (encCounterHalf specL (pushA0 1 A)) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Bs)) := by
                rw [eval_mkState_B, List.singleton_append, encB_cons_B0, encA_pushA0]
                exact step_B_0 (encCounterHalf specL A) _
              exact finish_cSweepZero_exact (Or.inl rfl) (Or.inr (Or.inl ⟨hA, rfl, rfl⟩)) hpre (validA_pushA0_1 hA) hBt hBsne
                (by simp [stackRecordBitLen, bitLen_B0]) hs
          | d' + 4 =>
              have hBs01 := validB_B0_tail_is_B0001 hB (by omega)
              have hvBt : validB ((.R0, d') :: Bs) = true := by
                obtain ⟨d2, r2, hEq⟩ := hBs01; subst hEq
                simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hB ⊢; exact ⟨⟨by decide, trivial⟩, hB.2⟩
              have hpre : multiStep target_tm (evalListCounterCfg (mkState .mBR A ([] ++ (.R0, d' + 4) :: Bs))) 1 =
                  some (cfgR 2 (encCounterHalf specL (pushA0 1 A)) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R0, d') :: Bs))) := by
                rw [eval_mkState_B, List.nil_append, encB_cons_B0, encB_cons_B0, encA_pushA0,
                    show d' + 4 + 1 = 4 + (d' + 1) by omega, append_repeat_add [0] 4 (d' + 1)]
                exact step_B_0 (encCounterHalf specL A) _
              exact finish_cSweepZero_B0drop (Or.inl rfl) (Or.inr (Or.inl ⟨hA, rfl, rfl⟩)) (by omega)
                (by simp [stackRecordBitLen]) hBs01 hpre (validA_pushA0_1 hA) hvBt hs
      | R1 =>
          match d with
          | _ + 1 => simp [stepB] at hs
          | 0 =>
              have hBt : validB Bs = true := validB_tail hB
              cases Bs with
              | nil =>
                  simp only [stepB, stepB_B1_0, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A [(.R1, 0)])) 2 =
                      some (evalListCounterCfg (mkState .mBR (pushA0 2 A) [])) := by
                    rw [eval_mkState_B, eval_mkState_B, encB_cons_B1, encB_nil, encA_pushA0]
                    conv_lhs => rw [show (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default from cons_zero_default.symm]
                    exact step_B_10 (encCounterHalf specL A) default
                  obtain ⟨rdA, wrA, hchuA, hrdA, hwrA⟩ := chu_pushA0 2 (by decide) A
                  refine ⟨valid_mkState .mBR _ _ (validA_pushA0_2 hA) rfl, 2, ?_, hm⟩
                  exact mk_prog_RR (Or.inl rfl) (Or.inl rfl) (by decide) hchuA (chu_prefix specR [(.R1, 0)] [] [])
                    (by simp [stackRecordBitLen, bitLen_B1]; omega) (by simp [stackRecordBitLen]; omega)
                    (Or.inr (by rw [sbl_pushA0 2 hAne]; omega)) (by simp)
              | cons p2 Bs2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | R1 => simp [validB] at hB
                  | R0001 =>
                      have hBs2v : validB Bs2 = true := validB_tail hBt
                      cases d2 with
                      | zero =>
                          simp only [stepB, stepB_B1_0, Option.some.injEq] at hs; subst hs
                          have hvR' : validB ((.R0, 1) :: pushB1 1 Bs2) = true := by
                            have hp := validB_pushB1 1 hBs2v
                            cases Bs2 with
                            | nil => simp [pushB1, validB]
                            | cons q rs => rcases q with ⟨tq, dq⟩; cases tq <;> simp only [pushB1, validB, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;> exact ⟨⟨by decide, by decide⟩, hp⟩
                          have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R1, 0) :: (.R0001, 0) :: Bs2))) 2 =
                              some (evalListCounterCfg (mkState .mBR (pushA0 2 A) ((.R0, 1) :: pushB1 1 Bs2))) := by
                            rw [eval_mkState_B, eval_mkState_B, encB_cons_B1, encB_cons_B0001, encB_cons_B0, encB_pushB1, encA_pushA0]
                            exact step_B_10 (encCounterHalf specL A) _
                          obtain ⟨rdA, wrA, hchuA, hrdA, hwrA⟩ := chu_pushA0 2 (by decide) A
                          have hchuB := chu_pref_pushB1 [(.R1, 0), (.R0001, 0)] [(.R0, 1)] 1 (by decide) Bs2
                          refine ⟨valid_mkState .mBR _ _ (validA_pushA0_2 hA) hvR', 2, ?_, hm⟩
                          exact mk_prog_RR (Or.inl rfl) (Or.inl rfl) (by decide) hchuA hchuB
                            (by simp [stackRecordBitLen, bitLen_B1, bitLen_B0001]; omega)
                            (by simp [stackRecordBitLen, bitLen_B0]; omega)
                            (Or.inr (by rw [sbl_pushA0 2 hAne]; omega)) (by simp)
                      | succ d2' =>
                          simp only [stepB, stepB_B1_0, Option.some.injEq] at hs; subst hs
                          have hA3 : validA_mode .mCR (pushA0 3 A) = true := validA_pushA0_3 hA
                          have hm1 : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R1, 0) :: (.R0001, d2' + 1) :: Bs2))) 3 =
                              some (cfgR 2 (encCounterHalf specL (pushA0 3 A))
                                ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specR Bs2))) := by
                            rw [eval_mkState_B, encB_cons_B1, encB_cons_B0001, list_repeat_succ [0, 0, 0, 1] (d2' + 1),
                                ListBlank.append_assoc, encA_pushA0]
                            exact step_B_100 (encCounterHalf specL A) _
                          have hsh : (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specR Bs2) =
                              (([0, 1, 0, 0] : List (Fin 2)) ^ (d2' + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs2) := by
                            have := shift_01_0001 (d2' + 1)
                            calc (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d2' + 1)) +> encCounterHalf specR Bs2)
                                = (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ (d2' + 1))) +> encCounterHalf specR Bs2 := by rw [ListBlank.append_assoc]; rfl
                              _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ (d2' + 1)) ++ [0, 1]) +> encCounterHalf specR Bs2 := by rw [this]
                              _ = (([0, 1, 0, 0] : List (Fin 2)) ^ (d2' + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs2) := by rw [ListBlank.append_assoc]; rfl
                          rw [hsh] at hm1
                          have hsw := sweep_C_0100 (d2' + 1) (encCounterHalf specL (pushA0 3 A)) ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs2)
                          have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R1, 0) :: (.R0001, d2' + 1) :: Bs2))) (3 + 4 * (d2' + 1)) =
                              some (evalListCounterCfg (mkState .mCR (pushA0111 (d2' + 1) (pushA0 3 A)) (pushB_01 Bs2))) := by
                            have hc := multiStep_add _ _ _ 3 (4 * (d2' + 1)) hm1 hsw
                            rw [eval_mkState_C, encA_pushA0111, encB_pushB_01]; exact hc
                          have hchuA : ∃ rdA wrA, CounterHalfUpdate specL A (pushA0111 (d2' + 1) (pushA0 3 A)) rdA wrA false ∧
                              rdA ≤ 3 ∧ wrA ≤ 4 * (d2' + 1) + 6 := by
                            cases A with
                            | nil => exact absurd rfl hAne
                            | cons q rs =>
                                rcases q with ⟨tq, dq⟩
                                cases tq with
                                | L0111 => simp [validA_mode] at hA
                                | L0 =>
                                    refine ⟨0, 4 * (d2' + 1) + 3,
                                      Or.inr ⟨[], [(.L0111, d2')], .L0, dq, dq + 3, rs, rfl,
                                        by simp [pushA0, pushA0111], by decide,
                                        (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                                        (by simp only [stackRecordBitLen, bitLen_A0111]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                                        (decide_eq_false (by omega)).symm⟩, by omega, by omega⟩
                                | L1 =>
                                    match dq with
                                    | 0 =>
                                        refine ⟨0, 4 * (d2' + 1) + 3,
                                          Or.inl ⟨[], [(.L0111, d2'), (.L0, 2)], (.L1, 0) :: rs, rfl, rfl, rfl,
                                            by simp [stackRecordBitLen, bitLen_A0111, bitLen_A0], rfl⟩, by omega, by omega⟩
                                    | 1 =>
                                        refine ⟨0, 4 * (d2' + 1) + 3,
                                          Or.inl ⟨[], [(.L0111, d2'), (.L0, 2)], (.L1, 1) :: rs, rfl, rfl, rfl,
                                            by simp [stackRecordBitLen, bitLen_A0111, bitLen_A0], rfl⟩, by omega, by omega⟩
                                    | dqq + 3 =>
                                        refine ⟨0, 4 * (d2' + 1) + 3,
                                          Or.inl ⟨[], [(.L0111, d2'), (.L0, 2)], (.L1, dqq + 3) :: rs, rfl, rfl, rfl,
                                            by simp [stackRecordBitLen, bitLen_A0111, bitLen_A0], rfl⟩, by omega, by omega⟩
                                    | 2 =>
                                        have hc := chu_pref_pushA0111 [(.L1, 2)] [(.L0111, d2'), (.L0, 1)] 1 (by decide) rs
                                        have hpush : pushA0111 (d2' + 1) (pushA0 3 ((.L1, 2) :: rs)) =
                                            [(.L0111, d2'), (.L0, 1)] ++ pushA0111 1 rs := rfl
                                        have hrd_eq : stackRecordBitLen specL [(.L1, 2)] = 3 := by
                                          simp [stackRecordBitLen, bitLen_A1]
                                        have hwr_eq : stackRecordBitLen specL [(.L0111, d2'), (.L0, 1)] + 4 * 1 = 4 * (d2' + 1) + 6 := by
                                          simp [stackRecordBitLen, bitLen_A0111, bitLen_A0]
                                        rw [hrd_eq, hwr_eq] at hc
                                        refine ⟨3, 4 * (d2' + 1) + 6, ?_, by omega, by omega⟩
                                        rw [hpush]; exact hc
                          obtain ⟨rdA, wrA, hcA, hrdA, hwrA⟩ := hchuA
                          have hchuB := chu_pref_pushB1 [(.R1, 0), (.R0001, d2' + 1)] [(.R0, 0)] 1 (by decide) Bs2
                          refine ⟨valid_mkState .mCR _ _ (validA_pushA0111_C d2' (validA_tail_of_mC hA3) (ne_A1_of_mC hA3)) (validB_pushB_01 hBs2v),
                                  3 + 4 * (d2' + 1), ?_, hm⟩
                          exact mk_prog_RR (Or.inl rfl) (Or.inr rfl) (by omega) hcA hchuB
                            (by simp [stackRecordBitLen, bitLen_B1, bitLen_B0001]; omega)
                            (by simp [stackRecordBitLen, bitLen_B0]; omega)
                            (Or.inr (by rw [sbl_pushA0111, sbl_pushA0 3 hAne]; omega)) (by simp)
                  | R0 =>
                      have hBs2v : validB Bs2 = true := validB_tail hBt
                      have hBs2ne : Bs2 ≠ [] := by intro hEq; subst hEq; simp [validB] at hBt
                      have hne0 : ∀ d' r', Bs2 ≠ (.R0, d') :: r' := by intro d' r' hEq; subst hEq; simp [validB] at hBt
                      match d2 with
                      | 0 =>
                          simp only [stepB, stepB_B1_0, Option.some.injEq] at hs; subst hs
                          have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R1, 0) :: (.R0, 0) :: Bs2))) 2 =
                              some (evalListCounterCfg (mkState .mBR (pushA0 2 A) Bs2)) := by
                            rw [eval_mkState_B, eval_mkState_B, encB_cons_B1, encB_cons_B0, encA_pushA0]
                            exact step_B_10 (encCounterHalf specL A) (encCounterHalf specR Bs2)
                          obtain ⟨rdA, wrA, hchuA, hrdA, hwrA⟩ := chu_pushA0 2 (by decide) A
                          refine ⟨valid_mkState .mBR _ _ (validA_pushA0_2 hA) hBs2v, 2, ?_, hm⟩
                          exact mk_prog_RR (Or.inl rfl) (Or.inl rfl) (by decide) hchuA (chu_prefix specR [(.R1, 0), (.R0, 0)] [] Bs2)
                            (by simp [stackRecordBitLen, bitLen_B1, bitLen_B0]; omega) (by simp [stackRecordBitLen]; omega)
                            (Or.inr (by rw [sbl_pushA0 2 hAne]; omega)) (by simp)
                      | 1 =>
                          simp only [stepB, stepB_B1_0, Option.some.injEq] at hs; subst hs
                          have hvR' : validB ((.R0, 0) :: Bs2) = true := by
                            cases Bs2 with
                            | nil => exact absurd rfl hBs2ne
                            | cons q rs => rcases q with ⟨tq, dq⟩; cases tq with | R0 => exact absurd rfl (hne0 dq rs) | R1 => simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hBt ⊢; exact ⟨⟨by decide, by decide⟩, hBt.2⟩ | R0001 => simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hBt ⊢; exact ⟨⟨by decide, trivial⟩, hBt.2⟩
                          have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R1, 0) :: (.R0, 1) :: Bs2))) 2 =
                              some (evalListCounterCfg (mkState .mBR (pushA0 2 A) ((.R0, 0) :: Bs2))) := by
                            rw [eval_mkState_B, eval_mkState_B, encB_cons_B1, encB_cons_B0, encB_cons_B0, encA_pushA0]
                            exact step_B_10 (encCounterHalf specL A) _
                          obtain ⟨rdA, wrA, hchuA, hrdA, hwrA⟩ := chu_pushA0 2 (by decide) A
                          refine ⟨valid_mkState .mBR _ _ (validA_pushA0_2 hA) hvR', 2, ?_, hm⟩
                          exact mk_prog_RR (Or.inl rfl) (Or.inl rfl) (by decide) hchuA (chu_prefix specR [(.R1, 0), (.R0, 1)] [(.R0, 0)] Bs2)
                            (by simp [stackRecordBitLen, bitLen_B1, bitLen_B0]; omega) (by simp [stackRecordBitLen, bitLen_B0]; omega)
                            (Or.inr (by rw [sbl_pushA0 2 hAne]; omega)) (by simp)
                      | 2 =>
                          simp only [stepB, stepB_B1_0, Option.some.injEq] at hs; subst hs
                          have hvR' : validB ((.R0, 0) :: Bs2) = true := by
                            obtain ⟨dq, rs, hEq⟩ := validB_B0_tail_is_B0001 hBt (by omega); subst hEq
                            simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hBt ⊢; exact ⟨⟨by decide, trivial⟩, hBt.2⟩
                          have hm : multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R1, 0) :: (.R0, 2) :: Bs2))) 3 =
                              some (evalListCounterCfg (mkState .mCR (pushA0 3 A) ((.R0, 0) :: Bs2))) := by
                            rw [eval_mkState_B, eval_mkState_C, encB_cons_B1, encB_cons_B0, encB_cons_B0, encA_pushA0]
                            exact step_B_100 (encCounterHalf specL A) _
                          obtain ⟨rdA, wrA, hchuA, hrdA, hwrA⟩ := chu_pushA0 3 (by decide) A
                          refine ⟨valid_mkState .mCR _ _ (validA_pushA0_3 hA) hvR', 3, ?_, hm⟩
                          exact mk_prog_RR (Or.inl rfl) (Or.inr rfl) (by decide) hchuA (chu_prefix specR [(.R1, 0), (.R0, 2)] [(.R0, 0)] Bs2)
                            (by simp [stackRecordBitLen, bitLen_B1, bitLen_B0]; omega) (by simp [stackRecordBitLen, bitLen_B0]; omega)
                            (Or.inr (by rw [sbl_pushA0 3 hAne]; omega)) (by simp)
                      | 3 =>
                          have hpre : multiStep target_tm (evalListCounterCfg (mkState .mBR A ([(.R1, 0), (.R0, 3)] ++ Bs2))) 3 =
                              some (cfgR 2 (encCounterHalf specL (pushA0 3 A)) ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Bs2)) := by
                            rw [eval_mkState_B, List.cons_append, List.singleton_append, encB_cons_B1, encB_cons_B0, encA_pushA0]
                            exact step_B_100 (encCounterHalf specL A) _
                          exact finish_cSweepR01 (Or.inl rfl) (Or.inr (Or.inr (Or.inl ⟨hA, rfl, rfl⟩))) hpre
                            (validA_pushA0_3 hA) hBs2v hne0 hBs2ne (by simp [stackRecordBitLen, bitLen_B1, bitLen_B0]) hs
                      | 4 =>
                          have hpre : multiStep target_tm (evalListCounterCfg (mkState .mBR A ([(.R1, 0), (.R0, 4)] ++ Bs2))) 3 =
                              some (cfgR 2 (encCounterHalf specL (pushA0 3 A)) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Bs2)) := by
                            rw [eval_mkState_B, List.cons_append, List.singleton_append, encB_cons_B1, encB_cons_B0, encA_pushA0]
                            exact step_B_100 (encCounterHalf specL A) _
                          exact finish_cSweepZero_exact (Or.inl rfl) (Or.inr (Or.inr (Or.inl ⟨hA, rfl, rfl⟩))) hpre
                            (validA_pushA0_3 hA) hBs2v hBs2ne (by simp [stackRecordBitLen, bitLen_B1, bitLen_B0]) hs
                      | d2' + 5 =>
                          have hBs01 := validB_B0_tail_is_B0001 hBt (by omega)
                          have hvBt : validB ((.R0, d2') :: Bs2) = true := by
                            obtain ⟨dq, rs, hEq⟩ := hBs01; subst hEq
                            simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hBt ⊢; exact ⟨⟨by decide, trivial⟩, hBt.2⟩
                          have hpre : multiStep target_tm (evalListCounterCfg (mkState .mBR A ([(.R1, 0)] ++ (.R0, d2' + 5) :: Bs2))) 3 =
                              some (cfgR 2 (encCounterHalf specL (pushA0 3 A)) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R0, d2') :: Bs2))) := by
                            rw [eval_mkState_B, List.singleton_append, encB_cons_B1, encB_cons_B0, encB_cons_B0, encA_pushA0,
                                show d2' + 5 + 1 = 5 + (d2' + 1) by omega, append_repeat_add [0] 5 (d2' + 1)]
                            exact step_B_100 (encCounterHalf specL A) _
                          exact finish_cSweepZero_B0drop (Or.inl rfl) (Or.inr (Or.inr (Or.inl ⟨hA, rfl, rfl⟩))) (by omega)
                            (by simp [stackRecordBitLen, bitLen_B1]) hBs01 hpre (validA_pushA0_3 hA) hvBt hs

-- ---- Standalone `step_sound_mC_B0001` (used for both `(.B0001, d)` and `(.B0, 0) :: (.B0001, d2)`!) ----
private theorem step_sound_mC_zero_B0001 (A : List (TokL × ℕ)) (d : ℕ) (Bs : List (TokR × ℕ))
    (hA : validA_mode .mCR A = true) (hB : validB ((.R0001, d) :: Bs) = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : cSweepZero A (pushB1 1 (decB0001 d Bs)) = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState .mCR A ((.R0001, d) :: Bs)) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0001, d) :: Bs))) k_step = some (evalListCounterCfg s') := by
  have hBt : validB Bs = true := validB_tail hB
  cases d with
  | zero =>
      dsimp only [decB0001] at hs
      have hpv : validB (pushB1 1 Bs) = true := validB_pushB1 1 hBt
      have hpne : pushB1 1 Bs ≠ [] := by cases Bs with | nil => simp [pushB1] | cons p rs => rcases p with ⟨t, d⟩; cases t <;> simp [pushB1]
      obtain ⟨hv', hcore⟩ := core_cSweepZero A (pushB1 1 Bs) hA hpv hpne hs
      have hcfg : evalListCounterCfg (mkState .mCR A ((.R0001, 0) :: Bs)) =
          cfgR 2 (encCounterHalf specL A) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR (pushB1 1 Bs)) := by
        rw [eval_mkState_C, encB_cons_B0001, encB_pushB1]; rfl
      rcases hcore with ⟨z, uA, vA, rest, rfl, hz, hAeq, hune, hnoA0, huA, hvA_le, hcons, hm2⟩ |
                        ⟨m, dL, uA, rest, rfl, hm_ge, hdL_ge, hAeq, hune, hnoA0, huA, hcons, hm2⟩
      · rw [← hcfg] at hm2
        have hp0 : pushB0 1 (pushB1 1 Bs) = (.R0, 0) :: pushB1 1 Bs := by
          cases Bs with | nil => rfl | cons q rs => rcases q with ⟨tq, dq⟩; cases tq <;> rfl
        rw [hp0] at hm2 hv' ⊢
        have hchuB := chu_pref_pushB1 [(.R0001, 0)] [(.R0, 1), (.R1, z), (.R0, 0)] 1 (by decide) Bs
        refine ⟨hv', 3 * z + 4, ?_, hm2⟩
        exact mk_prog_RE (Or.inr rfl) (by omega) hm2
          (by rw [hAeq]; exact chu_prefix specL uA vA rest) hchuB
          (by simp [stackRecordBitLen, bitLen_B0001]; omega)
          (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega) (by simp)
      · rw [← hcfg] at hm2
        have hp_c : ∃ wrB, CounterHalfUpdate specR ((.R0001, 0) :: Bs) (cSweepZeroB m dL (pushB1 1 Bs)) 4 wrB false ∧
            wrB = 2 * m + 4 * dL + 6 := by
          have h1 : ∀ k, 1 ≤ k → pushB1 k (pushB1 1 Bs) = pushB1 (k + 1) Bs := by
            intro k hk; cases k with | zero => omega | succ k' =>
              cases Bs with | nil => simp [pushB1] | cons q rs => rcases q with ⟨tq, dq⟩; cases tq with | R1 => simp [pushB1]; omega | R0 => simp [pushB1] | R0001 => simp [pushB1]
          match m with
          | 0 => omega
          | 1 =>
              have hc := chu_pref_pushB1 [(.R0001, 0)] [(.R0, 0), (.R1, 0), (.R0001, dL)] 2 (by decide) Bs
              have hrd_eq : stackRecordBitLen specR [(.R0001, 0)] = 4 := by simp [stackRecordBitLen, bitLen_B0001]
              have hwr_eq : stackRecordBitLen specR [(.R0, 0), (.R1, 0), (.R0001, dL)] + 2 = 2 * 1 + 4 * dL + 6 := by
                simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega
              rw [hrd_eq, hwr_eq] at hc
              refine ⟨2 * 1 + 4 * dL + 6, ?_, rfl⟩
              dsimp only [cSweepZeroB]; rw [h1 1 (by decide)]
              exact hc
          | m' + 2 =>
              obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hdL_ge
              let pfx := [(.R0, 0), (.R1, 0), (.R0001, d'), (.R0, 1)] ++ rep10B_list m' ++ [(.R1, 0), (.R0, 1)]
              have hc := chu_pref_pushB1 [(.R0001, 0)] pfx 3 (by decide) Bs
              have heq : cSweepZeroB (m' + 2) (d' + 1) (pushB1 1 Bs) = pfx ++ pushB1 3 Bs := by
                dsimp only [cSweepZeroB, pfx]; rw [show d' + 1 - 1 = d' by omega, rep10B_eq_append, h1 2 (by decide)]; simp [List.append_assoc]
              have hsbl : stackRecordBitLen specR pfx + 3 = 2 * (m' + 2) + 4 * (d' + 1) + 6 := by
                dsimp only [pfx]; rw [sbl_append, sbl_append, sbl_rep10B_list]; simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega
              rw [← heq, hsbl] at hc
              exact ⟨_, by simpa [stackRecordBitLen, bitLen_B0001] using hc, rfl⟩
        obtain ⟨wrB, hchuB, hwrB⟩ := hp_c
        refine ⟨hv', 14 * m + 12 * dL + 15, ?_, hm2⟩
        exact mk_prog_RE (Or.inr rfl) (by omega) hm2
          (by rw [hAeq]; exact chu_prefix specL uA [] rest) hchuB
          (by omega) (by simp [stackRecordBitLen]; omega) (by simp)
  | succ d' =>
      dsimp only [decB0001] at hs
      have hrem_v : validB ((.R0001, d') :: Bs) = true := by cases Bs with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validB] using hB
      have hpv : validB ((.R1, 0) :: (.R0001, d') :: Bs) = true := validB_pushB1 1 hrem_v
      obtain ⟨hv', hcore⟩ := core_cSweepZero A ((.R1, 0) :: (.R0001, d') :: Bs) hA hpv (by simp) hs
      have hcfg : evalListCounterCfg (mkState .mCR A ((.R0001, d' + 1) :: Bs)) =
          cfgR 2 (encCounterHalf specL A) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R1, 0) :: (.R0001, d') :: Bs)) := by
        rw [eval_mkState_C, encB_cons_B0001, encB_cons_B1, encB_cons_B0001, list_repeat_succ [0, 0, 0, 1] (d' + 1), ListBlank.append_assoc]; rfl
      rcases hcore with ⟨z, uA, vA, rest, rfl, hz, hAeq, hune, hnoA0, huA, hvA_le, hcons, hm2⟩ |
                        ⟨m, dL, uA, rest, rfl, hm_ge, hdL_ge, hAeq, hune, hnoA0, huA, hcons, hm2⟩
      · rw [← hcfg] at hm2
        obtain ⟨peelB, hchuB⟩ := chu_B0001_drop [] [(.R0, 1), (.R1, z), (.R0, 0), (.R1, 0)] d' Bs
        refine ⟨hv', 3 * z + 4, ?_, hm2⟩
        exact mk_prog_RE (Or.inr rfl) (by omega) hm2
          (by rw [hAeq]; exact chu_prefix specL uA vA rest)
          (by simpa [pushB0, pushB0_raw, List.nil_append] using hchuB)
          (by simp [stackRecordBitLen]; omega)
          (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega)
          (fun _ => Or.inl (by simp [pushB0, pushB0_raw, stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega))
      · rw [← hcfg] at hm2
        obtain ⟨vB, hvB_eq, hvB_sbl⟩ := cSweepZeroB_cons_B1_0 m dL hm_ge hdL_ge ((.R0001, d') :: Bs)
        obtain ⟨peelB, hchuB⟩ := chu_B0001_drop [] vB d' Bs
        rw [← hvB_eq] at hchuB
        refine ⟨hv', 14 * m + 12 * dL + 15, ?_, hm2⟩
        exact mk_prog_RE (Or.inr rfl) (by omega) hm2
          (by rw [hAeq]; exact chu_prefix specL uA [] rest)
          (by simpa [List.nil_append] using hchuB)
          (by simp [stackRecordBitLen]; omega)
          (by simp [stackRecordBitLen, hvB_sbl]; omega)
          (fun _ => Or.inl (by rw [sbl_cSweepZeroB m dL hm_ge hdL_ge]; simp [stackRecordBitLen, bitLen_B1, bitLen_B0001]; omega))

private theorem step_sound_mC_zero_B0_B0001 (A : List (TokL × ℕ)) (d2 : ℕ) (Bs2 : List (TokR × ℕ))
    (hA : validA_mode .mCR A = true) (hB : validB ((.R0, 0) :: (.R0001, d2) :: Bs2) = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : cSweepZero A (pushB_01 (match d2 with | 0 => Bs2 | d2' + 1 => (.R0001, d2') :: Bs2)) = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState .mCR A ((.R0, 0) :: (.R0001, d2) :: Bs2)) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R0001, d2) :: Bs2))) k_step = some (evalListCounterCfg s') := by
  have hBt : validB ((.R0001, d2) :: Bs2) = true := validB_tail hB
  have hBs2v : validB Bs2 = true := validB_tail hBt
  cases d2 with
  | zero =>
      dsimp only at hs
      have hpv : validB (pushB_01 Bs2) = true := validB_pushB_01 hBs2v
      obtain ⟨hv', hcore⟩ := core_cSweepZero A (pushB_01 Bs2) hA hpv (by simp [pushB_01]) hs
      have hcfg : evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R0001, 0) :: Bs2)) =
          cfgR 2 (encCounterHalf specL A) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR (pushB_01 Bs2)) := by
        rw [eval_mkState_C, encB_cons_B0, encB_cons_B0001, encB_pushB_01]; rfl
      rcases hcore with ⟨z, uA, vA, rest, rfl, hz, hAeq, hune, hnoA0, huA, hvA_le, hcons, hm2⟩ |
                        ⟨m, dL, uA, rest, rfl, hm_ge, hdL_ge, hAeq, hune, hnoA0, huA, hcons, hm2⟩
      · rw [← hcfg] at hm2
        have hp0 : pushB0 1 (pushB_01 Bs2) = (.R0, 1) :: pushB1 1 Bs2 := by
          cases Bs2 with | nil => rfl | cons q rs => rcases q with ⟨tq, dq⟩; cases tq <;> rfl
        rw [hp0] at hm2 hv' ⊢
        have hchuB := chu_pref_pushB1 [(.R0, 0), (.R0001, 0)] [(.R0, 1), (.R1, z), (.R0, 1)] 1 (by decide) Bs2
        refine ⟨hv', 3 * z + 4, ?_, hm2⟩
        exact mk_prog_RE (Or.inr rfl) (by omega) hm2
          (by rw [hAeq]; exact chu_prefix specL uA vA rest) hchuB
          (by simp [stackRecordBitLen, bitLen_B0, bitLen_B0001]; omega)
          (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega) (by simp)
      · rw [← hcfg] at hm2
        obtain ⟨vB, hvB_eq, hvB_sbl⟩ := cSweepZeroB_cons_B0 m dL hm_ge hdL_ge 0 (pushB1 1 Bs2)
        have hchuB := chu_pref_pushB1 [(.R0, 0), (.R0001, 0)] (vB ++ [(.R0, 0)]) 1 (by decide) Bs2
        have heqB : cSweepZeroB m dL (pushB_01 Bs2) = (vB ++ [(.R0, 0)]) ++ pushB1 1 Bs2 := by
          dsimp only [pushB_01]; rw [hvB_eq]; simp [List.append_assoc]
        refine ⟨hv', 14 * m + 12 * dL + 15, ?_, hm2⟩
        exact mk_prog_RE (Or.inr rfl) (by omega) hm2
          (by rw [hAeq]; exact chu_prefix specL uA [] rest)
          (by rw [heqB]; exact hchuB)
          (by simp [stackRecordBitLen, bitLen_B0, bitLen_B0001]; omega)
          (by rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0, hvB_sbl]; omega) (by simp)
  | succ d2' =>
      dsimp only at hs
      have hrem_v : validB ((.R0001, d2') :: Bs2) = true := by cases Bs2 with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validB] using hBt
      have hpv : validB (pushB_01 ((.R0001, d2') :: Bs2)) = true := validB_pushB_01 hrem_v
      obtain ⟨hv', hcore⟩ := core_cSweepZero A (pushB_01 ((.R0001, d2') :: Bs2)) hA hpv (by simp [pushB_01]) hs
      have hcfg : evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R0001, d2' + 1) :: Bs2)) =
          cfgR 2 (encCounterHalf specL A) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR (pushB_01 ((.R0001, d2') :: Bs2))) := by
        rw [eval_mkState_C, encB_cons_B0, encB_cons_B0001, encB_pushB_01, encB_cons_B0001, list_repeat_succ [0, 0, 0, 1] (d2' + 1), ListBlank.append_assoc]; rfl
      rcases hcore with ⟨z, uA, vA, rest, rfl, hz, hAeq, hune, hnoA0, huA, hvA_le, hcons, hm2⟩ |
                        ⟨m, dL, uA, rest, rfl, hm_ge, hdL_ge, hAeq, hune, hnoA0, huA, hcons, hm2⟩
      · rw [← hcfg] at hm2
        obtain ⟨peelB, hchuB⟩ := chu_B0001_drop [(.R0, 0)] [(.R0, 1), (.R1, z), (.R0, 1), (.R1, 0)] d2' Bs2
        refine ⟨hv', 3 * z + 4, ?_, hm2⟩
        exact mk_prog_RE (Or.inr rfl) (by omega) hm2
          (by rw [hAeq]; exact chu_prefix specL uA vA rest)
          (by simpa [pushB_01, pushB1, pushB0, pushB0_raw] using hchuB)
          (by simp [stackRecordBitLen, bitLen_B0]; omega)
          (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega)
          (fun _ => Or.inl (by simp [pushB_01, pushB1, pushB0, pushB0_raw, stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega))
      · rw [← hcfg] at hm2
        obtain ⟨vB, hvB_eq, hvB_sbl⟩ := cSweepZeroB_cons_B0 m dL hm_ge hdL_ge 0 ((.R1, 0) :: (.R0001, d2') :: Bs2)
        obtain ⟨peelB, hchuB⟩ := chu_B0001_drop [(.R0, 0)] (vB ++ [(.R0, 0), (.R1, 0)]) d2' Bs2
        have heqB : cSweepZeroB m dL (pushB_01 ((.R0001, d2') :: Bs2)) = (vB ++ [(.R0, 0), (.R1, 0)]) ++ (.R0001, d2') :: Bs2 := by
          dsimp only [pushB_01, pushB1]; rw [hvB_eq]; simp [List.append_assoc]
        refine ⟨hv', 14 * m + 12 * dL + 15, ?_, hm2⟩
        exact mk_prog_RE (Or.inr rfl) (by omega) hm2
          (by rw [hAeq]; exact chu_prefix specL uA [] rest)
          (by rw [heqB]; exact hchuB)
          (by simp [stackRecordBitLen, bitLen_B0]; omega)
          (by rw [sbl_append]; simp [stackRecordBitLen, bitLen_B0, bitLen_B1, hvB_sbl]; omega)
          (fun _ => Or.inl (by rw [sbl_cSweepZeroB m dL hm_ge hdL_ge]; simp [pushB_01, pushB1, stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega))

-- ---- Standalone `step_sound_mC` ----
theorem step_sound_mC (A : List (TokL × ℕ)) (B : List (TokR × ℕ))
    (hA : validA_mode .mCR A = true) (hB : validB B = true)
    {s' : GLCState ListCounterMode TokL TokR} (hs : stepC A B = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState .mCR A B) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState .mCR A B)) k_step = some (evalListCounterCfg s') := by
  have hAt : validA_tail A = true := validA_tail_of_mC hA
  have hAne1 : ∀ d r, A ≠ (.L1, d) :: r := ne_A1_of_mC hA
  cases B with
  | nil => exact step_sound_cSweepNil A hA hs
  | cons p Bs =>
      rcases p with ⟨t, d⟩
      cases t with
      | R1 =>
          have hBt : validB Bs = true := validB_tail hB
          cases d with
          | zero =>
              simp only [stepC, Option.some.injEq] at hs; subst hs
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R1, 0) :: Bs))) 1 =
                  some (evalListCounterCfg (mkState .mEL A (pushB0 1 Bs))) := by
                rw [eval_mkState_C, eval_mkState_E, encB_cons_B1, encB_pushB0]
                exact step_C_1 (encCounterHalf specL A) (encCounterHalf specR Bs)
              obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, hpeelB⟩ := chu_pushB0_peel [(.R1, 0)] [] 1 (by decide) Bs hBt
              refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hAt (fun d' r' hEq => absurd hEq (hAne1 d' r'))) (validB_pushB0 1 hBt), 1, ?_, hm⟩
              exact mk_prog_RE (Or.inr rfl) (by decide) hm (chu_refl specL A) hchuB
                (by simp [stackRecordBitLen, bitLen_B1] at hrdB; omega)
                (by simp [stackRecordBitLen] at hwrB; omega)
                (fun hp => by
                  obtain ⟨hBne, _⟩ := hpeelB hp
                  right; rw [sbl_pushB0 1 hBt hBne]; simp [stackRecordBitLen, bitLen_B1]; omega)
          | succ d' =>
              simp only [stepC, Option.some.injEq] at hs; subst hs
              have hrem_v : validB ((.R1, d') :: Bs) = true := by cases Bs with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validB] using hB
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R1, d' + 1) :: Bs))) 1 =
                  some (evalListCounterCfg (mkState .mEL A (pushB0 1 ((.R1, d') :: Bs)))) := by
                rw [eval_mkState_C, eval_mkState_E, encB_cons_B1, encB_pushB0, encB_cons_B1,
                    show d' + 1 + 1 = 1 + (d' + 1) by omega, append_repeat_add [1] 1 (d' + 1)]
                exact step_C_1 (encCounterHalf specL A) _
              have hp0 : pushB0 1 ((.R1, d') :: Bs) = (.R0, 0) :: (.R1, d') :: Bs := rfl
              rw [hp0] at hm ⊢
              refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hAt (fun d'' r'' hEq => absurd hEq (hAne1 d'' r''))) (validB_pushB0 1 hrem_v), 1, ?_, hm⟩
              have hchuB : CounterHalfUpdate specR ((.R1, d' + 1) :: Bs) ((.R0, 0) :: (.R1, d') :: Bs)
                  1 1 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                refine Or.inr ⟨[], [(.R0, 0)], .R1, d' + 1, d', Bs, rfl, rfl, by decide,
                  (by simp only [stackRecordBitLen]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                  (by simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
              exact mk_prog_RE (Or.inr rfl) (by decide) hm (chu_refl specL A) hchuB
                (by decide) (by decide)
                (fun _ => Or.inr (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega))
      | R0001 => cases d <;> exact step_sound_mC_zero_B0001 A _ Bs hA hB hs
      | R0 =>
          have hBt : validB Bs = true := validB_tail hB
          have hBsne : Bs ≠ [] := by intro hEq; subst hEq; simp [validB] at hB
          have hne0 : ∀ d' r', Bs ≠ (.R0, d') :: r' := by intro d' r' hEq; subst hEq; simp [validB] at hB
          match d with
          | 1 =>
              have hpre : multiStep target_tm (evalListCounterCfg (mkState .mCR A ([(.R0, 1)] ++ Bs))) 0 =
                  some (cfgR 2 (encCounterHalf specL A) ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Bs)) := by
                rw [eval_mkState_C, List.singleton_append, encB_cons_B0]; rfl
              exact finish_cSweepR01 (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) hpre hA hBt hne0 hBsne
                (by simp [stackRecordBitLen, bitLen_B0]) hs
          | 2 =>
              have hpre : multiStep target_tm (evalListCounterCfg (mkState .mCR A ([(.R0, 2)] ++ Bs))) 0 =
                  some (cfgR 2 (encCounterHalf specL A) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Bs)) := by
                rw [eval_mkState_C, List.singleton_append, encB_cons_B0]; rfl
              exact finish_cSweepZero_exact (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) hpre hA hBt hBsne
                (by simp [stackRecordBitLen, bitLen_B0]) hs
          | d' + 3 =>
              have hBs01 := validB_B0_tail_is_B0001 hB (by omega)
              have hvBt : validB ((.R0, d') :: Bs) = true := by
                obtain ⟨d2, r2, hEq⟩ := hBs01; subst hEq
                simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hB ⊢; exact ⟨⟨by decide, trivial⟩, hB.2⟩
              have hpre : multiStep target_tm (evalListCounterCfg (mkState .mCR A ([] ++ (.R0, d' + 3) :: Bs))) 0 =
                  some (cfgR 2 (encCounterHalf specL A) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R0, d') :: Bs))) := by
                rw [eval_mkState_C, List.nil_append, encB_cons_B0, encB_cons_B0,
                    show d' + 3 + 1 = 3 + (d' + 1) by omega, append_repeat_add [0] 3 (d' + 1)]; rfl
              exact finish_cSweepZero_B0drop (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) (by omega)
                (by simp [stackRecordBitLen]) hBs01 hpre hA hvBt hs
          | 0 =>
              cases Bs with
              | nil => exact absurd rfl hBsne
              | cons p2 Bs2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | R0 => exact absurd rfl (hne0 d2 Bs2)
                  | R0001 => cases d2 <;> exact step_sound_mC_zero_B0_B0001 A _ Bs2 hA hB hs
                  | R1 =>
                      have hBs2v : validB Bs2 = true := validB_tail hBt
                      match d2 with
                      | 1 =>
                          simp only [stepC, stepC_B0_0, Option.some.injEq] at hs; subst hs
                          have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R1, 1) :: Bs2))) 4 =
                              some (evalListCounterCfg (mkState .mEL (pushA1 1 A) (pushB0 2 Bs2))) := by
                            rw [eval_mkState_C, eval_mkState_E, encB_cons_B0, encB_cons_B1, encA_pushA1, encB_pushB0]
                            exact step_C_011 (encCounterHalf specL A) (encCounterHalf specR Bs2)
                          obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, hpeelB⟩ := chu_pushB0_peel [(.R0, 0), (.R1, 1)] [] 2 (by decide) Bs2 hBs2v
                          have hchuA := chu_pref_pushA1 [] [] 1 (by decide) A
                          refine ⟨valid_mkState .mEL _ _ (validA_pushA1_1 hAt hAne1).2 (validB_pushB0 2 hBs2v), 4, ?_, hm⟩
                          exact mk_prog_RE (Or.inr rfl) (by decide) hm hchuA hchuB
                            (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1] at hrdB ⊢; omega)
                            (by simp [stackRecordBitLen] at hwrB ⊢; omega)
                            (fun hp => by
                              obtain ⟨hBne, _⟩ := hpeelB hp
                              right; rw [sbl_pushA1, sbl_pushB0 2 hBs2v hBne]
                              simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega)
                      | d2' + 2 =>
                          simp only [stepC, stepC_B0_0, Option.some.injEq] at hs; subst hs
                          have hrem_v : validB ((.R1, d2') :: Bs2) = true := by cases Bs2 with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validB] using hBt
                          have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R1, d2' + 2) :: Bs2))) 4 =
                              some (evalListCounterCfg (mkState .mEL (pushA1 1 A) (pushB0 2 ((.R1, d2') :: Bs2)))) := by
                            rw [eval_mkState_C, eval_mkState_E, encB_cons_B0, encB_cons_B1, encA_pushA1, encB_pushB0, encB_cons_B1,
                                show d2' + 2 + 1 = 2 + (d2' + 1) by omega, append_repeat_add [1] 2 (d2' + 1)]
                            exact step_C_011 (encCounterHalf specL A) _
                          have hp0 : pushB0 2 ((.R1, d2') :: Bs2) = (.R0, 1) :: (.R1, d2') :: Bs2 := rfl
                          rw [hp0] at hm ⊢
                          have hchuA := chu_pref_pushA1 [] [] 1 (by decide) A
                          have hchuB : CounterHalfUpdate specR ((.R0, 0) :: (.R1, d2' + 2) :: Bs2)
                              ((.R0, 1) :: (.R1, d2') :: Bs2) 3 2 (decide (d2' < d2' + 2 ∧ 2 ≤ d2' + 2)) := by
                            refine Or.inr ⟨[(.R0, 0)], [(.R0, 1)], .R1, d2' + 2, d2', Bs2, rfl, rfl, by decide,
                              (by simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                              (by simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
                          refine ⟨valid_mkState .mEL _ _ (validA_pushA1_1 hAt hAne1).2 (validB_pushB0 2 hrem_v), 4, ?_, hm⟩
                          exact mk_prog_RE (Or.inr rfl) (by decide) hm hchuA hchuB
                            (by simp [stackRecordBitLen]) (by simp [stackRecordBitLen])
                            (fun _ => Or.inr (by rw [sbl_pushA1]; simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega))
                      | 0 =>
                          cases Bs2 with
                          | nil =>
                              simp only [stepC, stepC_B0_0, stepC_B0_0_B1_0, Option.some.injEq] at hs; subst hs
                              have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A [(.R0, 0), (.R1, 0)])) 4 =
                                  some (evalListCounterCfg (mkState .mCR (pushA0111 1 A) [])) := by
                                rw [eval_mkState_C, eval_mkState_C, encB_cons_B0, encB_cons_B1, encB_nil, encA_pushA0111]
                                conv_lhs => rw [show (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> default by rw [cons_zero_default, cons_zero_default]]
                                exact step_C_0100 (encCounterHalf specL A) default
                              refine ⟨valid_mkState .mCR _ _ (validA_pushA0111_C 0 hAt hAne1) rfl, 4, ?_, hm⟩
                              exact mk_prog_RR (Or.inr rfl) (Or.inr rfl) (by decide)
                                (chu_pref_pushA0111 [] [] 1 (by decide) A)
                                (chu_prefix specR [(.R0, 0), (.R1, 0)] [] [])
                                (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]) (by simp [stackRecordBitLen])
                                (Or.inr (by rw [sbl_pushA0111]; omega)) (by simp)
                          | cons p3 Bs3 =>
                              rcases p3 with ⟨t3, d3⟩
                              have hBs3v : validB Bs3 = true := validB_tail hBs2v
                              cases t3 with
                              | R1 => simp [validB] at hBt
                              | R0001 =>
                                  simp only [stepC, stepC_B0_0, stepC_B0_0_B1_0, Option.some.injEq] at hs; subst hs
                                  have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R1, 0) :: (.R0001, d3) :: Bs3))) (4 * (d3 + 1)) =
                                      some (evalListCounterCfg (mkState .mCR (pushA0111 (d3 + 1) A) (pushB_01 Bs3))) := by
                                    rw [eval_mkState_C, eval_mkState_C, encB_cons_B0, encB_cons_B1, encB_cons_B0001, encA_pushA0111, encB_pushB_01]
                                    have hsh : (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d3 + 1)) +> encCounterHalf specR Bs3) =
                                        (([0, 1, 0, 0] : List (Fin 2)) ^ (d3 + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs3) := by
                                      have := shift_01_0001 (d3 + 1)
                                      calc (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ (d3 + 1)) +> encCounterHalf specR Bs3)
                                          = (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ (d3 + 1))) +> encCounterHalf specR Bs3 := by rw [ListBlank.append_assoc]; rfl
                                        _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ (d3 + 1)) ++ [0, 1]) +> encCounterHalf specR Bs3 := by rw [this]
                                        _ = (([0, 1, 0, 0] : List (Fin 2)) ^ (d3 + 1)) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs3) := by rw [ListBlank.append_assoc]; rfl
                                    rw [show ([0] : List (Fin 2)) ^ (0 + 1) = [0] from rfl, show ([1] : List (Fin 2)) ^ (0 + 1) = [1] from rfl, append_cons_lb, append_nil_lb, append_cons_lb, append_nil_lb, hsh]
                                    exact sweep_C_0100 (d3 + 1) (encCounterHalf specL A) _
                                  refine ⟨valid_mkState .mCR _ _ (validA_pushA0111_C d3 hAt hAne1) (validB_pushB_01 hBs3v), 4 * (d3 + 1), ?_, hm⟩
                                  exact mk_prog_RR (Or.inr rfl) (Or.inr rfl) (by omega)
                                    (chu_pref_pushA0111 [] [] (d3 + 1) (by omega) A)
                                    (chu_pref_pushB1 [(.R0, 0), (.R1, 0), (.R0001, d3)] [(.R0, 0)] 1 (by decide) Bs3)
                                    (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega)
                                    (by simp [stackRecordBitLen, bitLen_B0])
                                    (Or.inr (by rw [sbl_pushA0111]; omega)) (by simp)
                              | R0 =>
                                  have hBs3ne : Bs3 ≠ [] := by intro hEq; subst hEq; simp [validB] at hBs2v
                                  have hne0_3 : ∀ d' r', Bs3 ≠ (.R0, d') :: r' := by intro d' r' hEq; subst hEq; simp [validB] at hBs2v
                                  match d3 with
                                  | 0 =>
                                      simp only [stepC, stepC_B0_0, stepC_B0_0_B1_0, Option.some.injEq] at hs; subst hs
                                      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R1, 0) :: (.R0, 0) :: Bs3))) 3 =
                                          some (evalListCounterCfg (mkState .mBR (pushA1 3 A) Bs3)) := by
                                        rw [eval_mkState_C, eval_mkState_B, encB_cons_B0, encB_cons_B1, encB_cons_B0, encA_pushA1]
                                        exact step_C_010 (encCounterHalf specL A) (encCounterHalf specR Bs3)
                                      refine ⟨valid_mkState .mBR _ _ (validA_pushA1_3 hAt hAne1) hBs3v, 3, ?_, hm⟩
                                      exact mk_prog_RR (Or.inr rfl) (Or.inl rfl) (by decide)
                                        (chu_pref_pushA1 [] [] 3 (by decide) A)
                                        (chu_prefix specR [(.R0, 0), (.R1, 0), (.R0, 0)] [] Bs3)
                                        (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1])
                                        (by simp [stackRecordBitLen])
                                        (Or.inr (by rw [sbl_pushA1]; omega)) (by simp)
                                  | 1 =>
                                      simp only [stepC, stepC_B0_0, stepC_B0_0_B1_0, Option.some.injEq] at hs; subst hs
                                      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: Bs3))) 4 =
                                          some (evalListCounterCfg (mkState .mCR (pushA0111 1 A) Bs3)) := by
                                        rw [eval_mkState_C, eval_mkState_C, encB_cons_B0, encB_cons_B1, encB_cons_B0, encA_pushA0111]
                                        exact step_C_0100 (encCounterHalf specL A) (encCounterHalf specR Bs3)
                                      refine ⟨valid_mkState .mCR _ _ (validA_pushA0111_C 0 hAt hAne1) hBs3v, 4, ?_, hm⟩
                                      exact mk_prog_RR (Or.inr rfl) (Or.inr rfl) (by decide)
                                        (chu_pref_pushA0111 [] [] 1 (by decide) A)
                                        (chu_prefix specR [(.R0, 0), (.R1, 0), (.R0, 1)] [] Bs3)
                                        (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1])
                                        (by simp [stackRecordBitLen])
                                        (Or.inr (by rw [sbl_pushA0111]; omega)) (by simp)
                                  | 2 =>
                                      simp only [stepC, stepC_B0_0, stepC_B0_0_B1_0, Option.some.injEq] at hs; subst hs
                                      have hvR' : validB ((.R0, 0) :: Bs3) = true := by
                                        obtain ⟨dq, rs, hEq⟩ := validB_B0_tail_is_B0001 hBs2v (by omega); subst hEq
                                        simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hBs2v ⊢; exact ⟨⟨by decide, trivial⟩, hBs2v.2⟩
                                      have hm : multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R1, 0) :: (.R0, 2) :: Bs3))) 4 =
                                          some (evalListCounterCfg (mkState .mCR (pushA0111 1 A) ((.R0, 0) :: Bs3))) := by
                                        rw [eval_mkState_C, eval_mkState_C, encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_cons_B0, encA_pushA0111]
                                        exact step_C_0100 (encCounterHalf specL A) _
                                      refine ⟨valid_mkState .mCR _ _ (validA_pushA0111_C 0 hAt hAne1) hvR', 4, ?_, hm⟩
                                      exact mk_prog_RR (Or.inr rfl) (Or.inr rfl) (by decide)
                                        (chu_pref_pushA0111 [] [] 1 (by decide) A)
                                        (chu_prefix specR [(.R0, 0), (.R1, 0), (.R0, 2)] [(.R0, 0)] Bs3)
                                        (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1])
                                        (by simp [stackRecordBitLen, bitLen_B0])
                                        (Or.inr (by rw [sbl_pushA0111]; omega)) (by simp)
                                  | 3 =>
                                      have hpre : multiStep target_tm (evalListCounterCfg (mkState .mCR A ([(.R0, 0), (.R1, 0), (.R0, 3)] ++ Bs3))) 4 =
                                          some (cfgR 2 (encCounterHalf specL (pushA0111 1 A)) ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Bs3)) := by
                                        rw [eval_mkState_C, List.cons_append, List.cons_append, List.singleton_append,
                                            encB_cons_B0, encB_cons_B1, encB_cons_B0, encA_pushA0111]
                                        exact step_C_0100 (encCounterHalf specL A) _
                                      exact finish_cSweepR01 (Or.inr rfl) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hpre
                                        (validA_pushA0111_C 0 hAt hAne1) hBs3v hne0_3 hBs3ne
                                        (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]) hs
                                  | 4 =>
                                      have hpre : multiStep target_tm (evalListCounterCfg (mkState .mCR A ([(.R0, 0), (.R1, 0), (.R0, 4)] ++ Bs3))) 4 =
                                          some (cfgR 2 (encCounterHalf specL (pushA0111 1 A)) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Bs3)) := by
                                        rw [eval_mkState_C, List.cons_append, List.cons_append, List.singleton_append,
                                            encB_cons_B0, encB_cons_B1, encB_cons_B0, encA_pushA0111]
                                        exact step_C_0100 (encCounterHalf specL A) _
                                      exact finish_cSweepZero_exact (Or.inr rfl) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hpre
                                        (validA_pushA0111_C 0 hAt hAne1) hBs3v hBs3ne
                                        (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]) hs
                                  | d3' + 5 =>
                                      have hBs01 := validB_B0_tail_is_B0001 hBs2v (by omega)
                                      have hvBt : validB ((.R0, d3') :: Bs3) = true := by
                                        obtain ⟨dq, rs, hEq⟩ := hBs01; subst hEq
                                        simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hBs2v ⊢; exact ⟨⟨by decide, trivial⟩, hBs2v.2⟩
                                      have hpre : multiStep target_tm (evalListCounterCfg (mkState .mCR A ([(.R0, 0), (.R1, 0)] ++ (.R0, d3' + 5) :: Bs3))) 4 =
                                          some (cfgR 2 (encCounterHalf specL (pushA0111 1 A)) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R0, d3') :: Bs3))) := by
                                        rw [eval_mkState_C, List.cons_append, List.singleton_append, encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_cons_B0, encA_pushA0111,
                                            show d3' + 5 + 1 = 5 + (d3' + 1) by omega, append_repeat_add [0] 5 (d3' + 1)]
                                        exact step_C_0100 (encCounterHalf specL A) _
                                      exact finish_cSweepZero_B0drop (Or.inr rfl) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (by omega)
                                        (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]) hBs01 hpre
                                        (validA_pushA0111_C 0 hAt hAne1) hvBt hs

/-! ### 9b. `step_sound_el00`, `step_sound_mE`, `guarded_list_counter_step_sound`, & `halt_sound` -/

private theorem validB_el00_30_out {B_tail : List (TokR × ℕ)} (hv : validB B_tail = true) :
    validB ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushB1 2 B_tail) = true := by
  have hp := validB_pushB1 2 hv
  cases B_tail with
  | nil => simp [pushB1, validB]
  | cons p rs =>
      rcases p with ⟨tb, db⟩
      cases tb <;> simp only [pushB1, validB, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;>
        exact ⟨⟨by decide, by decide⟩, ⟨⟨by decide, trivial⟩, ⟨⟨by decide, by decide⟩, hp⟩⟩⟩

private theorem validB_el00_30_split (d0 : ℕ) (hd0 : d0 ≤ 1) {B_rest : List (TokR × ℕ)} (hv : validB B_rest = true) :
    validB ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, d0) :: pushB1 1 B_rest) = true := by
  have hp := validB_pushB1 1 hv
  have h1 : validB ((.R0, d0) :: pushB1 1 B_rest) = true := by
    cases B_rest with
    | nil => simp only [pushB1, validB, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨by decide, hd0⟩, trivial⟩
    | cons p rs =>
        rcases p with ⟨tb, db⟩
        cases tb <;> simp only [pushB1, validB, Bool.and_eq_true, decide_eq_true_eq] at hp ⊢ <;>
          exact ⟨⟨by decide, hd0⟩, hp⟩
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by decide, by decide⟩, ⟨⟨by decide, trivial⟩, ⟨⟨by decide, by decide⟩, ⟨⟨by decide, trivial⟩, h1⟩⟩⟩⟩

-- Shared helper for `el00`!
-- `A_full` is `[]` (case 1), `(.A0, 1) :: A_rem` (case 2), or `(.A0, d' + 2) :: As` where `A_rem = (.A0, d') :: As` (case 3)!
private theorem step_sound_el00
    (A_full A_rem : List (TokL × ℕ)) (B : List (TokR × ℕ))
    (hA_enc : encCounterHalf specL A_full = (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL A_rem)
    (hA_rem_t : validA_tail A_rem = true) (hA_rem_ne1 : ∀ d r, A_rem ≠ (.L1, d) :: r)
    (hA_split :
      (A_full = [] ∧ A_rem = []) ∨
      (A_full = (.L0, 1) :: A_rem) ∨
      (∃ d' As, A_full = (.L0, d' + 2) :: As ∧ A_rem = (.L0, d') :: As))
    (hB : validB B = true) (hB_ne_1 : B ≠ [(.R1, 0)])
    {s' : GLCState ListCounterMode TokL TokR} (hs : el00 A_rem B = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState .mEL A_full B) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState .mEL A_full B)) k_step = some (evalListCounterCfg s') := by
  have hpushA1_chu : ∀ n, (n = 1 ∨ n = 3) → ∃ rdA wrA peelA,
      CounterHalfUpdate specL A_full (pushA1 n A_rem) rdA wrA peelA ∧
      rdA ≤ 2 ∧ wrA ≤ n ∧
      (A_full = [] → stackRecordBitLen specL (pushA1 n A_rem) = n ∧ peelA = false) ∧
      (A_full ≠ [] → stackRecordBitLen specL (pushA1 n A_rem) + 2 = stackRecordBitLen specL A_full + n) := by
    intro n hn
    have hpA : pushA1 n A_rem = (.L1, n - 1) :: A_rem := by
      cases A_rem with
      | nil => rcases hn with rfl | rfl <;> rfl
      | cons p rs =>
          rcases p with ⟨ta, da⟩
          cases ta with
          | L1 => exact absurd rfl (hA_rem_ne1 da rs)
          | L0 | L0111 => rcases hn with rfl | rfl <;> rfl
    rcases hA_split with ⟨rfl, rfl⟩ | rfl | ⟨d', As, rfl, rfl⟩
    · refine ⟨0, n, false, Or.inl ⟨[], [(.L1, n - 1)], [], rfl, by rw [hpA]; rfl, rfl,
        by simp [stackRecordBitLen, bitLen_A1]; rcases hn with rfl | rfl <;> omega, rfl⟩,
        by omega, by omega,
        fun _ => ⟨by rw [hpA]; simp [stackRecordBitLen, bitLen_A1]; rcases hn with rfl | rfl <;> omega, rfl⟩,
        fun hne => absurd rfl hne⟩
    · refine ⟨2, n, false, Or.inl ⟨[(.L0, 1)], [(.L1, n - 1)], A_rem, rfl, by rw [hpA]; rfl,
        by simp [stackRecordBitLen, bitLen_A0],
        by simp [stackRecordBitLen, bitLen_A1]; rcases hn with rfl | rfl <;> omega, rfl⟩,
        by omega, by omega,
        (fun h => by cases h),
        fun _ => by rw [hpA]; simp [stackRecordBitLen, bitLen_A0, bitLen_A1]; rcases hn with rfl | rfl <;> omega⟩
    · refine ⟨2, n, decide (d' < d' + 2 ∧ 2 ≤ d' + 2),
        Or.inr ⟨[], [(.L1, n - 1)], .L0, d' + 2, d', As, rfl, by rw [hpA]; rfl, by decide,
          (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
          (by simp only [stackRecordBitLen, bitLen_A1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; rcases hn with rfl | rfl <;> omega), rfl⟩,
        by omega, by omega,
        (fun h => by cases h),
        fun _ => by rw [hpA]; simp [stackRecordBitLen, bitLen_A0, bitLen_A1]; rcases hn with rfl | rfl <;> omega⟩
  cases B with
  | nil =>
      simp only [el00, Option.some.injEq] at hs; subst hs
      have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full [])) 4 =
          some (evalListCounterCfg (mkState .mBR (pushA1 3 A_rem) [])) := by
        rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_nil, encA_pushA1]
        conv_lhs => rw [show (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default from cons_zero_default.symm]
        exact step_EL_00_0 (encCounterHalf specL A_rem) default
      obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnil, hcons⟩ := hpushA1_chu 3 (Or.inr rfl)
      refine ⟨valid_mkState .mBR _ _ (validA_pushA1_3 hA_rem_t hA_rem_ne1) rfl, 4, ?_, hm⟩
      exact mk_prog_EB (by decide) hm hchuA (chu_refl specR []) (by omega) (by omega) (by simp)
        (fun hp => Or.inl (by
          by_cases h0 : A_full = []
          · exact absurd hp (by rw [(hnil h0).2]; decide)
          · have := hcons h0; omega))
  | cons p Bs =>
      rcases p with ⟨t, d⟩
      have hBt : validB Bs = true := validB_tail hB
      cases t with
      | R0001 =>
          simp only [el00, Option.some.injEq] at hs; subst hs
          have h4 := step_EL_00_0 (encCounterHalf specL A_rem)
            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ d) +> encCounterHalf specR Bs))
          have h1 := step_B_0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL A_rem)
            ((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ d) +> encCounterHalf specR Bs))
          have h5 := multiStep_add _ _ _ 4 1 h4 h1
          have hsh : (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ d) +> encCounterHalf specR Bs) =
              (([0, 1, 0, 0] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs) := by
            have := shift_01_0001 d
            calc (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ d) +> encCounterHalf specR Bs)
                = (([0, 1] : List (Fin 2)) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ d)) +> encCounterHalf specR Bs := by rw [ListBlank.append_assoc]; rfl
              _ = ((([0, 1, 0, 0] : List (Fin 2)) ^ d) ++ [0, 1]) +> encCounterHalf specR Bs := by rw [this]
              _ = (([0, 1, 0, 0] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs) := by rw [ListBlank.append_assoc]; rfl
          conv at h5 => rhs; rw [hsh]
          have hsw := sweep_C_0100 d ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL A_rem)
            ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs)
          have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0001, d) :: Bs))) (5 + 4 * d) =
              some (evalListCounterCfg (mkState .mCR (pushA0111 (d + 1) A_rem) (pushB_01 Bs))) := by
            rw [eval_mkState_E, eval_mkState_C, hA_enc, encB_cons_B0001, list_repeat_succ [0, 0, 0, 1] d, ListBlank.append_assoc,
                encA_pushA0111, encB_pushB_01]
            have hc := multiStep_add _ _ _ 5 (4 * d) h5 hsw
            have hcomm : (([0, 1, 1, 1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL A_rem) =
                (([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL A_rem := by
              have : ([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1) = (([0, 1, 1, 1] : List (Fin 2)) ^ d) ++ [0, 1, 1, 1] := list_repeat_succ_right [0, 1, 1, 1] d
              rw [this, ListBlank.append_assoc]; rfl
            rw [hcomm] at hc; exact hc
          have hdir : GLCFinalStepDir target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0001, d) :: Bs))) (5 + 4 * d) Dir.right := by
            rw [eval_mkState_E, hA_enc, encB_cons_B0001]
            exact final_dir_el00_B0001 d (encCounterHalf specL A_rem) (encCounterHalf specR Bs)
          have hchuA : ∃ rdA wrA peelA,
              CounterHalfUpdate specL A_full (pushA0111 (d + 1) A_rem) rdA wrA peelA ∧
              rdA ≤ 2 ∧ wrA ≤ 4 * (d + 1) ∧
              stackRecordBitLen specL A_full < stackRecordBitLen specL (pushA0111 (d + 1) A_rem) := by
            rcases hA_split with ⟨rfl, rfl⟩ | rfl | ⟨d', As, rfl, rfl⟩
            · exact ⟨0, 4 * (d + 1), false,
                Or.inl ⟨[], [(.L0111, d)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, bitLen_A0111], rfl⟩,
                by omega, by omega, by simp [pushA0111, stackRecordBitLen, bitLen_A0111]⟩
            · have hc := chu_pref_pushA0111 [(.L0, 1)] [] (d + 1) (by omega) A_rem
              simp only [stackRecordBitLen, bitLen_A0] at hc
              exact ⟨2, 4 * (d + 1), false, by simpa using hc, by omega, by omega,
                by rw [sbl_pushA0111]; simp [stackRecordBitLen, bitLen_A0]; omega⟩
            · refine ⟨2, 4 * (d + 1), decide (d' < d' + 2 ∧ 2 ≤ d' + 2),
                Or.inr ⟨[], [(.L0111, d)], .L0, d' + 2, d', As, rfl, rfl, by decide,
                  (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                  (by simp only [stackRecordBitLen, bitLen_A0111]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩,
                by omega, by omega,
                by simp [pushA0111, stackRecordBitLen, bitLen_A0, bitLen_A0111]; omega⟩
          obtain ⟨rdA, wrA, peelA, hcA, hrdA, hwrA, hgrA⟩ := hchuA
          have hchuB := chu_pref_pushB1 [(.R0001, d)] [(.R0, 0)] 1 (by decide) Bs
          refine ⟨valid_mkState .mCR _ _ (validA_pushA0111_C d hA_rem_t hA_rem_ne1) (validB_pushB_01 hBt), 5 + 4 * d, ?_, hm⟩
          exact mk_prog_EC (by omega) hdir hcA hchuB
            (by simp [stackRecordBitLen, bitLen_B0001]; omega)
            (by simp [stackRecordBitLen, bitLen_B0]; omega)
            (fun _ => hgrA)
      | R1 =>
          cases d with
          | zero =>
              cases Bs with
              | nil => exact absurd rfl hB_ne_1
              | cons b2 Bs2 =>
                  simp only [el00, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R1, 0) :: b2 :: Bs2))) 6 =
                      some (evalListCounterCfg (mkState .mBR (pushA1 1 A_rem) (pushB0 2 (b2 :: Bs2)))) := by
                    rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B1, encA_pushA1, encB_pushB0]
                    exact step_EL_00_1 (encCounterHalf specL A_rem) (encCounterHalf specR (b2 :: Bs2))
                  obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnilA, hconsA⟩ := hpushA1_chu 1 (Or.inl rfl)
                  obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, _⟩ := chu_pushB0_peel [(.R1, 0)] [] 2 (by decide) (b2 :: Bs2) hBt
                  have hgrB : stackRecordBitLen specR ((.R1, 0) :: b2 :: Bs2) < stackRecordBitLen specR (pushB0 2 (b2 :: Bs2)) := by
                    rw [sbl_pushB0 2 hBt (by simp)]; simp [stackRecordBitLen, bitLen_B1]; omega
                  refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hA_rem_t hA_rem_ne1).1 (validB_pushB0 2 hBt), 6, ?_, hm⟩
                  exact mk_prog_EB (by decide) hm hchuA hchuB
                    (by simp [stackRecordBitLen, bitLen_B1] at hrdB; omega)
                    (by simp [stackRecordBitLen] at hwrB; omega)
                    (fun _ => hgrB)
                    (fun hp => by
                      by_cases h0 : A_full = []
                      · exact absurd hp (by rw [(hnilA h0).2]; decide)
                      · right; have := hconsA h0; omega)
          | succ d' =>
              simp only [el00, Option.some.injEq] at hs; subst hs
              have hrem_v : validB ((.R1, d') :: Bs) = true := by cases Bs with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validB] using hB
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R1, d' + 1) :: Bs))) 6 =
                  some (evalListCounterCfg (mkState .mBR (pushA1 1 A_rem) (pushB0 2 ((.R1, d') :: Bs)))) := by
                rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B1, encA_pushA1, encB_pushB0, encB_cons_B1,
                    show d' + 1 + 1 = 1 + (d' + 1) by omega, append_repeat_add [1] 1 (d' + 1)]
                exact step_EL_00_1 (encCounterHalf specL A_rem) _
              have hp0 : pushB0 2 ((.R1, d') :: Bs) = (.R0, 1) :: (.R1, d') :: Bs := rfl
              rw [hp0] at hm ⊢
              obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnilA, hconsA⟩ := hpushA1_chu 1 (Or.inl rfl)
              have hchuB : CounterHalfUpdate specR ((.R1, d' + 1) :: Bs) ((.R0, 1) :: (.R1, d') :: Bs)
                  1 2 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                refine Or.inr ⟨[], [(.R0, 1)], .R1, d' + 1, d', Bs, rfl, rfl, by decide,
                  (by simp only [stackRecordBitLen]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega),
                  (by simp only [stackRecordBitLen, bitLen_B0]; dsimp only [specR]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
              have hgrB : stackRecordBitLen specR ((.R1, d' + 1) :: Bs) < stackRecordBitLen specR ((.R0, 1) :: (.R1, d') :: Bs) := by
                simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega
              refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hA_rem_t hA_rem_ne1).1 (validB_pushB0 2 hrem_v), 6, ?_, hm⟩
              exact mk_prog_EB (by decide) hm hchuA hchuB (by omega) (by omega) (fun _ => hgrB)
                (fun hp => by
                  by_cases h0 : A_full = []
                  · exact absurd hp (by rw [(hnilA h0).2]; decide)
                  · right; have := hconsA h0; omega)
      | R0 =>
          match d with
          | 0 =>
              simp only [el00, el00_B0, Option.some.injEq] at hs; subst hs
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0, 0) :: Bs))) 4 =
                  some (evalListCounterCfg (mkState .mBR (pushA1 3 A_rem) Bs)) := by
                rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B0, encA_pushA1]
                exact step_EL_00_0 (encCounterHalf specL A_rem) (encCounterHalf specR Bs)
              obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnilA, hconsA⟩ := hpushA1_chu 3 (Or.inr rfl)
              refine ⟨valid_mkState .mBR _ _ (validA_pushA1_3 hA_rem_t hA_rem_ne1) hBt, 4, ?_, hm⟩
              exact mk_prog_EB (by decide) hm hchuA (chu_prefix specR [(.R0, 0)] [] Bs)
                (by simp [stackRecordBitLen, bitLen_B0]; omega) (by simp [stackRecordBitLen]; omega) (by simp)
                (fun hp => Or.inl (by
                  by_cases h0 : A_full = []
                  · exact absurd hp (by rw [(hnilA h0).2]; decide)
                  · have := hconsA h0; omega))
          | 1 =>
              simp only [el00, el00_B0, Option.some.injEq] at hs; subst hs
              have hBsne : Bs ≠ [] := by intro hEq; subst hEq; simp [validB] at hB
              have hvR' : validB ((.R0, 0) :: Bs) = true := by
                cases Bs with
                | nil => exact absurd rfl hBsne
                | cons q rs => rcases q with ⟨tq, dq⟩; cases tq with | R0 => simp [validB] at hB | R1 => simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hB ⊢; exact ⟨⟨by decide, by decide⟩, hB.2⟩ | R0001 => simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hB ⊢; exact ⟨⟨by decide, trivial⟩, hB.2⟩
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0, 1) :: Bs))) 4 =
                  some (evalListCounterCfg (mkState .mBR (pushA1 3 A_rem) ((.R0, 0) :: Bs))) := by
                rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B0, encB_cons_B0, encA_pushA1]
                exact step_EL_00_0 (encCounterHalf specL A_rem) _
              obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnilA, hconsA⟩ := hpushA1_chu 3 (Or.inr rfl)
              refine ⟨valid_mkState .mBR _ _ (validA_pushA1_3 hA_rem_t hA_rem_ne1) hvR', 4, ?_, hm⟩
              exact mk_prog_EB (by decide) hm hchuA (chu_prefix specR [(.R0, 1)] [(.R0, 0)] Bs)
                (by simp [stackRecordBitLen, bitLen_B0]; omega) (by simp [stackRecordBitLen, bitLen_B0]; omega) (by simp)
                (fun hp => Or.inl (by
                  by_cases h0 : A_full = []
                  · exact absurd hp (by rw [(hnilA h0).2]; decide)
                  · have := hconsA h0; omega))
          | 2 =>
              obtain ⟨d2, Bs2, rfl⟩ := validB_B0_tail_is_B0001 hB (by omega)
              have hBs2v : validB Bs2 = true := validB_tail hBt
              obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnilA, hconsA⟩ := hpushA1_chu 1 (Or.inl rfl)
              cases d2 with
              | zero =>
                  simp only [el00, el00_B0, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0, 2) :: (.R0001, 0) :: Bs2))) 30 =
                      some (evalListCounterCfg (mkState .mBR (pushA1 1 A_rem)
                        ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 0) :: pushB1 1 Bs2))) := by
                    rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B0, encB_cons_B0001, encA_pushA1,
                        encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_pushB1]
                    exact step_EL_00_00000 (encCounterHalf specL A_rem) ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs2)
                  have hchuB := chu_pref_pushB1 [(.R0, 2), (.R0001, 0)]
                    [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1), (.R0, 0)] 1 (by decide) Bs2
                  have hgrB : stackRecordBitLen specR ((.R0, 2) :: (.R0001, 0) :: Bs2) <
                      stackRecordBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 0) :: pushB1 1 Bs2) := by
                    simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001, sbl_pushB1]; omega
                  refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hA_rem_t hA_rem_ne1).1 (validB_el00_30_split 0 (by decide) hBs2v), 30, ?_, hm⟩
                  exact mk_prog_EB (by decide) hm hchuA hchuB
                    (by simp [stackRecordBitLen, bitLen_B0, bitLen_B0001]; omega)
                    (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega) (by simp)
                    (fun hp => if h0 : A_full = [] then absurd hp (by rw [(hnilA h0).2]; decide) else Or.inr (by have := hconsA h0; omega))
              | succ d2' =>
                  simp only [el00, el00_B0, Option.some.injEq] at hs; subst hs
                  have hrem_v : validB ((.R0001, d2') :: Bs2) = true := by cases Bs2 with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validB] using hBt
                  have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0, 2) :: (.R0001, d2' + 1) :: Bs2))) 30 =
                      some (evalListCounterCfg (mkState .mBR (pushA1 1 A_rem)
                        ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 0) :: pushB1 1 ((.R0001, d2') :: Bs2)))) := by
                    rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B0, encB_cons_B0001,
                        list_repeat_succ [0, 0, 0, 1] (d2' + 1), ListBlank.append_assoc, encA_pushA1,
                        encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_pushB1, encB_cons_B0001]
                    exact step_EL_00_00000 (encCounterHalf specL A_rem) _
                  obtain ⟨peelB, hchuB⟩ := chu_B0001_drop [(.R0, 2)]
                    [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1), (.R0, 0), (.R1, 0)] d2' Bs2
                  have hgrB : stackRecordBitLen specR ((.R0, 2) :: (.R0001, d2' + 1) :: Bs2) <
                      stackRecordBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 0) :: pushB1 1 ((.R0001, d2') :: Bs2)) := by
                    simp [pushB1, stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega
                  refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hA_rem_t hA_rem_ne1).1 (validB_el00_30_split 0 (by decide) hrem_v), 30, ?_, hm⟩
                  exact mk_prog_EB (by decide) hm hchuA (by simpa [pushB1] using hchuB)
                    (by simp [stackRecordBitLen, bitLen_B0]; omega)
                    (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega)
                    (fun _ => hgrB)
                    (fun hp => if h0 : A_full = [] then absurd hp (by rw [(hnilA h0).2]; decide) else Or.inr (by have := hconsA h0; omega))
          | 3 =>
              obtain ⟨d2, Bs2, rfl⟩ := validB_B0_tail_is_B0001 hB (by omega)
              have hBs2v : validB Bs2 = true := validB_tail hBt
              obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnilA, hconsA⟩ := hpushA1_chu 1 (Or.inl rfl)
              cases d2 with
              | zero =>
                  simp only [el00, el00_B0, Option.some.injEq] at hs; subst hs
                  have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0, 3) :: (.R0001, 0) :: Bs2))) 30 =
                      some (evalListCounterCfg (mkState .mBR (pushA1 1 A_rem)
                        ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 1) :: pushB1 1 Bs2))) := by
                    rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B0, encB_cons_B0001, encA_pushA1,
                        encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_pushB1]
                    exact step_EL_00_00000 (encCounterHalf specL A_rem) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR Bs2)
                  have hchuB := chu_pref_pushB1 [(.R0, 3), (.R0001, 0)]
                    [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1), (.R0, 1)] 1 (by decide) Bs2
                  have hgrB : stackRecordBitLen specR ((.R0, 3) :: (.R0001, 0) :: Bs2) <
                      stackRecordBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 1) :: pushB1 1 Bs2) := by
                    simp [stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001, sbl_pushB1]; omega
                  refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hA_rem_t hA_rem_ne1).1 (validB_el00_30_split 1 (by decide) hBs2v), 30, ?_, hm⟩
                  exact mk_prog_EB (by decide) hm hchuA hchuB
                    (by simp [stackRecordBitLen, bitLen_B0, bitLen_B0001]; omega)
                    (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega) (by simp)
                    (fun hp => if h0 : A_full = [] then absurd hp (by rw [(hnilA h0).2]; decide) else Or.inr (by have := hconsA h0; omega))
              | succ d2' =>
                  simp only [el00, el00_B0, Option.some.injEq] at hs; subst hs
                  have hrem_v : validB ((.R0001, d2') :: Bs2) = true := by cases Bs2 with | nil => rfl | cons p_ r_ => rcases p_ with ⟨tp_, dp_⟩; simpa [validB] using hBt
                  have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0, 3) :: (.R0001, d2' + 1) :: Bs2))) 30 =
                      some (evalListCounterCfg (mkState .mBR (pushA1 1 A_rem)
                        ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 1) :: pushB1 1 ((.R0001, d2') :: Bs2)))) := by
                    rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B0, encB_cons_B0001,
                        list_repeat_succ [0, 0, 0, 1] (d2' + 1), ListBlank.append_assoc, encA_pushA1,
                        encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_pushB1, encB_cons_B0001]
                    exact step_EL_00_00000 (encCounterHalf specL A_rem) _
                  obtain ⟨peelB, hchuB⟩ := chu_B0001_drop [(.R0, 3)]
                    [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1), (.R0, 1), (.R1, 0)] d2' Bs2
                  have hgrB : stackRecordBitLen specR ((.R0, 3) :: (.R0001, d2' + 1) :: Bs2) <
                      stackRecordBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: (.R1, 1) :: (.R0, 1) :: pushB1 1 ((.R0001, d2') :: Bs2)) := by
                    simp [pushB1, stackRecordBitLen, bitLen_B0, bitLen_B1, bitLen_B0001]; omega
                  refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hA_rem_t hA_rem_ne1).1 (validB_el00_30_split 1 (by decide) hrem_v), 30, ?_, hm⟩
                  exact mk_prog_EB (by decide) hm hchuA (by simpa [pushB1] using hchuB)
                    (by simp [stackRecordBitLen, bitLen_B0]; omega)
                    (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega)
                    (fun _ => hgrB)
                    (fun hp => if h0 : A_full = [] then absurd hp (by rw [(hnilA h0).2]; decide) else Or.inr (by have := hconsA h0; omega))
          | 4 =>
              simp only [el00, el00_B0, Option.some.injEq] at hs; subst hs
              obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnilA, hconsA⟩ := hpushA1_chu 1 (Or.inl rfl)
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0, 4) :: Bs))) 30 =
                  some (evalListCounterCfg (mkState .mBR (pushA1 1 A_rem) ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushB1 2 Bs))) := by
                rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B0, encA_pushA1,
                    encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_pushB1]
                exact step_EL_00_00000 (encCounterHalf specL A_rem) (encCounterHalf specR Bs)
              have hchuB := chu_pref_pushB1 [(.R0, 4)] [(.R0, 0), (.R1, 0), (.R0, 1)] 2 (by decide) Bs
              have hgrB : stackRecordBitLen specR ((.R0, 4) :: Bs) <
                  stackRecordBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushB1 2 Bs) := by
                simp [stackRecordBitLen, bitLen_B0, bitLen_B1, sbl_pushB1]; omega
              refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hA_rem_t hA_rem_ne1).1 (validB_el00_30_out hBt), 30, ?_, hm⟩
              exact mk_prog_EB (by decide) hm hchuA hchuB
                (by simp [stackRecordBitLen, bitLen_B0]; omega)
                (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega) (by simp)
                (fun hp => if h0 : A_full = [] then absurd hp (by rw [(hnilA h0).2]; decide) else Or.inr (by have := hconsA h0; omega))
          | d' + 5 =>
              simp only [el00, el00_B0, Option.some.injEq] at hs; subst hs
              obtain ⟨d2, r2, hEq⟩ := validB_B0_tail_is_B0001 hB (by omega); subst hEq
              have hv_rem : validB ((.R0, d') :: (.R0001, d2) :: r2) = true := by
                simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at hB ⊢; exact ⟨⟨by decide, trivial⟩, hB.2⟩
              obtain ⟨rdA, wrA, peelA, hchuA, hrdA, hwrA, hnilA, hconsA⟩ := hpushA1_chu 1 (Or.inl rfl)
              have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL A_full ((.R0, d' + 5) :: (.R0001, d2) :: r2))) 30 =
                  some (evalListCounterCfg (mkState .mBR (pushA1 1 A_rem)
                    ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushB1 2 ((.R0, d') :: (.R0001, d2) :: r2)))) := by
                rw [eval_mkState_E, eval_mkState_B, hA_enc, encB_cons_B0, encA_pushA1,
                    encB_cons_B0, encB_cons_B1, encB_cons_B0, encB_pushB1, encB_cons_B0,
                    show d' + 5 + 1 = 5 + (d' + 1) by omega, append_repeat_add [0] 5 (d' + 1)]
                exact step_EL_00_00000 (encCounterHalf specL A_rem) _
              obtain ⟨peelB, hchuB⟩ := chu_B0_drop [] [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1)] 5 d' ((.R0001, d2) :: r2)
              have hgrB : stackRecordBitLen specR ((.R0, d' + 5) :: (.R0001, d2) :: r2) <
                  stackRecordBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushB1 2 ((.R0, d') :: (.R0001, d2) :: r2)) := by
                simp [pushB1, stackRecordBitLen, bitLen_B0, bitLen_B1]; omega
              refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hA_rem_t hA_rem_ne1).1 (validB_el00_30_out hv_rem), 30, ?_, hm⟩
              exact mk_prog_EB (by decide) hm hchuA (by simpa [pushB1, List.nil_append] using hchuB)
                (by simp [stackRecordBitLen]; omega)
                (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1]; omega)
                (fun _ => hgrB)
                (fun hp => if h0 : A_full = [] then absurd hp (by rw [(hnilA h0).2]; decide) else Or.inr (by have := hconsA h0; omega))

-- ---- Standalone `step_sound_mE` ----
theorem step_sound_mE (A : List (TokL × ℕ)) (B : List (TokR × ℕ))
    (hA : validA_mode .mEL A = true) (hB : validB B = true)
    {s' : GLCState ListCounterMode TokL TokR} (hs : stepE A B = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR (mkState .mEL A B) s' k_step ∧
      multiStep target_tm (evalListCounterCfg (mkState .mEL A B)) k_step = some (evalListCounterCfg s') := by
  cases A with
  | nil =>
      by_cases hB1 : B = [(.R1, 0)]
      · subst hB1; simp only [stepE, Option.some.injEq] at hs; subst hs
        have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL [] [(.R1, 0)])) 6 =
            some (evalListCounterCfg (mkState .mBR [(.L1, 0)] [])) := by
          rw [eval_mkState_E, eval_mkState_B, encA_nil, encB_cons_B1, encB_nil, encA_cons_A1, encA_nil]
          have h00 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> default := by rw [cons_zero_default, cons_zero_default]
          have hc := step_EL_00_1 default default
          rw [← h00] at hc; exact hc
        refine ⟨valid_mkState .mBR _ _ rfl rfl, 6, ?_, hm⟩
        exact mk_prog_EB (by decide) hm
          (chu_prefix specL [] [(.L1, 0)] [])
          (chu_prefix specR [(.R1, 0)] [] [])
          (by simp [stackRecordBitLen, bitLen_B1]) (by simp [stackRecordBitLen, bitLen_A1])
          (by simp) (by simp)
      · have hs' : el00 [] B = some s' := by
          cases B with
          | nil => exact hs
          | cons p rs =>
              rcases p with ⟨tb, db⟩
              cases tb with
              | R0 | R0001 => exact hs
              | R1 =>
                  cases db with
                  | succ _ => exact hs
                  | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => exact hs
        have h00 : encCounterHalf specL [] = (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL [] := by
          rw [encA_nil, cons_zero_default, cons_zero_default]
        exact step_sound_el00 [] [] B h00 rfl (by simp) (Or.inl ⟨rfl, rfl⟩) hB hB1 hs'
  | cons p As =>
      rcases p with ⟨t, d⟩
      cases t with
      | L1 =>
          simp only [stepE, Option.some.injEq] at hs; subst hs
          have hvt : validA_tail ((.L1, d) :: As) = true := by simp only [validA_mode, Bool.and_eq_true] at hA; exact hA.2
          have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL ((.L1, d) :: As) B)) 1 =
              some (evalListCounterCfg (mkState .mBR ((.L1, d) :: As) B)) := by
            rw [eval_mkState_E, eval_mkState_B, encA_cons_A1, list_repeat_succ [1] d, ListBlank.append_assoc]
            exact step_EL_1 _ (encCounterHalf specR B)
          refine ⟨valid_mkState .mBR _ _ hvt hB, 1, ?_, hm⟩
          exact mk_prog_EB (by decide) hm (chu_refl specL _) (chu_refl specR _) (by decide) (by decide) (by simp) (by simp)
      | L0111 =>
          simp only [stepE, Option.some.injEq] at hs; subst hs
          have hAs_t : validA_tail As = true := validA_tail_tail (by simpa [validA_mode] using hA)
          have hAs_ne1 : ∀ d' r', As ≠ (.L1, d') :: r' := by
            intro d' r' hEq; subst hEq; simp [validA_mode, validA_tail] at hA
          have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL ((.L0111, d) :: As) B)) (12 * (d + 1)) =
              some (evalListCounterCfg (mkState .mEL As (pushB_0100 (d + 1) B))) := by
            rw [eval_mkState_E, eval_mkState_E, encA_cons_A0111, encB_pushB_0100]
            exact sweep_EL_0111 (d + 1) (encCounterHalf specL As) (encCounterHalf specR B)
          obtain ⟨rdB, wrB, peelB, hchuB, hrdB, hwrB, hgrB⟩ := chu_pushB_0100 (d + 1) (by omega) B hB
          refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail hAs_t (fun d' r' hEq => absurd hEq (hAs_ne1 d' r'))) (validB_pushB_0100 (d + 1) hB),
                  12 * (d + 1), ?_, hm⟩
          exact mk_prog_EE (by omega)
            (chu_prefix specL [(.L0111, d)] [] As) hchuB
            (by simp [stackRecordBitLen, bitLen_A0111]; omega)
            (by simp [stackRecordBitLen]; omega)
            (Or.inr (by omega)) (fun _ => hgrB)
      | L0 =>
          have hAt : validA_tail ((.L0, d) :: As) = true := hA
          match d with
          | 0 =>
              cases As with
              | nil => simp [validA_tail] at hAt
              | cons p2 As2 =>
                  rcases p2 with ⟨t2, d2⟩
                  cases t2 with
                  | L0 => simp [validA_tail] at hAt
                  | L0111 => simp [validA_tail] at hAt
                  | L1 =>
                      have hd2 : d2 ≤ 1 := by simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hAt; exact hAt.1.1
                      have hAt2 : validA_tail ((.L1, d2) :: As2) = true := validA_tail_tail hAt
                      match d2, hd2 with
                      | _ + 2, hd2 => omega
                      | 0, _ =>
                        simp only [stepE, Option.some.injEq] at hs; subst hs
                        have hAs2_ne1 : ∀ d' r', As2 ≠ (.L1, d') :: r' := by
                          intro d' r' hEq; subst hEq; simp [validA_tail] at hAt2
                        have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL ((.L0, 0) :: (.L1, 0) :: As2) B)) 2 =
                            some (evalListCounterCfg (mkState .mEL As2 (pushB_01 B))) := by
                          rw [eval_mkState_E, eval_mkState_E, encA_cons_A0, encA_cons_A1, encB_pushB_01]
                          exact step_EL_01 (encCounterHalf specL As2) (encCounterHalf specR B)
                        refine ⟨valid_mkState .mEL _ _ (validA_mode_E_of_tail (validA_tail_tail hAt2) (fun d' r' hEq => absurd hEq (hAs2_ne1 d' r'))) (validB_pushB_01 hB), 2, ?_, hm⟩
                        exact mk_prog_EE (by decide)
                          (chu_prefix specL [(.L0, 0), (.L1, 0)] [] As2)
                          (chu_pref_pushB1 [] [(.R0, 0)] 1 (by decide) B)
                          (by simp [stackRecordBitLen, bitLen_A0, bitLen_A1])
                          (by simp [stackRecordBitLen, bitLen_B0])
                          (Or.inr (by rw [sbl_pushB_01]; omega)) (by simp)
                      | 1, _ =>
                        simp only [stepE, Option.some.injEq] at hs; subst hs
                        have hv_dec : validA_tail ((.L1, 0) :: As2) = true := by
                          cases As2 with
                          | nil => rfl
                          | cons q rs => rcases q with ⟨tq, dq⟩; simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hAt2 ⊢; exact ⟨⟨by decide, hAt2.1.2⟩, hAt2.2⟩
                        have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL ((.L0, 0) :: (.L1, 1) :: As2) B)) 2 =
                            some (evalListCounterCfg (mkState .mEL ((.L1, 0) :: As2) (pushB_01 B))) := by
                          rw [eval_mkState_E, eval_mkState_E, encA_cons_A0, encA_cons_A1, encA_cons_A1, encB_pushB_01]
                          exact step_EL_01 ((1 : Fin 2) >> encCounterHalf specL As2) (encCounterHalf specR B)
                        refine ⟨valid_mkState .mEL _ _ (by simp only [validA_mode, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, hv_dec⟩) (validB_pushB_01 hB), 2, ?_, hm⟩
                        exact mk_prog_EE (by decide)
                          (chu_prefix specL [(.L0, 0), (.L1, 1)] [(.L1, 0)] As2)
                          (chu_pref_pushB1 [] [(.R0, 0)] 1 (by decide) B)
                          (by simp [stackRecordBitLen, bitLen_A0, bitLen_A1])
                          (by simp [stackRecordBitLen, bitLen_A1, bitLen_B0])
                          (Or.inr (by rw [sbl_pushB_01]; omega)) (by simp)
          | 1 =>
              have hAs_t : validA_tail As = true := validA_tail_tail hAt
              have hAs_ne1 : ∀ d' r', As ≠ (.L1, d') :: r' := by
                intro d' r' hEq; subst hEq; simp [validA_tail] at hAt
              by_cases hB1 : B = [(.R1, 0)]
              · subst hB1; simp only [stepE, Option.some.injEq] at hs; subst hs
                have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL ((.L0, 1) :: As) [(.R1, 0)])) 6 =
                    some (evalListCounterCfg (mkState .mBR (pushA1 1 As) [])) := by
                  rw [eval_mkState_E, eval_mkState_B, encA_cons_A0, encB_cons_B1, encB_nil, encA_pushA1]
                  have hc := step_EL_00_1 (encCounterHalf specL As) default
                  rw [cons_zero_default, cons_zero_default] at hc; exact hc
                refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hAs_t hAs_ne1).1 rfl, 6, ?_, hm⟩
                exact mk_prog_EB (by decide) hm
                  (chu_pref_pushA1 [(.L0, 1)] [] 1 (by decide) As)
                  (chu_prefix specR [(.R1, 0)] [] [])
                  (by simp [stackRecordBitLen, bitLen_A0, bitLen_B1])
                  (by simp [stackRecordBitLen]) (by simp) (by simp)
              · have hs' : el00 As B = some s' := by
                  cases B with
                  | nil => exact hs
                  | cons q rs => rcases q with ⟨tb, db⟩; cases tb with | R0 | R0001 => exact hs | R1 => cases db with | succ _ => exact hs | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => exact hs
                have h00 : encCounterHalf specL ((.L0, 1) :: As) = (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL As := by
                  rw [encA_cons_A0]; rfl
                exact step_sound_el00 ((.L0, 1) :: As) As B h00 hAs_t hAs_ne1 (Or.inr (Or.inl rfl)) hB hB1 hs'
          | 2 =>
              have hrem_t : validA_tail ((.L0, 0) :: As) = true := by
                cases As with
                | nil => simp [validA_tail] at hAt
                | cons q rs => rcases q with ⟨tq, dq⟩; cases tq with | L0 => simp [validA_tail] at hAt | L1 => simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hAt ⊢; exact ⟨⟨hAt.1.1, by decide⟩, hAt.2⟩ | L0111 => simp [validA_tail] at hAt
              by_cases hB1 : B = [(.R1, 0)]
              · subst hB1; simp only [stepE, Option.some.injEq] at hs; subst hs
                have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL ((.L0, 2) :: As) [(.R1, 0)])) 6 =
                    some (evalListCounterCfg (mkState .mBR (pushA1 1 ((.L0, 0) :: As)) [])) := by
                  rw [eval_mkState_E, eval_mkState_B, encA_cons_A0, encB_cons_B1, encB_nil, encA_pushA1, encA_cons_A0]
                  have hc := step_EL_00_1 ((0 : Fin 2) >> encCounterHalf specL As) default
                  rw [cons_zero_default, cons_zero_default] at hc; exact hc
                refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hrem_t (by simp)).1 rfl, 6, ?_, hm⟩
                exact mk_prog_EB (by decide) hm
                  (chu_prefix specL [(.L0, 2)] [(.L1, 0), (.L0, 0)] As)
                  (chu_prefix specR [(.R1, 0)] [] [])
                  (by simp [stackRecordBitLen, bitLen_A0, bitLen_B1])
                  (by simp [stackRecordBitLen, bitLen_A1, bitLen_A0]) (by simp) (by simp)
              · have hs' : el00 ((.L0, 0) :: As) B = some s' := by
                  cases B with
                  | nil => exact hs
                  | cons q rs => rcases q with ⟨tb, db⟩; cases tb with | R0 | R0001 => exact hs | R1 => cases db with | succ _ => exact hs | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => exact hs
                have h00 : encCounterHalf specL ((.L0, 2) :: As) = (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.L0, 0) :: As) := by
                  rw [encA_cons_A0, encA_cons_A0]; rfl
                exact step_sound_el00 ((.L0, 2) :: As) ((.L0, 0) :: As) B h00 hrem_t (by simp) (Or.inr (Or.inr ⟨0, As, rfl, rfl⟩)) hB hB1 hs'
          | 3 =>
              have hrem_t : validA_tail ((.L0, 1) :: As) = true := by
                cases As with
                | nil => simp [validA_tail] at hAt
                | cons q rs => rcases q with ⟨tq, dq⟩; cases tq with | L0 => simp [validA_tail] at hAt | L1 => simp [validA_tail] at hAt | L0111 => simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hAt ⊢; exact ⟨by decide, hAt.2⟩
              by_cases hB1 : B = [(.R1, 0)]
              · subst hB1; simp only [stepE, Option.some.injEq] at hs; subst hs
                have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL ((.L0, 3) :: As) [(.R1, 0)])) 6 =
                    some (evalListCounterCfg (mkState .mBR (pushA1 1 ((.L0, 1) :: As)) [])) := by
                  rw [eval_mkState_E, eval_mkState_B, encA_cons_A0, encB_cons_B1, encB_nil, encA_pushA1, encA_cons_A0]
                  have hc := step_EL_00_1 ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL As) default
                  rw [cons_zero_default, cons_zero_default] at hc; exact hc
                refine ⟨valid_mkState .mBR _ _ (validA_pushA1_1 hrem_t (by simp)).1 rfl, 6, ?_, hm⟩
                exact mk_prog_EB (by decide) hm
                  (chu_prefix specL [(.L0, 3)] [(.L1, 0), (.L0, 1)] As)
                  (chu_prefix specR [(.R1, 0)] [] [])
                  (by simp [stackRecordBitLen, bitLen_A0, bitLen_B1])
                  (by simp [stackRecordBitLen, bitLen_A1, bitLen_A0]) (by simp) (by simp)
              · have hs' : el00 ((.L0, 1) :: As) B = some s' := by
                  cases B with
                  | nil => exact hs
                  | cons q rs => rcases q with ⟨tb, db⟩; cases tb with | R0 | R0001 => exact hs | R1 => cases db with | succ _ => exact hs | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => exact hs
                have h00 : encCounterHalf specL ((.L0, 3) :: As) = (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.L0, 1) :: As) := by
                  rw [encA_cons_A0, encA_cons_A0]; rfl
                exact step_sound_el00 ((.L0, 3) :: As) ((.L0, 1) :: As) B h00 hrem_t (by simp) (Or.inr (Or.inr ⟨1, As, rfl, rfl⟩)) hB hB1 hs'
          | d' + 4 =>
              have hrem2_t : validA_tail ((.L0, d' + 2) :: As) = true := by
                cases As with
                | nil => simp [validA_tail] at hAt
                | cons q rs =>
                    rcases q with ⟨tq, dq⟩
                    cases tq with
                    | L0 => simp [validA_tail] at hAt
                    | L1 => simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hAt ⊢; exact ⟨⟨hAt.1.1, by omega⟩, hAt.2⟩
                    | L0111 => simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hAt ⊢; exact ⟨by omega, hAt.2⟩
              have hrem4_t : validA_tail ((.L0, d') :: As) = true := by
                cases As with
                | nil => simp [validA_tail] at hAt
                | cons q rs =>
                    rcases q with ⟨tq, dq⟩
                    cases tq with
                    | L0 => simp [validA_tail] at hAt
                    | L1 => simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hAt ⊢; exact ⟨⟨hAt.1.1, by omega⟩, hAt.2⟩
                    | L0111 => simp only [validA_tail, Bool.and_eq_true, decide_eq_true_eq] at hAt ⊢; exact ⟨by omega, hAt.2⟩
              by_cases hB1 : B = [(.R1, 0)]
              · subst hB1; simp only [stepE, Option.some.injEq] at hs; subst hs
                have hm : multiStep target_tm (evalListCounterCfg (mkState .mEL ((.L0, d' + 4) :: As) [(.R1, 0)])) 18 =
                    some (evalListCounterCfg (mkState .mBR (pushA1 3 ((.L0, d') :: As)) [(.R0, 0), (.R1, 1)])) := by
                  rw [eval_mkState_E, eval_mkState_B, encA_cons_A0, encB_cons_B1, encB_nil, encA_pushA1, encA_cons_A0,
                      encB_cons_B0, encB_cons_B1, encB_nil, show d' + 4 + 1 = 4 + (d' + 1) by omega, append_repeat_add [0] 4 (d' + 1)]
                  exact step_EL_0000_1_nil ((([0] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specL As)
                have hchuA : CounterHalfUpdate specL ((.L0, d' + 4) :: As) ((.L1, 2) :: (.L0, d') :: As)
                    4 3 (decide (d' < d' + 4 ∧ 2 ≤ d' + 4)) := by
                  refine Or.inr ⟨[], [(.L1, 2)], .L0, d' + 4, d', As, rfl, rfl, by decide,
                    (by simp only [stackRecordBitLen]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega),
                    (by simp only [stackRecordBitLen, bitLen_A1]; dsimp only [specL]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩
                refine ⟨valid_mkState .mBR _ _ (validA_pushA1_3 hrem4_t (by simp)) rfl, 18, ?_, hm⟩
                exact mk_prog_EB (by decide) hm hchuA
                  (chu_prefix specR [(.R1, 0)] [(.R0, 0), (.R1, 1)] [])
                  (by simp [stackRecordBitLen, bitLen_B1]) (by simp [stackRecordBitLen, bitLen_B0, bitLen_B1])
                  (by simp) (fun _ => Or.inr (by simp [pushA1, stackRecordBitLen, bitLen_A0, bitLen_A1, bitLen_B0, bitLen_B1]; omega))
              · have hs' : el00 ((.L0, d' + 2) :: As) B = some s' := by
                  cases B with
                  | nil => exact hs
                  | cons q rs => rcases q with ⟨tb, db⟩; cases tb with | R0 | R0001 => exact hs | R1 => cases db with | succ _ => exact hs | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => exact hs
                have h00 : encCounterHalf specL ((.L0, d' + 4) :: As) = (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.L0, d' + 2) :: As) := by
                  rw [encA_cons_A0, encA_cons_A0, show d' + 4 + 1 = 2 + (d' + 3) by omega, append_repeat_add [0] 2 (d' + 3)]; rfl
                exact step_sound_el00 ((.L0, d' + 4) :: As) ((.L0, d' + 2) :: As) B h00 hrem2_t (by simp) (Or.inr (Or.inr ⟨d' + 2, As, rfl, rfl⟩)) hB hB1 hs'

theorem guarded_list_counter_step_sound :
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' →
      sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
          modeIsRight modePfxL modePfxR s s' k_step ∧
        multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  intro s s' hvs hs
  rcases s with ⟨m, A, B⟩
  simp only [sys, validState, Bool.and_eq_true] at hvs
  obtain ⟨hA, hB⟩ := hvs
  cases m with
  | mBR => exact step_sound_mB A B hA hB hs
  | mCR => exact step_sound_mC A B hA hB hs
  | mEL => exact step_sound_mE A B hA hB hs

private theorem cSweepNil_isSome {A : List (TokL × ℕ)} (hA : validA_mode .mCR A = true) :
    (cSweepNil A).isSome = true := by
  cases decompose_mC A hA <;> rename_i heq <;> subst_vars <;> rfl

private theorem cSweepR01_isSome {A : List (TokL × ℕ)} (hA : validA_mode .mCR A = true) (B : List (TokR × ℕ)) :
    (cSweepR01 A B).isSome = true := by
  cases decompose_mC A hA <;> subst_vars <;> rfl

private theorem cSweepZero_isSome {A : List (TokL × ℕ)} (hA : validA_mode .mCR A = true) (B : List (TokR × ℕ)) :
    (cSweepZero A B).isSome = true := by
  cases decompose_mC A hA <;> subst_vars <;> rfl

private theorem stepB_B0001_isSome {A : List (TokL × ℕ)} (hA : validA_mode .mCR A = true) (d : ℕ) (Bs : List (TokR × ℕ)) :
    (stepB_B0001_aux A d Bs).isSome = true := by
  cases decompose_mC A hA <;> subst_vars <;> rfl

private theorem el00_isSome {A_rem : List (TokL × ℕ)} {B : List (TokR × ℕ)} (hB : validB B = true) (hne : B ≠ [(.R1, 0)]) :
    (el00 A_rem B).isSome = true := by
  cases B with
  | nil => rfl
  | cons p Bs =>
      rcases p with ⟨t, d⟩
      cases t with
      | R0001 => rfl
      | R1 =>
          cases d with
          | succ _ => rfl
          | zero => cases Bs with | nil => exact absurd rfl hne | cons _ _ => rfl
      | R0 =>
          match d with
          | 0 | 1 | 4 | _ + 5 => rfl
          | 2 =>
              obtain ⟨d2, Bs2, rfl⟩ := validB_B0_tail_is_B0001 hB (by omega)
              cases d2 <;> rfl
          | 3 =>
              obtain ⟨d2, Bs2, rfl⟩ := validB_B0_tail_is_B0001 hB (by omega)
              cases d2 <;> rfl

private theorem halt_sound_core (m : ListCounterMode) (A : List (TokL × ℕ)) (B : List (TokR × ℕ))
    (hA : validA_mode m A = true) (hB : validB B = true)
    (hs : stepMacro (mkState m A B) = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep target_tm (evalListCounterCfg (mkState m A B)) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  cases m with
  | mBR =>
      cases B with
      | nil => simp [stepMacro, mkState, stepB] at hs
      | cons p Bs =>
          rcases p with ⟨t, d⟩
          cases t with
          | R0001 =>
              have hne := stepB_B0001_isSome (validA_pushA0_1 hA) d Bs
              simp [stepMacro, mkState, stepB] at hs; rw [hs] at hne; simp at hne
          | R0 =>
              match d with
              | 0 | 1 => simp [stepMacro, mkState, stepB] at hs
              | 2 => have hne := cSweepR01_isSome (validA_pushA0_1 hA) Bs; simp [stepMacro, mkState, stepB] at hs; rw [hs] at hne; simp at hne
              | 3 => have hne := cSweepZero_isSome (validA_pushA0_1 hA) Bs; simp [stepMacro, mkState, stepB] at hs; rw [hs] at hne; simp at hne
              | d' + 4 => have hne := cSweepZero_isSome (validA_pushA0_1 hA) ((.R0, d') :: Bs); simp [stepMacro, mkState, stepB] at hs; rw [hs] at hne; simp at hne
          | R1 =>
              cases d with
              | zero =>
                  cases Bs with
                  | nil => simp [stepMacro, mkState, stepB, stepB_B1_0] at hs
                  | cons p2 Bs2 =>
                      rcases p2 with ⟨t2, d2⟩
                      cases t2 with
                      | R1 => simp [validB] at hB
                      | R0001 => cases d2 <;> simp [stepMacro, mkState, stepB, stepB_B1_0] at hs
                      | R0 =>
                          match d2 with
                          | 0 | 1 | 2 => simp [stepMacro, mkState, stepB, stepB_B1_0] at hs
                          | 3 => have hne := cSweepR01_isSome (validA_pushA0_3 hA) Bs2; simp [stepMacro, mkState, stepB, stepB_B1_0] at hs; rw [hs] at hne; simp at hne
                          | 4 => have hne := cSweepZero_isSome (validA_pushA0_3 hA) Bs2; simp [stepMacro, mkState, stepB, stepB_B1_0] at hs; rw [hs] at hne; simp at hne
                          | d2' + 5 => have hne := cSweepZero_isSome (validA_pushA0_3 hA) ((.R0, d2') :: Bs2); simp [stepMacro, mkState, stepB, stepB_B1_0] at hs; rw [hs] at hne; simp at hne
              | succ d' =>
                  -- ONLY HALTING CASE: mB reading B1 (d' + 1) -> `1, 1` -> B1 (1 step) -> F1 HALT!
                  refine ⟨1, cfgR 5 ((0 : Fin 2) >> encCounterHalf specL A) ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specR Bs)), by decide, ?_, ?_⟩
                  · rw [eval_mkState_B, encB_cons_B1, list_repeat_succ [1] (d' + 1), list_repeat_succ [1] d',
                        ListBlank.append_assoc, ListBlank.append_assoc]
                    exact multiStep_one_of_step (rawR_B1 (encCounterHalf specL A) _)
                  · exact halt_F1_R _ _
  | mCR =>
      cases B with
      | nil => have hne := cSweepNil_isSome hA; simp [stepMacro, mkState, stepC] at hs; rw [hs] at hne; simp at hne
      | cons p Bs =>
          rcases p with ⟨t, d⟩
          cases t with
          | R1 => cases d <;> simp [stepMacro, mkState, stepC] at hs
          | R0001 =>
              cases d with
              | zero => have hne := cSweepZero_isSome hA (pushB1 1 Bs); simp [stepMacro, mkState, stepC] at hs; rw [hs] at hne; simp at hne
              | succ d' => have hne := cSweepZero_isSome hA (pushB1 1 ((.R0001, d') :: Bs)); simp [stepMacro, mkState, stepC] at hs; rw [hs] at hne; simp at hne
          | R0 =>
              match d with
              | 1 => have hne := cSweepR01_isSome hA Bs; simp [stepMacro, mkState, stepC] at hs; rw [hs] at hne; simp at hne
              | 2 => have hne := cSweepZero_isSome hA Bs; simp [stepMacro, mkState, stepC] at hs; rw [hs] at hne; simp at hne
              | d' + 3 => have hne := cSweepZero_isSome hA ((.R0, d') :: Bs); simp [stepMacro, mkState, stepC] at hs; rw [hs] at hne; simp at hne
              | 0 =>
                  cases Bs with
                  | nil => simp [validB] at hB
                  | cons p2 Bs2 =>
                      rcases p2 with ⟨t2, d2⟩
                      cases t2 with
                      | R0 => simp [validB] at hB
                      | R0001 =>
                          cases d2 with
                          | zero => have hne := cSweepZero_isSome hA (pushB_01 Bs2); simp [stepMacro, mkState, stepC, stepC_B0_0] at hs; rw [hs] at hne; simp at hne
                          | succ d2' => have hne := cSweepZero_isSome hA (pushB_01 ((.R0001, d2') :: Bs2)); simp [stepMacro, mkState, stepC, stepC_B0_0] at hs; rw [hs] at hne; simp at hne
                      | R1 =>
                          match d2 with
                          | 1 | _ + 2 => simp [stepMacro, mkState, stepC, stepC_B0_0] at hs
                          | 0 =>
                              cases Bs2 with
                              | nil => simp [stepMacro, mkState, stepC, stepC_B0_0, stepC_B0_0_B1_0] at hs
                              | cons p3 Bs3 =>
                                  rcases p3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | R1 => have hBt := validB_tail hB; simp [validB] at hBt
                                  | R0001 => simp [stepMacro, mkState, stepC, stepC_B0_0, stepC_B0_0_B1_0] at hs
                                  | R0 =>
                                      have hA' := validA_pushA0111_C 0 (validA_tail_of_mC hA) (ne_A1_of_mC hA)
                                      match d3 with
                                      | 0 | 1 | 2 => simp [stepMacro, mkState, stepC, stepC_B0_0, stepC_B0_0_B1_0] at hs
                                      | 3 => have hne := cSweepR01_isSome hA' Bs3; simp [stepMacro, mkState, stepC, stepC_B0_0, stepC_B0_0_B1_0] at hs; rw [hs] at hne; simp at hne
                                      | 4 => have hne := cSweepZero_isSome hA' Bs3; simp [stepMacro, mkState, stepC, stepC_B0_0, stepC_B0_0_B1_0] at hs; rw [hs] at hne; simp at hne
                                      | d3' + 5 => have hne := cSweepZero_isSome hA' ((.R0, d3') :: Bs3); simp [stepMacro, mkState, stepC, stepC_B0_0, stepC_B0_0_B1_0] at hs; rw [hs] at hne; simp at hne
  | mEL =>
      cases A with
      | nil =>
          by_cases hB1 : B = [(.R1, 0)]
          · subst hB1; simp [stepMacro, mkState, stepE] at hs
          · have hne := el00_isSome (A_rem := []) hB hB1
            cases B with
            | nil => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
            | cons p rs =>
                rcases p with ⟨tb, db⟩
                cases tb with
                | R0 | R0001 => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
                | R1 => cases db with | succ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
      | cons p As =>
          rcases p with ⟨t, d⟩
          cases t with
          | L1 | L0111 => simp [stepMacro, mkState, stepE] at hs
          | L0 =>
              match d with
              | 0 =>
                  cases As with
                  | nil => simp [validA_mode, validA_tail] at hA
                  | cons p2 As2 =>
                      rcases p2 with ⟨t2, d2⟩
                      cases t2 with
                      | L0 | L0111 => simp [validA_mode, validA_tail] at hA
                      | L1 => cases d2 <;> simp [stepMacro, mkState, stepE] at hs
              | 1 =>
                  by_cases hB1 : B = [(.R1, 0)]
                  · subst hB1; simp [stepMacro, mkState, stepE] at hs
                  · have hne := el00_isSome (A_rem := As) hB hB1
                    cases B with
                    | nil => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
                    | cons q rs => rcases q with ⟨tb, db⟩; cases tb with | R0 | R0001 => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | R1 => cases db with | succ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
              | 2 =>
                  by_cases hB1 : B = [(.R1, 0)]
                  · subst hB1; simp [stepMacro, mkState, stepE] at hs
                  · have hne := el00_isSome (A_rem := (.L0, 0) :: As) hB hB1
                    cases B with
                    | nil => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
                    | cons q rs => rcases q with ⟨tb, db⟩; cases tb with | R0 | R0001 => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | R1 => cases db with | succ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
              | 3 =>
                  by_cases hB1 : B = [(.R1, 0)]
                  · subst hB1; simp [stepMacro, mkState, stepE] at hs
                  · have hne := el00_isSome (A_rem := (.L0, 1) :: As) hB hB1
                    cases B with
                    | nil => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
                    | cons q rs => rcases q with ⟨tb, db⟩; cases tb with | R0 | R0001 => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | R1 => cases db with | succ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
              | d' + 4 =>
                  by_cases hB1 : B = [(.R1, 0)]
                  · subst hB1; simp [stepMacro, mkState, stepE] at hs
                  · have hne := el00_isSome (A_rem := (.L0, d' + 2) :: As) hB hB1
                    cases B with
                    | nil => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne
                    | cons q rs => rcases q with ⟨tb, db⟩; cases tb with | R0 | R0001 => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | R1 => cases db with | succ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne | zero => cases rs with | nil => exact absurd rfl hB1 | cons _ _ => simp [stepMacro, mkState, stepE] at hs; rw [hs] at hne; simp at hne

theorem guarded_list_counter_halt_sound :
    ∀ s, sys.validState s = true → sys.stepMacro s = none →
      ∃ k_halt cfg_h,
        k_halt ≤ 64 ∧
        multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone := by
  intro s hvs hs
  rcases s with ⟨m, A, B⟩
  simp only [sys, validState, Bool.and_eq_true] at hvs
  obtain ⟨hA, hB⟩ := hvs
  exact halt_sound_core m A B hA hB hs

/-! ### 10. Blank-Tape Entry, Orbit Checkpoints, Unbounded Depth, and Parametric Sweep Family -/

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg startState) := by
  refine ⟨1, by decide, ?_⟩
  rfl

private def orbitSt_0 : GLCState ListCounterMode TokL TokR := mkState .mBR [(.L1, 0)] []
private def orbitSt_1 : GLCState ListCounterMode TokL TokR := mkState .mCR [(.L0, 0), (.L1, 0)] []
private def orbitSt_2 : GLCState ListCounterMode TokL TokR := mkState .mEL [] [(.R0, 1), (.R1, 1)]
private def orbitSt_10 : GLCState ListCounterMode TokL TokR := mkState .mCR [(.L0111, 0), (.L0, 1), (.L0111, 0)] []
private def orbitSt_20 : GLCState ListCounterMode TokL TokR := mkState .mCR [(.L0, 0), (.L1, 0), (.L0, 1), (.L0111, 0)] [(.R1, 0), (.R0, 1), (.R1, 1)]
private def orbitSt_30 : GLCState ListCounterMode TokL TokR := mkState .mBR [(.L1, 2), (.L0111, 1)] [(.R0, 0), (.R1, 1)]
private def orbitSt_32 : GLCState ListCounterMode TokL TokR := mkState .mEL [(.L0111, 2)] [(.R0, 0), (.R1, 0)]
private def orbitSt_36 : GLCState ListCounterMode TokL TokR := mkState .mCR [(.L0111, 2), (.L0, 1), (.L0111, 0)] []
private def orbitSt_40 : GLCState ListCounterMode TokL TokR := mkState .mBR [(.L1, 0), (.L0111, 1), (.L0, 1), (.L0111, 0)] [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1)]
private def orbitSt_50 : GLCState ListCounterMode TokL TokR := mkState .mEL [(.L0111, 1), (.L0, 1), (.L0111, 1)] [(.R0, 1), (.R1, 1)]
private def orbitSt_60 : GLCState ListCounterMode TokL TokR := mkState .mBR [(.L1, 0), (.L0, 0), (.L1, 1), (.L0, 1), (.L0111, 2)] [(.R0, 1), (.R1, 1)]
private def orbitSt_70 : GLCState ListCounterMode TokL TokR := mkState .mEL [(.L0, 0), (.L1, 0), (.L0, 1), (.L0111, 2)] [(.R0, 1), (.R1, 0), (.R0, 1), (.R1, 1)]
private def orbitSt_73 : GLCState ListCounterMode TokL TokR := mkState .mBR [(.L0, 0), (.L0111, 3)] [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 1)]
private def orbitSt_32_next : GLCState ListCounterMode TokL TokR := mkState .mEL [] [(.R0, 0), (.R1, 0), (.R0001, 2)]

private theorem iter_step_0_1 : iterGuardedMacro stepMacro 1 orbitSt_0 = some orbitSt_1 := rfl
private theorem iter_step_1_2 : iterGuardedMacro stepMacro 1 orbitSt_1 = some orbitSt_2 := rfl
private theorem iter_step_2_10 : iterGuardedMacro stepMacro 8 orbitSt_2 = some orbitSt_10 := rfl
private theorem iter_step_10_20 : iterGuardedMacro stepMacro 10 orbitSt_10 = some orbitSt_20 := rfl
private theorem iter_step_20_30 : iterGuardedMacro stepMacro 10 orbitSt_20 = some orbitSt_30 := rfl
private theorem iter_step_30_32 : iterGuardedMacro stepMacro 2 orbitSt_30 = some orbitSt_32 := rfl
private theorem iter_step_32_36 : iterGuardedMacro stepMacro 4 orbitSt_32 = some orbitSt_36 := rfl
private theorem iter_step_36_40 : iterGuardedMacro stepMacro 4 orbitSt_36 = some orbitSt_40 := rfl
private theorem iter_step_40_50 : iterGuardedMacro stepMacro 10 orbitSt_40 = some orbitSt_50 := rfl
private theorem iter_step_50_60 : iterGuardedMacro stepMacro 10 orbitSt_50 = some orbitSt_60 := rfl
private theorem iter_step_60_70 : iterGuardedMacro stepMacro 10 orbitSt_60 = some orbitSt_70 := rfl
private theorem iter_step_70_73 : iterGuardedMacro stepMacro 3 orbitSt_70 = some orbitSt_73 := rfl

private theorem iter_reach_0 : iterGuardedMacro stepMacro 0 startState = some orbitSt_0 := rfl
private theorem iter_reach_1 : iterGuardedMacro stepMacro 1 startState = some orbitSt_1 :=
  iter_add stepMacro 0 1 startState orbitSt_0 orbitSt_1 iter_reach_0 iter_step_0_1
private theorem iter_reach_2 : iterGuardedMacro stepMacro 2 startState = some orbitSt_2 :=
  iter_add stepMacro 1 1 startState orbitSt_1 orbitSt_2 iter_reach_1 iter_step_1_2
private theorem iter_reach_10 : iterGuardedMacro stepMacro 10 startState = some orbitSt_10 :=
  iter_add stepMacro 2 8 startState orbitSt_2 orbitSt_10 iter_reach_2 iter_step_2_10
private theorem iter_reach_20 : iterGuardedMacro stepMacro 20 startState = some orbitSt_20 :=
  iter_add stepMacro 10 10 startState orbitSt_10 orbitSt_20 iter_reach_10 iter_step_10_20
private theorem iter_reach_30 : iterGuardedMacro stepMacro 30 startState = some orbitSt_30 :=
  iter_add stepMacro 20 10 startState orbitSt_20 orbitSt_30 iter_reach_20 iter_step_20_30
private theorem iter_reach_32 : iterGuardedMacro stepMacro 32 startState = some orbitSt_32 :=
  iter_add stepMacro 30 2 startState orbitSt_30 orbitSt_32 iter_reach_30 iter_step_30_32
private theorem iter_reach_36 : iterGuardedMacro stepMacro 36 startState = some orbitSt_36 :=
  iter_add stepMacro 32 4 startState orbitSt_32 orbitSt_36 iter_reach_32 iter_step_32_36
private theorem iter_reach_40 : iterGuardedMacro stepMacro 40 startState = some orbitSt_40 :=
  iter_add stepMacro 36 4 startState orbitSt_36 orbitSt_40 iter_reach_36 iter_step_36_40
private theorem iter_reach_50 : iterGuardedMacro stepMacro 50 startState = some orbitSt_50 :=
  iter_add stepMacro 40 10 startState orbitSt_40 orbitSt_50 iter_reach_40 iter_step_40_50
private theorem iter_reach_60 : iterGuardedMacro stepMacro 60 startState = some orbitSt_60 :=
  iter_add stepMacro 50 10 startState orbitSt_50 orbitSt_60 iter_reach_50 iter_step_50_60
private theorem iter_reach_70 : iterGuardedMacro stepMacro 70 startState = some orbitSt_70 :=
  iter_add stepMacro 60 10 startState orbitSt_60 orbitSt_70 iter_reach_60 iter_step_60_70
private theorem iter_reach_73 : iterGuardedMacro stepMacro 73 startState = some orbitSt_73 :=
  iter_add stepMacro 70 3 startState orbitSt_70 orbitSt_73 iter_reach_70 iter_step_70_73

private theorem orbit_sw_multi :
    multiStep target_tm (evalListCounterCfg orbitSt_32) 36 =
      some (evalListCounterCfg orbitSt_32_next) := by
  have hsw := sweep_EL_0111 3 default (encCounterHalf specR [(.R0, 0), (.R1, 0)])
  have hR : (([0, 1, 0, 0] : List (Fin 2)) ^ 3) +> encCounterHalf specR [(.R0, 0), (.R1, 0)] =
      encCounterHalf specR (pushB_0100 3 [(.R0, 0), (.R1, 0)]) := by
    rw [encB_pushB_0100]
  rw [hR] at hsw
  have hL : (([0, 1, 1, 1] : List (Fin 2)) ^ 3) +> (default : ListBlank (Fin 2)) =
      encCounterHalf specL [(.L0111, 2)] := by
    rw [encA_cons_A0111, encA_nil]
  rw [hL] at hsw
  exact hsw

theorem modes_visited_witness :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧
      s_m.mode = m := by
  intro m
  cases m with
  | mBR => exact ⟨0, orbitSt_0, by decide, iter_reach_0, rfl⟩
  | mCR => exact ⟨1, orbitSt_1, by decide, iter_reach_1, rfl⟩
  | mEL => exact ⟨2, orbitSt_2, by decide, iter_reach_2, rfl⟩

theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r :=
  ⟨36, orbitSt_36, by decide, iter_reach_36, by decide,
   (.L0111, 2), by decide, by decide⟩

theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) :=
  ⟨73, orbitSt_73, by decide, iter_reach_73, by decide,
   Or.inl ⟨(.L0111, 3), by decide, by decide, by decide⟩⟩

theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) :=
  ⟨32, orbitSt_32, orbitSt_32_next, 36,
   by decide, iter_reach_32, rfl, by decide, orbit_sw_multi,
   Or.inl ⟨⟨(.L0111, 2), [], rfl, Or.inl ⟨[], by decide, by decide, rfl⟩⟩, by decide⟩⟩

theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  have hrep : ∀ k : ℕ, validB (rep10B k [(.R1, 0)]) = true ∧
      (∃ rs, rep10B k [(.R1, 0)] = (.R1, 0) :: rs) ∧
      (rep10B k [(.R1, 0)]).length = 2 * k + 1 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, ⟨[], rfl⟩, rfl⟩
    | succ j ih =>
        obtain ⟨hv, ⟨rs, hEq⟩, hlen⟩ := ih
        refine ⟨?_, ⟨(.R0, 0) :: rep10B j [(.R1, 0)], rfl⟩, by simp [rep10B, hlen]; omega⟩
        simp only [rep10B, hEq] at hv ⊢
        simp only [validB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by decide, trivial⟩, ⟨⟨by decide, by decide⟩, hv⟩⟩
  obtain ⟨hv, _, hlen⟩ := hrep D
  refine ⟨mkState .mEL [] (rep10B D [(.R1, 0)]), valid_mkState .mEL _ _ rfl hv, ?_⟩
  simp only [mkState, List.length_nil, hlen]; omega

theorem parametric_sweep_family :
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (s_fam n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (s_fam n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧
              n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨
           (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧
              n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R)) := by
  refine ⟨fun n => mkState .mEL [(.L0111, n + 1)] [], fun n => ?_⟩
  refine ⟨valid_mkState .mEL _ _ rfl rfl, mkState .mEL [] (pushB_0100 (n + 2) []), 12 * (n + 2), rfl, by omega, ?_, ?_⟩
  · rw [eval_mkState_E, eval_mkState_E, encA_cons_A0111, encA_nil, encB_nil, encB_pushB_0100, encB_nil]
    exact sweep_EL_0111 (n + 2) default default
  · refine Or.inl ?_
    refine ⟨⟨(.L0111, n + 1), [], rfl, Or.inl ⟨[], by decide, by decide, rfl⟩⟩, ?_⟩
    simp [sys, mkState, topRecordBitLen, bitLen_A0111]; omega

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm := by
  exact ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance, sys,
    evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes,
    audit_toks,
    audit_specL,
    audit_specR,
    audit_oriented_modes,
    audit_canonical,
    evalListCounterCfg_inj,
    Or.inl ⟨left_truly_nowhere_dense, orbit_nd_witness⟩,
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

end BusyBeaver.M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH.PriorGuarded
