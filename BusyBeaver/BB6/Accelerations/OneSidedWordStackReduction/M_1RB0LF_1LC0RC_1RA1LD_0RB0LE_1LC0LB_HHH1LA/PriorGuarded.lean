/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Stack
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS


-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-! ## Section 1: Pure TM-Isolated 5-Mode Guarded List-Counter System (`mAR, mBR, mCL, mEL, mFL`) -/

inductive ListCounterMode
  | mAR
  | mBR
  | mCL
  | mEL
  | mFL
  deriving DecidableEq, Repr

inductive TokL
  | Z
  | O
  | W
  deriving DecidableEq, Repr

inductive TokR
  | Z
  | O
  | W
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim  | _ => []
  body   | .Z => [0] | .O => [1] | .W => [0, 1, 1]
  sfx    | _ => []
  stride | _ => 1
  offset | _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim  | _ => []
  body   | .Z => [0] | .O => [1] | .W => [0, 1, 1]
  sfx    | _ => []
  stride | _ => 1
  offset | _ => 1

def rPush (r : Fin 8) (b : Fin 2) : Fin 8 :=
  cond (Nat.beq b.val 0)
    (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (5 : Fin 8) (4 : Fin 8)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (4 : Fin 8) (5 : Fin 8)) (cond (Nat.beq r.val 0) (0 : Fin 8) (2 : Fin 8))))
    (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (7 : Fin 8) (6 : Fin 8)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (6 : Fin 8) (7 : Fin 8)) (cond (Nat.beq r.val 0) (1 : Fin 8) (3 : Fin 8))))

def dfaStep (c : Fin 22) (b : Fin 2) : Fin 22 :=
  cond (Nat.beq b.val 0)
    (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) (2 : Fin 22) (cond (Nat.beq c.val 20) (4 : Fin 22) (17 : Fin 22))) (cond (Nat.beq c.val 16) (17 : Fin 22) (cond (Nat.beq c.val 17) (15 : Fin 22) (11 : Fin 22)))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) (6 : Fin 22) (cond (Nat.beq c.val 14) (18 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 11) (15 : Fin 22) (17 : Fin 22)))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) (11 : Fin 22) (cond (Nat.beq c.val 9) (2 : Fin 22) (14 : Fin 22))) (cond (Nat.beq c.val 5) (4 : Fin 22) (cond (Nat.beq c.val 6) (8 : Fin 22) (2 : Fin 22)))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) (4 : Fin 22) (cond (Nat.beq c.val 3) (6 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 0) (0 : Fin 22) (2 : Fin 22)))))
    (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) (13 : Fin 22) (cond (Nat.beq c.val 20) (4 : Fin 22) (13 : Fin 22))) (cond (Nat.beq c.val 16) (4 : Fin 22) (cond (Nat.beq c.val 17) (16 : Fin 22) (21 : Fin 22)))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) (7 : Fin 22) (cond (Nat.beq c.val 14) (19 : Fin 22) (20 : Fin 22))) (cond (Nat.beq c.val 11) (16 : Fin 22) (13 : Fin 22)))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) (12 : Fin 22) (cond (Nat.beq c.val 9) (13 : Fin 22) (7 : Fin 22))) (cond (Nat.beq c.val 5) (4 : Fin 22) (cond (Nat.beq c.val 6) (9 : Fin 22) (10 : Fin 22)))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) (5 : Fin 22) (cond (Nat.beq c.val 3) (7 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 0) (1 : Fin 22) (3 : Fin 22)))))

def accMode (m : ListCounterMode) (r : Fin 8) (c : Fin 22) : Bool :=
  match m with
  | .mAR => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) true) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) true)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) false true)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) false) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) false (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) (cond (Nat.beq r.val 0) false (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) true false)))))))
  | .mBR => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true (cond (Nat.beq c.val 17) false true))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) true (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true)))) (cond (Nat.beq r.val 4) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) false)) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true)))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) true false)))))))
  | .mCL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))))))
  | .mEL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.ble 2 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) false (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)))))
  | .mFL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false true) (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) (cond (Nat.beq c.val 0) true false)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) false))))))

def rStepW (r : Fin 8) : Fin 8 :=
  rPush (rPush (rPush r 1) 1) 0

def rStepRec (r : Fin 8) (t : TokL) (d : ℕ) : Fin 8 :=
  match t with
  | .Z => match d with
          | 0 => rPush r 0
          | _ => rPush (rPush r 0) 0
  | .O => match d with
          | 0 => rPush r 1
          | 1 => rPush (rPush r 1) 1
          | _ => rPush (rPush (rPush r 1) 1) 1
  | .W => rStepW r

def dfaL : List (TokL × ℕ) → Fin 8
  | [] => 0
  | (t, d) :: rest => rStepRec (dfaL rest) t d

def dfaStepW (c : Fin 22) : Fin 22 :=
  dfaStep (dfaStep (dfaStep c 1) 1) 0

def dfaStepRec (c : Fin 22) (t : TokR) (d : ℕ) : Fin 22 :=
  match t with
  | .Z => match d with
          | 0 => dfaStep c 0
          | 1 => dfaStep (dfaStep c 0) 0
          | 2 => dfaStep (dfaStep (dfaStep c 0) 0) 0
          | 3 => dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0
          | _ => dfaStep (dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0) 0
  | .O => match d with
          | 0 => dfaStep c 1
          | 1 => dfaStep (dfaStep c 1) 1
          | d' + 2 =>
            let c3 := dfaStep (dfaStep (dfaStep c 1) 1) 1
            if d' % 2 == 0 then c3 else dfaStep c3 1
  | .W => match d with
          | 0 => dfaStepW c
          | _ => dfaStepW (dfaStepW c)

def dfaR : List (TokR × ℕ) → Fin 22
  | [] => 0
  | (t, d) :: rest => dfaStepRec (dfaR rest) t d

/-- Structural canonical side check for `TokL`:
bottom-anchored (cannot end in `.Z`), strictly alternating tags (`t₁ ≠ t₂`),
and no `(.Z, _) :: (.O, _ + 1)` (`0 1 1` coalesced into `.W`). -/
def validSideL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.Z, _)] => false
  | [_] => true
  | (.Z, _) :: (.O, _ + 1) :: _ => false
  | (t₁, _) :: (t₂, d₂) :: rest => if t₁ == t₂ then false else validSideL ((t₂, d₂) :: rest)

def validSideR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.Z, _)] => false
  | [_] => true
  | (.Z, _) :: (.O, _ + 1) :: _ => false
  | (t₁, _) :: (t₂, d₂) :: rest => if t₁ == t₂ then false else validSideR ((t₂, d₂) :: rest)

/-- Purely finite-state `validState`: completely isolated from `stepMacro` and TM definitions. -/
def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validSideL s.L && validSideR s.R && accMode s.mode (dfaL s.L) (dfaR s.R)

/-! ### Pure Canonical Push Helpers (`L` and `R`, zero `Nat` subtraction!) -/

def pushOL (cnt : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.O, d) :: rest => (.O, d + k + 1) :: rest
    | _ => (.O, k) :: xs

def pushWL (cnt : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.W, d) :: rest => (.W, d + k + 1) :: rest
    | _ => (.W, k) :: xs

def pushZ1L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.Z, d) :: rest => (.Z, d + 1) :: rest
  | (.W, d) :: rest => (.Z, 0) :: (.W, d) :: rest
  | (.O, 0) :: rest => (.Z, 0) :: (.O, 0) :: rest
  | (.O, 1) :: rest => pushWL 1 rest
  | (.O, d + 2) :: rest => (.W, 0) :: (.O, d) :: rest

def pushZL (cnt : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match cnt with
  | 0 => xs
  | 1 => pushZ1L xs
  | k + 2 =>
    match pushZ1L xs with
    | [] => []
    | (.Z, d) :: rest => (.Z, d + k + 1) :: rest
    | ys => (.Z, k) :: ys

def pushOR (cnt : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.O, d) :: rest => (.O, d + k + 1) :: rest
    | _ => (.O, k) :: xs

def pushWR (cnt : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.W, d) :: rest => (.W, d + k + 1) :: rest
    | _ => (.W, k) :: xs

def pushZ1R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.Z, d) :: rest => (.Z, d + 1) :: rest
  | (.W, d) :: rest => (.Z, 0) :: (.W, d) :: rest
  | (.O, 0) :: rest => (.Z, 0) :: (.O, 0) :: rest
  | (.O, 1) :: rest => pushWR 1 rest
  | (.O, d + 2) :: rest => (.W, 0) :: (.O, d) :: rest

def repZOR : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.Z, 0) :: (.O, 0) :: repZOR k

def push01PairsR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | q + 1, xs => repZOR q ++ pushZ1R (pushOR 1 xs)

def tailZL (a : ℕ) (Ls : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match a with | 0 => Ls | a' + 1 => (.Z, a') :: Ls

def tailWL (a : ℕ) (Ls : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match a with | 0 => Ls | a' + 1 => (.W, a') :: Ls

def tailOL (a : ℕ) (Ls : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match a with | 0 => Ls | a' + 1 => (.O, a') :: Ls

def tailZR (a : ℕ) (Rs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match a with | 0 => Rs | a' + 1 => (.Z, a') :: Rs

def tailWR (a : ℕ) (Rs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match a with | 0 => Rs | a' + 1 => (.W, a') :: Rs

def tailOR (a : ℕ) (Rs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match a with | 0 => Rs | a' + 1 => (.O, a') :: Rs

def stepMacro (s : GLCState ListCounterMode TokL TokR) : Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => some ⟨.mBR, pushOL 1 s.L, []⟩
    | (.Z, 0) :: Rt => some ⟨.mBR, pushOL 1 s.L, Rt⟩
    | (.Z, d + 1) :: Rt => some ⟨.mCL, pushOL 1 s.L, pushOR 1 (tailZR d Rt)⟩
    | (.O, d) :: Rt => some ⟨.mFL, s.L, pushZ1R (tailOR d Rt)⟩
    | (.W, d) :: Rt =>
      let mm := d / 2
      if d % 2 == 0 then
        some ⟨.mBR, pushWL (2 * mm) (pushZ1L (pushOL 1 s.L)), pushOR 1 Rt⟩
      else
        some ⟨.mAR, pushOL 1 (pushWL (2 * mm + 1) (pushZ1L (pushOL 1 s.L))), Rt⟩
  | .mBR =>
    match s.R with
    | [] => some ⟨.mCL, s.L, [(.O, 0)]⟩
    | (.Z, d) :: Rt => some ⟨.mCL, s.L, pushOR 1 (tailZR d Rt)⟩
    | (.W, d) :: Rt => some ⟨.mCL, s.L, pushOR 3 (tailWR d Rt)⟩
    | (.O, d) :: Rt =>
      let L1 := pushZL (d + 1) s.L
      match Rt with
      | [] => some ⟨.mAR, pushOL 1 L1, []⟩
      | (.Z, 0) :: Rt2 => some ⟨.mAR, pushOL 1 L1, Rt2⟩
      | (.Z, 1) :: Rt2 => some ⟨.mBR, pushOL 2 L1, Rt2⟩
      | (.Z, e + 2) :: Rt2 => some ⟨.mCL, pushOL 2 L1, pushOR 1 (tailZR e Rt2)⟩
      | (.W, e) :: Rt2 =>
        match s.L with
        | [] =>
          if e % 2 == 0 then
            some ⟨.mAR, [(.O, 0), (.W, e)], Rt2⟩
          else
            some ⟨.mBR, [(.W, e)], pushOR 1 Rt2⟩
        | _ :: _ =>
          some ⟨.mFL, pushOL 1 L1, pushZ1R (pushOR 1 (tailWR e Rt2))⟩
      | (.O, _) :: _ => none
  | .mCL =>
    match s.L with
    | [] => some ⟨.mAR, [(.O, 0)], s.R⟩
    | (.Z, d) :: Lt => some ⟨.mAR, pushOL 1 (tailZL d Lt), s.R⟩
    | (.W, d) :: Lt => some ⟨.mAR, pushOL 3 (tailWL d Lt), s.R⟩
    | (.O, 0) :: Lt => some ⟨.mBR, Lt, pushOR 1 s.R⟩
    | (.O, 1) :: Lt => some ⟨.mEL, Lt, pushZ1R (pushOR 1 s.R)⟩
    | (.O, 2) :: Lt =>
      let R1 := pushZ1R (pushZ1R (pushOR 1 s.R))
      match Lt with
      | [] => some ⟨.mCL, [], pushOR 1 R1⟩
      | (.Z, 0) :: Lt2 => some ⟨.mCL, Lt2, pushOR 1 R1⟩
      | (.Z, e + 1) :: Lt2 => some ⟨.mAR, pushOL 1 (tailZL e Lt2), pushOR 1 R1⟩
      | (.W, e) :: Lt2 => some ⟨.mEL, Lt2, pushWR (e + 1) R1⟩
      | (.O, _) :: _ => none
    | (.O, d + 3) :: Lt =>
      some ⟨.mAR, pushOL 1 (pushZ1L (tailOL d Lt)), pushZ1R (pushOR 1 s.R)⟩
  | .mEL =>
    match s.L with
    | [] => some ⟨.mCL, [], pushOR 1 s.R⟩
    | (.Z, 0) :: Lt => some ⟨.mCL, Lt, pushOR 1 s.R⟩
    | (.Z, d + 1) :: Lt => some ⟨.mAR, pushOL 1 (tailZL d Lt), pushOR 1 s.R⟩
    | (.W, d) :: Lt => some ⟨.mEL, Lt, pushWR (d + 1) s.R⟩
    | (.O, 0) :: Lt =>
      let R1 := pushZ1R s.R
      match Lt with
      | [] => some ⟨.mCL, [], pushOR 1 R1⟩
      | (.Z, 0) :: Lt2 => some ⟨.mCL, Lt2, pushOR 1 R1⟩
      | (.Z, e + 1) :: Lt2 => some ⟨.mAR, pushOL 1 (tailZL e Lt2), pushOR 1 R1⟩
      | (.W, e) :: Lt2 => some ⟨.mEL, Lt2, pushWR (e + 1) R1⟩
      | (.O, _) :: _ => none
    | (.O, d + 1) :: Lt =>
      some ⟨.mAR, pushOL 1 (pushZ1L (tailOL d Lt)), s.R⟩
  | .mFL =>
    match s.L with
    | [] => none
    | (.Z, _) :: _ => none
    | (.W, _) :: _ => none
    | (.O, d) :: Lt =>
      let q := d / 2
      if d % 2 == 1 then
        some ⟨.mFL, Lt, push01PairsR (q + 1) s.R⟩
      else
        let R1 := pushOR 1 (push01PairsR q s.R)
        match Lt with
        | [] => some ⟨.mBR, [(.O, 0)], R1⟩
        | (.Z, e) :: Lt2 => some ⟨.mBR, pushOL 1 (tailZL e Lt2), R1⟩
        | (.W, e) :: Lt2 => some ⟨.mBR, pushOL 3 (tailWL e Lt2), R1⟩
        | (.O, _) :: _ => none

def startCfg : GLCState ListCounterMode TokL TokR :=
  ⟨.mBR, [(.O, 0)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startCfg

/-! ## Section 2: Oriented Mode Decoding & Finite-Alphabet Audits -/

def modeIsRight : ListCounterMode → Bool
  | .mAR => true
  | .mBR => true
  | .mCL => false
  | .mEL => false
  | .mFL => false

def modePfxL : ListCounterMode → List (Fin 2) | _ => []
def modePfxR : ListCounterMode → List (Fin 2) | _ => []

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encCounterHalf specL s.L
  let r := encCounterHalf specR s.R
  match s.mode with
  | .mAR => l {{(0 : Fin 6)}}> r
  | .mBR => l {{(1 : Fin 6)}}> r
  | .mCL => l <{{(2 : Fin 6)}} r
  | .mEL => l <{{(4 : Fin 6)}} r
  | .mFL => l <{{(5 : Fin 6)}} r

theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mAR, .mBR, .mCL, .mEL, .mFL], by decide, by decide, by decide, fun m => by cases m <;> decide⟩

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.Z, .O, .W], [.Z, .O, .W],
    by decide, by decide,
    by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> decide,
    fun t => by cases t <;> decide⟩

theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

theorem audit_modes_oriented :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mAR => exact ⟨by decide, by decide, 0, fun L R => by simp [evalListCounterCfg, modePfxL, modePfxR, sys]⟩
  | mBR => exact ⟨by decide, by decide, 1, fun L R => by simp [evalListCounterCfg, modePfxL, modePfxR, sys]⟩
  | mCL => exact ⟨by decide, by decide, 2, fun L R => by simp [evalListCounterCfg, modePfxL, modePfxR, sys]⟩
  | mEL => exact ⟨by decide, by decide, 4, fun L R => by simp [evalListCounterCfg, modePfxL, modePfxR, sys]⟩
  | mFL => exact ⟨by decide, by decide, 5, fun L R => by simp [evalListCounterCfg, modePfxL, modePfxR, sys]⟩

theorem glcEffCushionL_zero (m : ListCounterMode) (L : List (TokL × ℕ)) :
    glcEffCushionLen (modePfxL m) L = 0 := rfl

theorem glcEffCushionR_zero (m : ListCounterMode) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxR m) R = 0 := rfl

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim :=
  ⟨3, fun s _ => by rcases s with ⟨m, L, R⟩; cases m <;> simp [evalListCounterCfg]⟩

/-! ## Section 3: Canonical `ListBlank` Encoding, `validSide` Closure, Bit Lengths & Injectivity -/

def rep0 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> rep0 n t

def rep1 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (1 : Fin 2) >> rep1 n t

def repW : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW n t

def rep01 : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (0 : Fin 2) >> (1 : Fin 2) >> rep01 n t

private theorem zero_cons_default : ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  ext i; cases i <;> rfl

private theorem head_default_zero : (default : ListBlank (Fin 2)).head = 0 := default_head
private theorem tail_default_eq : (default : ListBlank (Fin 2)).tail = default := default_tail

private theorem rep0_default (n : ℕ) : rep0 n (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rep0, ih, zero_cons_default]

private theorem rep0_add (a b : ℕ) (t : ListBlank (Fin 2)) : rep0 (a + b) t = rep0 a (rep0 b t) := by
  induction a with
  | zero => simp [rep0]
  | succ k ih => rw [Nat.succ_add, rep0, rep0, ih]

private theorem rep1_add (a b : ℕ) (t : ListBlank (Fin 2)) : rep1 (a + b) t = rep1 a (rep1 b t) := by
  induction a with
  | zero => simp [rep1]
  | succ k ih => rw [Nat.succ_add, rep1, rep1, ih]

private theorem repW_add (a b : ℕ) (t : ListBlank (Fin 2)) : repW (a + b) t = repW a (repW b t) := by
  induction a with
  | zero => simp [repW]
  | succ k ih => rw [Nat.succ_add, repW, repW, ih]

private theorem rep01_add (a b : ℕ) (t : ListBlank (Fin 2)) : rep01 (a + b) t = rep01 a (rep01 b t) := by
  induction a with
  | zero => simp [rep01]
  | succ k ih => rw [Nat.succ_add, rep01, rep01, ih]

private theorem rep0_succ_right (n : ℕ) (t : ListBlank (Fin 2)) : rep0 n ((0 : Fin 2) >> t) = rep0 (n + 1) t := by
  induction n generalizing t with | zero => rfl | succ k ih => simp [rep0, ih]

private theorem rep1_succ_right (n : ℕ) (t : ListBlank (Fin 2)) : rep1 n ((1 : Fin 2) >> t) = rep1 (n + 1) t := by
  induction n generalizing t with | zero => rfl | succ k ih => simp [rep1, ih]

private theorem repW_succ_right (n : ℕ) (t : ListBlank (Fin 2)) :
    repW n ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t) = repW (n + 1) t := by
  induction n generalizing t with | zero => rfl | succ k ih => simp [repW, ih]

private theorem rep01_succ_right (n : ℕ) (t : ListBlank (Fin 2)) :
    rep01 n ((0 : Fin 2) >> (1 : Fin 2) >> t) = rep01 (n + 1) t := by
  induction n generalizing t with | zero => rfl | succ k ih => simp [rep01, ih]

private theorem list_rep0_append (n : ℕ) (t : ListBlank (Fin 2)) :
    (([(0 : Fin 2)] ^ n) +> t) = rep0 n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (([0] ++ ([0] ^ k)) +> t) = (0 : Fin 2) >> rep0 k t
    rw [ListBlank.append_assoc, ih]; rfl

private theorem list_rep1_append (n : ℕ) (t : ListBlank (Fin 2)) :
    (([(1 : Fin 2)] ^ n) +> t) = rep1 n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (([1] ++ ([1] ^ k)) +> t) = (1 : Fin 2) >> rep1 k t
    rw [ListBlank.append_assoc, ih]; rfl

private theorem list_repW_append (n : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1] : List (Fin 2)) ^ n) +> t = repW n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (([0, 1, 1] ++ (([0, 1, 1] : List (Fin 2)) ^ k)) +> t) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW k t
    rw [ListBlank.append_assoc, ih]; rfl

private theorem list_pow_len {Γ : Type*} (w : List Γ) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => change ([] : List Γ).length = 0 * w.length; simp
  | succ k ih =>
    change (w ++ (w ^ k)).length = (k + 1) * w.length
    rw [List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem recordBitLenL_Z (d : ℕ) : recordBitLen specL (.Z, d) = d + 1 := by
  simp [recordBitLen, evalCounterRecord, specL, list_pow_len]
private theorem recordBitLenL_O (d : ℕ) : recordBitLen specL (.O, d) = d + 1 := by
  simp [recordBitLen, evalCounterRecord, specL, list_pow_len]
private theorem recordBitLenL_W (d : ℕ) : recordBitLen specL (.W, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalCounterRecord, specL, list_pow_len]; omega

private theorem recordBitLenR_Z (d : ℕ) : recordBitLen specR (.Z, d) = d + 1 := by
  simp [recordBitLen, evalCounterRecord, specR, list_pow_len]
private theorem recordBitLenR_O (d : ℕ) : recordBitLen specR (.O, d) = d + 1 := by
  simp [recordBitLen, evalCounterRecord, specR, list_pow_len]
private theorem recordBitLenR_W (d : ℕ) : recordBitLen specR (.W, d) = 3 * (d + 1) := by
  simp [recordBitLen, evalCounterRecord, specR, list_pow_len]; omega

private theorem stackBitLen_append {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) :
    stackRecordBitLen spec (u ++ v) = stackRecordBitLen spec u + stackRecordBitLen spec v := by
  induction u with
  | nil => simp [stackRecordBitLen]
  | cons x xs ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

private theorem encL_nil : encCounterHalf specL [] = (default : ListBlank (Fin 2)) := rfl
private theorem encL_cons_Z (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.Z, d) :: L) = rep0 (d + 1) (encCounterHalf specL L) := by
  simp [encCounterHalf, evalCounterRecord, specL, list_rep0_append]
private theorem encL_cons_O (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.O, d) :: L) = rep1 (d + 1) (encCounterHalf specL L) := by
  simp [encCounterHalf, evalCounterRecord, specL, list_rep1_append]
private theorem encL_cons_W (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.W, d) :: L) = repW (d + 1) (encCounterHalf specL L) := by
  simp [encCounterHalf, evalCounterRecord, specL, list_repW_append]

private theorem encR_nil : encCounterHalf specR [] = (default : ListBlank (Fin 2)) := rfl
private theorem encR_cons_Z (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.Z, d) :: R) = rep0 (d + 1) (encCounterHalf specR R) := by
  simp [encCounterHalf, evalCounterRecord, specR, list_rep0_append]
private theorem encR_cons_O (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.O, d) :: R) = rep1 (d + 1) (encCounterHalf specR R) := by
  simp [encCounterHalf, evalCounterRecord, specR, list_rep1_append]
private theorem encR_cons_W (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.W, d) :: R) = repW (d + 1) (encCounterHalf specR R) := by
  simp [encCounterHalf, evalCounterRecord, specR, list_repW_append]

private theorem encL_pushOL (cnt : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushOL cnt L) = rep1 cnt (encCounterHalf specL L) := by
  cases cnt with
  | zero => rfl
  | succ k =>
    cases L with
    | nil => simp [pushOL, encL_cons_O, encL_nil]
    | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | O =>
        simp only [pushOL, encL_cons_O]
        rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, rep1_add]
      | Z => simp [pushOL, encL_cons_O]
      | W => simp [pushOL, encL_cons_O]

private theorem encL_pushWL (cnt : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushWL cnt L) = repW cnt (encCounterHalf specL L) := by
  cases cnt with
  | zero => rfl
  | succ k =>
    cases L with
    | nil => simp [pushWL, encL_cons_W, encL_nil]
    | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | W =>
        simp only [pushWL, encL_cons_W]
        rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, repW_add]
      | Z => simp [pushWL, encL_cons_W]
      | O => simp [pushWL, encL_cons_W]

private theorem encL_pushZ1L (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushZ1L L) = (0 : Fin 2) >> encCounterHalf specL L := by
  cases L with
  | nil => simp [pushZ1L, encL_nil, zero_cons_default]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z =>
      simp only [pushZ1L, encL_cons_Z]
      rw [show d + 1 + 1 = 1 + (d + 1) by omega, rep0_add]; rfl
    | W => simp [pushZ1L, encL_cons_Z, rep0]
    | O =>
      cases d with
      | zero => simp [pushZ1L, encL_cons_Z, rep0]
      | succ d1 =>
        cases d1 with
        | zero => simp [pushZ1L, encL_pushWL, encL_cons_O, repW, rep1]
        | succ d2 => simp [pushZ1L, encL_cons_W, encL_cons_O, repW, rep1]

private theorem encL_pushZL (cnt : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushZL cnt L) = rep0 cnt (encCounterHalf specL L) := by
  cases cnt with
  | zero => rfl
  | succ c1 =>
    cases c1 with
    | zero => exact encL_pushZ1L L
    | succ k =>
      dsimp only [pushZL]
      have h1 := encL_pushZ1L L
      cases hz : pushZ1L L with
      | nil =>
        rw [hz, encL_nil] at h1
        change (default : ListBlank (Fin 2)) = rep0 (k + 2) (encCounterHalf specL L)
        rw [show k + 2 = (k + 1) + 1 by omega, ← rep0_succ_right, ← h1, rep0_default]
      | cons r rest =>
        rcases r with ⟨t, d⟩
        rw [hz] at h1
        cases t with
        | Z =>
          change encCounterHalf specL ((.Z, d + k + 1) :: rest) = rep0 (k + 2) (encCounterHalf specL L)
          rw [encL_cons_Z] at h1 ⊢
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, rep0_add, h1, rep0_succ_right]
        | O =>
          change encCounterHalf specL ((.Z, k) :: (.O, d) :: rest) = rep0 (k + 2) (encCounterHalf specL L)
          rw [encL_cons_Z, h1, rep0_succ_right]
        | W =>
          change encCounterHalf specL ((.Z, k) :: (.W, d) :: rest) = rep0 (k + 2) (encCounterHalf specL L)
          rw [encL_cons_Z, h1, rep0_succ_right]

private theorem encR_pushOR (cnt : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushOR cnt R) = rep1 cnt (encCounterHalf specR R) := by
  cases cnt with
  | zero => rfl
  | succ k =>
    cases R with
    | nil => simp [pushOR, encR_cons_O, encR_nil]
    | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | O =>
        simp only [pushOR, encR_cons_O]
        rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, rep1_add]
      | Z => simp [pushOR, encR_cons_O]
      | W => simp [pushOR, encR_cons_O]

private theorem encR_pushWR (cnt : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushWR cnt R) = repW cnt (encCounterHalf specR R) := by
  cases cnt with
  | zero => rfl
  | succ k =>
    cases R with
    | nil => simp [pushWR, encR_cons_W, encR_nil]
    | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | W =>
        simp only [pushWR, encR_cons_W]
        rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, repW_add]
      | Z => simp [pushWR, encR_cons_W]
      | O => simp [pushWR, encR_cons_W]

private theorem encR_pushZ1R (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushZ1R R) = (0 : Fin 2) >> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushZ1R, encR_nil, zero_cons_default]
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z =>
      simp only [pushZ1R, encR_cons_Z]
      rw [show d + 1 + 1 = 1 + (d + 1) by omega, rep0_add]; rfl
    | W => simp [pushZ1R, encR_cons_Z, rep0]
    | O =>
      cases d with
      | zero => simp [pushZ1R, encR_cons_Z, rep0]
      | succ d1 =>
        cases d1 with
        | zero => simp [pushZ1R, encR_pushWR, encR_cons_O, repW, rep1]
        | succ d2 => simp [pushZ1R, encR_cons_W, encR_cons_O, repW, rep1]

private theorem encR_repZOR_append (q : ℕ) (xs : List (TokR × ℕ)) :
    encCounterHalf specR (repZOR q ++ xs) = rep01 q (encCounterHalf specR xs) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    simp only [repZOR, List.cons_append, encR_cons_Z, encR_cons_O, rep0, rep1, ih, rep01]

private theorem encR_push01PairsR (q : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (push01PairsR q R) = rep01 q (encCounterHalf specR R) := by
  cases q with
  | zero => rfl
  | succ k =>
    simp only [push01PairsR, encR_repZOR_append, encR_pushZ1R, encR_pushOR, rep1]
    exact rep01_succ_right k (encCounterHalf specR R)

private theorem encL_tailZL (a : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (tailZL a L) = rep0 a (encCounterHalf specL L) := by
  cases a with | zero => rfl | succ k => exact encL_cons_Z k L

private theorem encL_tailWL (a : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (tailWL a L) = repW a (encCounterHalf specL L) := by
  cases a with | zero => rfl | succ k => exact encL_cons_W k L

private theorem encL_tailOL (a : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (tailOL a L) = rep1 a (encCounterHalf specL L) := by
  cases a with | zero => rfl | succ k => exact encL_cons_O k L

private theorem encR_tailZR (a : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (tailZR a R) = rep0 a (encCounterHalf specR R) := by
  cases a with | zero => rfl | succ k => exact encR_cons_Z k R

private theorem encR_tailWR (a : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (tailWR a R) = repW a (encCounterHalf specR R) := by
  cases a with | zero => rfl | succ k => exact encR_cons_W k R

private theorem encR_tailOR (a : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (tailOR a R) = rep1 a (encCounterHalf specR R) := by
  cases a with | zero => rfl | succ k => exact encR_cons_O k R

/-! ### `validSideL` / `validSideR` Structural Properties, `MergedCounterSide`, `AnchoredCounterSide` -/

private theorem validSideL_tail {r : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validSideL (r :: rest) = true) : validSideL rest = true := by
  cases rest with
  | nil => rfl
  | cons r2 rest2 =>
    rcases r with ⟨t1, d1⟩; rcases r2 with ⟨t2, d2⟩
    cases t1 <;> cases t2
    · simp [validSideL] at h
    · cases d2 with | zero => simpa [validSideL] using h | succ _ => simp [validSideL] at h
    · simpa [validSideL] using h
    · simpa [validSideL] using h
    · simp [validSideL] at h
    · simpa [validSideL] using h
    · simpa [validSideL] using h
    · simpa [validSideL] using h
    · simp [validSideL] at h

private theorem validSideR_tail {r : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : validSideR (r :: rest) = true) : validSideR rest = true := by
  cases rest with
  | nil => rfl
  | cons r2 rest2 =>
    rcases r with ⟨t1, d1⟩; rcases r2 with ⟨t2, d2⟩
    cases t1 <;> cases t2
    · simp [validSideR] at h
    · cases d2 with | zero => simpa [validSideR] using h | succ _ => simp [validSideR] at h
    · simpa [validSideR] using h
    · simpa [validSideR] using h
    · simp [validSideR] at h
    · simpa [validSideR] using h
    · simpa [validSideR] using h
    · simpa [validSideR] using h
    · simp [validSideR] at h

private theorem validSideL_ne_same {t : TokL} {d1 d2 : ℕ} {rest : List (TokL × ℕ)}
    (h : validSideL ((t, d1) :: (t, d2) :: rest) = true) : False := by
  cases t <;> simp [validSideL] at h

private theorem validSideR_ne_same {t : TokR} {d1 d2 : ℕ} {rest : List (TokR × ℕ)}
    (h : validSideR ((t, d1) :: (t, d2) :: rest) = true) : False := by
  cases t <;> simp [validSideR] at h

private theorem validSideL_cons_Z_ne_nil {d : ℕ} (h : validSideL [(.Z, d)] = true) : False := by
  simp [validSideL] at h

private theorem validSideR_cons_Z_ne_nil {d : ℕ} (h : validSideR [(.Z, d)] = true) : False := by
  simp [validSideR] at h

private theorem validSideL_cons_Z_O {d1 d2 : ℕ} {rest : List (TokL × ℕ)}
    (h : validSideL ((.Z, d1) :: (.O, d2) :: rest) = true) : d2 = 0 := by
  cases d2 with | zero => rfl | succ _ => simp [validSideL] at h

private theorem validSideR_cons_Z_O {d1 d2 : ℕ} {rest : List (TokR × ℕ)}
    (h : validSideR ((.Z, d1) :: (.O, d2) :: rest) = true) : d2 = 0 := by
  cases d2 with | zero => rfl | succ _ => simp [validSideR] at h

private theorem validSideL_cons_O_tail_eq {d1 d2 : ℕ} {rest : List (TokL × ℕ)}
    (h : validSideL ((.O, d1) :: rest) = true) : validSideL ((.O, d2) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons r2 rest2 =>
    rcases r2 with ⟨t2, e2⟩
    cases t2 <;> simp only [validSideL] at h ⊢ <;> exact h

private theorem validSideL_cons_W_tail_eq {d1 d2 : ℕ} {rest : List (TokL × ℕ)}
    (h : validSideL ((.W, d1) :: rest) = true) : validSideL ((.W, d2) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons r2 rest2 =>
    rcases r2 with ⟨t2, e2⟩
    cases t2 <;> simp only [validSideL] at h ⊢ <;> exact h

private theorem validSideL_cons_Z_tail_eq {d1 d2 : ℕ} {rest : List (TokL × ℕ)}
    (h : validSideL ((.Z, d1) :: rest) = true) : validSideL ((.Z, d2) :: rest) = true := by
  cases rest with
  | nil => simp [validSideL] at h
  | cons r2 rest2 =>
    rcases r2 with ⟨t2, e2⟩
    cases t2 with
    | Z => simp [validSideL] at h
    | O => cases e2 with | zero => simpa [validSideL] using h | succ _ => simp [validSideL] at h
    | W => simpa [validSideL] using h

private theorem validSideR_cons_O_tail_eq {d1 d2 : ℕ} {rest : List (TokR × ℕ)}
    (h : validSideR ((.O, d1) :: rest) = true) : validSideR ((.O, d2) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons r2 rest2 =>
    rcases r2 with ⟨t2, e2⟩
    cases t2 <;> simp only [validSideR] at h ⊢ <;> exact h

private theorem validSideR_cons_W_tail_eq {d1 d2 : ℕ} {rest : List (TokR × ℕ)}
    (h : validSideR ((.W, d1) :: rest) = true) : validSideR ((.W, d2) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons r2 rest2 =>
    rcases r2 with ⟨t2, e2⟩
    cases t2 <;> simp only [validSideR] at h ⊢ <;> exact h

private theorem validSideR_cons_Z_tail_eq {d1 d2 : ℕ} {rest : List (TokR × ℕ)}
    (h : validSideR ((.Z, d1) :: rest) = true) : validSideR ((.Z, d2) :: rest) = true := by
  cases rest with
  | nil => simp [validSideR] at h
  | cons r2 rest2 =>
    rcases r2 with ⟨t2, e2⟩
    cases t2 with
    | Z => simp [validSideR] at h
    | O => cases e2 with | zero => simpa [validSideR] using h | succ _ => simp [validSideR] at h
    | W => simpa [validSideR] using h

private theorem validSideL_pushOL (cnt : ℕ) {L : List (TokL × ℕ)} (h : validSideL L = true) :
    validSideL (pushOL cnt L) = true := by
  cases cnt with
  | zero => exact h
  | succ k =>
    cases L with
    | nil => rfl
    | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | O => exact validSideL_cons_O_tail_eq h
      | Z => simpa [pushOL, validSideL] using h
      | W => simpa [pushOL, validSideL] using h

private theorem validSideL_pushWL (cnt : ℕ) {L : List (TokL × ℕ)} (h : validSideL L = true) :
    validSideL (pushWL cnt L) = true := by
  cases cnt with
  | zero => exact h
  | succ k =>
    cases L with
    | nil => rfl
    | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | W => exact validSideL_cons_W_tail_eq h
      | Z => simpa [pushWL, validSideL] using h
      | O => simpa [pushWL, validSideL] using h

private theorem validSideL_pushZ1L {L : List (TokL × ℕ)} (h : validSideL L = true) :
    validSideL (pushZ1L L) = true := by
  cases L with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z => exact validSideL_cons_Z_tail_eq h
    | W => exact h
    | O =>
      cases d with
      | zero => exact h
      | succ d1 =>
        cases d1 with
        | zero => exact validSideL_pushWL 1 (validSideL_tail h)
        | succ d2 =>
          change validSideL ((.W, 0) :: (.O, d2) :: rest) = true
          exact validSideL_cons_O_tail_eq h

private theorem pushZ1L_ne_O (L : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    pushZ1L L ≠ (.O, d) :: rest := by
  cases L with
  | nil => simp [pushZ1L]
  | cons r rs =>
    rcases r with ⟨t, e⟩
    cases t with
    | Z => simp [pushZ1L]
    | W => simp [pushZ1L]
    | O =>
      cases e with
      | zero => simp [pushZ1L]
      | succ e1 =>
        cases e1 with
        | zero =>
          dsimp only [pushZ1L, pushWL]
          cases rs with
          | nil => simp
          | cons r2 rs2 => rcases r2 with ⟨t2, e2⟩; cases t2 <;> simp
        | succ e2 => simp [pushZ1L]

private theorem validSideL_pushZL (cnt : ℕ) {L : List (TokL × ℕ)} (h : validSideL L = true) :
    validSideL (pushZL cnt L) = true := by
  cases cnt with
  | zero => exact h
  | succ c1 =>
    cases c1 with
    | zero => exact validSideL_pushZ1L h
    | succ k =>
      dsimp only [pushZL]
      have hz := validSideL_pushZ1L h
      cases hq : pushZ1L L with
      | nil => rfl
      | cons r rest =>
        rw [hq] at hz
        rcases r with ⟨t, d⟩
        cases t with
        | Z => exact validSideL_cons_Z_tail_eq hz
        | O => exact absurd hq (pushZ1L_ne_O L d rest)
        | W => exact hz

private theorem validSideR_pushOR (cnt : ℕ) {R : List (TokR × ℕ)} (h : validSideR R = true) :
    validSideR (pushOR cnt R) = true := by
  cases cnt with
  | zero => exact h
  | succ k =>
    cases R with
    | nil => rfl
    | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | O => exact validSideR_cons_O_tail_eq h
      | Z => simpa [pushOR, validSideR] using h
      | W => simpa [pushOR, validSideR] using h

private theorem validSideR_pushWR (cnt : ℕ) {R : List (TokR × ℕ)} (h : validSideR R = true) :
    validSideR (pushWR cnt R) = true := by
  cases cnt with
  | zero => exact h
  | succ k =>
    cases R with
    | nil => rfl
    | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | W => exact validSideR_cons_W_tail_eq h
      | Z => simpa [pushWR, validSideR] using h
      | O => simpa [pushWR, validSideR] using h

private theorem validSideR_pushZ1R {R : List (TokR × ℕ)} (h : validSideR R = true) :
    validSideR (pushZ1R R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z => exact validSideR_cons_Z_tail_eq h
    | W => exact h
    | O =>
      cases d with
      | zero => exact h
      | succ d1 =>
        cases d1 with
        | zero => exact validSideR_pushWR 1 (validSideR_tail h)
        | succ d2 =>
          change validSideR ((.W, 0) :: (.O, d2) :: rest) = true
          exact validSideR_cons_O_tail_eq h

private theorem pushZ1R_ne_O (R : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    pushZ1R R ≠ (.O, d) :: rest := by
  cases R with
  | nil => simp [pushZ1R]
  | cons r rs =>
    rcases r with ⟨t, e⟩
    cases t with
    | Z => simp [pushZ1R]
    | W => simp [pushZ1R]
    | O =>
      cases e with
      | zero => simp [pushZ1R]
      | succ e1 =>
        cases e1 with
        | zero =>
          dsimp only [pushZ1R, pushWR]
          cases rs with
          | nil => simp
          | cons r2 rs2 => rcases r2 with ⟨t2, e2⟩; cases t2 <;> simp
        | succ e2 => simp [pushZ1R]

private theorem validSideR_repZOR_append (q : ℕ) {xs : List (TokR × ℕ)}
    (h : validSideR xs = true) (hne : xs ≠ []) (hno : ∀ d rs, xs ≠ (.O, d) :: rs) :
    validSideR (repZOR q ++ xs) = true := by
  induction q with
  | zero => exact h
  | succ k ih =>
    cases k with
    | zero =>
      cases xs with
      | nil => exact absurd rfl hne
      | cons r rs =>
        rcases r with ⟨t, d⟩
        cases t with
        | O => exact absurd rfl (hno d rs)
        | Z => simpa [repZOR, validSideR] using h
        | W => simpa [repZOR, validSideR] using h
    | succ k' =>
      change validSideR ((.Z, 0) :: (.O, 0) :: (repZOR (k' + 1) ++ xs)) = true
      exact ih

private theorem validSideR_push01PairsR (q : ℕ) {R : List (TokR × ℕ)} (h : validSideR R = true) :
    validSideR (push01PairsR q R) = true := by
  cases q with
  | zero => exact h
  | succ k =>
    apply validSideR_repZOR_append k (validSideR_pushZ1R (validSideR_pushOR 1 h))
    · cases R with
      | nil => simp [pushOR, pushZ1R]
      | cons r rs =>
        rcases r with ⟨t, d⟩
        cases t with
        | Z => simp [pushOR, pushZ1R]
        | W => simp [pushOR, pushZ1R]
        | O =>
          cases d with
          | zero =>
            dsimp only [pushOR, pushZ1R, pushWR]
            cases rs with
            | nil => simp
            | cons r2 rs2 => rcases r2 with ⟨t2, e2⟩; cases t2 <;> simp
          | succ _ => simp [pushOR, pushZ1R]
    · exact pushZ1R_ne_O (pushOR 1 R)

private theorem validSideL_tailZL {d e : ℕ} {Lt : List (TokL × ℕ)}
    (h : validSideL ((.Z, d) :: Lt) = true) : validSideL (tailZL e Lt) = true := by
  cases e with | zero => exact validSideL_tail h | succ _ => exact validSideL_cons_Z_tail_eq h

private theorem validSideL_tailWL {d e : ℕ} {Lt : List (TokL × ℕ)}
    (h : validSideL ((.W, d) :: Lt) = true) : validSideL (tailWL e Lt) = true := by
  cases e with | zero => exact validSideL_tail h | succ _ => exact validSideL_cons_W_tail_eq h

private theorem validSideL_tailOL {d e : ℕ} {Lt : List (TokL × ℕ)}
    (h : validSideL ((.O, d) :: Lt) = true) : validSideL (tailOL e Lt) = true := by
  cases e with | zero => exact validSideL_tail h | succ _ => exact validSideL_cons_O_tail_eq h

private theorem validSideR_tailZR {d e : ℕ} {Rt : List (TokR × ℕ)}
    (h : validSideR ((.Z, d) :: Rt) = true) : validSideR (tailZR e Rt) = true := by
  cases e with | zero => exact validSideR_tail h | succ _ => exact validSideR_cons_Z_tail_eq h

private theorem validSideR_tailWR {d e : ℕ} {Rt : List (TokR × ℕ)}
    (h : validSideR ((.W, d) :: Rt) = true) : validSideR (tailWR e Rt) = true := by
  cases e with | zero => exact validSideR_tail h | succ _ => exact validSideR_cons_W_tail_eq h

private theorem validSideR_tailOR {d e : ℕ} {Rt : List (TokR × ℕ)}
    (h : validSideR ((.O, d) :: Rt) = true) : validSideR (tailOR e Rt) = true := by
  cases e with | zero => exact validSideR_tail h | succ _ => exact validSideR_cons_O_tail_eq h

private theorem mergedL_of_valid : ∀ L, validSideL L = true → MergedCounterSide specL L
  | [], _ => trivial
  | [(t, d)], _ => by intro hs; cases t <;> simp [specL] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
    have hne : t₁ ≠ t₂ := fun heq => by subst heq; exact validSideL_ne_same hv
    refine ⟨fun hs => by cases t₁ <;> simp [specL] at hs,
            fun hs => by cases t₁ <;> simp [specL] at hs,
            ?_, ?_, mergedL_of_valid ((t₂, d₂) :: rest) (validSideL_tail hv)⟩
    · intro ⟨_, _, _, _, _, hbody⟩; cases t₁ <;> cases t₂ <;> simp [specL] at hne hbody
    · cases rest with
      | nil => trivial
      | cons r3 rest3 =>
        rcases r3 with ⟨t₃, _⟩
        intro ⟨_, _, _, _, _, _, hc1, _⟩
        cases t₁ <;> cases t₂ <;> simp [specL] at hne hc1

private theorem mergedR_of_valid : ∀ R, validSideR R = true → MergedCounterSide specR R
  | [], _ => trivial
  | [(t, d)], _ => by intro hs; cases t <;> simp [specR] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
    have hne : t₁ ≠ t₂ := fun heq => by subst heq; exact validSideR_ne_same hv
    refine ⟨fun hs => by cases t₁ <;> simp [specR] at hs,
            fun hs => by cases t₁ <;> simp [specR] at hs,
            ?_, ?_, mergedR_of_valid ((t₂, d₂) :: rest) (validSideR_tail hv)⟩
    · intro ⟨_, _, _, _, _, hbody⟩; cases t₁ <;> cases t₂ <;> simp [specR] at hne hbody
    · cases rest with
      | nil => trivial
      | cons r3 rest3 =>
        rcases r3 with ⟨t₃, _⟩
        intro ⟨_, _, _, _, _, _, hc1, _⟩
        cases t₁ <;> cases t₂ <;> simp [specR] at hne hc1

private theorem mem_pow_succ {x : Fin 2} {w : List (Fin 2)} (hx : x ∈ w) (d : ℕ) : x ∈ w ^ (d + 1) :=
  List.mem_append_left _ hx

private theorem anchoredL_of_valid : ∀ L, validSideL L = true → AnchoredCounterSide specL L
  | [], _ => trivial
  | [(.Z, _)], hv => by simp [validSideL] at hv
  | [(.O, d)], _ => ⟨1, by simp only [evalCounterRecord, specL, Nat.one_mul, List.nil_append, List.append_nil]; exact mem_pow_succ (by decide) d, by decide⟩
  | [(.W, d)], _ => ⟨1, by simp only [evalCounterRecord, specL, Nat.one_mul, List.nil_append, List.append_nil]; exact mem_pow_succ (by decide) d, by decide⟩
  | _ :: r₂ :: rest, hv => anchoredL_of_valid (r₂ :: rest) (validSideL_tail hv)

private theorem anchoredR_of_valid : ∀ R, validSideR R = true → AnchoredCounterSide specR R
  | [], _ => trivial
  | [(.Z, _)], hv => by simp [validSideR] at hv
  | [(.O, d)], _ => ⟨1, by simp only [evalCounterRecord, specR, Nat.one_mul, List.nil_append, List.append_nil]; exact mem_pow_succ (by decide) d, by decide⟩
  | [(.W, d)], _ => ⟨1, by simp only [evalCounterRecord, specR, Nat.one_mul, List.nil_append, List.append_nil]; exact mem_pow_succ (by decide) d, by decide⟩
  | _ :: r₂ :: rest, hv => anchoredR_of_valid (r₂ :: rest) (validSideR_tail hv)

theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨mergedL_of_valid s.L hv.1.1, mergedR_of_valid s.R hv.1.2,
         anchoredL_of_valid s.L hv.1.1, anchoredR_of_valid s.R hv.1.2⟩

/-! ### Global Injectivity of `evalListCounterCfg` on `validState` -/

private theorem rep0_eq_default_imp : ∀ n (t : ListBlank (Fin 2)), rep0 n t = default → t = default
  | 0, _, h => h
  | k + 1, t, h => rep0_eq_default_imp k t (by have := congrArg ListBlank.tail h; simpa [rep0, tail_default_eq] using this)

private theorem rep0_inj_of_head_one : ∀ a b (s t : ListBlank (Fin 2)),
    s.head = 1 → t.head = 1 → rep0 a s = rep0 b t → a = b ∧ s = t
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, _ + 1, _, _, hs, _, h => by have hh := congrArg ListBlank.head h; simp [rep0, hs] at hh
  | _ + 1, 0, _, _, _, ht, h => by have hh := congrArg ListBlank.head h; simp [rep0, ht] at hh
  | a + 1, b + 1, s, t, hs, ht, h => by
    have htl := congrArg ListBlank.tail h; simp [rep0] at htl
    obtain ⟨hab, hst⟩ := rep0_inj_of_head_one a b s t hs ht htl
    exact ⟨congrArg Nat.succ hab, hst⟩

private theorem rep1_inj_of_head_zero : ∀ a b (s t : ListBlank (Fin 2)),
    s.head = 0 → t.head = 0 → rep1 a s = rep1 b t → a = b ∧ s = t
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, _ + 1, _, _, hs, _, h => by have hh := congrArg ListBlank.head h; simp [rep1, hs] at hh
  | _ + 1, 0, _, _, _, ht, h => by have hh := congrArg ListBlank.head h; simp [rep1, ht] at hh
  | a + 1, b + 1, s, t, hs, ht, h => by
    have htl := congrArg ListBlank.tail h; simp [rep1] at htl
    obtain ⟨hab, hst⟩ := rep1_inj_of_head_zero a b s t hs ht htl
    exact ⟨congrArg Nat.succ hab, hst⟩

private theorem encL_head_zero_of_ne_O : ∀ L, (∀ d rest, L ≠ (.O, d) :: rest) →
    (encCounterHalf specL L).head = 0
  | [], _ => head_default_zero
  | (.Z, _) :: _, _ => by rw [encL_cons_Z]; exact ListBlank.head_cons _ _
  | (.W, _) :: _, _ => by rw [encL_cons_W]; exact ListBlank.head_cons _ _
  | (.O, d) :: rest, hne => absurd rfl (hne d rest)

private theorem encR_head_zero_of_ne_O : ∀ R, (∀ d rest, R ≠ (.O, d) :: rest) →
    (encCounterHalf specR R).head = 0
  | [], _ => head_default_zero
  | (.Z, _) :: _, _ => by rw [encR_cons_Z]; exact ListBlank.head_cons _ _
  | (.W, _) :: _, _ => by rw [encR_cons_W]; exact ListBlank.head_cons _ _
  | (.O, d) :: rest, hne => absurd rfl (hne d rest)

private theorem encL_ne_default : ∀ L, validSideL L = true → L ≠ [] →
    encCounterHalf specL L ≠ (default : ListBlank (Fin 2))
  | [], _, hne => absurd rfl hne
  | (.O, _) :: _, _, _ => fun h => by
    have hh := congrArg ListBlank.head h; rw [encL_cons_O, head_default_zero] at hh
    simp [rep1] at hh
  | (.W, _) :: _, _, _ => fun h => by
    have ht := congrArg (fun x => x.tail.head) h
    rw [encL_cons_W] at ht; simp [repW, tail_default_eq, head_default_zero] at ht
  | (.Z, d) :: rest, hv, _ => fun h => by
    cases rest with
    | nil => exact validSideL_cons_Z_ne_nil hv
    | cons r2 rs2 =>
      rw [encL_cons_Z] at h
      exact encL_ne_default (r2 :: rs2) (validSideL_tail hv) (by simp) (rep0_eq_default_imp (d + 1) _ h)

private theorem encR_ne_default : ∀ R, validSideR R = true → R ≠ [] →
    encCounterHalf specR R ≠ (default : ListBlank (Fin 2))
  | [], _, hne => absurd rfl hne
  | (.O, _) :: _, _, _ => fun h => by
    have hh := congrArg ListBlank.head h; rw [encR_cons_O, head_default_zero] at hh
    simp [rep1] at hh
  | (.W, _) :: _, _, _ => fun h => by
    have ht := congrArg (fun x => x.tail.head) h
    rw [encR_cons_W] at ht; simp [repW, tail_default_eq, head_default_zero] at ht
  | (.Z, d) :: rest, hv, _ => fun h => by
    cases rest with
    | nil => exact validSideR_cons_Z_ne_nil hv
    | cons r2 rs2 =>
      rw [encR_cons_Z] at h
      exact encR_ne_default (r2 :: rs2) (validSideR_tail hv) (by simp) (rep0_eq_default_imp (d + 1) _ h)

private theorem encL_not_011_of_Z {a : ℕ} {L : List (TokL × ℕ)} (hv : validSideL ((.Z, a) :: L) = true)
    (t : ListBlank (Fin 2)) (h : encCounterHalf specL ((.Z, a) :: L) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t) : False := by
  cases a with
  | succ a' =>
    have h1 := congrArg (fun x => x.tail.head) h
    rw [encL_cons_Z] at h1; simp [rep0] at h1
  | zero =>
    cases L with
    | nil => exact validSideL_cons_Z_ne_nil hv
    | cons r2 L2 =>
      rcases r2 with ⟨t2, e2⟩
      cases t2 with
      | Z => exact validSideL_ne_same hv
      | W =>
        have h1 := congrArg (fun x => x.tail.head) h
        rw [encL_cons_Z, encL_cons_W] at h1; simp [rep0, repW] at h1
      | O =>
        have he0 : e2 = 0 := validSideL_cons_Z_O hv
        subst he0
        have hL2 : (encCounterHalf specL L2).head = 0 := encL_head_zero_of_ne_O L2 (fun d rs hEq => by
          subst hEq; exact validSideL_ne_same (validSideL_tail hv))
        have h2 := congrArg (fun x => x.tail.tail.head) h
        rw [encL_cons_Z, encL_cons_O] at h2; simp [rep0, rep1, hL2] at h2

private theorem encR_not_011_of_Z {a : ℕ} {R : List (TokR × ℕ)} (hv : validSideR ((.Z, a) :: R) = true)
    (t : ListBlank (Fin 2)) (h : encCounterHalf specR ((.Z, a) :: R) = (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t) : False := by
  cases a with
  | succ a' =>
    have h1 := congrArg (fun x => x.tail.head) h
    rw [encR_cons_Z] at h1; simp [rep0] at h1
  | zero =>
    cases R with
    | nil => exact validSideR_cons_Z_ne_nil hv
    | cons r2 R2 =>
      rcases r2 with ⟨t2, e2⟩
      cases t2 with
      | Z => exact validSideR_ne_same hv
      | W =>
        have h1 := congrArg (fun x => x.tail.head) h
        rw [encR_cons_Z, encR_cons_W] at h1; simp [rep0, repW] at h1
      | O =>
        have he0 : e2 = 0 := validSideR_cons_Z_O hv
        subst he0
        have hR2 : (encCounterHalf specR R2).head = 0 := encR_head_zero_of_ne_O R2 (fun d rs hEq => by
          subst hEq; exact validSideR_ne_same (validSideR_tail hv))
        have h2 := congrArg (fun x => x.tail.tail.head) h
        rw [encR_cons_Z, encR_cons_O] at h2; simp [rep0, rep1, hR2] at h2

private theorem encL_not_011_of_ne_W : ∀ L, validSideL L = true → (∀ d rs, L ≠ (.W, d) :: rs) →
    ∀ t : ListBlank (Fin 2), encCounterHalf specL L ≠ (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t
  | [], _, _, t, h => by
    have h1 := congrArg (fun x => x.tail.head) h
    simp [encL_nil, tail_default_eq, head_default_zero] at h1
  | (.O, _) :: _, _, _, t, h => by
    have h0 := congrArg ListBlank.head h; rw [encL_cons_O] at h0; simp [rep1] at h0
  | (.W, d) :: rs, _, hne, _, _ => absurd rfl (hne d rs)
  | (.Z, a) :: rs, hv, _, t, h => encL_not_011_of_Z hv t h

private theorem encR_not_011_of_ne_W : ∀ R, validSideR R = true → (∀ d rs, R ≠ (.W, d) :: rs) →
    ∀ t : ListBlank (Fin 2), encCounterHalf specR R ≠ (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t
  | [], _, _, t, h => by
    have h1 := congrArg (fun x => x.tail.head) h
    simp [encR_nil, tail_default_eq, head_default_zero] at h1
  | (.O, _) :: _, _, _, t, h => by
    have h0 := congrArg ListBlank.head h; rw [encR_cons_O] at h0; simp [rep1] at h0
  | (.W, d) :: rs, _, hne, _, _ => absurd rfl (hne d rs)
  | (.Z, a) :: rs, hv, _, t, h => encR_not_011_of_Z hv t h

private theorem repW_inj_of_ne_011 : ∀ a b (s t : ListBlank (Fin 2)),
    (∀ u, s ≠ (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> u) →
    (∀ u, t ≠ (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> u) →
    repW a s = repW b t → a = b ∧ s = t
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, b + 1, _, _, hs, _, h => absurd h (hs _)
  | a + 1, 0, _, _, _, ht, h => absurd h.symm (ht _)
  | a + 1, b + 1, s, t, hs, ht, h => by
    have h3 := congrArg (fun x => x.tail.tail.tail) h
    simp only [repW, ListBlank.tail_cons] at h3
    obtain ⟨hab, hst⟩ := repW_inj_of_ne_011 a b s t hs ht h3
    exact ⟨congrArg Nat.succ hab, hst⟩

theorem encL_injective : ∀ L₁ L₂, validSideL L₁ = true → validSideL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], r :: L₂, _, hv₂, h => absurd h.symm (encL_ne_default (r :: L₂) hv₂ (by simp))
  | r :: L₁, [], hv₁, _, h => absurd h (encL_ne_default (r :: L₁) hv₁ (by simp))
  | (.O, _) :: _, (.Z, _) :: _, _, _, h => by
    have hh := congrArg ListBlank.head h; rw [encL_cons_O, encL_cons_Z] at hh; simp [rep1, rep0] at hh
  | (.Z, _) :: _, (.O, _) :: _, _, _, h => by
    have hh := congrArg ListBlank.head h; rw [encL_cons_Z, encL_cons_O] at hh; simp [rep0, rep1] at hh
  | (.O, _) :: _, (.W, _) :: _, _, _, h => by
    have hh := congrArg ListBlank.head h; rw [encL_cons_O, encL_cons_W] at hh; simp [rep1, repW] at hh
  | (.W, _) :: _, (.O, _) :: _, _, _, h => by
    have hh := congrArg ListBlank.head h; rw [encL_cons_W, encL_cons_O] at hh; simp [repW, rep1] at hh
  | (.Z, _) :: _, (.W, _) :: _, hv₁, _, h => by
    rw [encL_cons_W, repW] at h; exact absurd h (encL_not_011_of_Z hv₁ _)
  | (.W, _) :: _, (.Z, _) :: _, _, hv₂, h => by
    rw [encL_cons_W, repW] at h; exact absurd h.symm (encL_not_011_of_Z hv₂ _)
  | (.O, a) :: L₁, (.O, b) :: L₂, hv₁, hv₂, h => by
    have hs₁ : (encCounterHalf specL L₁).head = 0 := encL_head_zero_of_ne_O L₁ (fun d rs heq => by subst heq; exact validSideL_ne_same hv₁)
    have hs₂ : (encCounterHalf specL L₂).head = 0 := encL_head_zero_of_ne_O L₂ (fun d rs heq => by subst heq; exact validSideL_ne_same hv₂)
    rw [encL_cons_O, encL_cons_O] at h
    obtain ⟨hab, htl⟩ := rep1_inj_of_head_zero (a + 1) (b + 1) _ _ hs₁ hs₂ h
    rw [Nat.succ.inj hab, encL_injective L₁ L₂ (validSideL_tail hv₁) (validSideL_tail hv₂) htl]
  | (.W, a) :: L₁, (.W, b) :: L₂, hv₁, hv₂, h => by
    have hs₁ := encL_not_011_of_ne_W L₁ (validSideL_tail hv₁) (fun d rs heq => by subst heq; exact validSideL_ne_same hv₁)
    have hs₂ := encL_not_011_of_ne_W L₂ (validSideL_tail hv₂) (fun d rs heq => by subst heq; exact validSideL_ne_same hv₂)
    rw [encL_cons_W, encL_cons_W] at h
    obtain ⟨hab, htl⟩ := repW_inj_of_ne_011 (a + 1) (b + 1) _ _ hs₁ hs₂ h
    rw [Nat.succ.inj hab, encL_injective L₁ L₂ (validSideL_tail hv₁) (validSideL_tail hv₂) htl]
  | (.Z, a) :: [], (.Z, _) :: _, hv₁, _, _ => by simp [validSideL] at hv₁
  | (.Z, _) :: _ :: _, (.Z, _) :: [], _, hv₂, _ => by simp [validSideL] at hv₂
  | (.Z, a) :: (t1, e1) :: rs1, (.Z, b) :: (t2, e2) :: rs2, hv₁, hv₂, h => by
    cases t1 with
    | Z => exact absurd hv₁ validSideL_ne_same
    | O =>
      have he1 : e1 = 0 := validSideL_cons_Z_O hv₁; subst he1
      cases t2 with
      | Z => exact absurd hv₂ validSideL_ne_same
      | O =>
        have he2 : e2 = 0 := validSideL_cons_Z_O hv₂; subst he2
        rw [encL_cons_Z, encL_cons_Z] at h
        have hs1 : (encCounterHalf specL ((.O, 0) :: rs1)).head = 1 := by rw [encL_cons_O]; exact ListBlank.head_cons _ _
        have hs2 : (encCounterHalf specL ((.O, 0) :: rs2)).head = 1 := by rw [encL_cons_O]; exact ListBlank.head_cons _ _
        obtain ⟨hab, htl⟩ := rep0_inj_of_head_one (a + 1) (b + 1) _ _ hs1 hs2 h
        have hrec := encL_injective ((.O, 0) :: rs1) ((.O, 0) :: rs2) (validSideL_tail hv₁) (validSideL_tail hv₂) htl
        rw [Nat.succ.inj hab]; exact congrArg (List.cons (.Z, b)) hrec
      | W =>
        rw [encL_cons_Z, encL_cons_Z, encL_cons_O, encL_cons_W, repW, rep1, rep1, rep0_succ_right] at h
        obtain ⟨_, htl⟩ := rep0_inj_of_head_one (a + 1) (b + 2) _ _ (ListBlank.head_cons _ _) (ListBlank.head_cons _ _) h
        have h1 := congrArg (fun x => x.tail.head) htl
        have hrs1 : (encCounterHalf specL rs1).head = 0 := encL_head_zero_of_ne_O rs1 (fun d u heq => by subst heq; exact validSideL_ne_same (validSideL_tail hv₁))
        simp [hrs1] at h1
    | W =>
      cases t2 with
      | Z => exact absurd hv₂ validSideL_ne_same
      | O =>
        have he2 : e2 = 0 := validSideL_cons_Z_O hv₂; subst he2
        rw [encL_cons_Z, encL_cons_Z, encL_cons_W, encL_cons_O, repW, rep1, rep1, rep0_succ_right] at h
        obtain ⟨_, htl⟩ := rep0_inj_of_head_one (a + 2) (b + 1) _ _ (ListBlank.head_cons _ _) (ListBlank.head_cons _ _) h
        have h1 := congrArg (fun x => x.tail.head) htl
        have hrs2 : (encCounterHalf specL rs2).head = 0 := encL_head_zero_of_ne_O rs2 (fun d u heq => by subst heq; exact validSideL_ne_same (validSideL_tail hv₂))
        simp [hrs2] at h1
      | W =>
        rw [encL_cons_Z, encL_cons_Z, encL_cons_W, encL_cons_W, repW, repW, rep0_succ_right, rep0_succ_right] at h
        obtain ⟨hab, htl⟩ := rep0_inj_of_head_one (a + 2) (b + 2) _ _ (ListBlank.head_cons _ _) (ListBlank.head_cons _ _) h
        have ha : a = b := by omega
        have hW : encCounterHalf specL ((.W, e1) :: rs1) = encCounterHalf specL ((.W, e2) :: rs2) := by
          rw [encL_cons_W, encL_cons_W, repW, repW, htl]
        have hrec := encL_injective ((.W, e1) :: rs1) ((.W, e2) :: rs2) (validSideL_tail hv₁) (validSideL_tail hv₂) hW
        rw [ha]; exact congrArg (List.cons (.Z, b)) hrec
termination_by L₁ _ _ _ _ => L₁.length

theorem encR_injective : ∀ R₁ R₂, validSideR R₁ = true → validSideR R₂ = true →
    encCounterHalf specR R₁ = encCounterHalf specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], r :: R₂, _, hv₂, h => absurd h.symm (encR_ne_default (r :: R₂) hv₂ (by simp))
  | r :: R₁, [], hv₁, _, h => absurd h (encR_ne_default (r :: R₁) hv₁ (by simp))
  | (.O, _) :: _, (.Z, _) :: _, _, _, h => by
    have hh := congrArg ListBlank.head h; rw [encR_cons_O, encR_cons_Z] at hh; simp [rep1, rep0] at hh
  | (.Z, _) :: _, (.O, _) :: _, _, _, h => by
    have hh := congrArg ListBlank.head h; rw [encR_cons_Z, encR_cons_O] at hh; simp [rep0, rep1] at hh
  | (.O, _) :: _, (.W, _) :: _, _, _, h => by
    have hh := congrArg ListBlank.head h; rw [encR_cons_O, encR_cons_W] at hh; simp [rep1, repW] at hh
  | (.W, _) :: _, (.O, _) :: _, _, _, h => by
    have hh := congrArg ListBlank.head h; rw [encR_cons_W, encR_cons_O] at hh; simp [repW, rep1] at hh
  | (.Z, _) :: _, (.W, _) :: _, hv₁, _, h => by
    rw [encR_cons_W, repW] at h; exact absurd h (encR_not_011_of_Z hv₁ _)
  | (.W, _) :: _, (.Z, _) :: _, _, hv₂, h => by
    rw [encR_cons_W, repW] at h; exact absurd h.symm (encR_not_011_of_Z hv₂ _)
  | (.O, a) :: R₁, (.O, b) :: R₂, hv₁, hv₂, h => by
    have hs₁ : (encCounterHalf specR R₁).head = 0 := encR_head_zero_of_ne_O R₁ (fun d rs heq => by subst heq; exact validSideR_ne_same hv₁)
    have hs₂ : (encCounterHalf specR R₂).head = 0 := encR_head_zero_of_ne_O R₂ (fun d rs heq => by subst heq; exact validSideR_ne_same hv₂)
    rw [encR_cons_O, encR_cons_O] at h
    obtain ⟨hab, htl⟩ := rep1_inj_of_head_zero (a + 1) (b + 1) _ _ hs₁ hs₂ h
    rw [Nat.succ.inj hab, encR_injective R₁ R₂ (validSideR_tail hv₁) (validSideR_tail hv₂) htl]
  | (.W, a) :: R₁, (.W, b) :: R₂, hv₁, hv₂, h => by
    have hs₁ := encR_not_011_of_ne_W R₁ (validSideR_tail hv₁) (fun d rs heq => by subst heq; exact validSideR_ne_same hv₁)
    have hs₂ := encR_not_011_of_ne_W R₂ (validSideR_tail hv₂) (fun d rs heq => by subst heq; exact validSideR_ne_same hv₂)
    rw [encR_cons_W, encR_cons_W] at h
    obtain ⟨hab, htl⟩ := repW_inj_of_ne_011 (a + 1) (b + 1) _ _ hs₁ hs₂ h
    rw [Nat.succ.inj hab, encR_injective R₁ R₂ (validSideR_tail hv₁) (validSideR_tail hv₂) htl]
  | (.Z, a) :: [], (.Z, _) :: _, hv₁, _, _ => by simp [validSideR] at hv₁
  | (.Z, _) :: _ :: _, (.Z, _) :: [], _, hv₂, _ => by simp [validSideR] at hv₂
  | (.Z, a) :: (t1, e1) :: rs1, (.Z, b) :: (t2, e2) :: rs2, hv₁, hv₂, h => by
    cases t1 with
    | Z => exact absurd hv₁ validSideR_ne_same
    | O =>
      have he1 : e1 = 0 := validSideR_cons_Z_O hv₁; subst he1
      cases t2 with
      | Z => exact absurd hv₂ validSideR_ne_same
      | O =>
        have he2 : e2 = 0 := validSideR_cons_Z_O hv₂; subst he2
        rw [encR_cons_Z, encR_cons_Z] at h
        have hs1 : (encCounterHalf specR ((.O, 0) :: rs1)).head = 1 := by rw [encR_cons_O]; exact ListBlank.head_cons _ _
        have hs2 : (encCounterHalf specR ((.O, 0) :: rs2)).head = 1 := by rw [encR_cons_O]; exact ListBlank.head_cons _ _
        obtain ⟨hab, htl⟩ := rep0_inj_of_head_one (a + 1) (b + 1) _ _ hs1 hs2 h
        have hrec := encR_injective ((.O, 0) :: rs1) ((.O, 0) :: rs2) (validSideR_tail hv₁) (validSideR_tail hv₂) htl
        rw [Nat.succ.inj hab]; exact congrArg (List.cons (.Z, b)) hrec
      | W =>
        rw [encR_cons_Z, encR_cons_Z, encR_cons_O, encR_cons_W, repW, rep1, rep1, rep0_succ_right] at h
        obtain ⟨_, htl⟩ := rep0_inj_of_head_one (a + 1) (b + 2) _ _ (ListBlank.head_cons _ _) (ListBlank.head_cons _ _) h
        have h1 := congrArg (fun x => x.tail.head) htl
        have hrs1 : (encCounterHalf specR rs1).head = 0 := encR_head_zero_of_ne_O rs1 (fun d u heq => by subst heq; exact validSideR_ne_same (validSideR_tail hv₁))
        simp [hrs1] at h1
    | W =>
      cases t2 with
      | Z => exact absurd hv₂ validSideR_ne_same
      | O =>
        have he2 : e2 = 0 := validSideR_cons_Z_O hv₂; subst he2
        rw [encR_cons_Z, encR_cons_Z, encR_cons_W, encR_cons_O, repW, rep1, rep1, rep0_succ_right] at h
        obtain ⟨_, htl⟩ := rep0_inj_of_head_one (a + 2) (b + 1) _ _ (ListBlank.head_cons _ _) (ListBlank.head_cons _ _) h
        have h1 := congrArg (fun x => x.tail.head) htl
        have hrs2 : (encCounterHalf specR rs2).head = 0 := encR_head_zero_of_ne_O rs2 (fun d u heq => by subst heq; exact validSideR_ne_same (validSideR_tail hv₂))
        simp [hrs2] at h1
      | W =>
        rw [encR_cons_Z, encR_cons_Z, encR_cons_W, encR_cons_W, repW, repW, rep0_succ_right, rep0_succ_right] at h
        obtain ⟨hab, htl⟩ := rep0_inj_of_head_one (a + 2) (b + 2) _ _ (ListBlank.head_cons _ _) (ListBlank.head_cons _ _) h
        have ha : a = b := by omega
        have hW : encCounterHalf specR ((.W, e1) :: rs1) = encCounterHalf specR ((.W, e2) :: rs2) := by
          rw [encR_cons_W, encR_cons_W, repW, repW, htl]
        have hrec := encR_injective ((.W, e1) :: rs1) ((.W, e2) :: rs2) (validSideR_tail hv₁) (validSideR_tail hv₂) hW
        rw [ha]; exact congrArg (List.cons (.Z, b)) hrec
termination_by R₁ _ _ _ _ => R₁.length

private theorem headLeft_inj {q₁ q₂ : Fin 6} {l₁ l₂ r₁ r₂ : ListBlank (Fin 2)}
    (h : (l₁ <{{q₁}} r₁) = (l₂ <{{q₂}} r₂)) : q₁ = q₂ ∧ l₁ = l₂ ∧ r₁ = r₂ := by
  have hq : some q₁ = some q₂ := congrArg Cfg.q h
  have ht : (⟨l₁.head, l₁.tail, r₁⟩ : Tape (Fin 2)) = ⟨l₂.head, l₂.tail, r₂⟩ := congrArg Cfg.tape h
  have hhd : l₁.head = l₂.head := congrArg Tape.head ht
  have htl : l₁.tail = l₂.tail := congrArg Tape.left ht
  have hl : l₁ = l₂ := by rw [← ListBlank.cons_head_tail l₁, ← ListBlank.cons_head_tail l₂, hhd, htl]
  exact ⟨Option.some.inj hq, hl, congrArg Tape.right ht⟩

private theorem headRight_inj {q₁ q₂ : Fin 6} {l₁ l₂ r₁ r₂ : ListBlank (Fin 2)}
    (h : (l₁ {{q₁}}> r₁) = (l₂ {{q₂}}> r₂)) : q₁ = q₂ ∧ l₁ = l₂ ∧ r₁ = r₂ := by
  have hq : some q₁ = some q₂ := congrArg Cfg.q h
  have ht : (⟨r₁.head, l₁, r₁.tail⟩ : Tape (Fin 2)) = ⟨r₂.head, l₂, r₂.tail⟩ := congrArg Cfg.tape h
  have hhd : r₁.head = r₂.head := congrArg Tape.head ht
  have htl : r₁.tail = r₂.tail := congrArg Tape.right ht
  have hr : r₁ = r₂ := by rw [← ListBlank.cons_head_tail r₁, ← ListBlank.cons_head_tail r₂, hhd, htl]
  exact ⟨Option.some.inj hq, congrArg Tape.left ht, hr⟩

theorem evalCfg701_injective (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (hv₁ : validState s₁ = true) (hv₂ : validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩; rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [validState, Bool.and_eq_true] at hv₁ hv₂
  cases m₁ <;> cases m₂ <;> simp only [evalListCounterCfg] at heq
  case mAR.mAR =>
    obtain ⟨_, hL, hR⟩ := headRight_inj heq
    rw [encL_injective L₁ L₂ hv₁.1.1 hv₂.1.1 hL, encR_injective R₁ R₂ hv₁.1.2 hv₂.1.2 hR]
  case mBR.mBR =>
    obtain ⟨_, hL, hR⟩ := headRight_inj heq
    rw [encL_injective L₁ L₂ hv₁.1.1 hv₂.1.1 hL, encR_injective R₁ R₂ hv₁.1.2 hv₂.1.2 hR]
  case mCL.mCL =>
    obtain ⟨_, hL, hR⟩ := headLeft_inj heq
    rw [encL_injective L₁ L₂ hv₁.1.1 hv₂.1.1 hL, encR_injective R₁ R₂ hv₁.1.2 hv₂.1.2 hR]
  case mEL.mEL =>
    obtain ⟨_, hL, hR⟩ := headLeft_inj heq
    rw [encL_injective L₁ L₂ hv₁.1.1 hv₂.1.1 hL, encR_injective R₁ R₂ hv₁.1.2 hv₂.1.2 hR]
  case mFL.mFL =>
    obtain ⟨_, hL, hR⟩ := headLeft_inj heq
    rw [encL_injective L₁ L₂ hv₁.1.1 hv₂.1.1 hL, encR_injective R₁ R₂ hv₁.1.2 hv₂.1.2 hR]
  all_goals (have hq := congrArg Cfg.q heq; dsimp only at hq; exact absurd (Option.some.inj hq) (by decide))

/-! ## Section 4: Coupled `(NR=8, M=22)` `ListBlank` DFA Lift, 1-Step Closure & `IsTrulyNowhereDenseFamily` (`GLC-3`) -/

private def accFull (isRight : Bool) (q : Fin 6) (r : Fin 8) (c : Fin 22) : Bool :=
  cond isRight
    (cond (Nat.ble 3 q.val) false (cond (Nat.beq q.val 0) (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) true) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) true)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) false true)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) false) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) false (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) (cond (Nat.beq r.val 0) false (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) true false))))))) (cond (Nat.beq q.val 1) (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true (cond (Nat.beq c.val 17) false true))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) true (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true)))) (cond (Nat.beq r.val 4) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) false)) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true)))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) true false))))))) (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) false (cond (Nat.beq r.val 4) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) false true))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) false true)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false true) true)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false true)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) true))))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) false))) false) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) false true))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) false true))) false))))))
    (cond (Nat.ble 3 q.val) (cond (Nat.beq q.val 3) (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) false true)) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) false))) (cond (Nat.beq r.val 4) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) false)) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) false true)) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) false)))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) false)) (cond (Nat.ble 5 c.val) false (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) false)))))) (cond (Nat.beq q.val 4) (cond (Nat.ble 4 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.ble 2 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) false (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false))))) (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false true) (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) (cond (Nat.beq c.val 0) true false)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) false)))))))) (cond (Nat.beq q.val 0) (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) false)) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) true false)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) false)))) (cond (Nat.beq q.val 1) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) false true))) false) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false)) (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))))))))

private def foldL : List (Fin 2) → Fin 8
  | [] => 0
  | b :: bs => rPush (foldL bs) b

private def foldR : List (Fin 2) → Fin 22
  | [] => 0
  | b :: bs => dfaStep (foldR bs) b

private theorem rPush_0_0 : rPush 0 0 = 0 := by decide
private theorem dfaStep_0_0 : dfaStep 0 0 = 0 := by decide

private theorem foldL_rep0 (n : ℕ) : foldL (List.replicate n (default : Fin 2)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => change rPush (foldL (List.replicate k default)) 0 = 0; rw [ih, rPush_0_0]

private theorem foldR_rep0 (n : ℕ) : foldR (List.replicate n (default : Fin 2)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => change dfaStep (foldR (List.replicate k default)) 0 = 0; rw [ih, dfaStep_0_0]

private theorem foldL_append (a b : List (Fin 2)) (hb : foldL b = 0) : foldL (a ++ b) = foldL a := by
  induction a with
  | nil => exact hb
  | cons x xs ih => simp only [List.cons_append, foldL, ih]

private theorem foldR_append (a b : List (Fin 2)) (hb : foldR b = 0) : foldR (a ++ b) = foldR a := by
  induction a with
  | nil => exact hb
  | cons x xs ih => simp only [List.cons_append, foldR, ih]

private def dfaLB (t : ListBlank (Fin 2)) : Fin 8 :=
  ListBlank.liftOn t foldL (fun a b ⟨n, h⟩ => by rw [h, foldL_append a _ (foldL_rep0 n)])

private def dfaRB (t : ListBlank (Fin 2)) : Fin 22 :=
  ListBlank.liftOn t foldR (fun a b ⟨n, h⟩ => by rw [h, foldR_append a _ (foldR_rep0 n)])

private theorem dfaLB_default : dfaLB (default : ListBlank (Fin 2)) = 0 := rfl
private theorem dfaRB_default : dfaRB (default : ListBlank (Fin 2)) = 0 := rfl

private theorem dfaLB_cons (b : Fin 2) (t : ListBlank (Fin 2)) : dfaLB (b >> t) = rPush (dfaLB t) b := by
  refine ListBlank.induction_on t (fun l => ?_)
  rw [ListBlank.cons_mk]; rfl

private theorem dfaRB_cons (b : Fin 2) (t : ListBlank (Fin 2)) : dfaRB (b >> t) = dfaStep (dfaRB t) b := by
  refine ListBlank.induction_on t (fun l => ?_)
  rw [ListBlank.cons_mk]; rfl

/-! ### Exact `O(1)` Monoid Power Lemmas Linking `dfaLB`/`dfaRB` to `dfaL`/`dfaR` -/

private theorem rPush_0_stab : ∀ r : Fin 8, rPush (rPush (rPush r 0) 0) 0 = rPush (rPush r 0) 0 := by decide
private theorem rPush_1_stab : ∀ r : Fin 8, rPush (rPush (rPush (rPush r 1) 1) 1) 1 = rPush (rPush (rPush r 1) 1) 1 := by decide
private theorem rPush_W_stab : ∀ r : Fin 8, rStepW (rStepW r) = rStepW r := by decide

private theorem dfaLB_rep0 (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaLB (rep0 (d + 1) t) = rStepRec (dfaLB t) .Z d := by
  induction d with
  | zero => dsimp only [rep0, rStepRec]; rw [dfaLB_cons]; rfl
  | succ k ih =>
    cases k with
    | zero => dsimp only [rep0, rStepRec]; rw [dfaLB_cons, dfaLB_cons]; rfl
    | succ k' =>
      change dfaLB ((0 : Fin 2) >> rep0 (k' + 2) t) = rPush (rPush (dfaLB t) 0) 0
      rw [dfaLB_cons, ih]; exact rPush_0_stab (dfaLB t)

private theorem dfaLB_rep1 (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaLB (rep1 (d + 1) t) = rStepRec (dfaLB t) .O d := by
  induction d with
  | zero => dsimp only [rep1, rStepRec]; rw [dfaLB_cons]; rfl
  | succ k ih =>
    cases k with
    | zero => dsimp only [rep1, rStepRec]; rw [dfaLB_cons, dfaLB_cons]; rfl
    | succ k1 =>
      cases k1 with
      | zero => dsimp only [rep1, rStepRec]; rw [dfaLB_cons, dfaLB_cons, dfaLB_cons]; rfl
      | succ k2 =>
        change dfaLB ((1 : Fin 2) >> rep1 (k2 + 3) t) = rPush (rPush (rPush (dfaLB t) 1) 1) 1
        rw [dfaLB_cons, ih]; exact rPush_1_stab (dfaLB t)

private theorem dfaLB_repW (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaLB (repW (d + 1) t) = rStepW (dfaLB t) := by
  induction d with
  | zero => dsimp only [repW, rStepW]; rw [dfaLB_cons, dfaLB_cons, dfaLB_cons]
  | succ k ih =>
    change dfaLB ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW (k + 1) t) = rStepW (dfaLB t)
    rw [dfaLB_cons, dfaLB_cons, dfaLB_cons, ih]; exact rPush_W_stab (dfaLB t)

private theorem dfaLB_encL : ∀ L : List (TokL × ℕ), dfaLB (encCounterHalf specL L) = dfaL L
  | [] => rfl
  | (.Z, d) :: rest => by rw [encL_cons_Z, dfaLB_rep0, dfaLB_encL rest]; rfl
  | (.O, d) :: rest => by rw [encL_cons_O, dfaLB_rep1, dfaLB_encL rest]; rfl
  | (.W, d) :: rest => by rw [encL_cons_W, dfaLB_repW, dfaLB_encL rest]; rfl

private theorem dfa_0_stab : ∀ c : Fin 22,
    dfaStep (dfaStep (dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0) 0) 0 =
    dfaStep (dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0) 0 := by decide

private theorem dfa_1_per2 : ∀ c : Fin 22,
    dfaStep (dfaStep (dfaStep (dfaStep (dfaStep c 1) 1) 1) 1) 1 =
    dfaStep (dfaStep (dfaStep c 1) 1) 1 := by decide

private theorem dfa_W_stab : ∀ c : Fin 22,
    dfaStepW (dfaStepW (dfaStepW c)) = dfaStepW (dfaStepW c) := by decide

private theorem dfaRB_rep0 (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaRB (rep0 (d + 1) t) = dfaStepRec (dfaRB t) .Z d := by
  induction d with
  | zero => dsimp only [rep0, dfaStepRec]; rw [dfaRB_cons]; rfl
  | succ k ih =>
    cases k with
    | zero => dsimp only [rep0, dfaStepRec]; rw [dfaRB_cons, dfaRB_cons]; rfl
    | succ k1 =>
      cases k1 with
      | zero => dsimp only [rep0, dfaStepRec]; rw [dfaRB_cons, dfaRB_cons, dfaRB_cons]; rfl
      | succ k2 =>
        cases k2 with
        | zero => dsimp only [rep0, dfaStepRec]; rw [dfaRB_cons, dfaRB_cons, dfaRB_cons, dfaRB_cons]; rfl
        | succ k3 =>
          cases k3 with
          | zero => dsimp only [rep0, dfaStepRec]; rw [dfaRB_cons, dfaRB_cons, dfaRB_cons, dfaRB_cons, dfaRB_cons]; rfl
          | succ k4 =>
            change dfaRB ((0 : Fin 2) >> rep0 (k4 + 5) t) = _
            rw [dfaRB_cons, ih]; exact dfa_0_stab (dfaRB t)

private theorem dfaRB_rep1 (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaRB (rep1 (d + 1) t) = dfaStepRec (dfaRB t) .O d := by
  induction d with
  | zero => dsimp only [rep1, dfaStepRec]; rw [dfaRB_cons]
  | succ k ih =>
    cases k with
    | zero => dsimp only [rep1, dfaStepRec]; rw [dfaRB_cons, dfaRB_cons]
    | succ k1 =>
      cases k1 with
      | zero => dsimp only [rep1, dfaStepRec]; rw [dfaRB_cons, dfaRB_cons, dfaRB_cons]; rfl
      | succ k2 =>
        change dfaRB ((1 : Fin 2) >> rep1 (k2 + 3) t) = _
        rw [dfaRB_cons, ih]
        dsimp only [dfaStepRec]
        by_cases hp : (k2 % 2 == 0) = true
        · have hp1 : ((k2 + 1) % 2 == 0) = false := by simp at hp ⊢; omega
          simp [hp, hp1]
        · have hp0 : (k2 % 2 == 0) = false := Bool.eq_false_iff.mpr hp
          have hp1 : ((k2 + 1) % 2 == 0) = true := by simp at hp ⊢; omega
          simp only [hp0, hp1, Bool.false_eq_true, ↓reduceIte]
          exact dfa_1_per2 (dfaRB t)

private theorem dfaRB_repW (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaRB (repW (d + 1) t) = dfaStepRec (dfaRB t) .W d := by
  induction d with
  | zero => dsimp only [repW, dfaStepRec, dfaStepW]; rw [dfaRB_cons, dfaRB_cons, dfaRB_cons]; rfl
  | succ k ih =>
    cases k with
    | zero => dsimp only [repW, dfaStepRec, dfaStepW]; rw [dfaRB_cons, dfaRB_cons, dfaRB_cons, dfaRB_cons, dfaRB_cons, dfaRB_cons]; rfl
    | succ k' =>
      change dfaRB ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW (k' + 2) t) = _
      rw [dfaRB_cons, dfaRB_cons, dfaRB_cons, ih]
      exact dfa_W_stab (dfaRB t)

private theorem dfaRB_encR : ∀ R : List (TokR × ℕ), dfaRB (encCounterHalf specR R) = dfaR R
  | [] => rfl
  | (.Z, d) :: rest => by rw [encR_cons_Z, dfaRB_rep0, dfaRB_encR rest]; rfl
  | (.O, d) :: rest => by rw [encR_cons_O, dfaRB_rep1, dfaRB_encR rest]; rfl
  | (.W, d) :: rest => by rw [encR_cons_W, dfaRB_repW, dfaRB_encR rest]; rfl

/-! ### Two Tiny `decide` Closure Lemmas: `accDir` Preserved Automatically Across ALL `multiStep`! -/

private def accDir (isRight : Bool) (cfg : Cfg (Fin 2) (Fin 6)) : Bool :=
  match cfg.q with
  | none => false
  | some q =>
    if isRight then
      accFull true q (dfaLB cfg.tape.left) (dfaStep (dfaRB cfg.tape.right) cfg.tape.head)
    else
      accFull false q (rPush (dfaLB cfg.tape.left) cfg.tape.head) (dfaRB cfg.tape.right)

private theorem accMode_eq_accFull (m : ListCounterMode) (r : Fin 8) (c : Fin 22) :
    accMode m r c = match m with
      | .mAR => accFull true 0 r c
      | .mBR => accFull true 1 r c
      | .mCL => accFull false 2 r c
      | .mEL => accFull false 4 r c
      | .mFL => accFull false 5 r c := by
  cases m <;> revert r c <;> decide

private theorem accDir_evalCfg (s : GLCState ListCounterMode TokL TokR) :
    accDir (modeIsRight s.mode) (evalListCounterCfg s) = accMode s.mode (dfaL s.L) (dfaR s.R) := by
  rcases s with ⟨m, L, R⟩
  have hL := dfaLB_encL L
  have hR := dfaRB_encR R
  have hrR : dfaStep (dfaRB (encCounterHalf specR R).tail) (encCounterHalf specR R).head = dfaR R := by
    rw [← dfaRB_cons, ListBlank.cons_head_tail, hR]
  have hrL : rPush (dfaLB (encCounterHalf specL L).tail) (encCounterHalf specL L).head = dfaL L := by
    rw [← dfaLB_cons, ListBlank.cons_head_tail, hL]
  cases m <;> simp only [accDir, modeIsRight, evalListCounterCfg, hL, hR, hrR, hrL, accMode_eq_accFull, ↓reduceIte, Bool.false_eq_true]

private theorem af_false_0 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull false 0 (rPush r h) c = true →
      (match target_tm 0 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_false_1 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull false 1 (rPush r h) c = true →
      (match target_tm 1 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_false_2 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull false 2 (rPush r h) c = true →
      (match target_tm 2 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_false_3 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull false 3 (rPush r h) c = true →
      (match target_tm 3 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_false_4 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull false 4 (rPush r h) c = true →
      (match target_tm 4 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_false_5 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull false 5 (rPush r h) c = true →
      (match target_tm 5 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_true_0 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull true 0 r (dfaStep c h) = true →
      (match target_tm 0 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_true_1 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull true 1 r (dfaStep c h) = true →
      (match target_tm 1 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_true_2 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull true 2 r (dfaStep c h) = true →
      (match target_tm 2 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_true_3 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull true 3 r (dfaStep c h) = true →
      (match target_tm 3 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_true_4 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull true 4 r (dfaStep c h) = true →
      (match target_tm 4 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem af_true_5 :
    ∀ (r : Fin 8) (c : Fin 22) (h : Fin 2),
      accFull true 5 r (dfaStep c h) = true →
      (match target_tm 5 h with
      | none => true
      | some (none, _) => true
      | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
      | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by decide

private theorem accFull_step_table
    (isRight : Bool) (q : Fin 6) (r : Fin 8) (c : Fin 22) (h : Fin 2) :
    (if isRight then accFull true q r (dfaStep c h) else accFull false q (rPush r h) c) = true →
    (match target_tm q h with
    | none => true
    | some (none, _) => true
    | some (some nq, Stmt.write w Dir.right) => accFull true nq (rPush r w) c
    | some (some nq, Stmt.write w Dir.left) => accFull false nq r (dfaStep c w)) = true := by
  cases isRight with
  | false =>
    rcases q with ⟨qv, hqv⟩
    match qv, hqv with
    | 0, _ => exact af_false_0 r c h
    | 1, _ => exact af_false_1 r c h
    | 2, _ => exact af_false_2 r c h
    | 3, _ => exact af_false_3 r c h
    | 4, _ => exact af_false_4 r c h
    | 5, _ => exact af_false_5 r c h
  | true =>
    rcases q with ⟨qv, hqv⟩
    match qv, hqv with
    | 0, _ => exact af_true_0 r c h
    | 1, _ => exact af_true_1 r c h
    | 2, _ => exact af_true_2 r c h
    | 3, _ => exact af_true_3 r c h
    | 4, _ => exact af_true_4 r c h
    | 5, _ => exact af_true_5 r c h

private theorem target_tm_no_none :
    ∀ (q : Fin 6) (h : Fin 2), (match target_tm q h with | some (none, _) => false | _ => true) = true := by decide

private theorem target_tm_ne_none_state (q : Fin 6) (h : Fin 2) (s : Stmt (Fin 2)) :
    target_tm q h ≠ some (none, s) := by
  intro heq
  have h1 := target_tm_no_none q h
  rw [heq] at h1; cases h1

private theorem accDir_step (sd : Bool) (c c' : Cfg (Fin 2) (Fin 6)) (d : Dir)
    (hacc : accDir sd c = true) (hstep : step target_tm c = some c')
    (hdir : glcStepMoveDir target_tm c = some d) :
    accDir (decide (d = Dir.right)) c' = true := by
  rcases c with ⟨qopt, ⟨h, lt, rt⟩⟩
  cases qopt with
  | none => simp [step] at hstep
  | some q =>
    have htab := accFull_step_table sd q (dfaLB lt) (dfaRB rt) h (by
      cases sd <;> simpa [accDir] using hacc)
    cases htm : target_tm q h with
    | none => simp [step, htm] at hstep
    | some pair =>
      rcases pair with ⟨nqopt, ⟨w, mv⟩⟩
      simp only [glcStepMoveDir, htm, Option.map_some, Option.some.injEq] at hdir
      subst hdir
      simp only [step, htm, Option.map_some, Option.some.injEq] at hstep
      cases nqopt with
      | none =>
        exact absurd htm (target_tm_ne_none_state q h ⟨w, mv⟩)
      | some nq =>
        rw [htm] at htab
        subst hstep
        cases mv with
        | right =>
          simp only [decide_true, accDir, Tape.write, Tape.move, ↓reduceIte]
          rw [dfaLB_cons, ← dfaRB_cons, ListBlank.cons_head_tail]
          exact htab
        | left =>
          have hd : decide (Dir.left = Dir.right) = false := by decide
          simp only [hd, accDir, Tape.write, Tape.move, Bool.false_eq_true, ↓reduceIte]
          rw [dfaRB_cons, ← dfaLB_cons, ListBlank.cons_head_tail]
          exact htab

private theorem accDir_multiStep_ex : ∀ k (sd : Bool) (c c' : Cfg (Fin 2) (Fin 6)),
    accDir sd c = true → multiStep target_tm c k = some c' → ∃ sd', accDir sd' c' = true
  | 0, sd, c, c', hacc, hms => by
    simp only [multiStep, Function.iterate_zero, id_eq, Option.some.injEq] at hms; subst hms; exact ⟨sd, hacc⟩
  | k + 1, sd, c, c', hacc, hms => by
    rw [BusyBeaver.multiStep_succ] at hms
    cases hst : step target_tm c with
    | none => rw [hst] at hms; simp at hms
    | some cmid =>
      rw [hst, Option.bind_some] at hms
      rcases c with ⟨qopt, T⟩
      cases qopt with
      | none => simp [step] at hst
      | some q =>
        cases htm : target_tm q T.1 with
        | none => simp [step, htm] at hst
        | some pair =>
          have hdir : glcStepMoveDir target_tm ⟨some q, T⟩ = some pair.2.dir := by simp [glcStepMoveDir, htm]
          exact accDir_multiStep_ex k (decide (pair.2.dir = Dir.right)) cmid c'
            (accDir_step sd ⟨some q, T⟩ cmid pair.2.dir hacc hst hdir) hms

private theorem accDir_multiStep (k : ℕ) (hk : 1 ≤ k) (sd : Bool) (c c' : Cfg (Fin 2) (Fin 6)) (d : Dir)
    (hacc : accDir sd c = true) (hms : multiStep target_tm c k = some c')
    (hdir : GLCFinalStepDir target_tm c k d) :
    accDir (decide (d = Dir.right)) c' = true := by
  obtain ⟨cp, hprev, hd⟩ := hdir
  obtain ⟨sd_p, hacc_p⟩ := accDir_multiStep_ex (k - 1) sd c cp hacc hprev
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, BusyBeaver.multiStep_succ', hprev, Option.bind_some] at hms
  exact accDir_step sd_p cp c' d hacc_p hms hd

/-! ### Dead State `4`, `dfaR ≠ 0` Anchoring, `mEL`/`mCL` Empty-Right Exclusion & `IsTrulyNowhereDenseFamily` (`GLC-3`) -/

private theorem dfaStep_dead : ∀ b : Fin 2, dfaStep 4 b = 4 := by decide
private theorem dfaStep_00010 : ∀ c : Fin 22,
    dfaStep (dfaStep (dfaStep (dfaStep (dfaStep c 0) 1) 0) 0) 0 = 4 := by decide
private theorem accMode_dead_false : ∀ m r, accMode m r 4 = false := fun m => by cases m <;> decide
private theorem dfaStep_eq_zero_iff : ∀ (c : Fin 22) (b : Fin 2), dfaStep c b = 0 → c = 0 ∧ b = 0 := by decide
private theorem dfaStep_pow5_dead : ∀ c : Fin 22, c ≠ 0 →
    dfaStep (dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0) 0 = 4 := by decide
private theorem accMode_mEL_emptyR : ∀ r : Fin 8, accMode .mEL r 0 = false := by decide

private theorem dfaRB_dead_of_tail (t : ListBlank (Fin 2)) (ht : dfaRB t.tail = 4) : dfaRB t = 4 := by
  rw [← ListBlank.cons_head_tail t, dfaRB_cons, ht]; exact dfaStep_dead t.head

private theorem dfaRB_dead_of_factor : ∀ (pos : ℕ) (t : ListBlank (Fin 2)),
    t.nth pos = 0 → t.nth (pos + 1) = 0 → t.nth (pos + 2) = 0 →
    t.nth (pos + 3) = 1 → t.nth (pos + 4) = 0 → dfaRB t = 4
  | 0, t, h0, h1, h2, h3, h4 => by
    have hh0 : t.head = 0 := by simpa [ListBlank.nth_zero] using h0
    have hh1 : t.tail.head = 0 := by simpa [ListBlank.nth_succ, ListBlank.nth_zero] using h1
    have hh2 : t.tail.tail.head = 0 := by simpa [ListBlank.nth_succ, ListBlank.nth_zero] using h2
    have hh3 : t.tail.tail.tail.head = 1 := by simpa [ListBlank.nth_succ, ListBlank.nth_zero] using h3
    have hh4 : t.tail.tail.tail.tail.head = 0 := by simpa [ListBlank.nth_succ, ListBlank.nth_zero] using h4
    have e4 : t.tail.tail.tail.tail = (0 : Fin 2) >> t.tail.tail.tail.tail.tail := by rw [← hh4, ListBlank.cons_head_tail]
    have e3 : t.tail.tail.tail = (1 : Fin 2) >> (0 : Fin 2) >> t.tail.tail.tail.tail.tail := by rw [← e4, ← hh3, ListBlank.cons_head_tail]
    have e2 : t.tail.tail = (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t.tail.tail.tail.tail.tail := by rw [← e3, ← hh2, ListBlank.cons_head_tail]
    have e1 : t.tail = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t.tail.tail.tail.tail.tail := by rw [← e2, ← hh1, ListBlank.cons_head_tail]
    have heq : t = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t.tail.tail.tail.tail.tail := by rw [← e1, ← hh0, ListBlank.cons_head_tail]
    rw [heq, dfaRB_cons, dfaRB_cons, dfaRB_cons, dfaRB_cons, dfaRB_cons]
    exact dfaStep_00010 _
  | p + 1, t, h0, h1, h2, h3, h4 => by
    apply dfaRB_dead_of_tail
    apply dfaRB_dead_of_factor p t.tail
    · simpa [ListBlank.nth_succ] using h0
    · rw [show p + 1 + 1 = (p + 1).succ by omega, ListBlank.nth_succ] at h1; exact h1
    · rw [show p + 1 + 2 = (p + 2).succ by omega, ListBlank.nth_succ] at h2; exact h2
    · rw [show p + 1 + 3 = (p + 3).succ by omega, ListBlank.nth_succ] at h3; exact h3
    · rw [show p + 1 + 4 = (p + 4).succ by omega, ListBlank.nth_succ] at h4; exact h4

theorem isTrulyND_R : IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => validState s = true)
    (fun s => encCounterHalf specR s.R) := by
  apply isTrulyNowhereDenseFamily_of_noFactor _ _ ([0, 0, 0, 1, 0] : List (Fin 2)) (by decide)
  intro s hv pos hpat
  have hdead : dfaRB (encCounterHalf specR s.R) = 4 :=
    dfaRB_dead_of_factor pos _ (hpat 0 (by decide)) (hpat 1 (by decide))
      (hpat 2 (by decide)) (hpat 3 (by decide)) (hpat 4 (by decide))
  rw [dfaRB_encR] at hdead
  simp only [validState, Bool.and_eq_true] at hv
  rw [hdead, accMode_dead_false] at hv
  exact absurd hv.2 (by decide)

private theorem dfaRB_ne_zero_of_head_one (t : ListBlank (Fin 2)) (h : t.head = 1) : dfaRB t ≠ 0 := by
  intro hz
  rw [← ListBlank.cons_head_tail t, h, dfaRB_cons] at hz
  have hb := (dfaStep_eq_zero_iff _ _ hz).2
  exact absurd hb (by decide)

private theorem dfaR_ne_zero_of_valid : ∀ R, validSideR R = true → R ≠ [] → dfaR R ≠ 0
  | [], _, hne => absurd rfl hne
  | (.O, d) :: rest, _, _ => by
    rw [← dfaRB_encR, encR_cons_O]
    exact dfaRB_ne_zero_of_head_one _ (ListBlank.head_cons _ _)
  | (.W, d) :: rest, _, _ => by
    intro hz
    rw [← dfaRB_encR, encR_cons_W, repW, dfaRB_cons, dfaRB_cons] at hz
    have h1 := (dfaStep_eq_zero_iff _ _ hz).1
    have h2 := (dfaStep_eq_zero_iff _ _ h1).2
    exact absurd h2 (by decide)
  | (.Z, d) :: rest, hv, _ => by
    cases rest with
    | nil => simp [validSideR] at hv
    | cons r2 rs2 =>
      intro hz
      have ih := dfaR_ne_zero_of_valid (r2 :: rs2) (validSideR_tail hv) (by simp)
      rw [← dfaRB_encR, encR_cons_Z] at hz
      have hdrop : ∀ k (t : ListBlank (Fin 2)), dfaRB (rep0 k t) = 0 → dfaRB t = 0 := by
        intro k; induction k with
        | zero => intro t ht; exact ht
        | succ m ihm => intro t ht; rw [rep0, dfaRB_cons] at ht; exact ihm t (dfaStep_eq_zero_iff _ _ ht).1
      exact ih (by rw [← dfaRB_encR]; exact hdrop (d + 1) _ hz)

private theorem mBR_OZ_e_lt_2 (L : List (TokL × ℕ)) (d e : ℕ) (Rt2 : List (TokR × ℕ))
    (hv : validState ⟨.mBR, L, (.O, d) :: (.Z, e + 2) :: Rt2⟩ = true) : e < 2 := by
  by_contra hge
  have he : e ≥ 2 := by omega
  simp only [validState, Bool.and_eq_true] at hv
  have hvRt2 : validSideR ((.Z, e + 2) :: Rt2) = true := validSideR_tail hv.1.2
  cases Rt2 with
  | nil => exact validSideR_cons_Z_ne_nil hvRt2
  | cons r2 rs2 =>
    have hnz : dfaR (r2 :: rs2) ≠ 0 := dfaR_ne_zero_of_valid (r2 :: rs2) (validSideR_tail hvRt2) (by simp)
    have hZ : dfaR ((.Z, e + 2) :: r2 :: rs2) = 4 := by
      rcases e with _ | _ | e'
      · omega
      · omega
      · change dfaStep (dfaStep (dfaStep (dfaStep (dfaStep (dfaR (r2 :: rs2)) 0) 0) 0) 0) 0 = 4
        exact dfaStep_pow5_dead _ hnz
    have hO : dfaR ((.O, d) :: (.Z, e + 2) :: r2 :: rs2) = 4 := by
      have hstep : ∀ n, dfaRB (rep1 n (encCounterHalf specR ((.Z, e + 2) :: r2 :: rs2))) = 4 := by
        intro n; induction n with
        | zero => rw [rep1, dfaRB_encR, hZ]
        | succ k ih => rw [rep1, dfaRB_cons, ih]; exact dfaStep_dead 1
      rw [← dfaRB_encR, encR_cons_O]; exact hstep (d + 1)
    rw [hO, accMode_dead_false] at hv
    exact absurd hv.2 (by decide)

private theorem mEL_R_ne_nil (L : List (TokL × ℕ)) (hv : validState ⟨.mEL, L, []⟩ = true) : False := by
  simp only [validState, dfaR, accMode_mEL_emptyR, Bool.and_false] at hv
  cases hv

/-! ## Section 5: Core Inductive TM Sweeps & `ReachesDir` Combinators -/

def ReachesDir (c c' : Cfg (Fin 2) (Fin 6)) (k : ℕ) (d : Dir) : Prop :=
  1 ≤ k ∧ multiStep target_tm c k = some c' ∧ GLCFinalStepDir target_tm c k d

private theorem rd_single {c c' : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (hs : step target_tm c = some c') (hd : glcStepMoveDir target_tm c = some d) :
    ReachesDir c c' 1 d :=
  ⟨le_rfl, hs, ⟨c, rfl, hd⟩⟩

private theorem rd_prepend {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d : Dir}
    (h1 : multiStep target_tm c₁ m = some c₂) (h2 : ReachesDir c₂ c₃ n d) :
    ReachesDir c₁ c₃ (m + n) d := by
  rcases h2 with ⟨hn, hms2, cp, hprev, hdir⟩
  refine ⟨by omega, BusyBeaver.multiStep_trans h1 hms2, cp, ?_, hdir⟩
  rw [show m + n - 1 = m + (n - 1) by omega]
  exact BusyBeaver.multiStep_trans h1 hprev

private theorem rd_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d₁ d₂ : Dir}
    (h1 : ReachesDir c₁ c₂ m d₁) (h2 : ReachesDir c₂ c₃ n d₂) :
    ReachesDir c₁ c₃ (m + n) d₂ :=
  rd_prepend h1.2.1 h2

private theorem rd_step_A0_R (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(0 : Fin 6)}}> ((0 : Fin 2) >> r)) (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) 1 .right :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_A0_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((0 : Fin 2) >> l) <{{(0 : Fin 6)}} r) (((1 : Fin 2) >> l) {{(1 : Fin 6)}}> r) 1 .right :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_A1_R (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(0 : Fin 6)}}> ((1 : Fin 2) >> r)) (l <{{(5 : Fin 6)}} ((0 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_A1_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((1 : Fin 2) >> l) <{{(0 : Fin 6)}} r) (l <{{(5 : Fin 6)}} ((0 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_B0_R (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(1 : Fin 6)}}> ((0 : Fin 2) >> r)) (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_B0_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((0 : Fin 2) >> l) <{{(1 : Fin 6)}} r) (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_B1_R (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> r)) (((0 : Fin 2) >> l) {{(2 : Fin 6)}}> r) 1 .right :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_B1_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((1 : Fin 2) >> l) <{{(1 : Fin 6)}} r) (((0 : Fin 2) >> l) {{(2 : Fin 6)}}> r) 1 .right :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_C0_R (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(2 : Fin 6)}}> ((0 : Fin 2) >> r)) (((1 : Fin 2) >> l) {{(0 : Fin 6)}}> r) 1 .right :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_C0_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((0 : Fin 2) >> l) <{{(2 : Fin 6)}} r) (((1 : Fin 2) >> l) {{(0 : Fin 6)}}> r) 1 .right :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_C1_R (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(2 : Fin 6)}}> ((1 : Fin 2) >> r)) (l <{{(3 : Fin 6)}} ((1 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_C1_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((1 : Fin 2) >> l) <{{(2 : Fin 6)}} r) (l <{{(3 : Fin 6)}} ((1 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_D0_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((0 : Fin 2) >> l) <{{(3 : Fin 6)}} r) (((0 : Fin 2) >> l) {{(1 : Fin 6)}}> r) 1 .right :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_D1_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((1 : Fin 2) >> l) <{{(3 : Fin 6)}} r) (l <{{(4 : Fin 6)}} ((0 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_E0_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((0 : Fin 2) >> l) <{{(4 : Fin 6)}} r) (l <{{(2 : Fin 6)}} ((1 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_E1_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((1 : Fin 2) >> l) <{{(4 : Fin 6)}} r) (l <{{(1 : Fin 6)}} ((0 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem rd_step_F1_L (l r : ListBlank (Fin 2)) :
    ReachesDir (((1 : Fin 2) >> l) <{{(5 : Fin 6)}} r) (l <{{(0 : Fin 6)}} ((1 : Fin 2) >> r)) 1 .left :=
  rd_single (by simp [step, target_tm, Tape.write, Tape.move]) (by simp [glcStepMoveDir, target_tm])

private theorem step_F0_L_none (l r : ListBlank (Fin 2)) :
    step target_tm (((0 : Fin 2) >> l) <{{(5 : Fin 6)}} r) = none := by
  simp [step, target_tm]

/-- Shared 11-step block `block_C_W`: `((0) >> l) {C}> (0 >> 1 >> 1 >> r) ⊢^11 (1 >> 0 >> 1 >> 1 >> l) {A}> r`. -/
private theorem block_C_W (l r : ListBlank (Fin 2)) :
    ReachesDir (((0 : Fin 2) >> l) {{(2 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{(0 : Fin 6)}}> r) 11 .right := by
  have h1 := rd_step_C0_R ((0 : Fin 2) >> l) ((1 : Fin 2) >> (1 : Fin 2) >> r)
  have h2 := rd_step_A1_R ((1 : Fin 2) >> (0 : Fin 2) >> l) ((1 : Fin 2) >> r)
  have h3 := rd_step_F1_L ((0 : Fin 2) >> l) ((0 : Fin 2) >> (1 : Fin 2) >> r)
  have h4 := rd_step_A0_L l ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)
  have h5 := rd_step_B1_R ((1 : Fin 2) >> l) ((0 : Fin 2) >> (1 : Fin 2) >> r)
  have h6 := rd_step_C0_R ((0 : Fin 2) >> (1 : Fin 2) >> l) ((1 : Fin 2) >> r)
  have h7 := rd_step_A1_R ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) r
  have h8 := rd_step_F1_L ((0 : Fin 2) >> (1 : Fin 2) >> l) ((0 : Fin 2) >> r)
  have h9 := rd_step_A0_L ((1 : Fin 2) >> l) ((1 : Fin 2) >> (0 : Fin 2) >> r)
  have h10 := rd_step_B1_R ((1 : Fin 2) >> (1 : Fin 2) >> l) ((0 : Fin 2) >> r)
  have h11 := rd_step_C0_R ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) r
  exact rd_trans h1 (rd_trans h2 (rd_trans h3 (rd_trans h4 (rd_trans h5
    (rd_trans h6 (rd_trans h7 (rd_trans h8 (rd_trans h9 (rd_trans h10 h11)))))))))

/-- Shared 4-step odd-`W` finish `block_A_W_odd`: `l {A}> (0 >> 1 >> 1 >> r) ⊢^4 (0 >> 1 >> l) {B}> (1 >> r)`. -/
private theorem block_A_W_odd (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r))
      (((0 : Fin 2) >> (1 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> r)) 4 .right := by
  exact rd_trans (rd_step_A0_R l ((1 : Fin 2) >> (1 : Fin 2) >> r))
    (rd_trans (rd_step_B1_R ((1 : Fin 2) >> l) ((1 : Fin 2) >> r))
      (rd_trans (rd_step_C1_R ((0 : Fin 2) >> (1 : Fin 2) >> l) r)
        (rd_step_D0_L ((1 : Fin 2) >> l) ((1 : Fin 2) >> r))))

/-- Inductive Sweep 1 (`sweep_E_W`): `E` copies `n + 1` copies of `W = [0, 1, 1]` from `L` to `R` in `3 * (n + 1)` steps. -/
theorem sweep_E_W (n : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesDir (repW (n + 1) l <{{(4 : Fin 6)}} r) (l <{{(4 : Fin 6)}} repW (n + 1) r) (3 * (n + 1)) .left := by
  induction n generalizing l r with
  | zero =>
    change ReachesDir (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{(4 : Fin 6)}} r)
      (l <{{(4 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 3 .left
    exact rd_trans (rd_step_E0_L ((1 : Fin 2) >> (1 : Fin 2) >> l) r)
      (rd_trans (rd_step_C1_L ((1 : Fin 2) >> l) ((1 : Fin 2) >> r))
        (rd_step_D1_L l ((1 : Fin 2) >> (1 : Fin 2) >> r)))
  | succ k ih =>
    have h1 : ReachesDir (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW (k + 1) l) <{{(4 : Fin 6)}} r)
        (repW (k + 1) l <{{(4 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 3 .left :=
      rd_trans (rd_step_E0_L ((1 : Fin 2) >> (1 : Fin 2) >> repW (k + 1) l) r)
        (rd_trans (rd_step_C1_L ((1 : Fin 2) >> repW (k + 1) l) ((1 : Fin 2) >> r))
          (rd_step_D1_L (repW (k + 1) l) ((1 : Fin 2) >> (1 : Fin 2) >> r)))
    have h2 := ih l ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)
    have hW : repW (k + 1) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r) = repW (k + 2) r :=
      repW_succ_right (k + 1) r
    rw [hW] at h2
    have htot := rd_trans h1 h2
    rwa [show 3 + 3 * (k + 1) = 3 * (k + 2) by omega] at htot

/-- Inductive Sweep 2 (`sweep_A_WW`): `A` sweeps `m + 1` pairs `[0, 1, 1, 0, 1, 1]` from `R` to `L` in `16 * (m + 1)` steps. -/
theorem sweep_A_WW (m : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(0 : Fin 6)}}> repW (2 * (m + 1)) r)
      (((1 : Fin 2) >> repW (2 * m + 1) ((0 : Fin 2) >> (1 : Fin 2) >> l)) {{(0 : Fin 6)}}> r) (16 * (m + 1)) .right := by
  induction m generalizing l r with
  | zero =>
    have h1 := block_A_W_odd l ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)
    have h2 := rd_step_B1_R ((0 : Fin 2) >> (1 : Fin 2) >> l) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)
    have h3 := block_C_W ((0 : Fin 2) >> (1 : Fin 2) >> l) r
    have ht := rd_trans h1 (rd_trans h2 h3)
    exact ht
  | succ k ih =>
    have hstep : ReachesDir (l {{(0 : Fin 6)}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW (2 * (k + 1)) r))
        (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{(0 : Fin 6)}}> repW (2 * (k + 1)) r) 16 .right := by
      exact rd_trans (block_A_W_odd l ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW (2 * (k + 1)) r))
        (rd_trans (rd_step_B1_R ((0 : Fin 2) >> (1 : Fin 2) >> l) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW (2 * (k + 1)) r))
          (block_C_W ((0 : Fin 2) >> (1 : Fin 2) >> l) (repW (2 * (k + 1)) r)))
    have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) r
    have hW : repW (2 * k + 1) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) =
              repW (2 * (k + 1) + 1) ((0 : Fin 2) >> (1 : Fin 2) >> l) := by
      rw [repW_succ_right, repW_succ_right, show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega]
    rw [hW] at h2
    have htot := rd_trans hstep h2
    have hR : repW (2 * (k + 2)) r =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW (2 * (k + 1)) r := by
      rw [show 2 * (k + 2) = 2 + 2 * (k + 1) by omega, repW_add]; rfl
    rw [hR]
    rwa [show 16 + 16 * (k + 1) = 16 * (k + 2) by omega] at htot

/-- Convenience zero-safe `multiStep` wrapper for `sweep_A_WW` (`m = 0` or `m ≥ 1`). -/
private theorem sweep_A_W_odd_ms (m : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(0 : Fin 6)}}> repW (2 * m + 1) r)
      ((repW (2 * m) ((0 : Fin 2) >> (1 : Fin 2) >> l)) {{(1 : Fin 6)}}> ((1 : Fin 2) >> r)) (16 * m + 4) .right := by
  cases m with
  | zero => exact block_A_W_odd l r
  | succ k =>
    have hR : repW (2 * (k + 1) + 1) r = repW (2 * (k + 1)) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r) := by
      rw [repW_add]; rfl
    rw [hR]
    have h1 := sweep_A_WW k l ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)
    have h2 := block_A_W_odd ((1 : Fin 2) >> repW (2 * k + 1) ((0 : Fin 2) >> (1 : Fin 2) >> l)) r
    have hL : (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW (2 * k + 1) ((0 : Fin 2) >> (1 : Fin 2) >> l) =
              repW (2 * (k + 1)) ((0 : Fin 2) >> (1 : Fin 2) >> l) := by rfl
    rw [hL] at h2
    exact rd_trans h1 h2

/-- Inductive Sweep 3 (`sweep_B_O`): `B` sweeps `d + 1` ones from `R` to `0^(d+1)` on `L`, landing at `C` facing right in `3 * d + 1` steps. -/
theorem sweep_B_O (d : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesDir (l {{(1 : Fin 6)}}> rep1 (d + 1) r)
      (rep0 (d + 1) l {{(2 : Fin 6)}}> r) (3 * d + 1) .right := by
  induction d generalizing l r with
  | zero => exact rd_step_B1_R l r
  | succ k ih =>
    have h1 : ReachesDir (l {{(1 : Fin 6)}}> ((1 : Fin 2) >> (1 : Fin 2) >> rep1 k r))
        (((0 : Fin 2) >> l) {{(1 : Fin 6)}}> ((1 : Fin 2) >> rep1 k r)) 3 .right :=
      rd_trans (rd_step_B1_R l ((1 : Fin 2) >> rep1 k r))
        (rd_trans (rd_step_C1_R ((0 : Fin 2) >> l) (rep1 k r))
          (rd_step_D0_L l ((1 : Fin 2) >> rep1 k r)))
    have h2 := ih ((0 : Fin 2) >> l) r
    have h0 : rep0 (k + 1) ((0 : Fin 2) >> l) = rep0 (k + 2) l := rep0_succ_right (k + 1) l
    rw [h0] at h2
    have htot := rd_trans h1 h2
    rwa [show 3 + (3 * k + 1) = 3 * (k + 1) + 1 by omega] at htot

/-- Inductive Sweep 4 (`sweep_F_O`): `F` sweeps `2 * q` ones from `L` to `[0, 1]^q` on `R` in `2 * q` steps. -/
theorem sweep_F_O_pos (q : ℕ) (l r : ListBlank (Fin 2)) :
    ReachesDir (rep1 (2 * (q + 1)) l <{{(5 : Fin 6)}} r)
      (l <{{(5 : Fin 6)}} rep01 (q + 1) r) (2 * (q + 1)) .left := by
  induction q generalizing l r with
  | zero =>
    have ht := rd_trans (rd_step_F1_L ((1 : Fin 2) >> l) r) (rd_step_A1_L l ((1 : Fin 2) >> r))
    exact ht
  | succ k ih =>
    have hL : rep1 (2 * (k + 2)) l = (1 : Fin 2) >> (1 : Fin 2) >> rep1 (2 * (k + 1)) l := by
      rw [show 2 * (k + 2) = 2 + 2 * (k + 1) by omega, rep1_add]; rfl
    rw [hL]
    have h1 : ReachesDir (((1 : Fin 2) >> (1 : Fin 2) >> rep1 (2 * (k + 1)) l) <{{(5 : Fin 6)}} r)
        (rep1 (2 * (k + 1)) l <{{(5 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> r)) 2 .left :=
      rd_trans (rd_step_F1_L ((1 : Fin 2) >> rep1 (2 * (k + 1)) l) r)
        (rd_step_A1_L (rep1 (2 * (k + 1)) l) ((1 : Fin 2) >> r))
    have h2 := ih l ((0 : Fin 2) >> (1 : Fin 2) >> r)
    have hR : rep01 (k + 1) ((0 : Fin 2) >> (1 : Fin 2) >> r) = rep01 (k + 2) r := rep01_succ_right (k + 1) r
    rw [hR] at h2
    have htot := rd_trans h1 h2
    rwa [show 2 + 2 * (k + 1) = 2 * (k + 2) by omega] at htot

private theorem sweep_F_O_ms (q : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (rep1 (2 * q) l <{{(5 : Fin 6)}} r) (2 * q) =
      some (l <{{(5 : Fin 6)}} rep01 q r) := by
  cases q with
  | zero => rfl
  | succ k => exact (sweep_F_O_pos k l r).2.1

/-! ## Section 6: Exact `CounterHalfUpdate` & `CounterUnifiedJBLU` Algebra -/

private theorem chu_refl {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    CounterHalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem chu_caseA {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest) (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem chu_prepend {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (pre xs ys : List (Tok × ℕ)) (rd wr : ℕ) (p : Bool)
    (h : CounterHalfUpdate spec xs ys rd wr p) :
    CounterHalfUpdate spec xs (pre ++ ys) rd (stackRecordBitLen spec pre + wr) p := by
  rcases h with ⟨u, v, rest, rfl, rfl, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hst, hrd, hwr, hp⟩
  · refine Or.inl ⟨u, pre ++ v, rest, rfl, by simp [List.append_assoc], hrd, ?_, hp⟩
    rw [stackBitLen_append, hwr]
  · refine Or.inr ⟨u, pre ++ v, t, d, d', rest, rfl, by simp [List.append_assoc], hst, hrd, ?_, hp⟩
    rw [stackBitLen_append, hwr]; omega

private theorem chu_drop_prefix {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (pre xs ys : List (Tok × ℕ)) (rd wr : ℕ) (p : Bool)
    (h : CounterHalfUpdate spec xs ys rd wr p) :
    CounterHalfUpdate spec (pre ++ xs) ys (stackRecordBitLen spec pre + rd) wr p := by
  rcases h with ⟨u, v, rest, rfl, rfl, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hst, hrd, hwr, hp⟩
  · refine Or.inl ⟨pre ++ u, v, rest, by simp [List.append_assoc], rfl, ?_, hwr, hp⟩
    rw [stackBitLen_append, hrd]
  · refine Or.inr ⟨pre ++ u, v, t, d, d', rest, by simp [List.append_assoc], rfl, hst, ?_, hwr, hp⟩
    rw [stackBitLen_append, hrd]; omega

private theorem bitLenL_pushOL (cnt : ℕ) (xs : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushOL cnt xs) = stackRecordBitLen specL xs + cnt := by
  cases cnt with
  | zero => simp [pushOL]
  | succ k =>
    cases xs with
    | nil => simp [pushOL, stackRecordBitLen, recordBitLenL_O]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t <;> simp [pushOL, stackRecordBitLen, recordBitLenL_O, recordBitLenL_Z, recordBitLenL_W] <;> omega

private theorem bitLenR_pushOR (cnt : ℕ) (xs : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushOR cnt xs) = stackRecordBitLen specR xs + cnt := by
  cases cnt with
  | zero => simp [pushOR]
  | succ k =>
    cases xs with
    | nil => simp [pushOR, stackRecordBitLen, recordBitLenR_O]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t <;> simp [pushOR, stackRecordBitLen, recordBitLenR_O, recordBitLenR_Z, recordBitLenR_W] <;> omega

private theorem bitLenL_pushWL (cnt : ℕ) (xs : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushWL cnt xs) = stackRecordBitLen specL xs + 3 * cnt := by
  cases cnt with
  | zero => simp [pushWL]
  | succ k =>
    cases xs with
    | nil => simp [pushWL, stackRecordBitLen, recordBitLenL_W]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t <;> simp [pushWL, stackRecordBitLen, recordBitLenL_O, recordBitLenL_Z, recordBitLenL_W] <;> omega

private theorem bitLenR_pushWR (cnt : ℕ) (xs : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushWR cnt xs) = stackRecordBitLen specR xs + 3 * cnt := by
  cases cnt with
  | zero => simp [pushWR]
  | succ k =>
    cases xs with
    | nil => simp [pushWR, stackRecordBitLen, recordBitLenR_W]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t <;> simp [pushWR, stackRecordBitLen, recordBitLenR_O, recordBitLenR_Z, recordBitLenR_W] <;> omega

private theorem bitLenL_pushZ1L (xs : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushZ1L xs) = if xs = [] then 0 else stackRecordBitLen specL xs + 1 := by
  cases xs with
  | nil => rfl
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z => simp [pushZ1L, stackRecordBitLen, recordBitLenL_Z]; omega
    | W => simp [pushZ1L, stackRecordBitLen, recordBitLenL_Z, recordBitLenL_W]; omega
    | O =>
      cases d with
      | zero => simp [pushZ1L, stackRecordBitLen, recordBitLenL_Z, recordBitLenL_O]; omega
      | succ d1 =>
        cases d1 with
        | zero => simp [pushZ1L, bitLenL_pushWL, stackRecordBitLen, recordBitLenL_O]; omega
        | succ d2 => simp [pushZ1L, stackRecordBitLen, recordBitLenL_W, recordBitLenL_O]; omega

private theorem bitLenR_pushZ1R (xs : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushZ1R xs) = if xs = [] then 0 else stackRecordBitLen specR xs + 1 := by
  cases xs with
  | nil => rfl
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z => simp [pushZ1R, stackRecordBitLen, recordBitLenR_Z]; omega
    | W => simp [pushZ1R, stackRecordBitLen, recordBitLenR_Z, recordBitLenR_W]; omega
    | O =>
      cases d with
      | zero => simp [pushZ1R, stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O]; omega
      | succ d1 =>
        cases d1 with
        | zero => simp [pushZ1R, bitLenR_pushWR, stackRecordBitLen, recordBitLenR_O]; omega
        | succ d2 => simp [pushZ1R, stackRecordBitLen, recordBitLenR_W, recordBitLenR_O]; omega

private theorem bitLenL_pushZL (cnt : ℕ) (xs : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushZL cnt xs) = if xs = [] then 0 else stackRecordBitLen specL xs + cnt := by
  cases cnt with
  | zero => cases xs <;> simp [pushZL, stackRecordBitLen]
  | succ c1 =>
    cases c1 with
    | zero => exact bitLenL_pushZ1L xs
    | succ k =>
      cases xs with
      | nil => simp [pushZL, pushZ1L, stackRecordBitLen]
      | cons r rs =>
        have h1 := bitLenL_pushZ1L (r :: rs)
        simp only [List.cons_ne_nil, ↓reduceIte] at h1
        dsimp only [pushZL]
        cases hq : pushZ1L (r :: rs) with
        | nil =>
          rw [hq, stackRecordBitLen] at h1; omega
        | cons r' rs' =>
          rw [hq] at h1
          rcases r' with ⟨t', d'⟩
          cases t' with
          | Z =>
            simp only [List.cons_ne_nil, ↓reduceIte, stackRecordBitLen, recordBitLenL_Z] at h1 ⊢; omega
          | O => exact absurd hq (pushZ1L_ne_O _ _ _)
          | W =>
            simp only [List.cons_ne_nil, ↓reduceIte, stackRecordBitLen, recordBitLenL_Z] at h1 ⊢; omega

private theorem bitLenR_repZOR (q : ℕ) : stackRecordBitLen specR (repZOR q) = 2 * q := by
  induction q with
  | zero => rfl
  | succ k ih => simp [repZOR, stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O, ih]; omega

private theorem bitLenR_push01PairsR (q : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (push01PairsR q R) = stackRecordBitLen specR R + 2 * q := by
  cases q with
  | zero => simp [push01PairsR]
  | succ k =>
    have hne : pushOR 1 R ≠ [] := by
      cases R with | nil => simp [pushOR] | cons r rs => rcases r with ⟨t, d⟩; cases t <;> simp [pushOR]
    simp only [push01PairsR, stackBitLen_append, bitLenR_repZOR, bitLenR_pushZ1R, hne, ↓reduceIte, bitLenR_pushOR]
    omega

private theorem chu_pushOL (cnt : ℕ) (xs : List (TokL × ℕ)) :
    CounterHalfUpdate specL xs (pushOL cnt xs) 0 cnt false := by
  cases cnt with
  | zero => exact chu_refl specL xs
  | succ k =>
    cases xs with
    | nil =>
      refine Or.inl ⟨[], [(.O, k)], [], rfl, rfl, rfl, ?_, rfl⟩
      simp [stackRecordBitLen, recordBitLenL_O]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | O =>
        refine Or.inr ⟨[], [], .O, d, d + k + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
        · simp [stackRecordBitLen, specL]; omega
        · simp [stackRecordBitLen, specL]; omega
        · have hlt : ¬ (d + k + 1 < d) := by omega
          simp [hlt]
      | Z =>
        refine Or.inl ⟨[], [(.O, k)], (.Z, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
        simp [stackRecordBitLen, recordBitLenL_O]
      | W =>
        refine Or.inl ⟨[], [(.O, k)], (.W, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
        simp [stackRecordBitLen, recordBitLenL_O]

private theorem chu_pushOR (cnt : ℕ) (xs : List (TokR × ℕ)) :
    CounterHalfUpdate specR xs (pushOR cnt xs) 0 cnt false := by
  cases cnt with
  | zero => exact chu_refl specR xs
  | succ k =>
    cases xs with
    | nil =>
      refine Or.inl ⟨[], [(.O, k)], [], rfl, rfl, rfl, ?_, rfl⟩
      simp [stackRecordBitLen, recordBitLenR_O]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | O =>
        refine Or.inr ⟨[], [], .O, d, d + k + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
        · simp [stackRecordBitLen, specR]; omega
        · simp [stackRecordBitLen, specR]; omega
        · have hlt : ¬ (d + k + 1 < d) := by omega
          simp [hlt]
      | Z =>
        refine Or.inl ⟨[], [(.O, k)], (.Z, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
        simp [stackRecordBitLen, recordBitLenR_O]
      | W =>
        refine Or.inl ⟨[], [(.O, k)], (.W, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
        simp [stackRecordBitLen, recordBitLenR_O]

private theorem chu_pushWL (cnt : ℕ) (xs : List (TokL × ℕ)) :
    CounterHalfUpdate specL xs (pushWL cnt xs) 0 (3 * cnt) false := by
  cases cnt with
  | zero => exact chu_refl specL xs
  | succ k =>
    cases xs with
    | nil =>
      refine Or.inl ⟨[], [(.W, k)], [], rfl, rfl, rfl, ?_, rfl⟩
      simp [stackRecordBitLen, recordBitLenL_W]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | W =>
        refine Or.inr ⟨[], [], .W, d, d + k + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
        · simp [stackRecordBitLen, specL]; omega
        · simp [stackRecordBitLen, specL]; omega
        · have hlt : ¬ (d + k + 1 < d) := by omega
          simp [hlt]
      | Z =>
        refine Or.inl ⟨[], [(.W, k)], (.Z, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
        simp [stackRecordBitLen, recordBitLenL_W]
      | O =>
        refine Or.inl ⟨[], [(.W, k)], (.O, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
        simp [stackRecordBitLen, recordBitLenL_W]

private theorem chu_pushWR (cnt : ℕ) (xs : List (TokR × ℕ)) :
    CounterHalfUpdate specR xs (pushWR cnt xs) 0 (3 * cnt) false := by
  cases cnt with
  | zero => exact chu_refl specR xs
  | succ k =>
    cases xs with
    | nil =>
      refine Or.inl ⟨[], [(.W, k)], [], rfl, rfl, rfl, ?_, rfl⟩
      simp [stackRecordBitLen, recordBitLenR_W]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | W =>
        refine Or.inr ⟨[], [], .W, d, d + k + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
        · simp [stackRecordBitLen, specR]; omega
        · simp [stackRecordBitLen, specR]; omega
        · have hlt : ¬ (d + k + 1 < d) := by omega
          simp [hlt]
      | Z =>
        refine Or.inl ⟨[], [(.W, k)], (.Z, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
        simp [stackRecordBitLen, recordBitLenR_W]
      | O =>
        refine Or.inl ⟨[], [(.W, k)], (.O, d) :: rs, rfl, rfl, rfl, ?_, rfl⟩
        simp [stackRecordBitLen, recordBitLenR_W]

private theorem chu_pushZ1L (xs : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL xs (pushZ1L xs) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧ (p = true → stackRecordBitLen specL xs < stackRecordBitLen specL (pushZ1L xs)) := by
  cases xs with
  | nil => exact ⟨0, 0, false, chu_refl specL [], by omega, by omega, by simp⟩
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z =>
      refine ⟨0, 1, false, Or.inr ⟨[], [], .Z, d, d + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, by simp⟩
      · simp [stackRecordBitLen, specL]
      · simp [stackRecordBitLen, specL]
      · simp
    | W =>
      exact ⟨0, 1, false, Or.inl ⟨[], [(.Z, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_Z], rfl⟩, by omega, by omega, by simp⟩
    | O =>
      cases d with
      | zero =>
        exact ⟨0, 1, false, Or.inl ⟨[], [(.Z, 0)], (.O, 0) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_Z], rfl⟩, by omega, by omega, by simp⟩
      | succ d1 =>
        cases d1 with
        | zero =>
          have h := chu_drop_prefix specL [(.O, 1)] rs (pushWL 1 rs) 0 3 false (chu_pushWL 1 rs)
          simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h
          exact ⟨2, 3, false, h, by omega, by omega, by simp⟩
        | succ d2 =>
          refine ⟨2, 3, true, Or.inr ⟨[], [(.W, 0)], .O, d2 + 2, d2, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
          · simp [stackRecordBitLen, specL]
          · simp only [stackRecordBitLen, recordBitLenL_W]; simp [specL]
          · have : d2 < d2 + 2 ∧ 2 ≤ d2 + 2 := by omega
            simp [this]
          · intro _; rw [bitLenL_pushZ1L]; simp

private theorem chu_pushZ1R (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (pushZ1R xs) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧ (p = true → stackRecordBitLen specR xs < stackRecordBitLen specR (pushZ1R xs)) := by
  cases xs with
  | nil => exact ⟨0, 0, false, chu_refl specR [], by omega, by omega, by simp⟩
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z =>
      refine ⟨0, 1, false, Or.inr ⟨[], [], .Z, d, d + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, by simp⟩
      · simp [stackRecordBitLen, specR]
      · simp [stackRecordBitLen, specR]
      · simp
    | W =>
      exact ⟨0, 1, false, Or.inl ⟨[], [(.Z, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z], rfl⟩, by omega, by omega, by simp⟩
    | O =>
      cases d with
      | zero =>
        exact ⟨0, 1, false, Or.inl ⟨[], [(.Z, 0)], (.O, 0) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z], rfl⟩, by omega, by omega, by simp⟩
      | succ d1 =>
        cases d1 with
        | zero =>
          have h := chu_drop_prefix specR [(.O, 1)] rs (pushWR 1 rs) 0 3 false (chu_pushWR 1 rs)
          simp only [stackRecordBitLen, recordBitLenR_O, Nat.add_zero] at h
          exact ⟨2, 3, false, h, by omega, by omega, by simp⟩
        | succ d2 =>
          refine ⟨2, 3, true, Or.inr ⟨[], [(.W, 0)], .O, d2 + 2, d2, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
          · simp [stackRecordBitLen, specR]
          · simp only [stackRecordBitLen, recordBitLenR_W]; simp [specR]
          · have : d2 < d2 + 2 ∧ 2 ≤ d2 + 2 := by omega
            simp [this]
          · intro _; rw [bitLenR_pushZ1R]; simp

private theorem chu_pushZL (cnt : ℕ) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL xs (pushZL cnt xs) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ cnt + 2 ∧ (p = true → stackRecordBitLen specL xs < stackRecordBitLen specL (pushZL cnt xs)) := by
  cases cnt with
  | zero => exact ⟨0, 0, false, chu_refl specL xs, by omega, by omega, by simp⟩
  | succ c1 =>
    cases c1 with
    | zero => exact chu_pushZ1L xs
    | succ k =>
      cases xs with
      | nil => exact ⟨0, 0, false, chu_refl specL [], by omega, by omega, by simp⟩
      | cons r rs =>
        rcases r with ⟨t, d⟩
        cases t with
        | Z =>
          refine ⟨0, k + 2, false, Or.inr ⟨[], [], .Z, d, d + k + 2, rs, rfl, ?_, by decide, ?_, ?_, ?_⟩, by omega, by omega, by simp⟩
          · simp [pushZL, pushZ1L]; omega
          · simp [stackRecordBitLen, specL]; omega
          · simp [stackRecordBitLen, specL]; omega
          · have hlt : ¬ (d + k + 2 < d) := by omega
            simp [hlt]
        | W =>
          refine ⟨0, k + 2, false, Or.inl ⟨[], [(.Z, k + 1)], (.W, d) :: rs, rfl, ?_, rfl, ?_, rfl⟩, by omega, by omega, by simp⟩
          · simp [pushZL, pushZ1L]
          · simp [stackRecordBitLen, recordBitLenL_Z]
        | O =>
          cases d with
          | zero =>
            refine ⟨0, k + 2, false, Or.inl ⟨[], [(.Z, k + 1)], (.O, 0) :: rs, rfl, ?_, rfl, ?_, rfl⟩, by omega, by omega, by simp⟩
            · simp [pushZL, pushZ1L]
            · simp [stackRecordBitLen, recordBitLenL_Z]
          | succ d1 =>
            cases d1 with
            | zero =>
              have h := chu_prepend specL [(.Z, k)] ((.O, 1) :: rs) (pushWL 1 rs) 2 3 false
                (by have h0 := chu_drop_prefix specL [(.O, 1)] rs (pushWL 1 rs) 0 3 false (chu_pushWL 1 rs)
                    simpa [stackRecordBitLen, recordBitLenL_O] using h0)
              have hEq : pushZL (k + 2) ((.O, 1) :: rs) = (.Z, k) :: pushWL 1 rs := by
                dsimp only [pushZL, pushZ1L, pushWL]
                cases rs with | nil => rfl | cons r2 rs2 => rcases r2 with ⟨t2, e2⟩; cases t2 <;> rfl
              rw [List.singleton_append, ← hEq] at h
              simp only [stackRecordBitLen, recordBitLenL_Z] at h
              have h2 : CounterHalfUpdate specL ((.O, 1) :: rs) (pushZL (k + 2) ((.O, 1) :: rs)) 2 (k + 4) false := by simpa [show k + 1 + 0 + 3 = k + 4 by omega] using h
              exact ⟨2, k + 4, false, h2, by omega, by omega, by simp⟩
            | succ d2 =>
              refine ⟨2, k + 4, true, Or.inr ⟨[], [(.Z, k), (.W, 0)], .O, d2 + 2, d2, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, ?_⟩
              · simp [stackRecordBitLen, specL]
              · simp only [stackRecordBitLen, recordBitLenL_Z, recordBitLenL_W]; simp [specL]
              · have : d2 < d2 + 2 ∧ 2 ≤ d2 + 2 := by omega
                simp [this]
              · intro _; rw [bitLenL_pushZL]; simp

private theorem chu_pushO_pushZL (a b : ℕ) (ha : 1 ≤ a) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL xs (pushOL a (pushZL b xs)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ a + b + 2 ∧ (p = true → stackRecordBitLen specL xs < stackRecordBitLen specL (pushOL a (pushZL b xs))) := by
  cases a with
  | zero => omega
  | succ a' =>
    cases b with
    | zero => exact ⟨0, a' + 1, false, chu_pushOL (a' + 1) xs, by omega, by omega, by simp⟩
    | succ b' =>
      obtain ⟨rd, wr, p, hchu, hrd, hwr, hgr⟩ := chu_pushZL (b' + 1) xs
      have hneO : ∀ d rs, pushZL (b' + 1) xs ≠ (.O, d) :: rs := by
        cases b' with
        | zero => exact pushZ1L_ne_O xs
        | succ k =>
          intro d rs heq; dsimp only [pushZL] at heq
          cases hz : pushZ1L xs with
          | nil => rw [hz] at heq; cases heq
          | cons r2 rs2 =>
            rw [hz] at heq; rcases r2 with ⟨t2, e2⟩
            cases t2 <;> simp at heq
      have hpo : pushOL (a' + 1) (pushZL (b' + 1) xs) = [(.O, a')] ++ pushZL (b' + 1) xs := by
        cases hz : pushZL (b' + 1) xs with
        | nil => rfl
        | cons r2 rs2 =>
          rcases r2 with ⟨t2, e2⟩
          cases t2 with
          | O => exact absurd hz (hneO e2 rs2)
          | Z => rfl
          | W => rfl
      rw [hpo]
      have h' := chu_prepend specL [(.O, a')] xs (pushZL (b' + 1) xs) rd wr p hchu
      simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h'
      refine ⟨rd, (a' + 1) + wr, p, h', hrd, by omega, fun hp => ?_⟩
      have := hgr hp
      simp only [List.singleton_append, stackRecordBitLen, recordBitLenL_O]; omega

private theorem chu_pushZ1_pushO1_L (xs : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL xs (pushZ1L (pushOL 1 xs)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 3 ∧
      stackRecordBitLen specL (pushZ1L (pushOL 1 xs)) = stackRecordBitLen specL xs + 2 ∧
      (p = true → stackRecordBitLen specL xs < stackRecordBitLen specL (pushZ1L (pushOL 1 xs))) := by
  have hbl : stackRecordBitLen specL (pushZ1L (pushOL 1 xs)) = stackRecordBitLen specL xs + 2 := by
    have hne : pushOL 1 xs ≠ [] := by
      cases xs with | nil => simp [pushOL] | cons r rs => rcases r with ⟨t, d⟩; cases t <;> simp [pushOL]
    rw [bitLenL_pushZ1L, if_neg hne, bitLenL_pushOL]
  cases xs with
  | nil =>
    exact ⟨0, 2, false, Or.inl ⟨[], [(.Z, 0), (.O, 0)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_Z, recordBitLenL_O], rfl⟩,
      by omega, by omega, hbl, by simp⟩
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z =>
      exact ⟨0, 2, false, Or.inl ⟨[], [(.Z, 0), (.O, 0)], (.Z, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_Z, recordBitLenL_O], rfl⟩,
        by omega, by omega, hbl, by simp⟩
    | W =>
      exact ⟨0, 2, false, Or.inl ⟨[], [(.Z, 0), (.O, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_Z, recordBitLenL_O], rfl⟩,
        by omega, by omega, hbl, by simp⟩
    | O =>
      cases d with
      | zero =>
        have h := chu_drop_prefix specL [(.O, 0)] rs (pushWL 1 rs) 0 3 false (chu_pushWL 1 rs)
        simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h
        exact ⟨1, 3, false, h, by omega, by omega, hbl, by simp⟩
      | succ d' =>
        refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), Or.inr ⟨[], [(.W, 0)], .O, d' + 1, d', rs, rfl, ?_, by decide, ?_, ?_, rfl⟩,
          by omega, by omega, hbl, fun _ => by omega⟩
        · dsimp only [pushOL, pushZ1L]; rfl
        · simp [stackRecordBitLen, specL]
        · simp only [stackRecordBitLen, recordBitLenL_W]; simp [specL]

private theorem chu_pushZ1_pushO1_R (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (pushZ1R (pushOR 1 xs)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 3 ∧
      stackRecordBitLen specR (pushZ1R (pushOR 1 xs)) = stackRecordBitLen specR xs + 2 ∧
      (p = true → stackRecordBitLen specR xs < stackRecordBitLen specR (pushZ1R (pushOR 1 xs))) := by
  have hbl : stackRecordBitLen specR (pushZ1R (pushOR 1 xs)) = stackRecordBitLen specR xs + 2 := by
    have hne : pushOR 1 xs ≠ [] := by
      cases xs with | nil => simp [pushOR] | cons r rs => rcases r with ⟨t, d⟩; cases t <;> simp [pushOR]
    rw [bitLenR_pushZ1R, if_neg hne, bitLenR_pushOR]
  cases xs with
  | nil =>
    exact ⟨0, 2, false, Or.inl ⟨[], [(.Z, 0), (.O, 0)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O], rfl⟩,
      by omega, by omega, hbl, by simp⟩
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z =>
      exact ⟨0, 2, false, Or.inl ⟨[], [(.Z, 0), (.O, 0)], (.Z, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O], rfl⟩,
        by omega, by omega, hbl, by simp⟩
    | W =>
      exact ⟨0, 2, false, Or.inl ⟨[], [(.Z, 0), (.O, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O], rfl⟩,
        by omega, by omega, hbl, by simp⟩
    | O =>
      cases d with
      | zero =>
        have h := chu_drop_prefix specR [(.O, 0)] rs (pushWR 1 rs) 0 3 false (chu_pushWR 1 rs)
        simp only [stackRecordBitLen, recordBitLenR_O, Nat.add_zero] at h
        exact ⟨1, 3, false, h, by omega, by omega, hbl, by simp⟩
      | succ d' =>
        refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), Or.inr ⟨[], [(.W, 0)], .O, d' + 1, d', rs, rfl, ?_, by decide, ?_, ?_, rfl⟩,
          by omega, by omega, hbl, fun _ => by omega⟩
        · dsimp only [pushOR, pushZ1R]; rfl
        · simp [stackRecordBitLen, specR]
        · simp only [stackRecordBitLen, recordBitLenR_W]; simp [specR]

private theorem chu_pushW_pushZ1_pushO1_L (k : ℕ) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL xs (pushWL k (pushZ1L (pushOL 1 xs))) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 3 * k + 3 ∧
      stackRecordBitLen specL (pushWL k (pushZ1L (pushOL 1 xs))) = stackRecordBitLen specL xs + 3 * k + 2 := by
  have hbl : stackRecordBitLen specL (pushWL k (pushZ1L (pushOL 1 xs))) = stackRecordBitLen specL xs + 3 * k + 2 := by
    obtain ⟨_, _, _, _, _, _, hb, _⟩ := chu_pushZ1_pushO1_L xs
    rw [bitLenL_pushWL, hb]; omega
  cases k with
  | zero =>
    obtain ⟨rd, wr, p, hchu, hrd, hwr, _, _⟩ := chu_pushZ1_pushO1_L xs
    exact ⟨rd, wr, p, hchu, hrd, by omega, hbl⟩
  | succ k' =>
    cases xs with
    | nil =>
      exact ⟨0, 3 * (k' + 1) + 2, false,
        Or.inl ⟨[], [(.W, k'), (.Z, 0), (.O, 0)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_W, recordBitLenL_Z, recordBitLenL_O], rfl⟩,
        by omega, by omega, hbl⟩
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | Z =>
        exact ⟨0, 3 * (k' + 1) + 2, false,
          Or.inl ⟨[], [(.W, k'), (.Z, 0), (.O, 0)], (.Z, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_W, recordBitLenL_Z, recordBitLenL_O], rfl⟩,
          by omega, by omega, hbl⟩
      | W =>
        exact ⟨0, 3 * (k' + 1) + 2, false,
          Or.inl ⟨[], [(.W, k'), (.Z, 0), (.O, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_W, recordBitLenL_Z, recordBitLenL_O], rfl⟩,
          by omega, by omega, hbl⟩
      | O =>
        cases d with
        | zero =>
          have heq : pushWL (k' + 1) (pushZ1L (pushOL 1 ((.O, 0) :: rs))) = pushWL (k' + 2) rs := by
            cases rs with
            | nil => simp [pushOL, pushZ1L, pushWL]
            | cons r2 rs2 => rcases r2 with ⟨t2, e2⟩; cases t2 with | W => simp [pushOL, pushZ1L, pushWL]; omega | Z => simp [pushOL, pushZ1L, pushWL] | O => simp [pushOL, pushZ1L, pushWL]
          rw [heq]
          have h := chu_drop_prefix specL [(.O, 0)] rs (pushWL (k' + 2) rs) 0 (3 * (k' + 2)) false (chu_pushWL (k' + 2) rs)
          simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h
          exact ⟨1, 3 * (k' + 2), false, h, by omega, by omega, by rw [← heq]; exact hbl⟩
        | succ d' =>
          refine ⟨1, 3 * (k' + 2), decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
            Or.inr ⟨[], [(.W, k' + 1)], .O, d' + 1, d', rs, rfl, ?_, by decide, ?_, ?_, rfl⟩,
            by omega, by omega, hbl⟩
          · simp [pushOL, pushZ1L, pushWL]
          · simp [stackRecordBitLen, specL]
          · simp only [stackRecordBitLen, recordBitLenL_W]; simp [specL]

private theorem chu_pushO1_pushW_pushZ1_pushO1_L (k : ℕ) (hk : 1 ≤ k) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL xs (pushOL 1 (pushWL k (pushZ1L (pushOL 1 xs)))) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 3 * k + 4 ∧
      stackRecordBitLen specL (pushOL 1 (pushWL k (pushZ1L (pushOL 1 xs)))) = stackRecordBitLen specL xs + 3 * k + 3 := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr, hbl⟩ := chu_pushW_pushZ1_pushO1_L k xs
  have hpo : pushOL 1 (pushWL k (pushZ1L (pushOL 1 xs))) = [(.O, 0)] ++ pushWL k (pushZ1L (pushOL 1 xs)) := by
    cases k with
    | zero => omega
    | succ k' =>
      cases h : pushZ1L (pushOL 1 xs) with
      | nil => rfl
      | cons r rs => rcases r with ⟨t, d⟩; cases t <;> rfl
  rw [hpo]
  have h' := chu_prepend specL [(.O, 0)] xs (pushWL k (pushZ1L (pushOL 1 xs))) rd wr p hchu
  simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h'
  refine ⟨rd, 1 + wr, p, h', hrd, by omega, ?_⟩
  simp only [List.singleton_append, stackRecordBitLen, recordBitLenL_O, hbl]; omega

private theorem chu_pushZ1_pushZ1_pushO1_R (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (pushZ1R (pushZ1R (pushOR 1 xs))) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 4 ∧
      stackRecordBitLen specR (pushZ1R (pushZ1R (pushOR 1 xs))) = stackRecordBitLen specR xs + 3 := by
  have hne1 : pushOR 1 xs ≠ [] := by
    cases xs with | nil => simp [pushOR] | cons r rs => rcases r with ⟨t, d⟩; cases t <;> simp [pushOR]
  have hne2 : pushZ1R (pushOR 1 xs) ≠ [] := by
    cases xs with
    | nil => simp [pushOR, pushZ1R]
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | Z => simp [pushOR, pushZ1R]
      | W => simp [pushOR, pushZ1R]
      | O => cases d with
        | zero => dsimp only [pushOR, pushZ1R, pushWR]; cases rs with | nil => simp | cons r2 rs2 => rcases r2 with ⟨t2, _⟩; cases t2 <;> simp
        | succ _ => simp [pushOR, pushZ1R]
  have hbl : stackRecordBitLen specR (pushZ1R (pushZ1R (pushOR 1 xs))) = stackRecordBitLen specR xs + 3 := by
    rw [bitLenR_pushZ1R, if_neg hne2, bitLenR_pushZ1R, if_neg hne1, bitLenR_pushOR]
  cases xs with
  | nil =>
    exact ⟨0, 3, false, Or.inl ⟨[], [(.Z, 1), (.O, 0)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O], rfl⟩,
      by omega, by omega, hbl⟩
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z =>
      exact ⟨0, 3, false, Or.inl ⟨[], [(.Z, 1), (.O, 0)], (.Z, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O], rfl⟩,
        by omega, by omega, hbl⟩
    | W =>
      exact ⟨0, 3, false, Or.inl ⟨[], [(.Z, 1), (.O, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O], rfl⟩,
        by omega, by omega, hbl⟩
    | O =>
      cases d with
      | zero =>
        have heq : pushZ1R (pushZ1R (pushOR 1 ((.O, 0) :: rs))) = [(.Z, 0)] ++ pushWR 1 rs := by
          dsimp only [pushOR, pushZ1R, pushWR]
          cases rs with | nil => rfl | cons r2 rs2 => rcases r2 with ⟨t2, e2⟩; cases t2 <;> rfl
        rw [heq]
        have h := chu_prepend specR [(.Z, 0)] ((.O, 0) :: rs) (pushWR 1 rs) 1 3 false
          (by have h0 := chu_drop_prefix specR [(.O, 0)] rs (pushWR 1 rs) 0 3 false (chu_pushWR 1 rs)
              simpa [stackRecordBitLen, recordBitLenR_O] using h0)
        simp only [stackRecordBitLen, recordBitLenR_Z, Nat.add_zero] at h
        exact ⟨1, 4, false, h, by omega, by omega, by rw [← heq]; exact hbl⟩
      | succ d' =>
        refine ⟨1, 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
          Or.inr ⟨[], [(.Z, 0), (.W, 0)], .O, d' + 1, d', rs, rfl, rfl, by decide, ?_, ?_, rfl⟩,
          by omega, by omega, hbl⟩
        · simp [stackRecordBitLen, specR]
        · simp only [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_W]; simp [specR]

private theorem chu_pushO1_pushZ1_pushZ1_pushO1_R (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (pushOR 1 (pushZ1R (pushZ1R (pushOR 1 xs)))) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 5 ∧
      stackRecordBitLen specR (pushOR 1 (pushZ1R (pushZ1R (pushOR 1 xs)))) = stackRecordBitLen specR xs + 4 := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr, hbl⟩ := chu_pushZ1_pushZ1_pushO1_R xs
  have hpo : pushOR 1 (pushZ1R (pushZ1R (pushOR 1 xs))) = [(.O, 0)] ++ pushZ1R (pushZ1R (pushOR 1 xs)) := by
    cases hz : pushZ1R (pushZ1R (pushOR 1 xs)) with
    | nil => rfl
    | cons r rs => rcases r with ⟨t, d⟩; cases t with
      | O => exact absurd hz (pushZ1R_ne_O _ _ _)
      | Z => rfl | W => rfl
  rw [hpo]
  have h' := chu_prepend specR [(.O, 0)] xs _ rd wr p hchu
  simp only [stackRecordBitLen, recordBitLenR_O, Nat.add_zero] at h'
  exact ⟨rd, 1 + wr, p, h', hrd, by omega, by simp [stackRecordBitLen, recordBitLenR_O, hbl]; omega⟩

private theorem chu_pushW_pushZ1_pushZ1_pushO1_R (e : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (pushWR (e + 1) (pushZ1R (pushZ1R (pushOR 1 xs)))) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 3 * (e + 1) + 4 ∧
      stackRecordBitLen specR (pushWR (e + 1) (pushZ1R (pushZ1R (pushOR 1 xs)))) = stackRecordBitLen specR xs + 3 * (e + 1) + 3 := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr, hbl⟩ := chu_pushZ1_pushZ1_pushO1_R xs
  have hpw : pushWR (e + 1) (pushZ1R (pushZ1R (pushOR 1 xs))) = [(.W, e)] ++ pushZ1R (pushZ1R (pushOR 1 xs)) := by
    -- pushZ1R (pushZ1R (pushOR 1 xs)) ALWAYS starts with .Z!
    cases xs with
    | nil => rfl
    | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | Z => rfl
      | W => rfl
      | O => cases d with
        | zero => dsimp only [pushOR, pushZ1R, pushWR]; cases rs with | nil => rfl | cons r2 rs2 => rcases r2 with ⟨t2, _⟩; cases t2 <;> rfl
        | succ _ => rfl
  rw [hpw]
  have h' := chu_prepend specR [(.W, e)] xs _ rd wr p hchu
  simp only [stackRecordBitLen, recordBitLenR_W, Nat.add_zero] at h'
  exact ⟨rd, 3 * (e + 1) + wr, p, h', hrd, by omega, by simp [stackRecordBitLen, recordBitLenR_W, hbl]; omega⟩

private theorem chu_pushW_pushZ1_R (e : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (pushWR (e + 1) (pushZ1R xs)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 * (e + 1) + 3 ∧
      (xs ≠ [] → stackRecordBitLen specR (pushWR (e + 1) (pushZ1R xs)) = stackRecordBitLen specR xs + 3 * (e + 1) + 1) := by
  have hbl : xs ≠ [] → stackRecordBitLen specR (pushWR (e + 1) (pushZ1R xs)) = stackRecordBitLen specR xs + 3 * (e + 1) + 1 := by
    intro hne; rw [bitLenR_pushWR, bitLenR_pushZ1R, if_neg hne]; omega
  cases xs with
  | nil =>
    exact ⟨0, 3 * (e + 1), false, chu_pushWR (e + 1) [], by omega, by omega, hbl⟩
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | Z =>
      obtain ⟨rd, wr, p, hchu, hrd, hwr, _⟩ := chu_pushZ1R ((.Z, d) :: rs)
      have hpw : pushWR (e + 1) (pushZ1R ((.Z, d) :: rs)) = [(.W, e)] ++ pushZ1R ((.Z, d) :: rs) := rfl
      rw [hpw]
      have h' := chu_prepend specR [(.W, e)] ((.Z, d) :: rs) _ rd wr p hchu
      simp only [stackRecordBitLen, recordBitLenR_W, Nat.add_zero] at h'
      exact ⟨rd, 3 * (e + 1) + wr, p, h', hrd, by omega, hbl⟩
    | W =>
      exact ⟨0, 3 * (e + 1) + 1, false,
        Or.inl ⟨[], [(.W, e), (.Z, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_W, recordBitLenR_Z], rfl⟩,
        by omega, by omega, hbl⟩
    | O =>
      cases d with
      | zero =>
        exact ⟨0, 3 * (e + 1) + 1, false,
          Or.inl ⟨[], [(.W, e), (.Z, 0)], (.O, 0) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_W, recordBitLenR_Z], rfl⟩,
          by omega, by omega, hbl⟩
      | succ d1 =>
        cases d1 with
        | zero =>
          have heq : pushWR (e + 1) (pushZ1R ((.O, 1) :: rs)) = pushWR (e + 2) rs := by
            cases rs with
            | nil => simp [pushZ1R, pushWR]
            | cons r2 rs2 => rcases r2 with ⟨t2, f⟩; cases t2 with | W => simp [pushZ1R, pushWR]; omega | Z => simp [pushZ1R, pushWR] | O => simp [pushZ1R, pushWR]
          rw [heq]
          have h := chu_drop_prefix specR [(.O, 1)] rs (pushWR (e + 2) rs) 0 (3 * (e + 2)) false (chu_pushWR (e + 2) rs)
          simp only [stackRecordBitLen, recordBitLenR_O, Nat.add_zero] at h
          exact ⟨2, 3 * (e + 2), false, h, by omega, by omega, by rw [← heq]; exact hbl⟩
        | succ d2 =>
          refine ⟨2, 3 * (e + 2), true, Or.inr ⟨[], [(.W, e + 1)], .O, d2 + 2, d2, rs, rfl, ?_, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, hbl⟩
          · simp [pushZ1R, pushWR]
          · simp [stackRecordBitLen, specR]
          · simp only [stackRecordBitLen, recordBitLenR_W]; simp [specR]
          · have : d2 < d2 + 2 ∧ 2 ≤ d2 + 2 := by omega
            simp [this]

private theorem chu_pushO1_pushZ1_R (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (pushOR 1 (pushZ1R xs)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 4 ∧
      (xs ≠ [] → stackRecordBitLen specR (pushOR 1 (pushZ1R xs)) = stackRecordBitLen specR xs + 2) := by
  obtain ⟨rd, wr, p, hchu, hrd, hwr, _⟩ := chu_pushZ1R xs
  have hpo : pushOR 1 (pushZ1R xs) = [(.O, 0)] ++ pushZ1R xs := by
    cases hz : pushZ1R xs with
    | nil => rfl
    | cons r rs => rcases r with ⟨t, d⟩; cases t with
      | O => exact absurd hz (pushZ1R_ne_O _ _ _)
      | Z => rfl | W => rfl
  rw [hpo]
  have h' := chu_prepend specR [(.O, 0)] xs _ rd wr p hchu
  simp only [stackRecordBitLen, recordBitLenR_O, Nat.add_zero] at h'
  exact ⟨rd, 1 + wr, p, h', hrd, by omega, fun hne => by
    simp only [List.singleton_append, stackRecordBitLen, recordBitLenR_O, bitLenR_pushZ1R, if_neg hne]; omega⟩

private theorem chu_push01PairsR (q : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (push01PairsR q xs) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 2 * q + 1 ∧
      stackRecordBitLen specR (push01PairsR q xs) = stackRecordBitLen specR xs + 2 * q ∧
      (p = true → 1 ≤ q) := by
  cases q with
  | zero => exact ⟨0, 0, false, chu_refl specR xs, by omega, by omega, by simp [push01PairsR], by simp⟩
  | succ k =>
    obtain ⟨rd, wr, p, hchu, hrd, hwr, _, _⟩ := chu_pushZ1_pushO1_R xs
    have h' := chu_prepend specR (repZOR k) xs (pushZ1R (pushOR 1 xs)) rd wr p hchu
    rw [bitLenR_repZOR] at h'
    exact ⟨rd, 2 * k + wr, p, h', hrd, by omega, bitLenR_push01PairsR (k + 1) xs, fun _ => by omega⟩

private theorem chu_pushO1_push01PairsR (q : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR xs (pushOR 1 (push01PairsR q xs)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 2 * q + 2 ∧
      stackRecordBitLen specR (pushOR 1 (push01PairsR q xs)) = stackRecordBitLen specR xs + 2 * q + 1 := by
  cases q with
  | zero =>
    exact ⟨0, 1, false, chu_pushOR 1 xs, by omega, by omega, by rw [push01PairsR, bitLenR_pushOR]⟩
  | succ k =>
    obtain ⟨rd, wr, p, hchu, hrd, hwr, hbl, _⟩ := chu_push01PairsR (k + 1) xs
    have hpo : pushOR 1 (push01PairsR (k + 1) xs) = [(.O, 0)] ++ push01PairsR (k + 1) xs := by
      cases k with
      | zero =>
        change pushOR 1 (pushZ1R (pushOR 1 xs)) = [(.O, 0)] ++ pushZ1R (pushOR 1 xs)
        cases hz : pushZ1R (pushOR 1 xs) with
        | nil => rfl
        | cons r rs => rcases r with ⟨t, d⟩; cases t with
          | O => exact absurd hz (pushZ1R_ne_O _ _ _)
          | Z => rfl | W => rfl
      | succ k' => rfl
    rw [hpo]
    have h' := chu_prepend specR [(.O, 0)] xs _ rd wr p hchu
    simp only [stackRecordBitLen, recordBitLenR_O, Nat.add_zero] at h'
    exact ⟨rd, 1 + wr, p, h', hrd, by omega, by simp [stackRecordBitLen, recordBitLenR_O, hbl]; omega⟩

/-! ### Active-side `tail` + `push` `CounterHalfUpdate` helpers -/

private theorem chu_decZ1_pushO1_L (d : ℕ) (Lt : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL ((.Z, d) :: Lt) (pushOL 1 (tailZL d Lt)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 1 ∧
      stackRecordBitLen specL (pushOL 1 (tailZL d Lt)) = stackRecordBitLen specL ((.Z, d) :: Lt) := by
  cases d with
  | zero =>
    have h := chu_drop_prefix specL [(.Z, 0)] Lt (pushOL 1 Lt) 0 1 false (chu_pushOL 1 Lt)
    simp only [stackRecordBitLen, recordBitLenL_Z, Nat.add_zero] at h
    exact ⟨1, 1, false, h, by omega, by omega, by simp [tailZL, bitLenL_pushOL, stackRecordBitLen, recordBitLenL_Z]; omega⟩
  | succ d' =>
    refine ⟨1, 1, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
      Or.inr ⟨[], [(.O, 0)], .Z, d' + 1, d', Lt, rfl, rfl, by decide, ?_, ?_, rfl⟩,
      by omega, by omega, ?_⟩
    · simp [stackRecordBitLen, specL]
    · simp only [stackRecordBitLen, recordBitLenL_O]; simp [specL]
    · simp [tailZL, pushOL, stackRecordBitLen, recordBitLenL_O, recordBitLenL_Z]; omega

private theorem chu_decZ1_pushO1_R (d : ℕ) (Rt : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR ((.Z, d) :: Rt) (pushOR 1 (tailZR d Rt)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 1 ∧
      stackRecordBitLen specR (pushOR 1 (tailZR d Rt)) = stackRecordBitLen specR ((.Z, d) :: Rt) := by
  cases d with
  | zero =>
    have h := chu_drop_prefix specR [(.Z, 0)] Rt (pushOR 1 Rt) 0 1 false (chu_pushOR 1 Rt)
    simp only [stackRecordBitLen, recordBitLenR_Z, Nat.add_zero] at h
    exact ⟨1, 1, false, h, by omega, by omega, by simp [tailZR, bitLenR_pushOR, stackRecordBitLen, recordBitLenR_Z]; omega⟩
  | succ d' =>
    refine ⟨1, 1, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
      Or.inr ⟨[], [(.O, 0)], .Z, d' + 1, d', Rt, rfl, rfl, by decide, ?_, ?_, rfl⟩,
      by omega, by omega, ?_⟩
    · simp [stackRecordBitLen, specR]
    · simp only [stackRecordBitLen, recordBitLenR_O]; simp [specR]
    · simp [tailZR, pushOR, stackRecordBitLen, recordBitLenR_O, recordBitLenR_Z]; omega

private theorem chu_decZ2_pushO1_L (d : ℕ) (Lt : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL ((.Z, d + 1) :: Lt) (pushOL 1 (tailZL d Lt)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 1 ∧
      stackRecordBitLen specL (pushOL 1 (tailZL d Lt)) + 1 = stackRecordBitLen specL ((.Z, d + 1) :: Lt) := by
  cases d with
  | zero =>
    have h := chu_drop_prefix specL [(.Z, 1)] Lt (pushOL 1 Lt) 0 1 false (chu_pushOL 1 Lt)
    simp only [stackRecordBitLen, recordBitLenL_Z, Nat.add_zero] at h
    exact ⟨2, 1, false, h, by omega, by omega, by simp [tailZL, bitLenL_pushOL, stackRecordBitLen, recordBitLenL_Z]; omega⟩
  | succ d' =>
    refine ⟨2, 1, decide (d' < d' + 2 ∧ 2 ≤ d' + 2),
      Or.inr ⟨[], [(.O, 0)], .Z, d' + 2, d', Lt, rfl, rfl, by decide, ?_, ?_, rfl⟩,
      by omega, by omega, ?_⟩
    · simp [stackRecordBitLen, specL]
    · simp only [stackRecordBitLen, recordBitLenL_O]; simp [specL]
    · simp [tailZL, pushOL, stackRecordBitLen, recordBitLenL_O, recordBitLenL_Z]; omega

private theorem chu_decZ2_pushO1_R (d : ℕ) (Rt : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR ((.Z, d + 1) :: Rt) (pushOR 1 (tailZR d Rt)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 1 ∧
      stackRecordBitLen specR (pushOR 1 (tailZR d Rt)) + 1 = stackRecordBitLen specR ((.Z, d + 1) :: Rt) := by
  cases d with
  | zero =>
    have h := chu_drop_prefix specR [(.Z, 1)] Rt (pushOR 1 Rt) 0 1 false (chu_pushOR 1 Rt)
    simp only [stackRecordBitLen, recordBitLenR_Z, Nat.add_zero] at h
    exact ⟨2, 1, false, h, by omega, by omega, by simp [tailZR, bitLenR_pushOR, stackRecordBitLen, recordBitLenR_Z]; omega⟩
  | succ d' =>
    refine ⟨2, 1, decide (d' < d' + 2 ∧ 2 ≤ d' + 2),
      Or.inr ⟨[], [(.O, 0)], .Z, d' + 2, d', Rt, rfl, rfl, by decide, ?_, ?_, rfl⟩,
      by omega, by omega, ?_⟩
    · simp [stackRecordBitLen, specR]
    · simp only [stackRecordBitLen, recordBitLenR_O]; simp [specR]
    · simp [tailZR, pushOR, stackRecordBitLen, recordBitLenR_O, recordBitLenR_Z]; omega

private theorem chu_decW1_pushO3_L (d : ℕ) (Lt : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL ((.W, d) :: Lt) (pushOL 3 (tailWL d Lt)) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 3 ∧
      stackRecordBitLen specL (pushOL 3 (tailWL d Lt)) = stackRecordBitLen specL ((.W, d) :: Lt) := by
  cases d with
  | zero =>
    have h := chu_drop_prefix specL [(.W, 0)] Lt (pushOL 3 Lt) 0 3 false (chu_pushOL 3 Lt)
    simp only [stackRecordBitLen, recordBitLenL_W, Nat.add_zero] at h
    exact ⟨3, 3, false, h, by omega, by omega, by simp [tailWL, bitLenL_pushOL, stackRecordBitLen, recordBitLenL_W]; omega⟩
  | succ d' =>
    refine ⟨3, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
      Or.inr ⟨[], [(.O, 2)], .W, d' + 1, d', Lt, rfl, rfl, by decide, ?_, ?_, rfl⟩,
      by omega, by omega, ?_⟩
    · simp [stackRecordBitLen, specL]
    · simp only [stackRecordBitLen, recordBitLenL_O]; simp [specL]
    · simp [tailWL, pushOL, stackRecordBitLen, recordBitLenL_O, recordBitLenL_W]; omega

private theorem chu_decW1_pushO3_R (d : ℕ) (Rt : List (TokR × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specR ((.W, d) :: Rt) (pushOR 3 (tailWR d Rt)) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 3 ∧
      stackRecordBitLen specR (pushOR 3 (tailWR d Rt)) = stackRecordBitLen specR ((.W, d) :: Rt) := by
  cases d with
  | zero =>
    have h := chu_drop_prefix specR [(.W, 0)] Rt (pushOR 3 Rt) 0 3 false (chu_pushOR 3 Rt)
    simp only [stackRecordBitLen, recordBitLenR_W, Nat.add_zero] at h
    exact ⟨3, 3, false, h, by omega, by omega, by simp [tailWR, bitLenR_pushOR, stackRecordBitLen, recordBitLenR_W]; omega⟩
  | succ d' =>
    refine ⟨3, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
      Or.inr ⟨[], [(.O, 2)], .W, d' + 1, d', Rt, rfl, rfl, by decide, ?_, ?_, rfl⟩,
      by omega, by omega, ?_⟩
    · simp [stackRecordBitLen, specR]
    · simp only [stackRecordBitLen, recordBitLenR_O]; simp [specR]
    · simp [tailWR, pushOR, stackRecordBitLen, recordBitLenR_O, recordBitLenR_W]; omega

private theorem chu_pushZ1L_ne_O (xs : List (TokL × ℕ)) (hneO : ∀ e rs, xs ≠ (.O, e) :: rs) :
    ∃ wr, CounterHalfUpdate specL xs (pushZ1L xs) 0 wr false ∧ wr ≤ 1 := by
  cases xs with
  | nil => exact ⟨0, chu_refl specL [], by omega⟩
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | O => exact absurd rfl (hneO d rs)
    | Z =>
      refine ⟨1, Or.inr ⟨[], [], .Z, d, d + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega⟩
      · simp [stackRecordBitLen, specL]
      · simp [stackRecordBitLen, specL]
      · simp
    | W =>
      exact ⟨1, Or.inl ⟨[], [(.Z, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenL_Z], rfl⟩, by omega⟩

private theorem chu_pushZ1R_ne_O (xs : List (TokR × ℕ)) (hneO : ∀ e rs, xs ≠ (.O, e) :: rs) :
    ∃ wr, CounterHalfUpdate specR xs (pushZ1R xs) 0 wr false ∧ wr ≤ 1 := by
  cases xs with
  | nil => exact ⟨0, chu_refl specR [], by omega⟩
  | cons r rs =>
    rcases r with ⟨t, d⟩
    cases t with
    | O => exact absurd rfl (hneO d rs)
    | Z =>
      refine ⟨1, Or.inr ⟨[], [], .Z, d, d + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega⟩
      · simp [stackRecordBitLen, specR]
      · simp [stackRecordBitLen, specR]
      · simp
    | W =>
      exact ⟨1, Or.inl ⟨[], [(.Z, 0)], (.W, d) :: rs, rfl, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_Z], rfl⟩, by omega⟩

private theorem chu_decO1_pushZ1_R (d : ℕ) (Rt : List (TokR × ℕ))
    (hneO : ∀ e rs, Rt ≠ (.O, e) :: rs) :
    ∃ rd wr p, CounterHalfUpdate specR ((.O, d) :: Rt) (pushZ1R (tailOR d Rt)) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 3 ∧
      (p = true → stackRecordBitLen specR (pushZ1R (tailOR d Rt)) = stackRecordBitLen specR ((.O, d) :: Rt)) := by
  cases d with
  | zero =>
    obtain ⟨wr, hchu, hwr⟩ := chu_pushZ1R_ne_O Rt hneO
    have h := chu_drop_prefix specR [(.O, 0)] Rt (pushZ1R Rt) 0 wr false hchu
    simp only [stackRecordBitLen, recordBitLenR_O, Nat.add_zero] at h
    exact ⟨1, wr, false, h, by omega, by omega, by simp⟩
  | succ d1 =>
    cases d1 with
    | zero =>
      refine ⟨2, 2, false, Or.inl ⟨[(.O, 1)], [(.Z, 0), (.O, 0)], Rt, rfl, rfl, by simp [stackRecordBitLen, recordBitLenR_O], by simp [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O], rfl⟩,
        by omega, by omega, by simp⟩
    | succ d2 =>
      cases d2 with
      | zero =>
        have h := chu_drop_prefix specR [(.O, 2)] Rt (pushWR 1 Rt) 0 3 false (chu_pushWR 1 Rt)
        simp only [stackRecordBitLen, recordBitLenR_O, Nat.add_zero] at h
        exact ⟨3, 3, false, h, by omega, by omega, by simp⟩
      | succ d3 =>
        refine ⟨3, 3, true, Or.inr ⟨[], [(.W, 0)], .O, d3 + 3, d3, Rt, rfl, rfl, by decide, ?_, ?_, ?_⟩,
          by omega, by omega, ?_⟩
        · simp [stackRecordBitLen, specR]
        · simp only [stackRecordBitLen, recordBitLenR_W]; simp [specR]
        · have : d3 < d3 + 3 ∧ 2 ≤ d3 + 3 := by omega
          simp [this]
        · intro _; simp [tailOR, pushZ1R, stackRecordBitLen, recordBitLenR_W, recordBitLenR_O]; omega

private theorem chu_decO_pushO1_pushZ1_L (k_drop : ℕ) (d : ℕ) (Lt : List (TokL × ℕ))
    (hneO : ∀ e rs, Lt ≠ (.O, e) :: rs) :
    ∃ rd wr p, CounterHalfUpdate specL ((.O, d + k_drop) :: Lt) (pushOL 1 (pushZ1L (tailOL d Lt))) rd wr p ∧
      rd ≤ k_drop + 3 ∧ wr ≤ 4 ∧
      (p = true → stackRecordBitLen specL (pushOL 1 (pushZ1L (tailOL d Lt))) + k_drop =
        stackRecordBitLen specL ((.O, d + k_drop) :: Lt) + 1) := by
  cases d with
  | zero =>
    obtain ⟨wr, hchu, hwr⟩ := chu_pushZ1L_ne_O Lt hneO
    have hpo : pushOL 1 (pushZ1L Lt) = [(.O, 0)] ++ pushZ1L Lt := by
      cases hz : pushZ1L Lt with
      | nil => rfl
      | cons r rs => rcases r with ⟨t, e⟩; cases t with
        | O => exact absurd hz (pushZ1L_ne_O _ _ _)
        | Z => rfl | W => rfl
    have h1 := chu_prepend specL [(.O, 0)] Lt (pushZ1L Lt) 0 wr false hchu
    simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h1
    have h2 := chu_drop_prefix specL [(.O, 0 + k_drop)] Lt ([(.O, 0)] ++ pushZ1L Lt) 0 (1 + wr) false h1
    simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h2
    rw [← hpo] at h2
    exact ⟨k_drop + 1, 1 + wr, false, by simpa [tailOL, Nat.zero_add] using h2, by omega, by omega, by simp⟩
  | succ d1 =>
    cases d1 with
    | zero =>
      refine ⟨k_drop + 2, 3, false,
        Or.inl ⟨[(.O, 1 + k_drop)], [(.O, 0), (.Z, 0), (.O, 0)], Lt, rfl, rfl,
          by simp [stackRecordBitLen, recordBitLenL_O]; omega,
          by simp [stackRecordBitLen, recordBitLenL_O, recordBitLenL_Z], rfl⟩,
        by omega, by omega, by simp⟩
    | succ d2 =>
      cases d2 with
      | zero =>
        have h1 := chu_prepend specL [(.O, 0)] Lt (pushWL 1 Lt) 0 3 false (chu_pushWL 1 Lt)
        simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h1
        have hpo : pushOL 1 (pushWL 1 Lt) = [(.O, 0)] ++ pushWL 1 Lt := by
          cases Lt with | nil => rfl | cons r rs => rcases r with ⟨t, e⟩; cases t <;> rfl
        rw [← hpo] at h1
        have h2 := chu_drop_prefix specL [(.O, 2 + k_drop)] Lt (pushOL 1 (pushWL 1 Lt)) 0 4 false h1
        simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at h2
        exact ⟨k_drop + 3, 4, false, by simpa [tailOL, pushZ1L, show 2 + k_drop + 1 = k_drop + 3 by omega] using h2, by omega, by omega, by simp⟩
      | succ d3 =>
        refine ⟨k_drop + 3, 4, true,
          Or.inr ⟨[], [(.O, 0), (.W, 0)], .O, d3 + 3 + k_drop, d3, Lt, rfl, rfl, by decide, ?_, ?_, ?_⟩,
          by omega, by omega, ?_⟩
        · simp [stackRecordBitLen, specL]; omega
        · simp only [stackRecordBitLen, recordBitLenL_O, recordBitLenL_W]; simp [specL]; omega
        · have : d3 < d3 + 3 + k_drop ∧ 2 ≤ d3 + 3 + k_drop := by omega
          simp [this]
        · intro _; simp [tailOL, pushZ1L, pushOL, stackRecordBitLen, recordBitLenL_O, recordBitLenL_W]; omega

/-! ### Glue Lemmas for `CounterUnifiedJBLU` (`cL = cR = cL' = cR' = 0`) -/

private theorem jblu_mk {isR isR' : Bool} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL L L' rdL wrL pL)
    (hR : CounterHalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16)
    (hwr : wrL + wrR ≤ k + 16)
    (hsim : ¬ ((pL = true ∧ ¬ (stackRecordBitLen specL L < stackRecordBitLen specL L')) ∧
               (pR = true ∧ ¬ (stackRecordBitLen specR R < stackRecordBitLen specR R'))))
    (hsame : isR = isR' →
      if isR then (L' = [] ∨ stackRecordBitLen specL L ≤ stackRecordBitLen specL L') ∧ pR = false
      else (R' = [] ∨ stackRecordBitLen specR R ≤ stackRecordBitLen specR R') ∧ pL = false)
    (hpL : pL = true → stackRecordBitLen specL L < stackRecordBitLen specL L' ∨
      (isR = false ∧ isR' = true ∧ stackRecordBitLen specL L + stackRecordBitLen specR R ≤ stackRecordBitLen specL L' + stackRecordBitLen specR R'))
    (hpR : pR = true → stackRecordBitLen specR R < stackRecordBitLen specR R' ∨
      (isR = true ∧ isR' = false ∧ stackRecordBitLen specL L + stackRecordBitLen specR R ≤ stackRecordBitLen specL L' + stackRecordBitLen specR R')) :
    CounterUnifiedJBLU specL specR isR isR' 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.zero_add] using hsim
  · simpa only [Nat.zero_add] using hsame
  · simpa only [Nat.zero_add] using hpL
  · simpa only [Nat.zero_add] using hpR

/-! ## Section 7: `stepCost` & Complete Soundness Theorem (`step_sound_core`) -/

def stepCost (s : GLCState ListCounterMode TokL TokR) : ℕ :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => 1
    | (.Z, 0) :: _ => 1
    | (.Z, _ + 1) :: _ => 2
    | (.O, _) :: _ => 1
    | (.W, d) :: _ =>
      let mm := d / 2
      if d % 2 == 0 then 16 * mm + 4 else 16 * (mm + 1)
  | .mBR =>
    match s.R with
    | [] => 1
    | (.Z, _) :: _ => 1
    | (.W, _) :: _ => 1
    | (.O, d) :: Rt =>
      match Rt with
      | [] => 3 * d + 2
      | (.Z, 0) :: _ => 3 * d + 2
      | (.Z, 1) :: _ => 3 * d + 3
      | (.Z, _ + 2) :: _ => 3 * d + 4
      | (.W, e) :: _ =>
        match s.L with
        | [] =>
          if e % 2 == 0 then 3 * d + 12 + 16 * (e / 2)
          else 3 * d + 16 + 16 * (e / 2)
        | _ :: _ => 3 * d + 3
      | (.O, _) :: _ => 0
  | .mCL =>
    match s.L with
    | [] => 1
    | (.Z, _) :: _ => 1
    | (.W, _) :: _ => 1
    | (.O, 0) :: _ => 2
    | (.O, 1) :: _ => 2
    | (.O, 2) :: Lt =>
      match Lt with
      | [] => 4
      | (.Z, 0) :: _ => 4
      | (.Z, _ + 1) :: _ => 5
      | (.W, e) :: _ => 3 * (e + 1) + 3
      | (.O, _) :: _ => 0
    | (.O, _ + 3) :: _ => 5
  | .mEL =>
    match s.L with
    | [] => 1
    | (.Z, 0) :: _ => 1
    | (.Z, _ + 1) :: _ => 2
    | (.W, d) :: _ => 3 * (d + 1)
    | (.O, 0) :: Lt =>
      match Lt with
      | [] => 2
      | (.Z, 0) :: _ => 2
      | (.Z, _ + 1) :: _ => 3
      | (.W, e) :: _ => 3 * (e + 1) + 1
      | (.O, _) :: _ => 0
    | (.O, _ + 1) :: _ => 3
  | .mFL =>
    match s.L with
    | (.O, d) :: _ =>
      let q := d / 2
      if d % 2 == 1 then 2 * (q + 1) else 2 * q + 2
    | _ => 0

private def targetDir : ListCounterMode → Dir
  | .mAR => Dir.right
  | .mBR => Dir.right
  | .mCL => Dir.left
  | .mEL => Dir.left
  | .mFL => Dir.left

private theorem targetDir_eq (m : ListCounterMode) :
    (if modeIsRight m then Dir.right else Dir.left) = targetDir m := by
  cases m <;> rfl

private theorem step_sound_core (s s' : GLCState ListCounterMode TokL TokR)
    (hv : validState s = true) (hs : stepMacro s = some s') :
    validSideL s'.L = true ∧ validSideR s'.R = true ∧
    ReachesDir (evalListCounterCfg s) (evalListCounterCfg s') (stepCost s) (targetDir s'.mode) ∧
    CounterUnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
      0 0 0 0 s.L s'.L s.R s'.R (stepCost s) := by
  rcases s with ⟨m, L, R⟩
  have hvs := hv
  simp only [validState, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, hvR⟩, hacc⟩
  cases m with
  | mAR =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at hs; subst hs
      refine ⟨validSideL_pushOL 1 hvL, hvR, ?_, ?_⟩
      · dsimp only [evalListCounterCfg, targetDir, stepCost]; rw [encR_nil]
        have h := rd_step_A0_R (encCounterHalf specL L) default
        rw [zero_cons_default] at h
        simpa only [encL_pushOL, rep1] using h
      · dsimp only [modeIsRight, stepCost]
        exact jblu_mk (by omega) (chu_pushOL 1 L) (chu_refl specR []) (by omega) (by omega)
          (by simp) (fun _ => ⟨Or.inr (by rw [bitLenL_pushOL]; omega), rfl⟩) (by simp) (by simp)
    | cons rR Rt =>
      rcases rR with ⟨tR, d⟩
      cases tR with
      | Z =>
        cases d with
        | zero =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          refine ⟨validSideL_pushOL 1 hvL, validSideR_tail hvR, ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            rw [encR_cons_Z, rep0, encL_pushOL, rep1]
            exact rd_step_A0_R (encCounterHalf specL L) (encCounterHalf specR Rt)
          · have hR : CounterHalfUpdate specR ((.Z, 0) :: Rt) Rt 1 0 false := by
              simpa [stackRecordBitLen, recordBitLenR_Z] using chu_caseA specR [(.Z, 0)] [] Rt
            dsimp only [modeIsRight, stepCost]
            exact jblu_mk (by omega) (chu_pushOL 1 L) hR (by omega) (by omega)
              (by simp) (fun _ => ⟨Or.inr (by rw [bitLenL_pushOL]; omega), rfl⟩) (by simp) (by simp)
        | succ d' =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          refine ⟨validSideL_pushOL 1 hvL, validSideR_pushOR 1 (validSideR_tailZR hvR), ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            rw [encR_cons_Z, rep0, rep0, encL_pushOL, rep1, encR_pushOR, rep1, encR_tailZR]
            exact rd_trans (rd_step_A0_R (encCounterHalf specL L) ((0 : Fin 2) >> rep0 d' (encCounterHalf specR Rt)))
              (rd_step_B0_R ((1 : Fin 2) >> encCounterHalf specL L) (rep0 d' (encCounterHalf specR Rt)))
          · obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_decZ2_pushO1_R d' Rt
            dsimp only [modeIsRight, stepCost]
            exact jblu_mk (by omega) (chu_pushOL 1 L) hchuR (by omega) (by omega)
              (by simp) (fun h => Bool.noConfusion h) (by simp)
              (fun _ => Or.inr ⟨rfl, rfl, by rw [bitLenL_pushOL]; omega⟩)
      | O =>
        simp only [stepMacro, Option.some.injEq] at hs; subst hs
        refine ⟨hvL, validSideR_pushZ1R (validSideR_tailOR hvR), ?_, ?_⟩
        · dsimp only [evalListCounterCfg, targetDir, stepCost]
          rw [encR_cons_O, rep1, encR_pushZ1R, encR_tailOR]
          exact rd_step_A1_R (encCounterHalf specL L) (rep1 d (encCounterHalf specR Rt))
        · have hneO : ∀ e rs, Rt ≠ (.O, e) :: rs := fun e rs heq => by subst heq; exact validSideR_ne_same hvR
          obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_decO1_pushZ1_R d Rt hneO
          dsimp only [modeIsRight, stepCost]
          exact jblu_mk (by omega) (chu_refl specL L) hchuR (by omega) (by omega)
            (by simp) (fun h => Bool.noConfusion h) (by simp)
            (fun hp => Or.inr ⟨rfl, rfl, by have := hblR hp; omega⟩)
      | W =>
        dsimp only [stepMacro] at hs
        by_cases hev : d % 2 == 0
        · simp only [hev, ↓reduceIte, Option.some.injEq] at hs; subst hs
          have hdeq : d = 2 * (d / 2) := by simp at hev; omega
          refine ⟨validSideL_pushWL _ (validSideL_pushZ1L (validSideL_pushOL 1 hvL)),
                  validSideR_pushOR 1 (validSideR_tail hvR), ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            simp only [hev, ↓reduceIte]
            rw [encR_cons_W, show d + 1 = 2 * (d / 2) + 1 by omega, encL_pushWL, encL_pushZ1L, encL_pushOL, rep1, encR_pushOR, rep1]
            exact sweep_A_W_odd_ms (d / 2) (encCounterHalf specL L) (encCounterHalf specR Rt)
          · dsimp only [modeIsRight, stepCost]
            simp only [hev, ↓reduceIte]
            obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hblL⟩ := chu_pushW_pushZ1_pushO1_L (2 * (d / 2)) L
            have hchuR : CounterHalfUpdate specR ((.W, d) :: Rt) (pushOR 1 Rt) (3 * (d + 1)) 1 false := by
              have h := chu_drop_prefix specR [(.W, d)] Rt (pushOR 1 Rt) 0 1 false (chu_pushOR 1 Rt)
              simpa [stackRecordBitLen, recordBitLenR_W] using h
            exact jblu_mk (by omega) hchuL hchuR (by omega) (by omega)
              (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩)
              (fun _ => Or.inl (by omega)) (by simp)
        · have hevf : (d % 2 == 0) = false := by simpa using hev
          simp only [hevf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
          have hdeq : d + 1 = 2 * (d / 2 + 1) := by simp at hev; omega
          refine ⟨validSideL_pushOL 1 (validSideL_pushWL _ (validSideL_pushZ1L (validSideL_pushOL 1 hvL))),
                  validSideR_tail hvR, ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            simp only [hevf, Bool.false_eq_true, ↓reduceIte]
            rw [encR_cons_W, hdeq, encL_pushOL, rep1, encL_pushWL, encL_pushZ1L, encL_pushOL, rep1]
            exact sweep_A_WW (d / 2) (encCounterHalf specL L) (encCounterHalf specR Rt)
          · dsimp only [modeIsRight, stepCost]
            simp only [hevf, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hblL⟩ :=
              chu_pushO1_pushW_pushZ1_pushO1_L (2 * (d / 2) + 1) (by omega) L
            have hchuR : CounterHalfUpdate specR ((.W, d) :: Rt) Rt (3 * (d + 1)) 0 false := by
              simpa [stackRecordBitLen, recordBitLenR_W] using chu_caseA specR [(.W, d)] [] Rt
            exact jblu_mk (by omega) hchuL hchuR (by omega) (by omega)
              (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩)
              (fun _ => Or.inl (by omega)) (by simp)
  | mBR =>
    cases R with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at hs; subst hs
      refine ⟨hvL, rfl, ?_, ?_⟩
      · dsimp only [evalListCounterCfg, targetDir, stepCost]; rw [encR_nil]
        have h := rd_step_B0_R (encCounterHalf specL L) default
        rw [zero_cons_default] at h
        simpa only [encR_cons_O, rep1, encR_nil] using h
      · have hR : CounterHalfUpdate specR [] [(.O, 0)] 0 1 false := by
          simpa [stackRecordBitLen, recordBitLenR_O] using chu_caseA specR [] [(.O, 0)] []
        dsimp only [modeIsRight, stepCost]
        exact jblu_mk (by omega) (chu_refl specL L) hR (by omega) (by omega)
          (by simp) (fun h => Bool.noConfusion h) (by simp) (by simp)
    | cons rR Rt =>
      rcases rR with ⟨tR, d⟩
      cases tR with
      | Z =>
        simp only [stepMacro, Option.some.injEq] at hs; subst hs
        refine ⟨hvL, validSideR_pushOR 1 (validSideR_tailZR hvR), ?_, ?_⟩
        · dsimp only [evalListCounterCfg, targetDir, stepCost]
          rw [encR_cons_Z, rep0, encR_pushOR, rep1, encR_tailZR]
          exact rd_step_B0_R (encCounterHalf specL L) (rep0 d (encCounterHalf specR Rt))
        · obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_decZ1_pushO1_R d Rt
          dsimp only [modeIsRight, stepCost]
          exact jblu_mk (by omega) (chu_refl specL L) hchuR (by omega) (by omega)
            (by simp) (fun h => Bool.noConfusion h) (by simp)
            (fun _ => Or.inr ⟨rfl, rfl, by omega⟩)
      | W =>
        simp only [stepMacro, Option.some.injEq] at hs; subst hs
        refine ⟨hvL, validSideR_pushOR 3 (validSideR_tailWR hvR), ?_, ?_⟩
        · dsimp only [evalListCounterCfg, targetDir, stepCost]
          rw [encR_cons_W, repW, encR_pushOR, rep1, rep1, rep1, encR_tailWR]
          exact rd_step_B0_R (encCounterHalf specL L) ((1 : Fin 2) >> (1 : Fin 2) >> repW d (encCounterHalf specR Rt))
        · obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_decW1_pushO3_R d Rt
          dsimp only [modeIsRight, stepCost]
          exact jblu_mk (by omega) (chu_refl specL L) hchuR (by omega) (by omega)
            (by simp) (fun h => Bool.noConfusion h) (by simp)
            (fun _ => Or.inr ⟨rfl, rfl, by omega⟩)
      | O =>
        cases Rt with
        | nil =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          refine ⟨validSideL_pushOL 1 (validSideL_pushZL (d + 1) hvL), rfl, ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            rw [encR_cons_O, encR_nil, encL_pushOL, rep1, encL_pushZL]
            have h1 := sweep_B_O d (encCounterHalf specL L) default
            have h2 := rd_step_C0_R (rep0 (d + 1) (encCounterHalf specL L)) default
            rw [zero_cons_default] at h2
            have ht := rd_trans h1 h2
            rwa [show 3 * d + 1 + 1 = 3 * d + 2 by omega] at ht
          · obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hgrL⟩ := chu_pushO_pushZL 1 (d + 1) (by omega) L
            have hR : CounterHalfUpdate specR [(.O, d)] [] (d + 1) 0 false := by
              simpa [stackRecordBitLen, recordBitLenR_O] using chu_caseA specR [(.O, d)] [] []
            dsimp only [modeIsRight, stepCost]
            exact jblu_mk (by omega) hchuL hR (by omega) (by omega)
              (by simp) (fun _ => ⟨Or.inr (by rw [bitLenL_pushOL, bitLenL_pushZL]; cases L with | nil => simp [stackRecordBitLen] | cons _ _ => simp; omega), rfl⟩)
              (fun hp => Or.inl (hgrL hp)) (by simp)
        | cons r2 Rt2 =>
          rcases r2 with ⟨t2, e⟩
          cases t2 with
          | O => exact absurd hvR validSideR_ne_same
          | Z =>
            cases e with
            | zero =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              refine ⟨validSideL_pushOL 1 (validSideL_pushZL (d + 1) hvL), validSideR_tail (validSideR_tail hvR), ?_, ?_⟩
              · dsimp only [evalListCounterCfg, targetDir, stepCost]
                rw [encR_cons_O, encR_cons_Z, rep0, encL_pushOL, rep1, encL_pushZL]
                have ht := rd_trans (sweep_B_O d (encCounterHalf specL L) ((0 : Fin 2) >> encCounterHalf specR Rt2))
                  (rd_step_C0_R (rep0 (d + 1) (encCounterHalf specL L)) (encCounterHalf specR Rt2))
                rwa [show 3 * d + 1 + 1 = 3 * d + 2 by omega] at ht
              · obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hgrL⟩ := chu_pushO_pushZL 1 (d + 1) (by omega) L
                have hR : CounterHalfUpdate specR ((.O, d) :: (.Z, 0) :: Rt2) Rt2 (d + 2) 0 false := by
                  have h := chu_caseA specR [(.O, d), (.Z, 0)] [] Rt2
                  simp only [stackRecordBitLen, recordBitLenR_O, recordBitLenR_Z] at h
                  simpa [show d + 1 + (0 + 1 + 0) = d + 2 by omega] using h
                dsimp only [modeIsRight, stepCost]
                exact jblu_mk (by omega) hchuL hR (by omega) (by omega)
                  (by simp) (fun _ => ⟨Or.inr (by rw [bitLenL_pushOL, bitLenL_pushZL]; cases L with | nil => simp [stackRecordBitLen] | cons _ _ => simp; omega), rfl⟩)
                  (fun hp => Or.inl (hgrL hp)) (by simp)
            | succ e1 =>
              cases e1 with
              | zero =>
                simp only [stepMacro, Option.some.injEq] at hs; subst hs
                refine ⟨validSideL_pushOL 2 (validSideL_pushZL (d + 1) hvL), validSideR_tail (validSideR_tail hvR), ?_, ?_⟩
                · dsimp only [evalListCounterCfg, targetDir, stepCost]
                  rw [encR_cons_O, encR_cons_Z, rep0, rep0, encL_pushOL, rep1, rep1, encL_pushZL]
                  have htot := rd_trans (sweep_B_O d (encCounterHalf specL L) ((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR Rt2))
                    (rd_trans (rd_step_C0_R (rep0 (d + 1) (encCounterHalf specL L)) ((0 : Fin 2) >> encCounterHalf specR Rt2))
                      (rd_step_A0_R ((1 : Fin 2) >> rep0 (d + 1) (encCounterHalf specL L)) (encCounterHalf specR Rt2)))
                  rwa [show 3 * d + 1 + (1 + 1) = 3 * d + 3 by omega] at htot
                · obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hgrL⟩ := chu_pushO_pushZL 2 (d + 1) (by omega) L
                  have hR : CounterHalfUpdate specR ((.O, d) :: (.Z, 1) :: Rt2) Rt2 (d + 3) 0 false := by
                    have h := chu_caseA specR [(.O, d), (.Z, 1)] [] Rt2
                    simp only [stackRecordBitLen, recordBitLenR_O, recordBitLenR_Z] at h
                    simpa [show d + 1 + (1 + 1 + 0) = d + 3 by omega] using h
                  dsimp only [modeIsRight, stepCost]
                  exact jblu_mk (by omega) hchuL hR (by omega) (by omega)
                    (by simp) (fun _ => ⟨Or.inr (by rw [bitLenL_pushOL, bitLenL_pushZL]; cases L with | nil => simp [stackRecordBitLen] | cons _ _ => simp; omega), rfl⟩)
                    (fun hp => Or.inl (hgrL hp)) (by simp)
              | succ e2 =>
                simp only [stepMacro, Option.some.injEq] at hs; subst hs
                have he2_lt : e2 < 2 := mBR_OZ_e_lt_2 L d e2 Rt2 hvs
                refine ⟨validSideL_pushOL 2 (validSideL_pushZL (d + 1) hvL),
                        validSideR_pushOR 1 (validSideR_tailZR (validSideR_tail hvR)), ?_, ?_⟩
                · dsimp only [evalListCounterCfg, targetDir, stepCost]
                  rw [encR_cons_O, encR_cons_Z, rep0, rep0, rep0, encL_pushOL, rep1, rep1, encL_pushZL,
                      encR_pushOR, rep1, encR_tailZR]
                  have htot := rd_trans (sweep_B_O d (encCounterHalf specL L) ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> rep0 e2 (encCounterHalf specR Rt2)))
                    (rd_trans (rd_step_C0_R (rep0 (d + 1) (encCounterHalf specL L)) ((0 : Fin 2) >> (0 : Fin 2) >> rep0 e2 (encCounterHalf specR Rt2)))
                      (rd_trans (rd_step_A0_R ((1 : Fin 2) >> rep0 (d + 1) (encCounterHalf specL L)) ((0 : Fin 2) >> rep0 e2 (encCounterHalf specR Rt2)))
                        (rd_step_B0_R ((1 : Fin 2) >> (1 : Fin 2) >> rep0 (d + 1) (encCounterHalf specL L)) (rep0 e2 (encCounterHalf specR Rt2)))))
                  rwa [show 3 * d + 1 + (1 + (1 + 1)) = 3 * d + 4 by omega] at htot
                · obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hgrL⟩ := chu_pushO_pushZL 2 (d + 1) (by omega) L
                  -- Since e2 < 2 (guaranteed by coupled DFA on 0^5!), Case A avoids peeling completely for BOTH L=[] and L!=[]!
                  cases e2 with
                  | zero =>
                    have hR : CounterHalfUpdate specR ((.O, d) :: (.Z, 2) :: Rt2) (pushOR 1 Rt2) (d + 4) 1 false := by
                      have h := chu_drop_prefix specR [(.O, d), (.Z, 2)] Rt2 (pushOR 1 Rt2) 0 1 false (chu_pushOR 1 Rt2)
                      simp only [stackRecordBitLen, recordBitLenR_O, recordBitLenR_Z] at h
                      simpa [show d + 1 + (2 + 1 + 0) + 0 = d + 4 by omega] using h
                    dsimp only [modeIsRight, stepCost]
                    exact jblu_mk (by omega) hchuL hR (by omega) (by omega)
                      (by simp) (fun h => Bool.noConfusion h)
                      (fun hp => Or.inl (hgrL hp)) (by simp)
                  | succ e3 =>
                    have he3 : e3 = 0 := by omega
                    subst he3
                    have hR : CounterHalfUpdate specR ((.O, d) :: (.Z, 3) :: Rt2) ([(.O, 0), (.Z, 0)] ++ Rt2) (d + 5) 2 false := by
                      have h := chu_caseA specR [(.O, d), (.Z, 3)] [(.O, 0), (.Z, 0)] Rt2
                      simp only [stackRecordBitLen, recordBitLenR_O, recordBitLenR_Z] at h
                      simpa [show d + 1 + (3 + 1 + 0) = d + 5 by omega] using h
                    dsimp only [modeIsRight, stepCost]
                    exact jblu_mk (by omega) hchuL hR (by omega) (by omega)
                      (by simp) (fun h => Bool.noConfusion h)
                      (fun hp => Or.inl (hgrL hp)) (by simp)
          | W =>
            cases L with
            | nil =>
              dsimp only [stepMacro] at hs
              by_cases hev : e % 2 == 0
              · simp only [hev, ↓reduceIte, Option.some.injEq] at hs; subst hs
                have heeq : e = 2 * (e / 2) := by simp at hev; omega
                refine ⟨rfl, validSideR_tail (validSideR_tail hvR), ?_, ?_⟩
                · dsimp only [evalListCounterCfg, targetDir, stepCost]
                  simp only [hev, ↓reduceIte]
                  rw [encR_cons_O, encR_cons_W, encL_nil, encL_cons_O, encL_cons_W, encL_nil]
                  have h1 := sweep_B_O d default (repW (e + 1) (encCounterHalf specR Rt2))
                  rw [rep0_default] at h1
                  have h2 := block_C_W default (repW e (encCounterHalf specR Rt2))
                  rw [zero_cons_default] at h2
                  have h12 : ReachesDir (default {{(1 : Fin 6)}}> rep1 (d + 1) (repW (e + 1) (encCounterHalf specR Rt2)))
                      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) {{(0 : Fin 6)}}> repW e (encCounterHalf specR Rt2))
                      (3 * d + 12) .right := by
                    have ht := rd_trans h1 h2
                    rwa [show 3 * d + 1 + 11 = 3 * d + 12 by omega] at ht
                  cases hm : e / 2 with
                  | zero =>
                    have he0 : e = 0 := by omega
                    subst he0
                    exact h12
                  | succ k =>
                    have h3 := sweep_A_WW k ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) (encCounterHalf specR Rt2)
                    have hW : repW (2 * k + 1) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) =
                              repW (e + 1) default := by
                      rw [repW_succ_right, repW_succ_right, show 2 * k + 1 + 1 + 1 = e + 1 by omega]
                    rw [hW] at h3
                    have h3' : ReachesDir (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) {{(0 : Fin 6)}}> repW e (encCounterHalf specR Rt2))
                        (((1 : Fin 2) >> repW (e + 1) default) {{(0 : Fin 6)}}> encCounterHalf specR Rt2) (16 * (k + 1)) .right := by
                      rwa [show 2 * (k + 1) = e by omega] at h3
                    exact rd_trans h12 h3'
                · dsimp only [modeIsRight, stepCost]
                  simp only [hev, ↓reduceIte]
                  have hL : CounterHalfUpdate specL [] [(.O, 0), (.W, e)] 0 (3 * (e + 1) + 1) false := by
                    have h := chu_caseA specL [] [(.O, 0), (.W, e)] []
                    simp only [stackRecordBitLen, recordBitLenL_O, recordBitLenL_W, Nat.add_zero] at h
                    rwa [Nat.add_comm 1 (3 * (e + 1))] at h
                  have hR : CounterHalfUpdate specR ((.O, d) :: (.W, e) :: Rt2) Rt2 (d + 1 + 3 * (e + 1)) 0 false := by
                    have h := chu_caseA specR [(.O, d), (.W, e)] [] Rt2
                    simp only [stackRecordBitLen, recordBitLenR_O, recordBitLenR_W] at h
                    simpa [show d + 1 + (3 * (e + 1) + 0) = d + 1 + 3 * (e + 1) by omega] using h
                  have hdiv : e = 2 * (e / 2) := by simp at hev; omega
                  exact jblu_mk (by omega) hL hR (by omega) (by omega)
                    (by simp) (fun _ => ⟨Or.inr (by simp [stackRecordBitLen]), rfl⟩) (by simp) (by simp)
              · have hevf : (e % 2 == 0) = false := by simpa using hev
                simp only [hevf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
                have heeq : e = 2 * (e / 2) + 1 := by simp at hev; omega
                refine ⟨rfl, validSideR_pushOR 1 (validSideR_tail (validSideR_tail hvR)), ?_, ?_⟩
                · dsimp only [evalListCounterCfg, targetDir, stepCost]
                  simp only [hevf, Bool.false_eq_true, ↓reduceIte]
                  rw [encR_cons_O, encR_cons_W, encL_nil, encL_cons_W, encL_nil, encR_pushOR, rep1]
                  have h1 := sweep_B_O d default (repW (e + 1) (encCounterHalf specR Rt2))
                  rw [rep0_default] at h1
                  have h2 := block_C_W default (repW e (encCounterHalf specR Rt2))
                  rw [zero_cons_default] at h2
                  have h12 : ReachesDir (default {{(1 : Fin 6)}}> rep1 (d + 1) (repW (e + 1) (encCounterHalf specR Rt2)))
                      (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) {{(0 : Fin 6)}}> repW e (encCounterHalf specR Rt2))
                      (3 * d + 12) .right := by
                    have ht := rd_trans h1 h2
                    rwa [show 3 * d + 1 + 11 = 3 * d + 12 by omega] at ht
                  have h3 := sweep_A_W_odd_ms (e / 2) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) (encCounterHalf specR Rt2)
                  rw [← heeq] at h3
                  have hW : repW (2 * (e / 2)) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) =
                            repW (e + 1) default := by
                    rw [repW_succ_right, repW_succ_right, show 2 * (e / 2) + 2 = e + 1 by omega]
                  rw [hW] at h3
                  have ht := rd_trans h12 h3
                  rwa [show 3 * d + 12 + (16 * (e / 2) + 4) = 3 * d + 16 + 16 * (e / 2) by omega] at ht
                · dsimp only [modeIsRight, stepCost]
                  simp only [hevf, Bool.false_eq_true, ↓reduceIte]
                  have hL : CounterHalfUpdate specL [] [(.W, e)] 0 (3 * (e + 1)) false := by
                    simpa [stackRecordBitLen, recordBitLenL_W] using chu_caseA specL [] [(.W, e)] []
                  have hR : CounterHalfUpdate specR ((.O, d) :: (.W, e) :: Rt2) (pushOR 1 Rt2) (d + 1 + 3 * (e + 1)) 1 false := by
                    have h := chu_drop_prefix specR [(.O, d), (.W, e)] Rt2 (pushOR 1 Rt2) 0 1 false (chu_pushOR 1 Rt2)
                    simp only [stackRecordBitLen, recordBitLenR_O, recordBitLenR_W] at h
                    simpa [show d + 1 + (3 * (e + 1) + 0) + 0 = d + 1 + 3 * (e + 1) by omega] using h
                  exact jblu_mk (by omega) hL hR (by omega) (by omega)
                    (by simp) (fun _ => ⟨Or.inr (by simp [stackRecordBitLen]), rfl⟩) (by simp) (by simp)
            | cons rL Ls =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              refine ⟨validSideL_pushOL 1 (validSideL_pushZL (d + 1) hvL),
                      validSideR_pushZ1R (validSideR_pushOR 1 (validSideR_tailWR (validSideR_tail hvR))), ?_, ?_⟩
              · dsimp only [evalListCounterCfg, targetDir, stepCost]
                rw [encR_cons_O, encR_cons_W, repW, encL_pushOL, rep1, encL_pushZL, encR_pushZ1R, encR_pushOR, rep1, encR_tailWR]
                have htot := rd_trans (sweep_B_O d (encCounterHalf specL (rL :: Ls)) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specR Rt2)))
                  (rd_trans (rd_step_C0_R (rep0 (d + 1) (encCounterHalf specL (rL :: Ls))) ((1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specR Rt2)))
                    (rd_step_A1_R ((1 : Fin 2) >> rep0 (d + 1) (encCounterHalf specL (rL :: Ls))) ((1 : Fin 2) >> repW e (encCounterHalf specR Rt2))))
                rwa [show 3 * d + 1 + (1 + 1) = 3 * d + 3 by omega] at htot
              · obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hgrL⟩ := chu_pushO_pushZL 1 (d + 1) (by omega) (rL :: Ls)
                have hblL : stackRecordBitLen specL (pushOL 1 (pushZL (d + 1) (rL :: Ls))) =
                            stackRecordBitLen specL (rL :: Ls) + d + 2 := by
                  rw [bitLenL_pushOL, bitLenL_pushZL]; simp; omega
                cases e with
                | zero =>
                  obtain ⟨rdR0, wrR0, pR0, hchuR0, hrdR0, hwrR0, hblR0, _⟩ := chu_pushZ1_pushO1_R Rt2
                  have hR := chu_drop_prefix specR [(.O, d), (.W, 0)] Rt2 (pushZ1R (pushOR 1 Rt2)) rdR0 wrR0 pR0 hchuR0
                  simp only [stackRecordBitLen, recordBitLenR_O, recordBitLenR_W] at hR
                  dsimp only [modeIsRight, stepCost]
                  exact jblu_mk (by omega) hchuL hR (by omega) (by omega)
                    (by intro ⟨⟨_, hLnot⟩, _⟩; exact hLnot (by omega))
                    (fun h => Bool.noConfusion h)
                    (fun _ => Or.inl (by omega))
                    (fun _ => Or.inr ⟨rfl, rfl, by
                      rw [hblL]; simp only [tailWR, hblR0, stackRecordBitLen, recordBitLenR_O, recordBitLenR_W]; omega⟩)
                | succ e' =>
                  have hR : CounterHalfUpdate specR ((.O, d) :: (.W, e' + 1) :: Rt2)
                      ([(.Z, 0), (.O, 0)] ++ (.W, e') :: Rt2) (d + 4) 2 (decide (e' < e' + 1 ∧ 2 ≤ e' + 1)) := by
                    refine Or.inr ⟨[(.O, d)], [(.Z, 0), (.O, 0)], .W, e' + 1, e', Rt2, rfl, rfl, by decide, ?_, ?_, rfl⟩
                    · simp only [stackRecordBitLen, recordBitLenR_O]; simp [specR]
                    · simp only [stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O]; simp [specR]
                  dsimp only [modeIsRight, stepCost]
                  exact jblu_mk (by omega) hchuL hR (by omega) (by omega)
                    (by intro ⟨⟨_, hLnot⟩, _⟩; exact hLnot (by omega))
                    (fun h => Bool.noConfusion h)
                    (fun _ => Or.inl (by omega))
                    (fun _ => Or.inr ⟨rfl, rfl, by
                      rw [hblL]; simp only [tailWR, pushOR, pushZ1R, stackRecordBitLen, recordBitLenR_Z, recordBitLenR_O, recordBitLenR_W]; omega⟩)
  | mCL =>
    cases L with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at hs; subst hs
      refine ⟨rfl, hvR, ?_, ?_⟩
      · dsimp only [evalListCounterCfg, targetDir, stepCost]; rw [encL_nil]
        have h := rd_step_C0_L default (encCounterHalf specR R)
        rw [zero_cons_default] at h
        simpa only [encL_cons_O, rep1, encL_nil] using h
      · have hL : CounterHalfUpdate specL [] [(.O, 0)] 0 1 false := by
          simpa [stackRecordBitLen, recordBitLenL_O] using chu_caseA specL [] [(.O, 0)] []
        dsimp only [modeIsRight, stepCost]
        exact jblu_mk (by omega) hL (chu_refl specR R) (by omega) (by omega)
          (by simp) (fun h => Bool.noConfusion h) (by simp) (by simp)
    | cons rL Lt =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z =>
        simp only [stepMacro, Option.some.injEq] at hs; subst hs
        refine ⟨validSideL_pushOL 1 (validSideL_tailZL hvL), hvR, ?_, ?_⟩
        · dsimp only [evalListCounterCfg, targetDir, stepCost]
          rw [encL_cons_Z, rep0, encL_pushOL, rep1, encL_tailZL]
          exact rd_step_C0_L (rep0 d (encCounterHalf specL Lt)) (encCounterHalf specR R)
        · obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hblL⟩ := chu_decZ1_pushO1_L d Lt
          dsimp only [modeIsRight, stepCost]
          exact jblu_mk (by omega) hchuL (chu_refl specR R) (by omega) (by omega)
            (by simp) (fun h => Bool.noConfusion h)
            (fun _ => Or.inr ⟨rfl, rfl, by omega⟩) (by simp)
      | W =>
        simp only [stepMacro, Option.some.injEq] at hs; subst hs
        refine ⟨validSideL_pushOL 3 (validSideL_tailWL hvL), hvR, ?_, ?_⟩
        · dsimp only [evalListCounterCfg, targetDir, stepCost]
          rw [encL_cons_W, repW, encL_pushOL, rep1, rep1, rep1, encL_tailWL]
          exact rd_step_C0_L ((1 : Fin 2) >> (1 : Fin 2) >> repW d (encCounterHalf specL Lt)) (encCounterHalf specR R)
        · obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hblL⟩ := chu_decW1_pushO3_L d Lt
          dsimp only [modeIsRight, stepCost]
          exact jblu_mk (by omega) hchuL (chu_refl specR R) (by omega) (by omega)
            (by simp) (fun h => Bool.noConfusion h)
            (fun _ => Or.inr ⟨rfl, rfl, by omega⟩) (by simp)
      | O =>
        cases d with
        | zero =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          have hLt0 : (encCounterHalf specL Lt).head = 0 :=
            encL_head_zero_of_ne_O Lt (fun e rs heq => by subst heq; exact validSideL_ne_same hvL)
          refine ⟨validSideL_tail hvL, validSideR_pushOR 1 hvR, ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            rw [encL_cons_O, rep1, encR_pushOR, rep1]
            have h1 := rd_step_C1_L (encCounterHalf specL Lt) (encCounterHalf specR R)
            have h2 := rd_step_D0_L (encCounterHalf specL Lt).tail ((1 : Fin 2) >> encCounterHalf specR R)
            rw [show (0 : Fin 2) >> (encCounterHalf specL Lt).tail = encCounterHalf specL Lt by
              rw [← hLt0, ListBlank.cons_head_tail]] at h2
            exact rd_trans h1 h2
          · have hL : CounterHalfUpdate specL ((.O, 0) :: Lt) Lt 1 0 false := by
              simpa [stackRecordBitLen, recordBitLenL_O] using chu_caseA specL [(.O, 0)] [] Lt
            dsimp only [modeIsRight, stepCost]
            exact jblu_mk (by omega) hL (chu_pushOR 1 R) (by omega) (by omega)
              (by simp) (fun h => Bool.noConfusion h) (by simp) (by simp)
        | succ d1 =>
          cases d1 with
          | zero =>
            simp only [stepMacro, Option.some.injEq] at hs; subst hs
            refine ⟨validSideL_tail hvL, validSideR_pushZ1R (validSideR_pushOR 1 hvR), ?_, ?_⟩
            · dsimp only [evalListCounterCfg, targetDir, stepCost]
              rw [encL_cons_O, rep1, rep1, encR_pushZ1R, encR_pushOR, rep1]
              exact rd_trans (rd_step_C1_L ((1 : Fin 2) >> encCounterHalf specL Lt) (encCounterHalf specR R))
                (rd_step_D1_L (encCounterHalf specL Lt) ((1 : Fin 2) >> encCounterHalf specR R))
            · have hL : CounterHalfUpdate specL ((.O, 1) :: Lt) Lt 2 0 false := by
                simpa [stackRecordBitLen, recordBitLenL_O] using chu_caseA specL [(.O, 1)] [] Lt
              obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR, _⟩ := chu_pushZ1_pushO1_R R
              dsimp only [modeIsRight, stepCost]
              exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩) (by simp) (fun _ => Or.inl (by omega))
          | succ d2 =>
            cases d2 with
            | zero =>
              have h3 : ReachesDir (encCounterHalf specL ((.O, 2) :: Lt) <{{(2 : Fin 6)}} encCounterHalf specR R)
                  (encCounterHalf specL Lt <{{(1 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)) 3 .left := by
                rw [encL_cons_O, rep1, rep1, rep1]
                exact rd_trans (rd_step_C1_L ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Lt) (encCounterHalf specR R))
                  (rd_trans (rd_step_D1_L ((1 : Fin 2) >> encCounterHalf specL Lt) ((1 : Fin 2) >> encCounterHalf specR R))
                    (rd_step_E1_L (encCounterHalf specL Lt) ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)))
              cases Lt with
              | nil =>
                simp only [stepMacro, Option.some.injEq] at hs; subst hs
                refine ⟨rfl, validSideR_pushOR 1 (validSideR_pushZ1R (validSideR_pushZ1R (validSideR_pushOR 1 hvR))), ?_, ?_⟩
                · dsimp only [evalListCounterCfg, targetDir, stepCost]
                  rw [encR_pushOR, rep1, encR_pushZ1R, encR_pushZ1R, encR_pushOR, rep1]
                  have h4 := rd_step_B0_L default ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)
                  rw [zero_cons_default] at h4
                  exact rd_trans h3 h4
                · have hL : CounterHalfUpdate specL [(.O, 2)] [] 3 0 false := by
                    simpa [stackRecordBitLen, recordBitLenL_O] using chu_caseA specL [(.O, 2)] [] []
                  obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_pushZ1_pushZ1_pushO1_R R
                  dsimp only [modeIsRight, stepCost]
                  exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                    (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩) (by simp) (fun _ => Or.inl (by omega))
              | cons r2 Lt2 =>
                rcases r2 with ⟨t2, e⟩
                cases t2 with
                | O => exact absurd hvL validSideL_ne_same
                | Z =>
                  cases e with
                  | zero =>
                    simp only [stepMacro, Option.some.injEq] at hs; subst hs
                    refine ⟨validSideL_tail (validSideL_tail hvL),
                            validSideR_pushOR 1 (validSideR_pushZ1R (validSideR_pushZ1R (validSideR_pushOR 1 hvR))), ?_, ?_⟩
                    · dsimp only [evalListCounterCfg, targetDir, stepCost]
                      rw [encR_pushOR, rep1, encR_pushZ1R, encR_pushZ1R, encR_pushOR, rep1]
                      rw [encL_cons_Z, rep0] at h3
                      exact rd_trans h3 (rd_step_B0_L (encCounterHalf specL Lt2) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
                    · have hL : CounterHalfUpdate specL ((.O, 2) :: (.Z, 0) :: Lt2) Lt2 4 0 false := by
                        simpa [stackRecordBitLen, recordBitLenL_O, recordBitLenL_Z] using chu_caseA specL [(.O, 2), (.Z, 0)] [] Lt2
                      obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_pushZ1_pushZ1_pushO1_R R
                      dsimp only [modeIsRight, stepCost]
                      exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                        (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩) (by simp) (fun _ => Or.inl (by omega))
                  | succ e' =>
                    simp only [stepMacro, Option.some.injEq] at hs; subst hs
                    refine ⟨validSideL_pushOL 1 (validSideL_tailZL (validSideL_tail hvL)),
                            validSideR_pushOR 1 (validSideR_pushZ1R (validSideR_pushZ1R (validSideR_pushOR 1 hvR))), ?_, ?_⟩
                    · dsimp only [evalListCounterCfg, targetDir, stepCost]
                      rw [encL_pushOL, rep1, encL_tailZL, encR_pushOR, rep1, encR_pushZ1R, encR_pushZ1R, encR_pushOR, rep1]
                      rw [encL_cons_Z, rep0, rep0] at h3
                      exact rd_trans h3
                        (rd_trans (rd_step_B0_L ((0 : Fin 2) >> rep0 e' (encCounterHalf specL Lt2)) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
                          (rd_step_C0_L (rep0 e' (encCounterHalf specL Lt2)) ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)))
                    · obtain ⟨rdL0, wrL0, pL0, hchuL0, hrdL0, hwrL0, hblL0⟩ := chu_decZ2_pushO1_L e' Lt2
                      have hL := chu_drop_prefix specL [(.O, 2)] ((.Z, e' + 1) :: Lt2) (pushOL 1 (tailZL e' Lt2)) rdL0 wrL0 pL0 hchuL0
                      simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at hL
                      obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_pushZ1_pushZ1_pushO1_R R
                      dsimp only [modeIsRight, stepCost]
                      exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                        (by intro ⟨_, ⟨_, hRnot⟩⟩; exact hRnot (by omega))
                        (fun h => Bool.noConfusion h)
                        (fun _ => Or.inr ⟨rfl, rfl, by
                          simp only [stackRecordBitLen, recordBitLenL_O] at hblL0 ⊢; omega⟩)
                        (fun _ => Or.inl (by omega))
                | W =>
                  simp only [stepMacro, Option.some.injEq] at hs; subst hs
                  refine ⟨validSideL_tail (validSideL_tail hvL),
                          validSideR_pushWR (e + 1) (validSideR_pushZ1R (validSideR_pushZ1R (validSideR_pushOR 1 hvR))), ?_, ?_⟩
                  · dsimp only [evalListCounterCfg, targetDir, stepCost]
                    rw [encR_pushWR, encR_pushZ1R, encR_pushZ1R, encR_pushOR, rep1]
                    rw [encL_cons_W, repW] at h3
                    have hmid : ReachesDir (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) <{{(1 : Fin 6)}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
                        (repW e (encCounterHalf specL Lt2) <{{(4 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)) 3 .left :=
                      rd_trans (rd_step_B0_L ((1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
                        (rd_trans (rd_step_C1_L ((1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
                          (rd_step_D1_L (repW e (encCounterHalf specL Lt2)) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)))
                    cases e with
                    | zero =>
                      exact rd_trans h3 hmid
                    | succ e' =>
                      have hsw := sweep_E_W e' (encCounterHalf specL Lt2) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)
                      have hW : repW (e' + 1) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R) =
                                repW (e' + 2) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R) := by
                        exact repW_succ_right (e' + 1) _
                      rw [hW] at hsw
                      have htot := rd_trans h3 (rd_trans hmid hsw)
                      rwa [show 3 + (3 + 3 * (e' + 1)) = 3 * (e' + 1 + 1) + 3 by omega] at htot
                  · have hL : CounterHalfUpdate specL ((.O, 2) :: (.W, e) :: Lt2) Lt2 (3 + 3 * (e + 1)) 0 false := by
                      have h := chu_caseA specL [(.O, 2), (.W, e)] [] Lt2
                      simp only [stackRecordBitLen, recordBitLenL_O, recordBitLenL_W] at h
                      simpa [show 3 + (3 * (e + 1) + 0) = 3 + 3 * (e + 1) by omega] using h
                    obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushW_pushZ1_pushZ1_pushO1_R e R
                    dsimp only [modeIsRight, stepCost]
                    exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                      (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩) (by simp) (fun _ => Or.inl (by omega))
            | succ d3 =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              refine ⟨validSideL_pushOL 1 (validSideL_pushZ1L (validSideL_tailOL hvL)),
                      validSideR_pushZ1R (validSideR_pushOR 1 hvR), ?_, ?_⟩
              · dsimp only [evalListCounterCfg, targetDir, stepCost]
                rw [encL_cons_O, rep1, rep1, rep1, rep1, encL_pushOL, rep1, encL_pushZ1L, encL_tailOL,
                    encR_pushZ1R, encR_pushOR, rep1]
                exact rd_trans (rd_step_C1_L ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> rep1 d3 (encCounterHalf specL Lt)) (encCounterHalf specR R))
                  (rd_trans (rd_step_D1_L ((1 : Fin 2) >> (1 : Fin 2) >> rep1 d3 (encCounterHalf specL Lt)) ((1 : Fin 2) >> encCounterHalf specR R))
                    (rd_trans (rd_step_E1_L ((1 : Fin 2) >> rep1 d3 (encCounterHalf specL Lt)) ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
                      (rd_trans (rd_step_B1_L (rep1 d3 (encCounterHalf specL Lt)) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R))
                        (rd_step_C0_R ((0 : Fin 2) >> rep1 d3 (encCounterHalf specL Lt)) ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR R)))))
              · have hneO : ∀ e rs, Lt ≠ (.O, e) :: rs := fun e rs heq => by subst heq; exact validSideL_ne_same hvL
                obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hblL⟩ := chu_decO_pushO1_pushZ1_L 3 d3 Lt hneO
                obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR, _⟩ := chu_pushZ1_pushO1_R R
                dsimp only [modeIsRight, stepCost]
                exact jblu_mk (by omega) hchuL hchuR (by omega) (by omega)
                  (by intro ⟨_, ⟨_, hRnot⟩⟩; exact hRnot (by omega))
                  (fun h => Bool.noConfusion h)
                  (fun hp => Or.inr ⟨rfl, rfl, by have h := hblL hp; rw [show d3 + 3 = d3 + 1 + 1 + 1 by omega] at h; omega⟩)
                  (fun _ => Or.inl (by omega))
  | mEL =>
    have hRne : R ≠ [] := fun heq => by subst heq; exact mEL_R_ne_nil L hvs
    cases L with
    | nil =>
      simp only [stepMacro, Option.some.injEq] at hs; subst hs
      refine ⟨rfl, validSideR_pushOR 1 hvR, ?_, ?_⟩
      · dsimp only [evalListCounterCfg, targetDir, stepCost]; rw [encL_nil]
        have h := rd_step_E0_L default (encCounterHalf specR R)
        rw [zero_cons_default] at h
        simpa only [encR_pushOR, rep1] using h
      · dsimp only [modeIsRight, stepCost]
        exact jblu_mk (by omega) (chu_refl specL []) (chu_pushOR 1 R) (by omega) (by omega)
          (by simp) (fun _ => ⟨Or.inr (by rw [bitLenR_pushOR]; omega), rfl⟩) (by simp) (by simp)
    | cons rL Lt =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z =>
        cases d with
        | zero =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          refine ⟨validSideL_tail hvL, validSideR_pushOR 1 hvR, ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            rw [encL_cons_Z, rep0, encR_pushOR, rep1]
            exact rd_step_E0_L (encCounterHalf specL Lt) (encCounterHalf specR R)
          · have hL : CounterHalfUpdate specL ((.Z, 0) :: Lt) Lt 1 0 false := by
              simpa [stackRecordBitLen, recordBitLenL_Z] using chu_caseA specL [(.Z, 0)] [] Lt
            dsimp only [modeIsRight, stepCost]
            exact jblu_mk (by omega) hL (chu_pushOR 1 R) (by omega) (by omega)
              (by simp) (fun _ => ⟨Or.inr (by rw [bitLenR_pushOR]; omega), rfl⟩) (by simp) (by simp)
        | succ d' =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          refine ⟨validSideL_pushOL 1 (validSideL_tailZL hvL), validSideR_pushOR 1 hvR, ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            rw [encL_cons_Z, rep0, rep0, encL_pushOL, rep1, encL_tailZL, encR_pushOR, rep1]
            exact rd_trans (rd_step_E0_L ((0 : Fin 2) >> rep0 d' (encCounterHalf specL Lt)) (encCounterHalf specR R))
              (rd_step_C0_L (rep0 d' (encCounterHalf specL Lt)) ((1 : Fin 2) >> encCounterHalf specR R))
          · obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hblL⟩ := chu_decZ2_pushO1_L d' Lt
            dsimp only [modeIsRight, stepCost]
            exact jblu_mk (by omega) hchuL (chu_pushOR 1 R) (by omega) (by omega)
              (by simp) (fun h => Bool.noConfusion h)
              (fun _ => Or.inr ⟨rfl, rfl, by rw [bitLenR_pushOR]; omega⟩) (by simp)
      | W =>
        simp only [stepMacro, Option.some.injEq] at hs; subst hs
        refine ⟨validSideL_tail hvL, validSideR_pushWR (d + 1) hvR, ?_, ?_⟩
        · dsimp only [evalListCounterCfg, targetDir, stepCost]
          rw [encL_cons_W, encR_pushWR]
          exact sweep_E_W d (encCounterHalf specL Lt) (encCounterHalf specR R)
        · have hL : CounterHalfUpdate specL ((.W, d) :: Lt) Lt (3 * (d + 1)) 0 false := by
            simpa [stackRecordBitLen, recordBitLenL_W] using chu_caseA specL [(.W, d)] [] Lt
          dsimp only [modeIsRight, stepCost]
          exact jblu_mk (by omega) hL (chu_pushWR (d + 1) R) (by omega) (by omega)
            (by simp) (fun _ => ⟨Or.inr (by rw [bitLenR_pushWR]; omega), rfl⟩) (by simp) (by simp)
      | O =>
        cases d with
        | zero =>
          cases Lt with
          | nil =>
            simp only [stepMacro, Option.some.injEq] at hs; subst hs
            refine ⟨rfl, validSideR_pushOR 1 (validSideR_pushZ1R hvR), ?_, ?_⟩
            · dsimp only [evalListCounterCfg, targetDir, stepCost]
              rw [encL_cons_O, rep1, encL_nil, encR_pushOR, rep1, encR_pushZ1R]
              have h2 := rd_step_B0_L default ((0 : Fin 2) >> encCounterHalf specR R)
              rw [zero_cons_default] at h2
              exact rd_trans (rd_step_E1_L default (encCounterHalf specR R)) h2
            · have hL : CounterHalfUpdate specL [(.O, 0)] [] 1 0 false := by
                simpa [stackRecordBitLen, recordBitLenL_O] using chu_caseA specL [(.O, 0)] [] []
              obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_pushZ1_R R
              dsimp only [modeIsRight, stepCost]
              exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                (by simp) (fun _ => ⟨Or.inr (by have := hblR hRne; omega), rfl⟩) (by simp)
                (fun _ => Or.inl (by have := hblR hRne; omega))
          | cons r2 Lt2 =>
            rcases r2 with ⟨t2, e⟩
            cases t2 with
            | O => exact absurd hvL validSideL_ne_same
            | Z =>
              cases e with
              | zero =>
                simp only [stepMacro, Option.some.injEq] at hs; subst hs
                refine ⟨validSideL_tail (validSideL_tail hvL), validSideR_pushOR 1 (validSideR_pushZ1R hvR), ?_, ?_⟩
                · dsimp only [evalListCounterCfg, targetDir, stepCost]
                  rw [encL_cons_O, rep1, encL_cons_Z, rep0, encR_pushOR, rep1, encR_pushZ1R]
                  exact rd_trans (rd_step_E1_L ((0 : Fin 2) >> encCounterHalf specL Lt2) (encCounterHalf specR R))
                    (rd_step_B0_L (encCounterHalf specL Lt2) ((0 : Fin 2) >> encCounterHalf specR R))
                · have hL : CounterHalfUpdate specL ((.O, 0) :: (.Z, 0) :: Lt2) Lt2 2 0 false := by
                    simpa [stackRecordBitLen, recordBitLenL_O, recordBitLenL_Z] using chu_caseA specL [(.O, 0), (.Z, 0)] [] Lt2
                  obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_pushZ1_R R
                  dsimp only [modeIsRight, stepCost]
                  exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                    (by simp) (fun _ => ⟨Or.inr (by have := hblR hRne; omega), rfl⟩) (by simp)
                    (fun _ => Or.inl (by have := hblR hRne; omega))
              | succ e' =>
                simp only [stepMacro, Option.some.injEq] at hs; subst hs
                refine ⟨validSideL_pushOL 1 (validSideL_tailZL (validSideL_tail hvL)),
                        validSideR_pushOR 1 (validSideR_pushZ1R hvR), ?_, ?_⟩
                · dsimp only [evalListCounterCfg, targetDir, stepCost]
                  rw [encL_cons_O, rep1, encL_cons_Z, rep0, rep0, encL_pushOL, rep1, encL_tailZL, encR_pushOR, rep1, encR_pushZ1R]
                  exact rd_trans (rd_step_E1_L ((0 : Fin 2) >> (0 : Fin 2) >> rep0 e' (encCounterHalf specL Lt2)) (encCounterHalf specR R))
                    (rd_trans (rd_step_B0_L ((0 : Fin 2) >> rep0 e' (encCounterHalf specL Lt2)) ((0 : Fin 2) >> encCounterHalf specR R))
                      (rd_step_C0_L (rep0 e' (encCounterHalf specL Lt2)) ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)))
                · obtain ⟨rdL0, wrL0, pL0, hchuL0, hrdL0, hwrL0, hblL0⟩ := chu_decZ2_pushO1_L e' Lt2
                  have hL := chu_drop_prefix specL [(.O, 0)] ((.Z, e' + 1) :: Lt2) (pushOL 1 (tailZL e' Lt2)) rdL0 wrL0 pL0 hchuL0
                  simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at hL
                  obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_pushZ1_R R
                  have hRgr := hblR hRne
                  dsimp only [modeIsRight, stepCost]
                  exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                    (by intro ⟨_, ⟨_, hRnot⟩⟩; exact hRnot (by omega))
                    (fun h => Bool.noConfusion h)
                    (fun _ => Or.inr ⟨rfl, rfl, by
                      simp only [stackRecordBitLen, recordBitLenL_O] at hblL0 ⊢; omega⟩)
                    (fun _ => Or.inl (by omega))
            | W =>
              simp only [stepMacro, Option.some.injEq] at hs; subst hs
              refine ⟨validSideL_tail (validSideL_tail hvL),
                      validSideR_pushWR (e + 1) (validSideR_pushZ1R hvR), ?_, ?_⟩
              · dsimp only [evalListCounterCfg, targetDir, stepCost]
                rw [encL_cons_O, rep1, encL_cons_W, repW, encR_pushWR, encR_pushZ1R]
                have h1 := rd_step_E1_L ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) (encCounterHalf specR R)
                have hmid : ReachesDir (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) <{{(1 : Fin 6)}} ((0 : Fin 2) >> encCounterHalf specR R))
                    (repW e (encCounterHalf specL Lt2) <{{(4 : Fin 6)}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)) 3 .left :=
                  rd_trans (rd_step_B0_L ((1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) ((0 : Fin 2) >> encCounterHalf specR R))
                    (rd_trans (rd_step_C1_L ((1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R))
                      (rd_step_D1_L (repW e (encCounterHalf specL Lt2)) ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)))
                cases e with
                | zero =>
                  have ht := rd_trans h1 hmid
                  rwa [show 1 + 3 = 3 * (0 + 1) + 1 by omega] at ht
                | succ e' =>
                  have hsw := sweep_E_W e' (encCounterHalf specL Lt2) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)
                  have hW : repW (e' + 1) ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R) =
                            repW (e' + 2) ((0 : Fin 2) >> encCounterHalf specR R) := by
                    exact repW_succ_right (e' + 1) _
                  rw [hW] at hsw
                  have htot := rd_trans h1 (rd_trans hmid hsw)
                  rwa [show 1 + (3 + 3 * (e' + 1)) = 3 * (e' + 1 + 1) + 1 by omega] at htot
              · have hL : CounterHalfUpdate specL ((.O, 0) :: (.W, e) :: Lt2) Lt2 (1 + 3 * (e + 1)) 0 false := by
                  have h := chu_caseA specL [(.O, 0), (.W, e)] [] Lt2
                  simp only [stackRecordBitLen, recordBitLenL_O, recordBitLenL_W] at h
                  simpa [show 1 + (3 * (e + 1) + 0) = 1 + 3 * (e + 1) by omega] using h
                obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushW_pushZ1_R e R
                have hRgr := hblR hRne
                dsimp only [modeIsRight, stepCost]
                exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                  (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩) (by simp) (fun _ => Or.inl (by omega))
        | succ d' =>
          simp only [stepMacro, Option.some.injEq] at hs; subst hs
          refine ⟨validSideL_pushOL 1 (validSideL_pushZ1L (validSideL_tailOL hvL)), hvR, ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            rw [encL_cons_O, rep1, rep1, encL_pushOL, rep1, encL_pushZ1L, encL_tailOL]
            exact rd_trans (rd_step_E1_L ((1 : Fin 2) >> rep1 d' (encCounterHalf specL Lt)) (encCounterHalf specR R))
              (rd_trans (rd_step_B1_L (rep1 d' (encCounterHalf specL Lt)) ((0 : Fin 2) >> encCounterHalf specR R))
                (rd_step_C0_R ((0 : Fin 2) >> rep1 d' (encCounterHalf specL Lt)) (encCounterHalf specR R)))
          · have hneO : ∀ e rs, Lt ≠ (.O, e) :: rs := fun e rs heq => by subst heq; exact validSideL_ne_same hvL
            obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hblL⟩ := chu_decO_pushO1_pushZ1_L 1 d' Lt hneO
            dsimp only [modeIsRight, stepCost]
            exact jblu_mk (by omega) hchuL (chu_refl specR R) (by omega) (by omega)
              (by simp) (fun h => Bool.noConfusion h)
              (fun hp => Or.inr ⟨rfl, rfl, by have := hblL hp; omega⟩) (by simp)
  | mFL =>
    cases L with
    | nil => simp [stepMacro] at hs
    | cons rL Lt =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z => simp [stepMacro] at hs
      | W => simp [stepMacro] at hs
      | O =>
        dsimp only [stepMacro] at hs
        by_cases hodd : d % 2 == 1
        · simp only [hodd, ↓reduceIte, Option.some.injEq] at hs; subst hs
          have hdeq : d + 1 = 2 * (d / 2 + 1) := by simp at hodd; omega
          refine ⟨validSideL_tail hvL, validSideR_push01PairsR (d / 2 + 1) hvR, ?_, ?_⟩
          · dsimp only [evalListCounterCfg, targetDir, stepCost]
            simp only [hodd, ↓reduceIte]
            rw [encL_cons_O, hdeq, encR_push01PairsR]
            exact sweep_F_O_pos (d / 2) (encCounterHalf specL Lt) (encCounterHalf specR R)
          · dsimp only [modeIsRight, stepCost]
            simp only [hodd, ↓reduceIte]
            have hL : CounterHalfUpdate specL ((.O, d) :: Lt) Lt (d + 1) 0 false := by
              simpa [stackRecordBitLen, recordBitLenL_O] using chu_caseA specL [(.O, d)] [] Lt
            obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR, _⟩ := chu_push01PairsR (d / 2 + 1) R
            exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
              (by simp) (fun _ => ⟨Or.inr (by omega), rfl⟩) (by simp) (fun _ => Or.inl (by omega))
        · have hoddf : (d % 2 == 1) = false := by simpa using hodd
          have hdeq : d = 2 * (d / 2) := by simp at hodd; omega
          simp only [hoddf, Bool.false_eq_true, ↓reduceIte] at hs
          have hsw := sweep_F_O_ms (d / 2) ((1 : Fin 2) >> encCounterHalf specL Lt) (encCounterHalf specR R)
          have hR1_eq : encCounterHalf specR (pushOR 1 (push01PairsR (d / 2) R)) =
                        (1 : Fin 2) >> rep01 (d / 2) (encCounterHalf specR R) := by
            rw [encR_pushOR, rep1, rep1, encR_push01PairsR]
          have hL_enc : encCounterHalf specL ((.O, d) :: Lt) = rep1 (2 * (d / 2)) ((1 : Fin 2) >> encCounterHalf specL Lt) := by
            rw [encL_cons_O, show d + 1 = 2 * (d / 2) + 1 by omega, ← rep1_succ_right]
          cases Lt with
          | nil =>
            simp only [Option.some.injEq] at hs; subst hs
            refine ⟨rfl, validSideR_pushOR 1 (validSideR_push01PairsR (d / 2) hvR), ?_, ?_⟩
            · dsimp only [evalListCounterCfg, targetDir, stepCost]
              simp only [hoddf, Bool.false_eq_true, ↓reduceIte]
              rw [hL_enc, encL_cons_O, rep1, encL_nil, hR1_eq]
              have h2 := rd_step_A0_L default ((1 : Fin 2) >> rep01 (d / 2) (encCounterHalf specR R))
              rw [zero_cons_default] at h2
              have ht := rd_prepend hsw (rd_trans (rd_step_F1_L default (rep01 (d / 2) (encCounterHalf specR R))) h2)
              rwa [show 2 * (d / 2) + (1 + 1) = 2 * (d / 2) + 2 by omega] at ht
            · dsimp only [modeIsRight, stepCost]
              simp only [hoddf, Bool.false_eq_true, ↓reduceIte]
              have hL : CounterHalfUpdate specL [(.O, d)] [(.O, 0)] (d + 1) 1 false := by
                simpa [stackRecordBitLen, recordBitLenL_O] using chu_caseA specL [(.O, d)] [(.O, 0)] []
              obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_push01PairsR (d / 2) R
              exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                (by simp) (fun h => Bool.noConfusion h) (by simp) (fun _ => Or.inl (by omega))
          | cons r2 Lt2 =>
            rcases r2 with ⟨t2, e⟩
            cases t2 with
            | O => exact absurd hvL validSideL_ne_same
            | Z =>
              simp only [Option.some.injEq] at hs; subst hs
              refine ⟨validSideL_pushOL 1 (validSideL_tailZL (validSideL_tail hvL)),
                      validSideR_pushOR 1 (validSideR_push01PairsR (d / 2) hvR), ?_, ?_⟩
              · dsimp only [evalListCounterCfg, targetDir, stepCost]
                simp only [hoddf, Bool.false_eq_true, ↓reduceIte]
                rw [hL_enc, encL_pushOL, rep1, rep1, encL_tailZL, hR1_eq, encL_cons_Z, rep0]
                rw [encL_cons_Z, rep0] at hsw
                have ht := rd_prepend hsw (rd_trans
                  (rd_step_F1_L ((0 : Fin 2) >> rep0 e (encCounterHalf specL Lt2)) (rep01 (d / 2) (encCounterHalf specR R)))
                  (rd_step_A0_L (rep0 e (encCounterHalf specL Lt2)) ((1 : Fin 2) >> rep01 (d / 2) (encCounterHalf specR R))))
                rwa [show 2 * (d / 2) + (1 + 1) = 2 * (d / 2) + 2 by omega] at ht
              · dsimp only [modeIsRight, stepCost]
                simp only [hoddf, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨rdL0, wrL0, pL0, hchuL0, hrdL0, hwrL0, hblL0⟩ := chu_decZ1_pushO1_L e Lt2
                have hL := chu_drop_prefix specL [(.O, d)] ((.Z, e) :: Lt2) (pushOL 1 (tailZL e Lt2)) rdL0 wrL0 pL0 hchuL0
                simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at hL
                obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_push01PairsR (d / 2) R
                exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                  (by intro ⟨_, ⟨_, hRnot⟩⟩; exact hRnot (by omega))
                  (fun h => Bool.noConfusion h)
                  (fun _ => Or.inr ⟨rfl, rfl, by
                    simp only [stackRecordBitLen, recordBitLenL_O] at hblL0 ⊢; omega⟩)
                  (fun _ => Or.inl (by omega))
            | W =>
              simp only [Option.some.injEq] at hs; subst hs
              refine ⟨validSideL_pushOL 3 (validSideL_tailWL (validSideL_tail hvL)),
                      validSideR_pushOR 1 (validSideR_push01PairsR (d / 2) hvR), ?_, ?_⟩
              · dsimp only [evalListCounterCfg, targetDir, stepCost]
                simp only [hoddf, Bool.false_eq_true, ↓reduceIte]
                rw [hL_enc, encL_pushOL, rep1, rep1, rep1, rep1, encL_tailWL, hR1_eq, encL_cons_W, repW]
                rw [encL_cons_W, repW] at hsw
                have ht := rd_prepend hsw (rd_trans
                  (rd_step_F1_L ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) (rep01 (d / 2) (encCounterHalf specR R)))
                  (rd_step_A0_L ((1 : Fin 2) >> (1 : Fin 2) >> repW e (encCounterHalf specL Lt2)) ((1 : Fin 2) >> rep01 (d / 2) (encCounterHalf specR R))))
                rwa [show 2 * (d / 2) + (1 + 1) = 2 * (d / 2) + 2 by omega] at ht
              · dsimp only [modeIsRight, stepCost]
                simp only [hoddf, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨rdL0, wrL0, pL0, hchuL0, hrdL0, hwrL0, hblL0⟩ := chu_decW1_pushO3_L e Lt2
                have hL := chu_drop_prefix specL [(.O, d)] ((.W, e) :: Lt2) (pushOL 3 (tailWL e Lt2)) rdL0 wrL0 pL0 hchuL0
                simp only [stackRecordBitLen, recordBitLenL_O, Nat.add_zero] at hL
                obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hblR⟩ := chu_pushO1_push01PairsR (d / 2) R
                exact jblu_mk (by omega) hL hchuR (by omega) (by omega)
                  (by intro ⟨_, ⟨_, hRnot⟩⟩; exact hRnot (by omega))
                  (fun h => Bool.noConfusion h)
                  (fun _ => Or.inr ⟨rfl, rfl, by
                    simp only [stackRecordBitLen, recordBitLenL_O] at hblL0 ⊢; omega⟩)
                  (fun _ => Or.inl (by omega))

theorem guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hs : sys.stepMacro s = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
        modeIsRight modePfxL modePfxR s s' k_step ∧
      multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  obtain ⟨hvL', hvR', ⟨hk, hms, hdir⟩, hjblu⟩ := step_sound_core s s' hv hs
  have hacc_s : accDir (modeIsRight s.mode) (evalListCounterCfg s) = true := by
    rw [accDir_evalCfg]
    simp only [sys, validState, Bool.and_eq_true] at hv
    exact hv.2
  have hacc_s' : accMode s'.mode (dfaL s'.L) (dfaR s'.R) = true := by
    have hstep := accDir_multiStep (stepCost s) hk (modeIsRight s.mode)
      (evalListCounterCfg s) (evalListCounterCfg s')
      (targetDir s'.mode) hacc_s hms hdir
    rw [← accDir_evalCfg]
    cases hm' : s'.mode <;> simp [hm', modeIsRight, targetDir] at hstep ⊢ <;> exact hstep
  have hv' : sys.validState s' = true := by
    simp only [sys, validState, hvL', hvR', hacc_s', Bool.and_self]
  refine ⟨hv', stepCost s, ⟨?_, ?_, ?_⟩, hms⟩
  · simpa only [sys, glcEffCushionL_zero, glcEffCushionR_zero] using hjblu
  · intro _ h2; rw [← targetDir_eq] at hdir; simpa [h2] using hdir
  · intro _ h2; rw [← targetDir_eq] at hdir; simpa [h2] using hdir

/-- Exact bounded halting branch fidelity (**`k_halt = 0 ≤ 64`**!). -/
theorem step_halt (s : GLCState ListCounterMode TokL TokR) (hv : validState s = true) (hnone : stepMacro s = none) :
    ∃ k_halt cfg_h, k_halt ≤ 64 ∧
      multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  simp only [validState, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, hvR⟩, _⟩
  cases m with
  | mAR =>
    cases R with
    | nil => simp [stepMacro] at hnone
    | cons rR Rt =>
      rcases rR with ⟨tR, d⟩
      cases tR with
      | Z => cases d <;> simp [stepMacro] at hnone
      | O => simp [stepMacro] at hnone
      | W => by_cases h : d % 2 == 0 <;> simp [stepMacro, h] at hnone
  | mBR =>
    cases R with
    | nil => simp [stepMacro] at hnone
    | cons rR Rt =>
      rcases rR with ⟨tR, d⟩
      cases tR with
      | Z => simp [stepMacro] at hnone
      | W => simp [stepMacro] at hnone
      | O =>
        cases Rt with
        | nil => simp [stepMacro] at hnone
        | cons r2 Rt2 =>
          rcases r2 with ⟨t2, e⟩
          cases t2 with
          | O => exact absurd hvR validSideR_ne_same
          | Z => cases e with | zero => simp [stepMacro] at hnone | succ e1 => cases e1 <;> simp [stepMacro] at hnone
          | W => cases L with
            | nil => by_cases h : e % 2 == 0 <;> simp [stepMacro, h] at hnone
            | cons _ _ => simp [stepMacro] at hnone
  | mCL =>
    cases L with
    | nil => simp [stepMacro] at hnone
    | cons rL Lt =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z => simp [stepMacro] at hnone
      | W => simp [stepMacro] at hnone
      | O =>
        cases d with
        | zero => simp [stepMacro] at hnone
        | succ d1 => cases d1 with
          | zero => simp [stepMacro] at hnone
          | succ d2 => cases d2 with
            | succ _ => simp [stepMacro] at hnone
            | zero => cases Lt with
              | nil => simp [stepMacro] at hnone
              | cons r2 Lt2 => rcases r2 with ⟨t2, e⟩; cases t2 with
                | O => exact absurd hvL validSideL_ne_same
                | Z => cases e <;> simp [stepMacro] at hnone
                | W => simp [stepMacro] at hnone
  | mEL =>
    cases L with
    | nil => simp [stepMacro] at hnone
    | cons rL Lt =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z => cases d <;> simp [stepMacro] at hnone
      | W => simp [stepMacro] at hnone
      | O => cases d with
        | succ _ => simp [stepMacro] at hnone
        | zero => cases Lt with
          | nil => simp [stepMacro] at hnone
          | cons r2 Lt2 => rcases r2 with ⟨t2, e⟩; cases t2 with
            | O => exact absurd hvL validSideL_ne_same
            | Z => cases e <;> simp [stepMacro] at hnone
            | W => simp [stepMacro] at hnone
  | mFL =>
    cases L with
    | nil =>
      refine ⟨0, evalListCounterCfg ⟨.mFL, [], R⟩, by omega, rfl, ?_⟩
      dsimp only [evalListCounterCfg]; rw [encL_nil]
      have h := step_F0_L_none default (encCounterHalf specR R)
      rw [zero_cons_default] at h; rw [h]; rfl
    | cons rL Lt =>
      rcases rL with ⟨tL, d⟩
      cases tL with
      | Z =>
        refine ⟨0, evalListCounterCfg ⟨.mFL, (.Z, d) :: Lt, R⟩, by omega, rfl, ?_⟩
        dsimp only [evalListCounterCfg]; rw [encL_cons_Z, rep0, step_F0_L_none]; rfl
      | W =>
        refine ⟨0, evalListCounterCfg ⟨.mFL, (.W, d) :: Lt, R⟩, by omega, rfl, ?_⟩
        dsimp only [evalListCounterCfg]; rw [encL_cons_W, repW, step_F0_L_none]; rfl
      | O =>
        by_cases h : d % 2 == 1
        · simp [stepMacro, h] at hnone
        · have hf : (d % 2 == 1) = false := by simpa using h
          cases Lt with
          | nil => simp [stepMacro, hf] at hnone
          | cons r2 Lt2 => rcases r2 with ⟨t2, e⟩; cases t2 with
            | O => exact absurd hvL validSideL_ne_same
            | Z => simp [stepMacro, hf] at hnone
            | W => simp [stepMacro, hf] at hnone

/-! ## Section 8: Blank-Tape Entry, `modes_visited`, Orbit Growth/Sweep, Depth & Parametric Sweep -/

private def checkOrbitAt_l (step : GLCState ListCounterMode TokL TokR → Option (GLCState ListCounterMode TokL TokR))
    (n : ℕ) (s₀ : GLCState ListCounterMode TokL TokR) (pred : GLCState ListCounterMode TokL TokR → Bool) : Bool :=
  match iterGuardedMacro step n s₀ with
  | none => false
  | some s => pred s

private theorem exists_of_checkOrbitAt_l {n : ℕ} {s₀ : GLCState ListCounterMode TokL TokR}
    {pred : GLCState ListCounterMode TokL TokR → Bool}
    (h : checkOrbitAt_l stepMacro n s₀ pred = true) :
    ∃ s, iterGuardedMacro stepMacro n s₀ = some s ∧ pred s = true := by
  unfold checkOrbitAt_l at h
  cases hiter : iterGuardedMacro stepMacro n s₀ with
  | none => rw [hiter] at h; cases h
  | some s => rw [hiter] at h; exact ⟨s, rfl, h⟩

private theorem init_nil_eq : (init ([] : List (Fin 2)) : Cfg (Fin 2) (Fin 6)) = ⟨some 0, ⟨0, default, default⟩⟩ := rfl

theorem entry701 : multiStep target_tm (init []) 1 = some (evalListCounterCfg startCfg) := by
  rw [init_nil_eq]
  simp only [multiStep, Function.iterate_one, Option.bind_some, step, target_tm, Option.map_some,
    Tape.write, Tape.move, head_default_zero, tail_default_eq,
    evalListCounterCfg, startCfg, encL_cons_O, encL_nil, encR_nil, rep1]

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) :=
  ⟨1, by decide, entry701⟩

private def checkModeAt (n : ℕ) (m : ListCounterMode) : Bool :=
  checkOrbitAt_l stepMacro n startCfg (fun s => s.mode == m)

/-- ALL `5` modes visited on blank-tape orbit by macro step `n ≤ 9 ≪ 2048` (`0, 1, 3, 6, 9`). -/
theorem modes_visited_witness :
    ∀ m : ListCounterMode, ∃ n_m s_m, n_m ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m; cases m with
  | mBR => exact ⟨0, startCfg, by omega, rfl, rfl⟩
  | mCL => obtain ⟨s, hs, hp⟩ := exists_of_checkOrbitAt_l (by decide : checkModeAt 1 .mCL = true); exact ⟨1, s, by omega, hs, by simpa using hp⟩
  | mAR => obtain ⟨s, hs, hp⟩ := exists_of_checkOrbitAt_l (by decide : checkModeAt 3 .mAR = true); exact ⟨3, s, by omega, hs, by simpa using hp⟩
  | mEL => obtain ⟨s, hs, hp⟩ := exists_of_checkOrbitAt_l (by decide : checkModeAt 6 .mEL = true); exact ⟨6, s, by omega, hs, by simpa using hp⟩
  | mFL => obtain ⟨s, hs, hp⟩ := exists_of_checkOrbitAt_l (by decide : checkModeAt 9 .mFL = true); exact ⟨9, s, by omega, hs, by simpa using hp⟩

private def checkActive12 (s : GLCState ListCounterMode TokL TokR) : Bool :=
  decide (2 ≤ s.R.length) && s.R.any (fun r => match r with | (.W, d) => decide (3 ≤ d) | _ => false)

private def checkGrow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  decide (3 ≤ s.L.length + s.R.length) &&
    s.R.any (fun r => match r with | (.W, d) => decide (4 ≤ d) | _ => false)

private def checkSweepR (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validState s && (s.mode == .mAR) &&
  match s.R with
  | [(.W, d)] => decide (3 ≤ d) && (d % 2 == 1)
  | _ => false

private theorem orbit_active12_701 : checkOrbitAt_l stepMacro 177 startCfg checkActive12 = true := by decide
private theorem orbit_grow_701     : checkOrbitAt_l stepMacro 176 startCfg checkGrow     = true := by decide
private theorem orbit_sweep_701    : checkOrbitAt_l stepMacro 171 startCfg checkSweepR   = true := by decide

theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r := by
  obtain ⟨s, hs, hp⟩ := exists_of_checkOrbitAt_l orbit_active12_701
  simp only [checkActive12, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hp
  obtain ⟨r, hr_mem, hr_ge⟩ := hp.2
  refine ⟨177, s, by omega, hs, hp.1, r, hr_mem, ?_⟩
  rcases r with ⟨t, d⟩
  cases t with
  | Z => simp at hr_ge
  | O => simp at hr_ge
  | W =>
    simp only [decide_eq_true_eq] at hr_ge
    dsimp only [sys]; rw [recordBitLenR_W]; omega

theorem orbit_grow_witness :
    ∃ n_grow s_grow, n_grow ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧ 12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧ 12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) := by
  obtain ⟨s, hs, hp⟩ := exists_of_checkOrbitAt_l orbit_grow_701
  simp only [checkGrow, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hp
  obtain ⟨r, hr_mem, hr_ge⟩ := hp.2
  refine ⟨176, s, by omega, hs, hp.1, Or.inr ⟨r, hr_mem, ?_, ?_⟩⟩
  · rcases r with ⟨t, d⟩; cases t <;> simp at hr_ge; omega
  · rcases r with ⟨t, d⟩; cases t <;> simp at hr_ge; dsimp only [sys, specR]; simp; omega

theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  obtain ⟨s, hs, hp⟩ := exists_of_checkOrbitAt_l orbit_sweep_701
  rcases s with ⟨m, L, R⟩
  simp only [checkSweepR, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨⟨hv, hm⟩, hR⟩
  subst hm
  cases R with
  | nil => simp at hR
  | cons r1 Rs =>
    cases Rs with
    | cons _ _ => simp at hR
    | nil =>
      rcases r1 with ⟨t, d⟩
      cases t with
      | Z => simp at hR
      | O => simp at hR
      | W =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hR
        rcases hR with ⟨hd3, hodd⟩
        have hevf : (d % 2 == 0) = false := by simp; omega
        set s' : GLCState ListCounterMode TokL TokR :=
          ⟨.mAR, pushOL 1 (pushWL (2 * (d / 2) + 1) (pushZ1L (pushOL 1 L))), []⟩
        have hst : stepMacro ⟨.mAR, L, [(.W, d)]⟩ = some s' := by
          simp [stepMacro, hevf, s']
        have hcost : stepCost ⟨.mAR, L, [(.W, d)]⟩ = 16 * (d / 2 + 1) := by
          simp [stepCost, hevf]
        have hcore := step_sound_core ⟨.mAR, L, [(.W, d)]⟩ s' hv hst
        refine ⟨171, ⟨.mAR, L, [(.W, d)]⟩, s', stepCost ⟨.mAR, L, [(.W, d)]⟩, by omega, hs, hst,
          by omega, hcore.2.2.1.2.1, Or.inr ⟨?_, ?_⟩⟩
        · exact ⟨(.W, d), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩
        · dsimp only [sys, topRecordBitLen]; rw [recordBitLenR_W]; omega

private def depthL : ℕ → List (TokL × ℕ)
  | 0 => [(.O, 0), (.W, 0)]
  | k + 1 => (.O, 0) :: (.W, 0) :: depthL k

private theorem depthL_len (k : ℕ) : (depthL k).length = 2 * k + 2 := by
  induction k with | zero => rfl | succ n ih => simp [depthL, ih]; omega

private theorem depthL_valid (k : ℕ) : validSideL (depthL k) = true := by
  induction k with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih

private theorem depthL_dfa (k : ℕ) : dfaL (depthL k) = dfaL [(.O, 0), (.W, 0)] := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change rStepRec (rStepRec (dfaL (depthL n)) .W 0) .O 0 = dfaL [(.O, 0), (.W, 0)]
    rw [ih]; decide

theorem unbounded_valid_depth :
    ∀ D : ℕ, ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  intro D
  refine ⟨⟨.mAR, depthL D, []⟩, ?_, by rw [depthL_len]; simp; omega⟩
  simp only [sys, validState, depthL_valid, validSideR, depthL_dfa]
  decide

theorem parametric_sweep_family :
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (s_fam n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (s_fam n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨
           (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R)) := by
  refine ⟨fun n => ⟨.mEL, [(.W, n)], [(.W, 0)]⟩, fun n => ?_⟩
  have hv : sys.validState ⟨.mEL, [(.W, n)], [(.W, 0)]⟩ = true := by
    simp only [sys, validState, validSideL, validSideR, dfaL, dfaR, rStepRec, dfaStepRec]
    decide
  have hst : sys.stepMacro ⟨.mEL, [(.W, n)], [(.W, 0)]⟩ = some ⟨.mEL, [], [(.W, n + 1)]⟩ := by
    simp [sys, stepMacro, pushWR]
  have hcore := step_sound_core ⟨.mEL, [(.W, n)], [(.W, 0)]⟩ ⟨.mEL, [], [(.W, n + 1)]⟩ hv hst
  refine ⟨hv, ⟨.mEL, [], [(.W, n + 1)]⟩, 3 * (n + 1), hst, by omega, ?_, Or.inl ⟨?_, ?_⟩⟩
  · simpa [stepCost] using hcore.2.2.1.2.1
  · exact ⟨(.W, n), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩
  · dsimp only [sys, topRecordBitLen]; rw [recordBitLenL_W]; omega

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm :=
  ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes,
    audit_toks,
    audit_specL,
    audit_specR,
    audit_modes_oriented,
    audit_canonical,
    evalCfg701_injective,
    Or.inr ⟨isTrulyND_R, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    step_halt,
    by decide,
    by decide,
    init_reaches_guarded_list_counter_system,
    modes_visited_witness,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.PriorGuarded
