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
# Busy Beaver Machine `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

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
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1))
local macro "execute32" : tactic =>
  `(tactic| (execute; execute; execute; execute))

/-- Five head modes of Active Holdout `797:#739` (`1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`). -/
inductive SegMode where
  | mDL
  | mEL
  | mAL
  | mCR
  | mCRt
deriving DecidableEq, Repr

/-- Thirteen bounded left-tape words `0^(z+1) ++ 1^(u+1)`. -/
inductive LTok where
  | l00 | l01 | l02
  | l10 | l11 | l12
  | l20 | l21 | l22
  | l30 | l31 | l40 | l50
deriving DecidableEq, Repr

/-- Right-record zero-delimiter width `s ∈ {0, 1, 2, 3}` representing `0^(s+1) ++ 1^(a+1)`. -/
inductive S4 where
  | z0 | z1 | z2 | z3

/-- Threshold-4 mod-4 residue class of `a : ℕ` (`0, 1, 2, 3`, then `4 + ((a - 4) % 4)`). -/
inductive AClass where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7

/-- Minimized 43-state left-stack automaton. -/
inductive QL where
  | ql0 | ql1 | ql2 | ql3 | ql4 | ql5 | ql6 | ql7
  | ql8 | ql9 | ql10 | ql11 | ql12 | ql13 | ql14 | ql15
  | ql16 | ql17 | ql18 | ql19 | ql20 | ql21 | ql22 | ql23
  | ql24 | ql25 | ql26 | ql27 | ql28 | ql29 | ql30 | ql31
  | ql32 | ql33 | ql34 | ql35 | ql36 | ql37 | ql38 | ql39
  | ql40 | ql41 | qlDead

/-- Minimized 25-state right-stack automaton. -/
inductive QR where
  | qr0 | qr1 | qr2 | qr3 | qr4 | qr5 | qr6 | qr7
  | qr8 | qr9 | qr10 | qr11 | qr12 | qr13 | qr14 | qr15
  | qr16 | qr17 | qr18 | qr19 | qr20 | qr21 | qr22 | qr23
  | qrDead

def aSucc : AClass → AClass
  | .a0 => .a1 | .a1 => .a2 | .a2 => .a3 | .a3 => .a4
  | .a4 => .a5 | .a5 => .a6 | .a6 => .a7 | .a7 => .a4

@[simp] theorem aSucc_c0 : aSucc .a0 = .a1 := rfl
@[simp] theorem aSucc_c1 : aSucc .a1 = .a2 := rfl
@[simp] theorem aSucc_c2 : aSucc .a2 = .a3 := rfl
@[simp] theorem aSucc_c3 : aSucc .a3 = .a4 := rfl
@[simp] theorem aSucc_c4 : aSucc .a4 = .a5 := rfl
@[simp] theorem aSucc_c5 : aSucc .a5 = .a6 := rfl
@[simp] theorem aSucc_c6 : aSucc .a6 = .a7 := rfl
@[simp] theorem aSucc_c7 : aSucc .a7 = .a4 := rfl

@[simp]
def aClass : ℕ → AClass
  | 0 => .a0
  | n + 1 => aSucc (aClass n)

def deltaL : LTok → QL → QL
  | .l00, q => match q with | .ql0 => .ql15 | .ql1 => .ql32 | .ql12 => .ql32 | .ql14 => .ql22 | .ql15 => .ql21 | .ql16 => .ql22 | .ql17 => .ql20 | .ql18 => .ql22 | .ql19 => .ql19 | .ql20 => .ql19 | .ql21 => .ql19 | .ql22 => .ql19 | .ql23 => .ql32 | .ql24 => .ql20 | .ql25 => .ql20 | .ql26 => .ql41 | .ql27 => .ql41 | .ql28 => .ql41 | .ql29 => .ql41 | .ql30 => .ql41 | .ql31 => .ql41 | .ql32 => .ql19 | .ql33 => .ql19 | .ql34 => .ql40 | .ql35 => .ql32 | .ql36 => .ql40 | .ql37 => .ql20 | .ql38 => .ql33 | .ql39 => .ql33 | .ql40 => .ql19 | _ => .qlDead
  | .l01, q => match q with | .ql0 => .ql36 | .ql1 => .ql18 | .ql12 => .ql18 | .ql14 => .ql16 | .ql15 => .ql14 | .ql16 => .ql16 | .ql17 => .ql16 | .ql18 => .ql16 | .ql19 => .ql14 | .ql20 => .ql14 | .ql21 => .ql14 | .ql22 => .ql14 | .ql23 => .ql18 | .ql24 => .ql16 | .ql25 => .ql16 | .ql32 => .ql14 | .ql33 => .ql14 | .ql34 => .ql18 | .ql35 => .ql18 | .ql36 => .ql18 | .ql37 => .ql16 | .ql38 => .ql41 | .ql39 => .ql41 | .ql40 => .ql14 | _ => .qlDead
  | .l02, q => match q with | .ql0 => .ql41 | .ql1 => .ql34 | .ql12 => .ql34 | .ql14 => .ql34 | .ql15 => .ql34 | .ql16 => .ql34 | .ql17 => .ql34 | .ql18 => .ql34 | .ql19 => .ql34 | .ql20 => .ql34 | .ql21 => .ql34 | .ql22 => .ql34 | .ql23 => .ql34 | .ql24 => .ql34 | .ql25 => .ql34 | .ql32 => .ql34 | .ql33 => .ql34 | .ql34 => .ql34 | .ql35 => .ql34 | .ql36 => .ql34 | .ql37 => .ql34 | .ql40 => .ql34 | _ => .qlDead
  | .l10, q => match q with | .ql0 => .ql10 | .ql1 => .ql39 | .ql12 => .ql39 | .ql14 => .ql39 | .ql15 => .ql39 | .ql16 => .ql39 | .ql17 => .ql39 | .ql18 => .ql39 | .ql19 => .ql39 | .ql20 => .ql39 | .ql21 => .ql39 | .ql22 => .ql39 | .ql23 => .ql39 | .ql24 => .ql39 | .ql25 => .ql39 | .ql32 => .ql39 | .ql33 => .ql39 | .ql34 => .ql38 | .ql35 => .ql39 | .ql36 => .ql38 | .ql37 => .ql39 | .ql38 => .ql7 | .ql39 => .ql7 | .ql40 => .ql39 | _ => .qlDead
  | .l11, q => match q with | .ql0 => .ql6 | .ql1 => .ql8 | .ql12 => .ql8 | .ql14 => .ql11 | .ql15 => .ql13 | .ql16 => .ql11 | .ql17 => .ql11 | .ql18 => .ql11 | .ql19 => .ql13 | .ql20 => .ql13 | .ql21 => .ql13 | .ql22 => .ql13 | .ql23 => .ql8 | .ql24 => .ql11 | .ql25 => .ql11 | .ql32 => .ql13 | .ql33 => .ql13 | .ql34 => .ql8 | .ql35 => .ql8 | .ql36 => .ql8 | .ql37 => .ql11 | .ql40 => .ql13 | _ => .qlDead
  | .l12, q => match q with | .ql1 => .ql7 | .ql12 => .ql7 | .ql14 => .ql7 | .ql15 => .ql7 | .ql16 => .ql7 | .ql17 => .ql7 | .ql18 => .ql7 | .ql19 => .ql7 | .ql20 => .ql7 | .ql21 => .ql7 | .ql22 => .ql7 | .ql23 => .ql7 | .ql24 => .ql7 | .ql25 => .ql7 | .ql32 => .ql7 | .ql33 => .ql7 | .ql34 => .ql7 | .ql35 => .ql7 | .ql36 => .ql7 | .ql37 => .ql7 | .ql40 => .ql7 | _ => .qlDead
  | .l20, q => match q with | .ql0 => .ql27 | .ql1 => .ql37 | .ql12 => .ql37 | .ql14 => .ql25 | .ql15 => .ql24 | .ql16 => .ql25 | .ql17 => .ql25 | .ql18 => .ql25 | .ql19 => .ql24 | .ql20 => .ql24 | .ql21 => .ql24 | .ql22 => .ql24 | .ql23 => .ql37 | .ql24 => .ql25 | .ql25 => .ql25 | .ql32 => .ql24 | .ql33 => .ql24 | .ql34 => .ql17 | .ql35 => .ql37 | .ql36 => .ql17 | .ql37 => .ql25 | .ql38 => .ql5 | .ql39 => .ql5 | .ql40 => .ql24 | _ => .qlDead
  | .l21, q => match q with | .ql0 => .ql3 | .ql1 => .ql26 | .ql12 => .ql26 | .ql14 => .ql30 | .ql15 => .ql29 | .ql16 => .ql30 | .ql17 => .ql30 | .ql18 => .ql30 | .ql19 => .ql29 | .ql20 => .ql29 | .ql21 => .ql29 | .ql22 => .ql29 | .ql23 => .ql26 | .ql24 => .ql30 | .ql25 => .ql30 | .ql32 => .ql29 | .ql33 => .ql29 | .ql34 => .ql26 | .ql35 => .ql26 | .ql36 => .ql26 | .ql37 => .ql30 | .ql40 => .ql29 | _ => .qlDead
  | .l22, q => match q with | .ql1 => .ql5 | .ql12 => .ql5 | .ql14 => .ql5 | .ql15 => .ql5 | .ql16 => .ql5 | .ql17 => .ql5 | .ql18 => .ql5 | .ql19 => .ql5 | .ql20 => .ql5 | .ql21 => .ql5 | .ql22 => .ql5 | .ql23 => .ql5 | .ql24 => .ql5 | .ql25 => .ql5 | .ql32 => .ql5 | .ql33 => .ql5 | .ql34 => .ql5 | .ql35 => .ql5 | .ql36 => .ql5 | .ql37 => .ql5 | .ql40 => .ql5 | _ => .qlDead
  | .l30, q => match q with | .ql0 => .ql1 | .ql1 => .ql23 | .ql12 => .ql23 | .ql14 => .ql35 | .ql15 => .ql35 | .ql16 => .ql35 | .ql17 => .ql35 | .ql18 => .ql35 | .ql19 => .ql35 | .ql20 => .ql35 | .ql21 => .ql35 | .ql22 => .ql35 | .ql23 => .ql23 | .ql24 => .ql35 | .ql25 => .ql35 | .ql32 => .ql35 | .ql33 => .ql35 | .ql34 => .ql9 | .ql35 => .ql23 | .ql36 => .ql9 | .ql37 => .ql35 | .ql38 => .ql2 | .ql39 => .ql2 | .ql40 => .ql35 | _ => .qlDead
  | .l31, q => match q with | .ql0 => .ql2 | .ql1 => .ql12 | .ql12 => .ql12 | .ql14 => .ql12 | .ql15 => .ql12 | .ql16 => .ql12 | .ql17 => .ql12 | .ql18 => .ql12 | .ql19 => .ql12 | .ql20 => .ql12 | .ql21 => .ql12 | .ql22 => .ql12 | .ql23 => .ql12 | .ql24 => .ql12 | .ql25 => .ql12 | .ql32 => .ql12 | .ql33 => .ql12 | .ql34 => .ql12 | .ql35 => .ql12 | .ql36 => .ql12 | .ql37 => .ql12 | .ql40 => .ql12 | _ => .qlDead
  | .l40, q => match q with | .ql0 => .ql4 | .ql1 => .ql4 | .ql12 => .ql4 | .ql14 => .ql31 | .ql15 => .ql31 | .ql16 => .ql31 | .ql17 => .ql31 | .ql18 => .ql31 | .ql19 => .ql31 | .ql20 => .ql31 | .ql21 => .ql31 | .ql22 => .ql31 | .ql23 => .ql4 | .ql24 => .ql31 | .ql25 => .ql31 | .ql32 => .ql31 | .ql33 => .ql31 | .ql34 => .ql28 | .ql35 => .ql4 | .ql36 => .ql28 | .ql37 => .ql31 | .ql40 => .ql31 | _ => .qlDead
  | .l50, q => match q with | .ql14 => .ql12 | .ql15 => .ql12 | .ql16 => .ql12 | .ql17 => .ql12 | .ql18 => .ql12 | .ql19 => .ql12 | .ql20 => .ql12 | .ql21 => .ql12 | .ql22 => .ql12 | .ql24 => .ql12 | .ql25 => .ql12 | .ql32 => .ql12 | .ql33 => .ql12 | .ql34 => .ql12 | .ql36 => .ql12 | .ql37 => .ql12 | .ql40 => .ql12 | _ => .qlDead

def lStepOk : LTok → QL → Bool
  | .l00, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql26 | .ql27 | .ql28 | .ql29 | .ql30 | .ql31 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 => true | _ => false
  | .l01, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 => true | _ => false
  | .l02, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
  | .l10, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 => true | _ => false
  | .l11, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
  | .l12, q => match q with | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
  | .l20, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 => true | _ => false
  | .l21, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
  | .l22, q => match q with | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
  | .l30, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 => true | _ => false
  | .l31, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
  | .l40, q => match q with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
  | .l50, q => match q with | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql36 | .ql37 | .ql40 => true | _ => false

def deltaR : S4 → AClass → QR → QR
  | .z0, .a0, q => match q with | .qr0 => .qr3 | .qr1 => .qr15 | .qr10 => .qr14 | .qr12 => .qr6 | .qr13 => .qr6 | .qr14 => .qr7 | .qr15 => .qr7 | .qr16 => .qr22 | .qr21 => .qr15 | .qr23 => .qr22 | _ => .qrDead
  | .z0, .a1, q => match q with | .qr0 => .qr23 | .qr1 => .qr11 | .qr10 => .qr11 | .qr12 => .qr18 | .qr13 => .qr18 | .qr14 => .qr17 | .qr15 => .qr17 | .qr21 => .qr11 | _ => .qrDead
  | .z0, .a2, q => match q with | .qr0 => .qr2 | .qr1 => .qr12 | .qr10 => .qr12 | .qr21 => .qr12 | _ => .qrDead
  | .z0, .a3, q => match q with | .qr0 => .qr16 | .qr1 => .qr5 | .qr10 => .qr5 | .qr21 => .qr5 | _ => .qrDead
  | .z0, .a4, q => match q with | .qr0 => .qr5 | .qr1 => .qr13 | .qr10 => .qr13 | .qr21 => .qr13 | _ => .qrDead
  | .z0, .a5, q => match q with | .qr0 => .qr13 | .qr1 => .qr5 | .qr10 => .qr5 | .qr21 => .qr5 | _ => .qrDead
  | .z0, .a6, q => match q with | .qr0 => .qr5 | .qr1 => .qr13 | .qr10 => .qr13 | .qr21 => .qr13 | _ => .qrDead
  | .z0, .a7, q => match q with | .qr0 => .qr13 | .qr1 => .qr5 | .qr10 => .qr5 | .qr21 => .qr5 | _ => .qrDead
  | .z1, .a0, q => match q with | .qr1 => .qr20 | .qr10 => .qr20 | .qr21 => .qr20 | _ => .qrDead
  | .z1, .a1, q => match q with | .qr0 => .qr4 | _ => .qrDead
  | .z1, .a2, q => match q with | .qr1 => .qr21 | .qr10 => .qr21 | .qr21 => .qr21 | _ => .qrDead
  | .z1, .a3, q => match q with | .qr0 => .qr19 | _ => .qrDead
  | .z1, .a4, q => match q with | .qr1 => .qr21 | .qr10 => .qr21 | .qr21 => .qr21 | _ => .qrDead
  | .z1, .a5, q => match q with | .qr0 => .qr21 | _ => .qrDead
  | .z1, .a6, q => match q with | .qr1 => .qr21 | .qr10 => .qr21 | .qr21 => .qr21 | _ => .qrDead
  | .z1, .a7, q => match q with | .qr0 => .qr21 | _ => .qrDead
  | .z2, .a0, q => match q with | .qr1 => .qr1 | .qr10 => .qr1 | .qr21 => .qr1 | _ => .qrDead
  | .z2, .a1, q => match q with | _ => .qrDead
  | .z2, .a2, q => match q with | .qr1 => .qr10 | .qr10 => .qr10 | .qr21 => .qr10 | _ => .qrDead
  | .z2, .a3, q => match q with | _ => .qrDead
  | .z2, .a4, q => match q with | .qr1 => .qr10 | .qr10 => .qr10 | .qr21 => .qr10 | _ => .qrDead
  | .z2, .a5, q => match q with | .qr0 => .qr10 | _ => .qrDead
  | .z2, .a6, q => match q with | .qr1 => .qr10 | .qr10 => .qr10 | .qr21 => .qr10 | _ => .qrDead
  | .z2, .a7, q => match q with | .qr0 => .qr10 | _ => .qrDead
  | .z3, .a0, q => match q with | .qr1 => .qr9 | .qr10 => .qr9 | .qr21 => .qr9 | _ => .qrDead
  | .z3, .a1, q => match q with | _ => .qrDead
  | .z3, .a2, q => match q with | .qr1 => .qr8 | .qr10 => .qr8 | .qr21 => .qr8 | _ => .qrDead
  | .z3, .a3, q => match q with | _ => .qrDead
  | .z3, .a4, q => match q with | .qr1 => .qr8 | .qr10 => .qr8 | .qr21 => .qr8 | _ => .qrDead
  | .z3, .a5, q => match q with | .qr0 => .qr8 | _ => .qrDead
  | .z3, .a6, q => match q with | .qr1 => .qr8 | .qr10 => .qr8 | .qr21 => .qr8 | _ => .qrDead
  | .z3, .a7, q => match q with | .qr0 => .qr8 | _ => .qrDead

def rStepOk : S4 → AClass → QR → Bool
  | .z0, .a0, q => match q with | .qr0 | .qr1 | .qr10 | .qr12 | .qr13 | .qr14 | .qr15 | .qr16 | .qr21 | .qr23 => true | _ => false
  | .z0, .a1, q => match q with | .qr0 | .qr1 | .qr10 | .qr12 | .qr13 | .qr14 | .qr15 | .qr21 => true | _ => false
  | .z0, .a2, q => match q with | .qr0 | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z0, .a3, q => match q with | .qr0 | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z0, .a4, q => match q with | .qr0 | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z0, .a5, q => match q with | .qr0 | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z0, .a6, q => match q with | .qr0 | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z0, .a7, q => match q with | .qr0 | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z1, .a0, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z1, .a1, q => match q with | .qr0 => true | _ => false
  | .z1, .a2, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z1, .a3, q => match q with | .qr0 => true | _ => false
  | .z1, .a4, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z1, .a5, q => match q with | .qr0 => true | _ => false
  | .z1, .a6, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z1, .a7, q => match q with | .qr0 => true | _ => false
  | .z2, .a0, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z2, .a1, _ => false
  | .z2, .a2, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z2, .a3, _ => false
  | .z2, .a4, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z2, .a5, q => match q with | .qr0 => true | _ => false
  | .z2, .a6, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z2, .a7, q => match q with | .qr0 => true | _ => false
  | .z3, .a0, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z3, .a1, _ => false
  | .z3, .a2, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z3, .a3, _ => false
  | .z3, .a4, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z3, .a5, q => match q with | .qr0 => true | _ => false
  | .z3, .a6, q => match q with | .qr1 | .qr10 | .qr21 => true | _ => false
  | .z3, .a7, q => match q with | .qr0 => true | _ => false

def modeOk : SegMode → QL → QR → Bool
  | .mDL, ql, qr => match qr with
    | .qr0 => match ql with | .ql12 => true | _ => false
    | .qr2 => match ql with | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql24 | .ql25 | .ql37 => true | _ => false
    | .qr3 => match ql with | .ql0 | .ql20 | .ql21 | .ql22 | .ql25 => true | _ => false
    | .qr4 => match ql with | .ql1 | .ql2 | .ql12 | .ql23 | .ql35 => true | _ => false
    | .qr5 => match ql with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql26 | .ql27 | .ql28 | .ql29 | .ql30 | .ql31 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 | .ql41 => true | _ => false
    | .qr6 => match ql with | .ql24 | .ql25 | .ql26 | .ql27 | .ql28 | .ql29 | .ql30 | .ql31 => true | _ => false
    | .qr7 => match ql with | .ql24 | .ql25 | .ql26 | .ql28 | .ql29 | .ql30 | .ql31 => true | _ => false
    | .qr8 => match ql with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
    | .qr9 => match ql with | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
    | .qr10 => match ql with | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
    | .qr11 => match ql with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 | .ql41 => true | _ => false
    | .qr19 => match ql with | .ql1 | .ql2 | .ql12 | .ql23 | .ql35 => true | _ => false
    | .qr20 => match ql with | .ql1 | .ql2 | .ql12 | .ql23 | .ql35 => true | _ => false
    | .qr21 => match ql with | .ql1 | .ql2 | .ql12 | .ql23 | .ql35 => true | _ => false
    | _ => false
  | .mEL, ql, qr => match qr with
    | .qr0 => match ql with | .ql27 | .ql28 | .ql30 | .ql31 => true | _ => false
    | .qr12 => match ql with | .ql0 | .ql3 | .ql4 | .ql5 | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql29 | .ql30 | .ql31 | .ql32 | .ql35 | .ql37 | .ql38 | .ql39 | .ql40 => true | _ => false
    | .qr13 => match ql with | .ql0 | .ql3 | .ql4 | .ql5 | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql29 | .ql30 | .ql31 | .ql32 | .ql35 | .ql37 | .ql38 | .ql39 | .ql40 => true | _ => false
    | .qr14 => match ql with | .ql0 | .ql4 | .ql5 | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql29 | .ql30 | .ql31 | .ql32 | .ql35 | .ql38 | .ql39 | .ql40 => true | _ => false
    | .qr15 => match ql with | .ql0 | .ql4 | .ql5 | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql29 | .ql30 | .ql31 | .ql32 | .ql35 | .ql38 | .ql39 | .ql40 => true | _ => false
    | .qr16 => match ql with | .ql4 | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql23 | .ql31 | .ql35 | .ql38 | .ql39 => true | _ => false
    | _ => false
  | .mAL, ql, qr => match qr with
    | .qr0 => match ql with | .ql9 | .ql10 | .ql11 | .ql35 => true | _ => false
    | .qr3 => match ql with | .ql8 | .ql9 | .ql11 | .ql13 | .ql35 => true | _ => false
    | .qr6 => match ql with | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql35 | .ql39 => true | _ => false
    | .qr7 => match ql with | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql35 | .ql39 => true | _ => false
    | .qr12 => match ql with | .ql0 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql19 | .ql20 | .ql21 | .ql22 | .ql32 | .ql35 | .ql39 | .ql40 => true | _ => false
    | .qr13 => match ql with | .ql0 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql24 | .ql25 | .ql32 | .ql35 | .ql39 | .ql40 => true | _ => false
    | .qr14 => match ql with | .ql0 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql19 | .ql20 | .ql21 | .ql22 | .ql32 | .ql35 | .ql39 | .ql40 => true | _ => false
    | .qr15 => match ql with | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql19 | .ql20 | .ql21 | .ql22 | .ql32 | .ql35 | .ql39 | .ql40 => true | _ => false
    | .qr16 => match ql with | .ql19 | .ql20 | .ql21 | .ql22 | .ql32 | .ql40 => true | _ => false
    | .qr17 => match ql with | .ql14 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql24 | .ql25 => true | _ => false
    | .qr18 => match ql with | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql24 | .ql25 => true | _ => false
    | .qr19 => match ql with | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
    | .qr20 => match ql with | .ql0 | .ql1 | .ql7 | .ql11 | .ql12 | .ql13 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql40 => true | _ => false
    | .qr21 => match ql with | .ql0 | .ql1 | .ql6 | .ql7 | .ql11 | .ql12 | .ql13 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 => true | _ => false
    | .qr22 => match ql with | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql13 | .ql35 | .ql39 => true | _ => false
    | .qr23 => match ql with | .ql0 | .ql20 | .ql22 => true | _ => false
    | _ => false
  | .mCR, ql, qr => match qr with
    | .qr0 => match ql with | .ql20 | .ql21 | .ql22 | .ql25 => true | _ => false
    | .qr12 => match ql with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql26 | .ql27 | .ql28 | .ql29 | .ql30 | .ql31 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 | .ql41 => true | _ => false
    | .qr13 => match ql with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql26 | .ql27 | .ql28 | .ql29 | .ql30 | .ql31 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 | .ql41 => true | _ => false
    | .qr14 => match ql with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 | .ql41 => true | _ => false
    | .qr15 => match ql with | .ql0 | .ql1 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql23 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql35 | .ql36 | .ql37 | .ql38 | .ql39 | .ql40 | .ql41 => true | _ => false
    | .qr16 => match ql with | .ql0 | .ql14 | .ql16 | .ql18 | .ql20 | .ql33 | .ql34 | .ql36 | .ql41 => true | _ => false
    | .qr20 => match ql with | .ql24 | .ql25 | .ql26 | .ql28 | .ql29 | .ql30 | .ql31 => true | _ => false
    | .qr21 => match ql with | .ql24 | .ql25 | .ql26 | .ql27 | .ql28 | .ql29 | .ql30 | .ql31 => true | _ => false
    | .qr23 => match ql with | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql24 | .ql25 | .ql37 => true | _ => false
    | _ => false
  | .mCRt, ql, qr => match qr with
    | .qr3 => match ql with | .ql20 | .ql22 => true | _ => false
    | .qr6 => match ql with | .ql19 | .ql20 | .ql21 | .ql22 | .ql40 => true | _ => false
    | .qr7 => match ql with | .ql19 | .ql20 | .ql21 | .ql22 | .ql40 => true | _ => false
    | .qr12 => match ql with | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql24 | .ql25 | .ql32 => true | _ => false
    | .qr13 => match ql with | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql24 | .ql25 | .ql32 | .ql33 | .ql34 | .ql36 => true | _ => false
    | .qr14 => match ql with | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql24 | .ql25 => true | _ => false
    | .qr15 => match ql with | .ql14 | .ql16 | .ql17 | .ql18 | .ql19 | .ql20 | .ql21 | .ql22 | .ql24 | .ql25 => true | _ => false
    | .qr16 => match ql with | .ql14 | .ql16 | .ql17 | .ql18 | .ql24 | .ql25 => true | _ => false
    | .qr17 => match ql with | .ql14 | .ql16 | .ql33 | .ql34 => true | _ => false
    | .qr18 => match ql with | .ql14 | .ql16 | .ql33 | .ql34 | .ql36 => true | _ => false
    | .qr22 => match ql with | .ql19 | .ql20 | .ql21 | .ql22 | .ql40 => true | _ => false
    | .qr23 => match ql with | .ql15 | .ql16 | .ql17 | .ql24 | .ql25 => true | _ => false
    | _ => false

@[simp]
def lWord : LTok → List (Fin 2)
  | .l00 => [0, 1]
  | .l01 => [0, 1, 1]
  | .l02 => [0, 1, 1, 1]
  | .l10 => [0, 0, 1]
  | .l11 => [0, 0, 1, 1]
  | .l12 => [0, 0, 1, 1, 1]
  | .l20 => [0, 0, 0, 1]
  | .l21 => [0, 0, 0, 1, 1]
  | .l22 => [0, 0, 0, 1, 1, 1]
  | .l30 => [0, 0, 0, 0, 1]
  | .l31 => [0, 0, 0, 0, 1, 1]
  | .l40 => [0, 0, 0, 0, 0, 1]
  | .l50 => [0, 0, 0, 0, 0, 0, 1]

@[simp]
def oTail : ℕ → List (Fin 2)
  | 0 => []
  | a + 1 => 1 :: oTail a

@[simp]
def oWord : S4 → ℕ → List (Fin 2)
  | .z0, a => 0 :: 1 :: oTail a
  | .z1, a => 0 :: 0 :: 1 :: oTail a
  | .z2, a => 0 :: 0 :: 0 :: 1 :: oTail a
  | .z3, a => 0 :: 0 :: 0 :: 0 :: 1 :: oTail a

abbrev RRec := S4 × ℕ

@[simp]
def oRecWord (p : RRec) : List (Fin 2) := oWord p.1 p.2

@[simp]
def encLeft : List LTok → zB
  | [] => default
  | tok :: L => lWord tok +> encLeft L

@[simp]
def encRight : List RRec → zB
  | [] => default
  | p :: R => oWord p.1 p.2 +> encRight R

@[simp]
def qL : List LTok → QL
  | [] => .ql0
  | tok :: Lt => deltaL tok (qL Lt)

@[simp]
def ValidL : List LTok → Prop
  | [] => True
  | tok :: Lt => lStepOk tok (qL Lt) = true ∧ ValidL Lt

@[simp]
def qR : List RRec → QR
  | [] => .qr0
  | p :: Rt => deltaR p.1 (aClass p.2) (qR Rt)

@[simp]
def ValidR : List RRec → Prop
  | [] => True
  | p :: Rt => rStepOk p.1 (aClass p.2) (qR Rt) = true ∧ ValidR Rt

abbrev SegState := SegMode × List LTok × List RRec

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (s : SegState) : Prop :=
  modeOk s.1 (qL s.2.1) (qR s.2.2) = true ∧ ValidL s.2.1 ∧ ValidR s.2.2

@[simp]
def topHeadR : List RRec → List (Fin 2)
  | [] => []
  | (.z0, _) :: _ => [0, 1]
  | (.z1, _) :: _ => [0, 0, 1]
  | (.z2, _) :: _ => [0, 0, 0, 1]
  | (.z3, _) :: _ => [0, 0, 0, 0, 1]

@[simp]
def topTailOnesR : List RRec → ℕ
  | [] => 0
  | (_, a) :: _ => a

@[simp]
def restWordsR : List RRec → List (List (Fin 2))
  | [] => []
  | _ :: Rt => Rt.map oRecWord

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (topHeadR s.2.2), .reg [1] (topTailOnesR s.2.2), .finWord (restWordsR s.2.2)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem pow_one_eq_oTail : ∀ a : ℕ, (([1] : List (Fin 2)) ^ a) = oTail a
  | 0 => rfl
  | a + 1 => by
    have ih := pow_one_eq_oTail a
    simp only [HPow.hPow, List.replicate, List.flatten, List.append_eq, List.cons_append, List.nil_append] at ih ⊢
    simpa only [oTail] using congrArg ((1 : Fin 2) :: ·) ih

theorem evalSegRegion_lWord (L : List LTok) :
    evalSegRegion (.finWord (L.map lWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons tok rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (lWord tok) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_oRecWord (R : List RRec) :
    evalSegRegion (.finWord (R.map oRecWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, oRecWord, encRight, ← ih]
    exact append_assoc_blank (oWord p.1 p.2) (evalSegRegion (.finWord (rest.map oRecWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List LTok) (R : List RRec) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L :=
  evalSegRegion_lWord L

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List LTok) (R : List RRec) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R := by
  rcases R with _ | ⟨⟨s, a⟩, Rt⟩
  · simp [segsR, topHeadR, topTailOnesR, restWordsR, evalSegmentedHalf, evalSegRegion, encRight, listblank_append_nil]
  · simp only [segsR, topHeadR, topTailOnesR, restWordsR, evalSegmentedHalf, evalSegRegion]
    rw [evalSegRegion_oRecWord Rt, pow_one_eq_oTail a]
    cases s <;> simp [topHeadR, oWord, encRight, ListBlank.append]

theorem encLeft_nth_zero : ∀ L : List LTok, (encLeft L).nth 0 = 0
  | [] => rfl
  | tok :: L => by cases tok <;> simp only [encLeft, lWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_L_zero (u : zB) (hu : WordRunStack.NoFactor [1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] (0 : Fin 2) u hu 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_L_ones (u : zB) (hu0 : u.nth 0 = 0)
    (hu : WordRunStack.NoFactor [1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> u) ∧
    WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> u) ∧
    WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> u) := by
  have h1 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> u) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 u hu 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, hu0]; decide)
  have h2 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> u) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_two, WordRunStack.nth_cons_succ, hu0]; decide)
  have h3 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> u) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h2 3 (by decide)
      (by rw [WordRunStack.nth_cons_three, WordRunStack.nth_cons_two, WordRunStack.nth_cons_succ, hu0]; decide)
  exact ⟨h1, h2, h3⟩

theorem noFactor_L_lWord (tok : LTok) (u : zB) (hu0 : u.nth 0 = 0)
    (hu : WordRunStack.NoFactor [1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1] (lWord tok +> u) := by
  rcases noFactor_L_ones u hu0 hu with ⟨h1, h2, h3⟩
  cases tok <;> simp only [lWord, ListBlank.append] <;>
    (repeat apply noFactor_L_zero) <;> assumption

theorem noFactor_L_encLeft :
    ∀ L : List LTok, WordRunStack.NoFactor [1, 1, 1, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [1, 1, 1, 1] 0 (by decide) (by decide)
  | tok :: L => noFactor_L_lWord tok (encLeft L) (encLeft_nth_zero L) (noFactor_L_encLeft L)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [1, 1, 1, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_L_encLeft L)

theorem noFactor_R_one (u : zB) (hu : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] u) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((1 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (1 : Fin 2) u hu 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_R_oTail (a : ℕ) (u : zB) (hu : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] u) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (oTail a +> u) := by
  induction a with
  | zero => exact hu
  | succ a ih => simpa only [oTail, ListBlank.append] using noFactor_R_one _ ih

theorem noFactor_R_oWord (s : S4) (a : ℕ) (u : zB)
    (hu : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] u) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (oWord s a +> u) := by
  have hb : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((1 : Fin 2) >> (oTail a +> u)) :=
    noFactor_R_one _ (noFactor_R_oTail a u hu)
  have hz1 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((0 : Fin 2) >> (1 : Fin 2) >> (oTail a +> u)) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] 0 _ hb 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  have hz2 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (oTail a +> u)) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] 0 _ hz1 2 (by decide)
      (by rw [WordRunStack.nth_cons_two, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  have hz3 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (oTail a +> u)) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] 0 _ hz2 3 (by decide)
      (by rw [WordRunStack.nth_cons_three, WordRunStack.nth_cons_two, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  have hz4 : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (oTail a +> u)) :=
    WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] 0 _ hz3 4 (by decide)
      (by rw [WordRunStack.nth_cons_succ, WordRunStack.nth_cons_three, WordRunStack.nth_cons_two, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  cases s with
  | z0 => simpa only [oWord, ListBlank.append] using hz1
  | z1 => simpa only [oWord, ListBlank.append] using hz2
  | z2 => simpa only [oWord, ListBlank.append] using hz3
  | z3 => simpa only [oWord, ListBlank.append] using hz4

theorem noFactor_R_encRight :
    ∀ R : List RRec, WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1] 5 (by decide) (by decide)
  | (s, a) :: R => noFactor_R_oWord s a (encRight R) (noFactor_R_encRight R)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 0, 0, 0, 0, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_R_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List LTok → List RRec → Cfg (Fin 2) (Fin 6)
  | .mDL, L, R => (applyView (.id []) (encLeft L)) <{{3}} (applyView (.tail []) (encRight R))
  | .mEL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mCRt, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.tail []) (encRight R))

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
  | mDL =>
    refine ⟨3, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mEL =>
    refine ⟨4, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mCR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCRt =>
    refine ⟨2, .id [], .tail [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)

theorem reachPlus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

@[simp]
def s₀ : SegState := (.mCR, [.l00, .l01, .l00], [])

theorem valid_s₀ : ValidSeg s₀ := ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, trivial⟩⟩⟩, trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute32; finish

@[simp]
def pushR_l10 : List RRec → List RRec
  | [] => [(.z2, 0)]
  | (.z0, a) :: Rt => (.z2, a + 1) :: Rt
  | (.z1, a) :: Rt => (.z2, 0) :: (.z0, a) :: Rt
  | (.z2, a) :: Rt => (.z2, 0) :: (.z1, a) :: Rt
  | (.z3, a) :: Rt => (.z2, 0) :: (.z2, a) :: Rt

theorem step_mDL_l10 (Lt : List LTok) (R : List RRec) :
    (evalCfg (.mDL, .l10 :: Lt, R)) [target_tm]⊢⁺
      (evalCfg (.mDL, Lt, pushR_l10 R)) := by
  rcases R with _ | ⟨⟨s, a⟩, Rt⟩
  · simp only [pushR_l10, evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · cases s <;>
      (simp only [pushR_l10, evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]; execute)

theorem ok_mDL_l10 (Lt : List LTok) (R : List RRec)
    (hV : ValidSeg (.mDL, .l10 :: Lt, R)) :
    ValidSeg (.mDL, Lt, pushR_l10 R) := by
  rcases R with _ | ⟨⟨s, a⟩, Rt⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushR_l10, aClass] at hV ⊢
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL Lt = ql at *
    cases ql; all_goals (try cases hl1); all_goals (try cases hM)
    all_goals (exact ⟨rfl, hL, ⟨rfl, trivial⟩⟩)
  · cases s
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushR_l10, aClass] at hV ⊢
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mDL (qL Lt) (deltaR .z2 (aSucc (aClass a)) (qR Rt)) &&
          rStepOk .z2 (aSucc (aClass a)) (qR Rt)) = true := by
        generalize aClass a = ac at *; generalize qR Rt = qr at *; generalize qL Lt = ql at *
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM))
      simp only [Bool.and_eq_true] at hok
      exact ⟨hok.1, hL, ⟨hok.2, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushR_l10, aClass] at hV ⊢
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      have hok : ((modeOk .mDL (qL Lt) (deltaR .z2 .a0 (deltaR .z0 (aClass a) (qR Rt))) &&
          rStepOk .z2 .a0 (deltaR .z0 (aClass a) (qR Rt))) &&
          rStepOk .z0 (aClass a) (qR Rt)) = true := by
        generalize aClass a = ac at *; generalize qR Rt = qr at *; generalize qL Lt = ql at *
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM))
      simp only [Bool.and_eq_true] at hok
      exact ⟨hok.1.1, hL, ⟨hok.1.2, ⟨hok.2, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushR_l10, aClass] at hV ⊢
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      have hok : ((modeOk .mDL (qL Lt) (deltaR .z2 .a0 (deltaR .z1 (aClass a) (qR Rt))) &&
          rStepOk .z2 .a0 (deltaR .z1 (aClass a) (qR Rt))) &&
          rStepOk .z1 (aClass a) (qR Rt)) = true := by
        generalize aClass a = ac at *; generalize qR Rt = qr at *; generalize qL Lt = ql at *
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM))
      simp only [Bool.and_eq_true] at hok
      exact ⟨hok.1.1, hL, ⟨hok.1.2, ⟨hok.2, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushR_l10, aClass] at hV ⊢
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      have hok : ((modeOk .mDL (qL Lt) (deltaR .z2 .a0 (deltaR .z2 (aClass a) (qR Rt))) &&
          rStepOk .z2 .a0 (deltaR .z2 (aClass a) (qR Rt))) &&
          rStepOk .z2 (aClass a) (qR Rt)) = true := by
        generalize aClass a = ac at *; generalize qR Rt = qr at *; generalize qL Lt = ql at *
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM))
      simp only [Bool.and_eq_true] at hok
      exact ⟨hok.1.1, hL, ⟨hok.1.2, ⟨hok.2, hR⟩⟩⟩

theorem drain_mDL_l10 (Lt : List LTok) (R : List RRec)
    (hV : ValidSeg (.mDL, .l10 :: Lt, R)) :
    ∃ cfg', ((evalCfg (.mDL, .l10 :: Lt, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Lt generalizing R with
  | nil =>
    exact ⟨evalCfg (.mDL, [], pushR_l10 R), step_mDL_l10 [] R,
      Or.inl ⟨(.mDL, [], pushR_l10 R), ok_mDL_l10 [] R hV, rfl⟩⟩
  | cons tok Lt2 ih =>
    have h1 := step_mDL_l10 (tok :: Lt2) R
    have hV' := ok_mDL_l10 (tok :: Lt2) R hV
    if htok : tok = .l10 then
      subst htok
      rcases ih (pushR_l10 R) hV' with ⟨cfg', h2, hout⟩
      exact ⟨cfg', reachPlus_trans h1 h2, hout⟩
    else
      exact ⟨evalCfg (.mDL, tok :: Lt2, pushR_l10 R), h1,
        Or.inl ⟨(.mDL, tok :: Lt2, pushR_l10 R), hV', rfl⟩⟩

theorem step_sub_mDL_0 (L : List LTok)
    (hV : ValidSeg (.mDL, L, [])) :
    let s : SegState := (.mDL, L, [])
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L10⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · exact drain_mDL_l10 L10 ([]) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR ([]) = qr_top at hM
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR ([]) = qr_top at hM
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR ([]) = qr_top at hM
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l11 :: L10, (.z0, 0) :: []), ?_, Or.inl ⟨(.mAL, .l11 :: L10, (.z0, 0) :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L10))) (deltaR .z0 .a0 (.qr0)) && lStepOk .l11 ((qL L10))) && rStepOk .z0 .a0 (.qr0)) = true := by
          generalize qL L10 = ql at *
          cases ql; all_goals (try cases hl1)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L10 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l30 :: L10, (.z0, 0) :: []), ?_, Or.inl ⟨(.mAL, .l30 :: L10, (.z0, 0) :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L10))) (deltaR .z0 .a0 (.qr0)) && lStepOk .l30 ((qL L10))) && rStepOk .z0 .a0 (.qr0)) = true := by
          generalize qL L10 = ql at *
          cases ql; all_goals (try cases hl1)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩

theorem step_sub_mDL_1 (n23 : ℕ) (L25 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l00 :: L25), ((.z0, n23) :: R24))) :
    let s : SegState := (.mDL, (.l00 :: L25), ((.z0, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L25 with _ | ⟨tok25, L26⟩
  · refine ⟨evalCfg (.mCR, [], (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, [], (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mCR (.ql0) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hRf with hcur | hRf
        · rw [hcur] at hM
          try cases hl1; all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            try cases hl1; all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              try cases hl1; all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                try cases hl1; all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  try cases hl1; all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases tok25
    · refine ⟨evalCfg (.mCR, .l00 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l00 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l00 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l01 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l01 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l01 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l01 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l02 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l02 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l02 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l02 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l10 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l10 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l10 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l10 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L26 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L26 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l20 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l20 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l20 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l21 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l21 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l21 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l21 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L26 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l30 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l30 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l30 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l30 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l31 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l31 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l31 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l31 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l40 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l40 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l40 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l40 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l50 :: L26, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mCR, .l50 :: L26, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l50 ((qL L26))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l50 ((qL L26))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L26 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mDL_2 (n23 : ℕ) (L25 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l01 :: L25), ((.z0, n23) :: R24))) :
    let s : SegState := (.mDL, (.l01 :: L25), ((.z0, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L25 with _ | ⟨tok39, L40⟩
  · refine ⟨evalCfg (.mEL, [], (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, [], (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mEL (.ql0) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hRf with hcur | hRf
        · rw [hcur] at hM
          try cases hl1; all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            try cases hl1; all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              try cases hl1; all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                try cases hl1; all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  try cases hl1; all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases tok39
    · refine ⟨evalCfg (.mEL, .l10 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l10 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l10 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l10 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l11 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l11 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l11 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l11 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l12 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l12 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l12 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l12 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l20 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l20 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l20 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l20 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l30 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l30 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l30 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l30 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l40 :: L40, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l40 :: L40, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l40 ((qL L40))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l40 ((qL L40))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l31 :: L40, (.z1, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l31 :: L40, (.z1, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l31 ((qL L40))) (deltaR .z1 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l31 ((qL L40))) && rStepOk .z1 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr21 ∧ rStepOk .z1 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr19 ∧ rStepOk .z1 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr21 ∧ rStepOk .z1 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L40 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l50 :: L40, (.z1, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l50 :: L40, (.z1, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l50 ((qL L40))) (deltaR .z1 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l50 ((qL L40))) && rStepOk .z1 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L40 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr21 ∧ rStepOk .z1 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr19 ∧ rStepOk .z1 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z1 (aSucc ac) (qr)) = .qr21 ∧ rStepOk .z1 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mDL_3 (n23 : ℕ) (L : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, L, ((.z0, n23) :: R24))) :
    let s : SegState := (.mDL, L, ((.z0, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L25⟩
  · refine ⟨evalCfg (.mAL, [], (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, [], (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hRf with hcur | hRf
        · rcases hcur with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          first | rfl | cases hM
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases hM
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases hM
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases hM
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  first | rfl | cases hM
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases tok2
    · exact step_sub_mDL_1 n23 L25 R24 hV
    · exact step_sub_mDL_2 n23 L25 R24 hV
    · refine ⟨evalCfg (.mEL, .l00 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mEL, .l00 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l00 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l00 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · exact drain_mDL_l10 L25 (((.z0, n23) :: R24)) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L25 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L25 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l00 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l00 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l00 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l00 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr23 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr18 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr17 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr16 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l01 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l01 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l01 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l01 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr18 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr17 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr11) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, n23) :: R24)) = qr_top at hM
      generalize qL L25 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l10 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l10 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l10 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l11 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l11 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l11 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l20 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l20 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l20 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l20 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr18 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr17 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr11) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l30 :: L25, (.z0, (n23 + 1)) :: R24), ?_, Or.inl ⟨(.mAL, .l30 :: L25, (.z0, (n23 + 1)) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L25))) (deltaR .z0 (aSucc (aClass n23)) ((qR R24))) && lStepOk .l30 ((qL L25))) && rStepOk .z0 (aSucc (aClass n23)) ((qR R24))) = true := by
          generalize qL L25 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr11 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr2) ∨ (deltaR .z0 ac (qr) = .qr5 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mDL_4 (n23 : ℕ) (L : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, L, ((.z1, n23) :: R24))) :
    let s : SegState := (.mDL, L, ((.z1, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L66⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R24 = qr at *
    generalize aClass n23 = ac at *
    have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
      cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
    rcases hRf with hcur | hRf
    · rw [hcur] at hM
      cases hM
    · rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases hM
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases hM
        · rw [hRf] at hM
          cases hM
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · exact drain_mDL_l10 L66 (((.z1, n23) :: R24)) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z1, n23) :: R24)) = qr_top at hM
      generalize qL L66 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z1, n23) :: R24)) = qr_top at hM
      generalize qL L66 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z1, n23) :: R24)) = qr_top at hM
      generalize qL L66 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l10 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l10 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L66))) (deltaR .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L66))) && (rStepOk .z0 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24))))) = true := by
          generalize qL L66 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr4 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l11 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l11 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L66))) (deltaR .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L66))) && (rStepOk .z0 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24))))) = true := by
          generalize qL L66 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr4 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L66 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z1 ac (qr) = .qr20) ∨ ((deltaR .z1 ac (qr) = .qr4) ∨ ((deltaR .z1 ac (qr) = .qr21) ∨ (deltaR .z1 ac (qr) = .qr19)))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rw [hRf] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l30 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l30 :: L66, (.z0, 0) :: (.z0, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L66))) (deltaR .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L66))) && (rStepOk .z0 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n23) ((qR R24))))) = true := by
          generalize qL L66 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr4 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_5 (n23 : ℕ) (L81 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l00 :: L81), ((.z2, n23) :: R24))) :
    let s : SegState := (.mDL, (.l00 :: L81), ((.z2, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L81 with _ | ⟨tok81, L82⟩
  · refine ⟨evalCfg (.mCR, [], (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, [], (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mCR (.ql0) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
        rcases hRf with ⟨hqi, hqo, hbr⟩
        rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
        try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok81
    · refine ⟨evalCfg (.mCR, .l00 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l00 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l01 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l01 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l01 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l01 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l02 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l02 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l02 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l02 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l10 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l10 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l10 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L82 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L82 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l20 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l20 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l20 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L82 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L82 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l30 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l30 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l30 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l31 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l31 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l31 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l31 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L82 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, .l50 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l50 :: L82, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l50 ((qL L82))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l50 ((qL L82))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L82 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_6 (n23 : ℕ) (L81 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l01 :: L81), ((.z2, n23) :: R24))) :
    let s : SegState := (.mDL, (.l01 :: L81), ((.z2, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L81 with _ | ⟨tok95, L96⟩
  · refine ⟨evalCfg (.mEL, [], (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, [], (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mEL (.ql0) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
        rcases hRf with ⟨hqi, hqo, hbr⟩
        rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
        try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok95
    · refine ⟨evalCfg (.mEL, .l10 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l10 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l10 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mEL, .l11 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l11 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l11 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mEL, .l12 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l12 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l12 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l12 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L96 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l30 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l30 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l30 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l40 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l40 :: L96, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l40 ((qL L96))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l40 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l31 :: L96, (.z1, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l31 :: L96, (.z1, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l31 ((qL L96))) (deltaR .z1 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l31 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z1 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z1 .a0 (deltaR .z1 ac (qr))) = .qr20 ∧ (rStepOk .z1 ac (qr) && rStepOk .z1 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L96 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l50 :: L96, (.z1, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l50 :: L96, (.z1, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l50 ((qL L96))) (deltaR .z1 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l50 ((qL L96))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z1 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L96 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z1 .a0 (deltaR .z1 ac (qr))) = .qr20 ∧ (rStepOk .z1 ac (qr) && rStepOk .z1 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_7 (n23 : ℕ) (L : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, L, ((.z2, n23) :: R24))) :
    let s : SegState := (.mDL, L, ((.z2, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L81⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R24 = qr at *
    generalize aClass n23 = ac at *
    have hRf : (deltaR .z2 ac (qr) = .qr10) := by
      cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (first | exact rfl | cases hM)
    rw [hRf] at hM
    cases hM
  · cases tok2
    · exact step_sub_mDL_5 n23 L81 R24 hV
    · exact step_sub_mDL_6 n23 L81 R24 hV
    · refine ⟨evalCfg (.mEL, .l00 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l00 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l00 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · exact drain_mDL_l10 L81 (((.z2, n23) :: R24)) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L81 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L81 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l00 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l00 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l00 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L81 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z2, n23) :: R24)) = qr_top at hM
      generalize qL L81 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l10 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l10 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l11 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l11 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L81 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : (deltaR .z2 ac (qr) = .qr10) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l30 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l30 :: L81, (.z0, 0) :: (.z1, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L81))) (deltaR .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L81))) && (rStepOk .z1 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z1 (aClass n23) ((qR R24))))) = true := by
          generalize qL L81 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : (deltaR .z2 ac (qr) = .qr10 ∧ (deltaR .z0 .a0 (deltaR .z1 ac (qr))) = .qr15 ∧ (rStepOk .z1 ac (qr) && rStepOk .z0 .a0 (deltaR .z1 ac (qr))) = true) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_8 (n23 : ℕ) (L122 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l00 :: L122), ((.z3, n23) :: R24))) :
    let s : SegState := (.mDL, (.l00 :: L122), ((.z3, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L122 with _ | ⟨tok122, L123⟩
  · refine ⟨evalCfg (.mCR, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mCR (.ql0) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hRf with hcur | hRf
        · rcases hcur with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          try cases hl1; all_goals (first | rfl | cases hM)
        · rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok122
    · refine ⟨evalCfg (.mCR, .l00 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l00 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l01 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l01 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l01 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l01 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l02 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l02 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l02 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l02 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l10 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l10 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l10 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L123 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L123 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l20 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l20 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l20 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L123 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L123 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l30 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l30 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l30 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mCR, .l31 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l31 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l31 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l31 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L123 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, .l50 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mCR, .l50 :: L123, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l50 ((qL L123))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l50 ((qL L123))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L123 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_9 (n23 : ℕ) (L122 : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, (.l01 :: L122), ((.z3, n23) :: R24))) :
    let s : SegState := (.mDL, (.l01 :: L122), ((.z3, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L122 with _ | ⟨tok136, L137⟩
  · refine ⟨evalCfg (.mEL, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mEL (.ql0) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hRf with hcur | hRf
        · rcases hcur with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          try cases hl1; all_goals (first | rfl | cases hM)
        · rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          try cases hl1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok136
    · refine ⟨evalCfg (.mEL, .l10 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l10 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l10 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mEL, .l11 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l11 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l11 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mEL, .l12 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l12 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l12 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l12 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qL L137 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l30 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l30 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l30 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l40 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l40 :: L137, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l40 ((qL L137))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l40 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l31 :: L137, (.z1, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l31 :: L137, (.z1, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l31 ((qL L137))) (deltaR .z1 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l31 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z1 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z1 .a0 (deltaR .z2 ac (qr))) = .qr20 ∧ (rStepOk .z2 ac (qr) && rStepOk .z1 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z1 .a0 (deltaR .z2 ac (qr))) = .qr20 ∧ (rStepOk .z2 ac (qr) && rStepOk .z1 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L137 = ql at *
      cases ql; all_goals (try cases hl2); all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l50 :: L137, (.z1, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l50 :: L137, (.z1, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l50 ((qL L137))) (deltaR .z1 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l50 ((qL L137))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z1 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L137 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z1 .a0 (deltaR .z2 ac (qr))) = .qr20 ∧ (rStepOk .z2 ac (qr) && rStepOk .z1 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z1 .a0 (deltaR .z2 ac (qr))) = .qr20 ∧ (rStepOk .z2 ac (qr) && rStepOk .z1 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sub_mDL_10 (n23 : ℕ) (L : List LTok) (R24 : List RRec)
    (hV : ValidSeg (.mDL, L, ((.z3, n23) :: R24))) :
    let s : SegState := (.mDL, L, ((.z3, n23) :: R24))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L122⟩
  · refine ⟨evalCfg (.mAL, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, [], (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
        generalize qR R24 = qr at *
        generalize aClass n23 = ac at *
        have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
          cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases hM
        · rcases hRf with ⟨hqi, hqo, hbr⟩
          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
          first | rfl | cases hM
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases tok2
    · exact step_sub_mDL_8 n23 L122 R24 hV
    · exact step_sub_mDL_9 n23 L122 R24 hV
    · refine ⟨evalCfg (.mEL, .l00 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mEL, .l00 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l00 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · exact drain_mDL_l10 L122 (((.z3, n23) :: R24)) hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L122 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L122 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l00 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l00 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l00 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l00 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L122 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z3, n23) :: R24)) = qr_top at hM
      generalize qL L122 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, .l10 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l10 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l10 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, .l11 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l11 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l11 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L122 = ql at *
      generalize qR R24 = qr at *
      generalize aClass n23 = ac at *
      have hRf : ((deltaR .z3 ac (qr) = .qr9) ∨ (deltaR .z3 ac (qr) = .qr8)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, .l30 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, Or.inl ⟨(.mAL, .l30 :: L122, (.z0, 0) :: (.z2, n23) :: R24), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L122))) (deltaR .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24)))) && lStepOk .l30 ((qL L122))) && (rStepOk .z2 (aClass n23) ((qR R24)) && rStepOk .z0 .a0 (deltaR .z2 (aClass n23) ((qR R24))))) = true := by
          generalize qL L122 = ql at *
          generalize qR R24 = qr at *
          generalize aClass n23 = ac at *
          have hRf : ((deltaR .z3 ac (qr) = .qr9 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr15 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true) ∨ (deltaR .z3 ac (qr) = .qr8 ∧ (deltaR .z0 .a0 (deltaR .z2 ac (qr))) = .qr14 ∧ (rStepOk .z2 ac (qr) && rStepOk .z0 .a0 (deltaR .z2 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩

theorem step_sound_mDL (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mDL, L, R)) :
    let s : SegState := (.mDL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n23⟩, R24⟩
  · exact step_sub_mDL_0 L hV
  · cases s1
    · exact step_sub_mDL_3 n23 L R24 hV
    · exact step_sub_mDL_4 n23 L R24 hV
    · exact step_sub_mDL_7 n23 L R24 hV
    · exact step_sub_mDL_10 n23 L R24 hV

theorem step_sub_mEL_0 (R : List RRec)
    (hV : ValidSeg (.mEL, [], R)) :
    let s : SegState := (.mEL, [], R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n161⟩, R162⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · refine ⟨evalCfg (.mAL, [], (.z1, n161) :: R162), ?_, Or.inl ⟨(.mAL, [], (.z1, n161) :: R162), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mAL (.ql0) (deltaR .z1 (aClass n161) ((qR R162))) && rStepOk .z1 (aClass n161) ((qR R162))) = true := by
          generalize qR R162 = qr at *
          generalize aClass n161 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            first | rfl | cases hM
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              first | rfl | cases hM
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases hM
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  first | rfl | cases hM
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R162 = qr at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R162 = qr at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R162 = qr at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_1 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l00 :: L169), R)) :
    let s : SegState := (.mEL, (.l00 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n170⟩, R171⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mDL, L169, (.z3, n170) :: R171), ?_, Or.inl ⟨(.mDL, L169, (.z3, n170) :: R171), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mDL ((qL L169)) (deltaR .z3 (aClass n170) ((qR R171))) && rStepOk .z3 (aClass n170) ((qR R171))) = true := by
          generalize qL L169 = ql at *
          generalize qR R171 = qr at *
          generalize aClass n170 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z3 ac (qr)) = .qr9 ∧ rStepOk .z3 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z3 ac (qr)) = .qr9 ∧ rStepOk .z3 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z3 ac (qr)) = .qr8 ∧ rStepOk .z3 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z3 ac (qr)) = .qr8 ∧ rStepOk .z3 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, hL, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R171 = qr at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R171 = qr at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R171 = qr at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_2 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l01 :: L169), R)) :
    let s : SegState := (.mEL, (.l01 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n179⟩, R180⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨((1 : Fin 2) >> encLeft L169) <{{3}} (encRight ((.z2, n179) :: R180)), ?_, Or.inr (by simp only [Turing.ListBlank.head_cons]; rfl)⟩
      simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R180 = qr at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R180 = qr at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R180 = qr at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_3 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l10 :: L169), R)) :
    let s : SegState := (.mEL, (.l10 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n189⟩, R190⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l00 :: L169, (.z1, n189) :: R190), ?_, Or.inl ⟨(.mAL, .l00 :: L169, (.z1, n189) :: R190), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l00 ((qL L169))) (deltaR .z1 (aClass n189) ((qR R190))) && lStepOk .l00 ((qL L169))) && rStepOk .z1 (aClass n189) ((qR R190))) = true := by
          generalize qL L169 = ql at *
          generalize qR R190 = qr at *
          generalize aClass n189 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R190 = qr at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R190 = qr at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R190 = qr at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_4 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l11 :: L169), R)) :
    let s : SegState := (.mEL, (.l11 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n198⟩, R199⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l01 :: L169, (.z1, n198) :: R199), ?_, Or.inl ⟨(.mAL, .l01 :: L169, (.z1, n198) :: R199), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l01 ((qL L169))) (deltaR .z1 (aClass n198) ((qR R199))) && lStepOk .l01 ((qL L169))) && rStepOk .z1 (aClass n198) ((qR R199))) = true := by
          generalize qL L169 = ql at *
          generalize qR R199 = qr at *
          generalize aClass n198 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R199 = qr at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R199 = qr at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R199 = qr at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_5 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l12 :: L169), R)) :
    let s : SegState := (.mEL, (.l12 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n207⟩, R208⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l02 :: L169, (.z1, n207) :: R208), ?_, Or.inl ⟨(.mAL, .l02 :: L169, (.z1, n207) :: R208), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l02 ((qL L169))) (deltaR .z1 (aClass n207) ((qR R208))) && lStepOk .l02 ((qL L169))) && rStepOk .z1 (aClass n207) ((qR R208))) = true := by
          generalize qL L169 = ql at *
          generalize qR R208 = qr at *
          generalize aClass n207 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R208 = qr at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R208 = qr at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R208 = qr at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_6 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l20 :: L169), R)) :
    let s : SegState := (.mEL, (.l20 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n216⟩, R217⟩
  · refine ⟨evalCfg (.mAL, .l10 :: L169, []), ?_, Or.inl ⟨(.mAL, .l10 :: L169, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mAL (deltaL .l10 ((qL L169))) (.qr0) && lStepOk .l10 ((qL L169))) = true := by
        generalize qL L169 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mAL, .l10 :: L169, (.z1, n216) :: R217), ?_, Or.inl ⟨(.mAL, .l10 :: L169, (.z1, n216) :: R217), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l10 ((qL L169))) (deltaR .z1 (aClass n216) ((qR R217))) && lStepOk .l10 ((qL L169))) && rStepOk .z1 (aClass n216) ((qR R217))) = true := by
          generalize qL L169 = ql at *
          generalize qR R217 = qr at *
          generalize aClass n216 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R217 = qr at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R217 = qr at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R217 = qr at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_7 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l21 :: L169), R)) :
    let s : SegState := (.mEL, (.l21 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n225⟩, R226⟩
  · refine ⟨evalCfg (.mAL, .l11 :: L169, []), ?_, Or.inl ⟨(.mAL, .l11 :: L169, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mAL (deltaL .l11 ((qL L169))) (.qr0) && lStepOk .l11 ((qL L169))) = true := by
        generalize qL L169 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mAL, .l11 :: L169, (.z1, n225) :: R226), ?_, Or.inl ⟨(.mAL, .l11 :: L169, (.z1, n225) :: R226), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l11 ((qL L169))) (deltaR .z1 (aClass n225) ((qR R226))) && lStepOk .l11 ((qL L169))) && rStepOk .z1 (aClass n225) ((qR R226))) = true := by
          generalize qL L169 = ql at *
          generalize qR R226 = qr at *
          generalize aClass n225 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R226 = qr at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R226 = qr at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R226 = qr at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_8 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l22 :: L169), R)) :
    let s : SegState := (.mEL, (.l22 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n234⟩, R235⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l12 :: L169, (.z1, n234) :: R235), ?_, Or.inl ⟨(.mAL, .l12 :: L169, (.z1, n234) :: R235), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l12 ((qL L169))) (deltaR .z1 (aClass n234) ((qR R235))) && lStepOk .l12 ((qL L169))) && rStepOk .z1 (aClass n234) ((qR R235))) = true := by
          generalize qL L169 = ql at *
          generalize qR R235 = qr at *
          generalize aClass n234 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R235 = qr at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R235 = qr at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R235 = qr at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_9 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l30 :: L169), R)) :
    let s : SegState := (.mEL, (.l30 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n243⟩, R244⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L169 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mAL, .l20 :: L169, (.z1, n243) :: R244), ?_, Or.inl ⟨(.mAL, .l20 :: L169, (.z1, n243) :: R244), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l20 ((qL L169))) (deltaR .z1 (aClass n243) ((qR R244))) && lStepOk .l20 ((qL L169))) && rStepOk .z1 (aClass n243) ((qR R244))) = true := by
          generalize qL L169 = ql at *
          generalize qR R244 = qr at *
          generalize aClass n243 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R244 = qr at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R244 = qr at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R244 = qr at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mEL_10 (L169 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, (.l40 :: L169), R)) :
    let s : SegState := (.mEL, (.l40 :: L169), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n253⟩, R254⟩
  · refine ⟨evalCfg (.mAL, .l30 :: L169, []), ?_, Or.inl ⟨(.mAL, .l30 :: L169, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mAL (deltaL .l30 ((qL L169))) (.qr0) && lStepOk .l30 ((qL L169))) = true := by
        generalize qL L169 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mAL, .l30 :: L169, (.z1, n253) :: R254), ?_, Or.inl ⟨(.mAL, .l30 :: L169, (.z1, n253) :: R254), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l30 ((qL L169))) (deltaR .z1 (aClass n253) ((qR R254))) && lStepOk .l30 ((qL L169))) && rStepOk .z1 (aClass n253) ((qR R254))) = true := by
          generalize qL L169 = ql at *
          generalize qR R254 = qr at *
          generalize aClass n253 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R254 = qr at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R254 = qr at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R254 = qr at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sound_mEL (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mEL, L, R)) :
    let s : SegState := (.mEL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L169⟩
  · exact step_sub_mEL_0 R hV
  · cases tok2
    · exact step_sub_mEL_1 L169 R hV
    · exact step_sub_mEL_2 L169 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L169 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · exact step_sub_mEL_3 L169 R hV
    · exact step_sub_mEL_4 L169 R hV
    · exact step_sub_mEL_5 L169 R hV
    · exact step_sub_mEL_6 L169 R hV
    · exact step_sub_mEL_7 L169 R hV
    · exact step_sub_mEL_8 L169 R hV
    · exact step_sub_mEL_9 L169 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L169 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · exact step_sub_mEL_10 L169 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L169 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mAL_0 (R : List RRec)
    (hV : ValidSeg (.mAL, [], R)) :
    let s : SegState := (.mAL, [], R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n262⟩, R263⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: [], (.z0, n262) :: R263), ?_, Or.inl ⟨(.mCRt, .l00 :: [], (.z0, n262) :: R263), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (.ql0)) (deltaR .z0 (aClass n262) ((qR R263))) && lStepOk .l00 (.ql0)) && rStepOk .z0 (aClass n262) ((qR R263))) = true := by
          generalize qR R263 = qr at *
          generalize aClass n262 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23 ∧ (deltaR .z0 ac (qr)) = .qr23 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases hM
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases hM
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases hM
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases hM
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases hM
                    · rcases hRf with hcur | hRf
                      · rcases hcur with ⟨hqi, hqo, hbr⟩
                        rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                        first | rfl | cases hM
                      · rcases hRf with hcur | hRf
                        · rw [hcur] at hM
                          cases hM
                        · rcases hRf with hcur | hRf
                          · rw [hcur] at hM
                            cases hM
                          · rcases hRf with hcur | hRf
                            · rcases hcur with ⟨hqi, hqo, hbr⟩
                              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                              first | rfl | cases hM
                            · rcases hRf with hcur | hRf
                              · rw [hcur] at hM
                                cases hM
                              · rcases hRf with ⟨hqi, hqo, hbr⟩
                                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                                first | rfl | cases hM
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: [], (.z0, n262) :: R263), ?_, Or.inl ⟨(.mCR, .l00 :: [], (.z0, n262) :: R263), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (.ql0)) (deltaR .z0 (aClass n262) ((qR R263))) && lStepOk .l00 (.ql0)) && rStepOk .z0 (aClass n262) ((qR R263))) = true := by
          generalize qR R263 = qr at *
          generalize aClass n262 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            first | rfl | cases hM
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              first | rfl | cases hM
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases hM
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  first | rfl | cases hM
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R263 = qr at *
      generalize aClass n262 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R263 = qr at *
      generalize aClass n262 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_1 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l00 :: L270), R)) :
    let s : SegState := (.mAL, (.l00 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n271⟩, R272⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l01 :: L270, (.z0, n271) :: R272), ?_, Or.inl ⟨(.mCRt, .l01 :: L270, (.z0, n271) :: R272), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l01 ((qL L270))) (deltaR .z0 (aClass n271) ((qR R272))) && lStepOk .l01 ((qL L270))) && rStepOk .z0 (aClass n271) ((qR R272))) = true := by
          generalize qL L270 = ql at *
          generalize qR R272 = qr at *
          generalize aClass n271 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23 ∧ (deltaR .z0 ac (qr)) = .qr23 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr18 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr17 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
                      · rcases hcur with ⟨hqi, hqo, hbr⟩
                        rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                        cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                      · rcases hRf with hcur | hRf
                        · rcases hcur with ⟨hqi, hqo, hbr⟩
                          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                        · rcases hRf with hcur | hRf
                          · rcases hcur with ⟨hqi, hqo, hbr⟩
                            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                          · rcases hRf with hcur | hRf
                            · rcases hcur with ⟨hqi, hqo, hbr⟩
                              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                            · rcases hRf with hcur | hRf
                              · rcases hcur with ⟨hqi, hqo, hbr⟩
                                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                              · rcases hRf with ⟨hqi, hqo, hbr⟩
                                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l01 :: L270, (.z0, n271) :: R272), ?_, Or.inl ⟨(.mCR, .l01 :: L270, (.z0, n271) :: R272), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l01 ((qL L270))) (deltaR .z0 (aClass n271) ((qR R272))) && lStepOk .l01 ((qL L270))) && rStepOk .z0 (aClass n271) ((qR R272))) = true := by
          generalize qL L270 = ql at *
          generalize qR R272 = qr at *
          generalize aClass n271 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R272 = qr at *
      generalize aClass n271 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R272 = qr at *
      generalize aClass n271 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_2 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l01 :: L270), R)) :
    let s : SegState := (.mAL, (.l01 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n280⟩, R281⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l02 :: L270, (.z0, n280) :: R281), ?_, Or.inl ⟨(.mCRt, .l02 :: L270, (.z0, n280) :: R281), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l02 ((qL L270))) (deltaR .z0 (aClass n280) ((qR R281))) && lStepOk .l02 ((qL L270))) && rStepOk .z0 (aClass n280) ((qR R281))) = true := by
          generalize qL L270 = ql at *
          generalize qR R281 = qr at *
          generalize aClass n280 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr18 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr17 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rcases hcur with ⟨hqi, hqo, hbr⟩
                          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                        · rcases hRf with hcur | hRf
                          · rcases hcur with ⟨hqi, hqo, hbr⟩
                            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                          · rcases hRf with hcur | hRf
                            · rw [hcur] at hM
                              cases ql; all_goals (try cases hl1); all_goals (cases hM)
                            · rcases hRf with hcur | hRf
                              · rw [hcur] at hM
                                cases ql; all_goals (try cases hl1); all_goals (cases hM)
                              · rcases hRf with ⟨hqi, hqo, hbr⟩
                                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l02 :: L270, (.z0, n280) :: R281), ?_, Or.inl ⟨(.mCR, .l02 :: L270, (.z0, n280) :: R281), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l02 ((qL L270))) (deltaR .z0 (aClass n280) ((qR R281))) && lStepOk .l02 ((qL L270))) && rStepOk .z0 (aClass n280) ((qR R281))) = true := by
          generalize qL L270 = ql at *
          generalize qR R281 = qr at *
          generalize aClass n280 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R281 = qr at *
      generalize aClass n280 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R281 = qr at *
      generalize aClass n280 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_3 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l02 :: L270), R)) :
    let s : SegState := (.mAL, (.l02 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n289⟩, R290⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L270 = ql at *
      generalize qR R290 = qr at *
      generalize aClass n289 = ac at *
      have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13)))))))))))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rw [hcur] at hM
                          cases ql; all_goals (try cases hl1); all_goals (cases hM)
                        · rcases hRf with hcur | hRf
                          · rw [hcur] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
                          · rw [hRf] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mEL, .l01 :: L270, (.z0, ((n289 + 1) + 1)) :: R290), ?_, Or.inl ⟨(.mEL, .l01 :: L270, (.z0, ((n289 + 1) + 1)) :: R290), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mEL (deltaL .l01 ((qL L270))) (deltaR .z0 (aSucc (aSucc (aClass n289))) ((qR R290))) && lStepOk .l01 ((qL L270))) && rStepOk .z0 (aSucc (aSucc (aClass n289))) ((qR R290))) = true := by
          generalize qL L270 = ql at *
          generalize qR R290 = qr at *
          generalize aClass n289 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 (aSucc (aSucc ac)) (qr)) = .qr12 ∧ rStepOk .z0 (aSucc (aSucc ac)) (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 (aSucc (aSucc ac)) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc (aSucc ac)) (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 (aSucc (aSucc ac)) (qr)) = .qr13 ∧ rStepOk .z0 (aSucc (aSucc ac)) (qr) = true))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R290 = qr at *
      generalize aClass n289 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R290 = qr at *
      generalize aClass n289 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_4 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l10 :: L270), R)) :
    let s : SegState := (.mAL, (.l10 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n298⟩, R299⟩
  · refine ⟨evalCfg (.mCR, .l00 :: .l00 :: L270, []), ?_, Or.inl ⟨(.mCR, .l00 :: .l00 :: L270, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mCR (deltaL .l00 (deltaL .l00 ((qL L270)))) (.qr0) && (lStepOk .l00 ((qL L270)) && lStepOk .l00 (deltaL .l00 ((qL L270))))) = true := by
        generalize qL L270 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l00 :: L270, (.z0, n298) :: R299), ?_, Or.inl ⟨(.mCRt, .l00 :: .l00 :: L270, (.z0, n298) :: R299), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l00 ((qL L270)))) (deltaR .z0 (aClass n298) ((qR R299))) && (lStepOk .l00 ((qL L270)) && lStepOk .l00 (deltaL .l00 ((qL L270))))) && rStepOk .z0 (aClass n298) ((qR R299))) = true := by
          generalize qL L270 = ql at *
          generalize qR R299 = qr at *
          generalize aClass n298 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr6 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr7 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr22 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with hcur | hRf
                    · rcases hcur with ⟨hqi, hqo, hbr⟩
                      rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                      cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rw [hcur] at hM
                          cases ql; all_goals (try cases hl1); all_goals (cases hM)
                        · rcases hRf with hcur | hRf
                          · rw [hcur] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
                          · rcases hRf with hcur | hRf
                            · rcases hcur with ⟨hqi, hqo, hbr⟩
                              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                            · rcases hRf with hcur | hRf
                              · rw [hcur] at hM
                                cases ql; all_goals (try cases hl1); all_goals (cases hM)
                              · rcases hRf with ⟨hqi, hqo, hbr⟩
                                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l00 :: L270, (.z0, n298) :: R299), ?_, Or.inl ⟨(.mCR, .l00 :: .l00 :: L270, (.z0, n298) :: R299), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l00 ((qL L270)))) (deltaR .z0 (aClass n298) ((qR R299))) && (lStepOk .l00 ((qL L270)) && lStepOk .l00 (deltaL .l00 ((qL L270))))) && rStepOk .z0 (aClass n298) ((qR R299))) = true := by
          generalize qL L270 = ql at *
          generalize qR R299 = qr at *
          generalize aClass n298 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R299 = qr at *
      generalize aClass n298 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R299 = qr at *
      generalize aClass n298 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_5 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l11 :: L270), R)) :
    let s : SegState := (.mAL, (.l11 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n307⟩, R308⟩
  · refine ⟨evalCfg (.mCR, .l00 :: .l01 :: L270, []), ?_, Or.inl ⟨(.mCR, .l00 :: .l01 :: L270, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mCR (deltaL .l00 (deltaL .l01 ((qL L270)))) (.qr0) && (lStepOk .l01 ((qL L270)) && lStepOk .l00 (deltaL .l01 ((qL L270))))) = true := by
        generalize qL L270 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l01 :: L270, (.z0, n307) :: R308), ?_, Or.inl ⟨(.mCRt, .l00 :: .l01 :: L270, (.z0, n307) :: R308), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l01 ((qL L270)))) (deltaR .z0 (aClass n307) ((qR R308))) && (lStepOk .l01 ((qL L270)) && lStepOk .l00 (deltaL .l01 ((qL L270))))) && rStepOk .z0 (aClass n307) ((qR R308))) = true := by
          generalize qL L270 = ql at *
          generalize qR R308 = qr at *
          generalize aClass n307 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 ac (qr)) = .qr3 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr6 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr7 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr22 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with hcur | hRf
                    · rcases hcur with ⟨hqi, hqo, hbr⟩
                      rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                      cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rw [hcur] at hM
                          cases ql; all_goals (try cases hl1); all_goals (cases hM)
                        · rcases hRf with hcur | hRf
                          · rw [hcur] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
                          · rcases hRf with hcur | hRf
                            · rcases hcur with ⟨hqi, hqo, hbr⟩
                              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                            · rcases hRf with hcur | hRf
                              · rw [hcur] at hM
                                cases ql; all_goals (try cases hl1); all_goals (cases hM)
                              · rcases hRf with ⟨hqi, hqo, hbr⟩
                                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l01 :: L270, (.z0, n307) :: R308), ?_, Or.inl ⟨(.mCR, .l00 :: .l01 :: L270, (.z0, n307) :: R308), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l01 ((qL L270)))) (deltaR .z0 (aClass n307) ((qR R308))) && (lStepOk .l01 ((qL L270)) && lStepOk .l00 (deltaL .l01 ((qL L270))))) && rStepOk .z0 (aClass n307) ((qR R308))) = true := by
          generalize qL L270 = ql at *
          generalize qR R308 = qr at *
          generalize aClass n307 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R308 = qr at *
      generalize aClass n307 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R308 = qr at *
      generalize aClass n307 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_6 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l12 :: L270), R)) :
    let s : SegState := (.mAL, (.l12 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n316⟩, R317⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l02 :: L270, (.z0, n316) :: R317), ?_, Or.inl ⟨(.mCRt, .l00 :: .l02 :: L270, (.z0, n316) :: R317), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l02 ((qL L270)))) (deltaR .z0 (aClass n316) ((qR R317))) && (lStepOk .l02 ((qL L270)) && lStepOk .l00 (deltaL .l02 ((qL L270))))) && rStepOk .z0 (aClass n316) ((qR R317))) = true := by
          generalize qL L270 = ql at *
          generalize qR R317 = qr at *
          generalize aClass n316 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr6 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr7 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr22 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with hcur | hRf
                    · rcases hcur with ⟨hqi, hqo, hbr⟩
                      rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                      cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rw [hcur] at hM
                          cases ql; all_goals (try cases hl1); all_goals (cases hM)
                        · rcases hRf with hcur | hRf
                          · rw [hcur] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
                          · rcases hRf with hcur | hRf
                            · rw [hcur] at hM
                              cases ql; all_goals (try cases hl1); all_goals (cases hM)
                            · rcases hRf with hcur | hRf
                              · rw [hcur] at hM
                                cases ql; all_goals (try cases hl1); all_goals (cases hM)
                              · rw [hRf] at hM
                                cases ql; all_goals (try cases hl1); all_goals (cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l02 :: L270, (.z0, n316) :: R317), ?_, Or.inl ⟨(.mCR, .l00 :: .l02 :: L270, (.z0, n316) :: R317), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l02 ((qL L270)))) (deltaR .z0 (aClass n316) ((qR R317))) && (lStepOk .l02 ((qL L270)) && lStepOk .l00 (deltaL .l02 ((qL L270))))) && rStepOk .z0 (aClass n316) ((qR R317))) = true := by
          generalize qL L270 = ql at *
          generalize qR R317 = qr at *
          generalize aClass n316 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R317 = qr at *
      generalize aClass n316 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R317 = qr at *
      generalize aClass n316 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_7 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l20 :: L270), R)) :
    let s : SegState := (.mAL, (.l20 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n325⟩, R326⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l10 :: L270, (.z0, n325) :: R326), ?_, Or.inl ⟨(.mCRt, .l00 :: .l10 :: L270, (.z0, n325) :: R326), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l10 ((qL L270)))) (deltaR .z0 (aClass n325) ((qR R326))) && (lStepOk .l10 ((qL L270)) && lStepOk .l00 (deltaL .l10 ((qL L270))))) && rStepOk .z0 (aClass n325) ((qR R326))) = true := by
          generalize qL L270 = ql at *
          generalize qR R326 = qr at *
          generalize aClass n325 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr18 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr17 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rcases hcur with ⟨hqi, hqo, hbr⟩
                          rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                          cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                        · rcases hRf with hcur | hRf
                          · rcases hcur with ⟨hqi, hqo, hbr⟩
                            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                          · rcases hRf with hcur | hRf
                            · rw [hcur] at hM
                              cases ql; all_goals (try cases hl1); all_goals (cases hM)
                            · rcases hRf with hcur | hRf
                              · rw [hcur] at hM
                                cases ql; all_goals (try cases hl1); all_goals (cases hM)
                              · rcases hRf with ⟨hqi, hqo, hbr⟩
                                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l10 :: L270, (.z0, n325) :: R326), ?_, Or.inl ⟨(.mCR, .l00 :: .l10 :: L270, (.z0, n325) :: R326), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l10 ((qL L270)))) (deltaR .z0 (aClass n325) ((qR R326))) && (lStepOk .l10 ((qL L270)) && lStepOk .l00 (deltaL .l10 ((qL L270))))) && rStepOk .z0 (aClass n325) ((qR R326))) = true := by
          generalize qL L270 = ql at *
          generalize qR R326 = qr at *
          generalize aClass n325 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R326 = qr at *
      generalize aClass n325 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R326 = qr at *
      generalize aClass n325 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_8 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l30 :: L270), R)) :
    let s : SegState := (.mAL, (.l30 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n336⟩, R337⟩
  · refine ⟨evalCfg (.mCR, .l00 :: .l20 :: L270, []), ?_, Or.inl ⟨(.mCR, .l00 :: .l20 :: L270, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mCR (deltaL .l00 (deltaL .l20 ((qL L270)))) (.qr0) && (lStepOk .l20 ((qL L270)) && lStepOk .l00 (deltaL .l20 ((qL L270))))) = true := by
        generalize qL L270 = ql at *
        cases ql; all_goals (try cases hl1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases s1
    · refine ⟨evalCfg (.mCRt, .l00 :: .l20 :: L270, (.z0, n336) :: R337), ?_, Or.inl ⟨(.mCRt, .l00 :: .l20 :: L270, (.z0, n336) :: R337), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l20 ((qL L270)))) (deltaR .z0 (aClass n336) ((qR R337))) && (lStepOk .l20 ((qL L270)) && lStepOk .l00 (deltaL .l20 ((qL L270))))) && rStepOk .z0 (aClass n336) ((qR R337))) = true := by
          generalize qL L270 = ql at *
          generalize qR R337 = qr at *
          generalize aClass n336 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr3 ∧ (deltaR .z0 ac (qr)) = .qr3 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr6 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr7 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr22 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))))))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with hcur | hRf
                    · rcases hcur with ⟨hqi, hqo, hbr⟩
                      rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                      cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rw [hcur] at hM
                          cases ql; all_goals (try cases hl1); all_goals (cases hM)
                        · rcases hRf with hcur | hRf
                          · rw [hcur] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
                          · rcases hRf with hcur | hRf
                            · rcases hcur with ⟨hqi, hqo, hbr⟩
                              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                            · rcases hRf with hcur | hRf
                              · rw [hcur] at hM
                                cases ql; all_goals (try cases hl1); all_goals (cases hM)
                              · rcases hRf with ⟨hqi, hqo, hbr⟩
                                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l20 :: L270, (.z0, n336) :: R337), ?_, Or.inl ⟨(.mCR, .l00 :: .l20 :: L270, (.z0, n336) :: R337), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l20 ((qL L270)))) (deltaR .z0 (aClass n336) ((qR R337))) && (lStepOk .l20 ((qL L270)) && lStepOk .l00 (deltaL .l20 ((qL L270))))) && rStepOk .z0 (aClass n336) ((qR R337))) = true := by
          generalize qL L270 = ql at *
          generalize qR R337 = qr at *
          generalize aClass n336 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R337 = qr at *
      generalize aClass n336 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R337 = qr at *
      generalize aClass n336 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_9 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l31 :: L270), R)) :
    let s : SegState := (.mAL, (.l31 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n345⟩, R346⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L270 = ql at *
      generalize qR R346 = qr at *
      generalize aClass n345 = ac at *
      have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13)))))))))))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rw [hcur] at hM
                          cases ql; all_goals (try cases hl1); all_goals (cases hM)
                        · rcases hRf with hcur | hRf
                          · rw [hcur] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
                          · rw [hRf] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, .l00 :: .l21 :: L270, (.z0, n345) :: R346), ?_, Or.inl ⟨(.mCR, .l00 :: .l21 :: L270, (.z0, n345) :: R346), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l21 ((qL L270)))) (deltaR .z0 (aClass n345) ((qR R346))) && (lStepOk .l21 ((qL L270)) && lStepOk .l00 (deltaL .l21 ((qL L270))))) && rStepOk .z0 (aClass n345) ((qR R346))) = true := by
          generalize qL L270 = ql at *
          generalize qR R346 = qr at *
          generalize aClass n345 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R346 = qr at *
      generalize aClass n345 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R346 = qr at *
      generalize aClass n345 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mAL_10 (L270 : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, (.l50 :: L270), R)) :
    let s : SegState := (.mAL, (.l50 :: L270), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n355⟩, R356⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L270 = ql at *
    cases ql; all_goals (try cases hl1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qL L270 = ql at *
      generalize qR R356 = qr at *
      generalize aClass n355 = ac at *
      have hRf : ((deltaR .z0 ac (qr) = .qr3) ∨ ((deltaR .z0 ac (qr) = .qr15) ∨ ((deltaR .z0 ac (qr) = .qr14) ∨ ((deltaR .z0 ac (qr) = .qr6) ∨ ((deltaR .z0 ac (qr) = .qr7) ∨ ((deltaR .z0 ac (qr) = .qr22) ∨ ((deltaR .z0 ac (qr) = .qr23) ∨ ((deltaR .z0 ac (qr) = .qr18) ∨ ((deltaR .z0 ac (qr) = .qr17) ∨ ((deltaR .z0 ac (qr) = .qr12) ∨ ((deltaR .z0 ac (qr) = .qr16) ∨ (deltaR .z0 ac (qr) = .qr13)))))))))))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rcases hRf with hcur | hRf
          · rw [hcur] at hM
            cases ql; all_goals (try cases hl1); all_goals (cases hM)
          · rcases hRf with hcur | hRf
            · rw [hcur] at hM
              cases ql; all_goals (try cases hl1); all_goals (cases hM)
            · rcases hRf with hcur | hRf
              · rw [hcur] at hM
                cases ql; all_goals (try cases hl1); all_goals (cases hM)
              · rcases hRf with hcur | hRf
                · rw [hcur] at hM
                  cases ql; all_goals (try cases hl1); all_goals (cases hM)
                · rcases hRf with hcur | hRf
                  · rw [hcur] at hM
                    cases ql; all_goals (try cases hl1); all_goals (cases hM)
                  · rcases hRf with hcur | hRf
                    · rw [hcur] at hM
                      cases ql; all_goals (try cases hl1); all_goals (cases hM)
                    · rcases hRf with hcur | hRf
                      · rw [hcur] at hM
                        cases ql; all_goals (try cases hl1); all_goals (cases hM)
                      · rcases hRf with hcur | hRf
                        · rw [hcur] at hM
                          cases ql; all_goals (try cases hl1); all_goals (cases hM)
                        · rcases hRf with hcur | hRf
                          · rw [hcur] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
                          · rw [hRf] at hM
                            cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, .l00 :: .l40 :: L270, (.z0, n355) :: R356), ?_, Or.inl ⟨(.mCR, .l00 :: .l40 :: L270, (.z0, n355) :: R356), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l40 ((qL L270)))) (deltaR .z0 (aClass n355) ((qR R356))) && (lStepOk .l40 ((qL L270)) && lStepOk .l00 (deltaL .l40 ((qL L270))))) && rStepOk .z0 (aClass n355) ((qR R356))) = true := by
          generalize qL L270 = ql at *
          generalize qR R356 = qr at *
          generalize aClass n355 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z1 ac (qr) = .qr19 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R356 = qr at *
      generalize aClass n355 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R356 = qr at *
      generalize aClass n355 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sound_mAL (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mAL, L, R)) :
    let s : SegState := (.mAL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L270⟩
  · exact step_sub_mAL_0 R hV
  · cases tok2
    · exact step_sub_mAL_1 L270 R hV
    · exact step_sub_mAL_2 L270 R hV
    · exact step_sub_mAL_3 L270 R hV
    · exact step_sub_mAL_4 L270 R hV
    · exact step_sub_mAL_5 L270 R hV
    · exact step_sub_mAL_6 L270 R hV
    · exact step_sub_mAL_7 L270 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L270 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L270 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · exact step_sub_mAL_8 L270 R hV
    · exact step_sub_mAL_9 L270 R hV
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (R) = qr_top at hM
      generalize qL L270 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · exact step_sub_mAL_10 L270 R hV

theorem step_sound_mCR (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mCR, L, R)) :
    let s : SegState := (.mCR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n363⟩, R364⟩
  · refine ⟨evalCfg (.mDL, L, (.z0, 0) :: []), ?_, Or.inl ⟨(.mDL, L, (.z0, 0) :: []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, hL, _⟩
      have hok : (modeOk .mDL ((qL L)) (deltaR .z0 .a0 (.qr0)) && rStepOk .z0 .a0 (.qr0)) = true := by
        generalize qL L = ql at *
        cases ql
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, hL, ⟨hbr0, trivial⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mDL, L, (.z0, (n363 + 1)) :: R364), ?_, Or.inl ⟨(.mDL, L, (.z0, (n363 + 1)) :: R364), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mDL ((qL L)) (deltaR .z0 (aSucc (aClass n363)) ((qR R364))) && rStepOk .z0 (aSucc (aClass n363)) ((qR R364))) = true := by
          generalize qL L = ql at *
          generalize qR R364 = qr at *
          generalize aClass n363 = ac at *
          have hRf : ((deltaR .z0 ac (qr) = .qr15 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr11 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr14 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr11 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr23 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr2 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr12 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr5 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ ((deltaR .z0 ac (qr) = .qr16 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr5 ∧ rStepOk .z0 (aSucc ac) (qr) = true) ∨ (deltaR .z0 ac (qr) = .qr13 ∧ (deltaR .z0 (aSucc ac) (qr)) = .qr5 ∧ rStepOk .z0 (aSucc ac) (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, hL, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDL, L, (.z0, 0) :: (.z0, n363) :: R364), ?_, Or.inl ⟨(.mDL, L, (.z0, 0) :: (.z0, n363) :: R364), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, hL, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mDL ((qL L)) (deltaR .z0 .a0 (deltaR .z0 (aClass n363) ((qR R364)))) && (rStepOk .z0 (aClass n363) ((qR R364)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n363) ((qR R364))))) = true := by
          generalize qL L = ql at *
          generalize qR R364 = qr at *
          generalize aClass n363 = ac at *
          have hRf : ((deltaR .z1 ac (qr) = .qr20 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z1 ac (qr) = .qr21 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, hL, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R364 = qr at *
      generalize aClass n363 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R364 = qr at *
      generalize aClass n363 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_0 (L : List LTok)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: []))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: []))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L374⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, 0) :: [])) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, .l20 :: L374, []), ?_, Or.inl ⟨(.mCR, .l20 :: L374, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mCR (deltaL .l20 ((qL L374))) (.qr0) && lStepOk .l20 ((qL L374))) = true := by
          generalize qL L374 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L374 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L374 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L374 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: [])) = qr_top at hM
      generalize qL L374 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_1 (n387 : ℕ) (L : List LTok) (R388 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: ((.z0, n387) :: R388)))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: ((.z0, n387) :: R388)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L389⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCRt, .l20 :: L389, (.z0, n387) :: R388), ?_, Or.inl ⟨(.mCRt, .l20 :: L389, (.z0, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l20 ((qL L389))) (deltaR .z0 (aClass n387) ((qR R388))) && lStepOk .l20 ((qL L389))) && rStepOk .z0 (aClass n387) ((qR R388))) = true := by
          generalize qL L389 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr23 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22 ∧ (deltaR .z0 ac (qr)) = .qr16 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with hcur | hRf
                · rcases hcur with ⟨hqi, hqo, hbr⟩
                  rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                  cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                · rcases hRf with hcur | hRf
                  · rcases hcur with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
                  · rcases hRf with ⟨hqi, hqo, hbr⟩
                    rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                    cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L389 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22) ∨ (deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rw [hRf] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L389 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22) ∨ (deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rw [hRf] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L389 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr7) ∨ ((deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr22) ∨ (deltaR .z0 .a0 (deltaR .z0 ac (qr)) = .qr6))) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rcases hRf with hcur | hRf
        · rw [hcur] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
        · rw [hRf] at hM
          cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z0, n387) :: R388))) = qr_top at hM
      generalize qL L389 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_2 (n387 : ℕ) (L : List LTok) (R388 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: ((.z1, n387) :: R388)))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: ((.z1, n387) :: R388)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L404⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, .l20 :: L404, (.z0, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l20 :: L404, (.z0, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L404))) (deltaR .z0 (aClass n387) ((qR R388))) && lStepOk .l20 ((qL L404))) && rStepOk .z0 (aClass n387) ((qR R388))) = true := by
          generalize qL L404 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l21 :: L404, (.z0, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l21 :: L404, (.z0, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l21 ((qL L404))) (deltaR .z0 (aClass n387) ((qR R388))) && lStepOk .l21 ((qL L404))) && rStepOk .z0 (aClass n387) ((qR R388))) = true := by
          generalize qL L404 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L404 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : (deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l40 :: L404, (.z0, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l40 :: L404, (.z0, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l40 ((qL L404))) (deltaR .z0 (aClass n387) ((qR R388))) && lStepOk .l40 ((qL L404))) && rStepOk .z0 (aClass n387) ((qR R388))) = true := by
          generalize qL L404 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z1 ac (qr)) = .qr15 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z1, n387) :: R388))) = qr_top at hM
      generalize qL L404 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_3 (n387 : ℕ) (L : List LTok) (R388 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: ((.z2, n387) :: R388)))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: ((.z2, n387) :: R388)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L419⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, .l20 :: L419, (.z1, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l20 :: L419, (.z1, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l20 ((qL L419))) (deltaR .z1 (aClass n387) ((qR R388))) && lStepOk .l20 ((qL L419))) && rStepOk .z1 (aClass n387) ((qR R388))) = true := by
          generalize qL L419 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l21 :: L419, (.z1, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l21 :: L419, (.z1, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l21 ((qL L419))) (deltaR .z1 (aClass n387) ((qR R388))) && lStepOk .l21 ((qL L419))) && rStepOk .z1 (aClass n387) ((qR R388))) = true := by
          generalize qL L419 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L419 = ql at *
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      have hRf : ((deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr15) ∨ (deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr14)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l40 :: L419, (.z1, n387) :: R388), ?_, Or.inl ⟨(.mCR, .l40 :: L419, (.z1, n387) :: R388), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l40 ((qL L419))) (deltaR .z1 (aClass n387) ((qR R388))) && lStepOk .l40 ((qL L419))) && rStepOk .z1 (aClass n387) ((qR R388))) = true := by
          generalize qL L419 = ql at *
          generalize qR R388 = qr at *
          generalize aClass n387 = ac at *
          have hRf : ((deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr15 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 .a0 (deltaR .z2 ac (qr)) = .qr14 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, 0) :: ((.z2, n387) :: R388))) = qr_top at hM
      generalize qL L419 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_4 (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, 0) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, 0) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R372 with _ | ⟨⟨s372, n387⟩, R388⟩
  · exact step_sub_mCRt_0 L hV
  · cases s372
    · exact step_sub_mCRt_1 n387 L R388 hV
    · exact step_sub_mCRt_2 n387 L R388 hV
    · exact step_sub_mCRt_3 n387 L R388 hV
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R388 = qr at *
      generalize aClass n387 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_5 (L : List LTok)
    (hV : ValidSeg (.mCRt, L, ((.z0, (0 + 1)) :: []))) :
    let s : SegState := (.mCRt, L, ((.z0, (0 + 1)) :: []))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L435⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mEL, .l20 :: L435, []), ?_, Or.inl ⟨(.mEL, .l20 :: L435, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mEL (deltaL .l20 ((qL L435))) (.qr0) && lStepOk .l20 ((qL L435))) = true := by
          generalize qL L435 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · refine ⟨evalCfg (.mEL, .l21 :: L435, []), ?_, Or.inl ⟨(.mEL, .l21 :: L435, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mEL (deltaL .l21 ((qL L435))) (.qr0) && lStepOk .l21 ((qL L435))) = true := by
          generalize qL L435 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L435 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mEL, .l40 :: L435, []), ?_, Or.inl ⟨(.mEL, .l40 :: L435, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mEL (deltaL .l40 ((qL L435))) (.qr0) && lStepOk .l40 ((qL L435))) = true := by
          generalize qL L435 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: [])) = qr_top at hM
      generalize qL L435 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_6 (n448 : ℕ) (L : List LTok) (R449 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (0 + 1)) :: ((.z0, n448) :: R449)))) :
    let s : SegState := (.mCRt, L, ((.z0, (0 + 1)) :: ((.z0, n448) :: R449)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L450⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mEL, .l20 :: L450, (.z0, n448) :: R449), ?_, Or.inl ⟨(.mEL, .l20 :: L450, (.z0, n448) :: R449), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mEL (deltaL .l20 ((qL L450))) (deltaR .z0 (aClass n448) ((qR R449))) && lStepOk .l20 ((qL L450))) && rStepOk .z0 (aClass n448) ((qR R449))) = true := by
          generalize qL L450 = ql at *
          generalize qR R449 = qr at *
          generalize aClass n448 = ac at *
          have hRf : ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l21 :: L450, (.z0, n448) :: R449), ?_, Or.inl ⟨(.mEL, .l21 :: L450, (.z0, n448) :: R449), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mEL (deltaL .l21 ((qL L450))) (deltaR .z0 (aClass n448) ((qR R449))) && lStepOk .l21 ((qL L450))) && rStepOk .z0 (aClass n448) ((qR R449))) = true := by
          generalize qL L450 = ql at *
          generalize qR R449 = qr at *
          generalize aClass n448 = ac at *
          have hRf : ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mEL, .l22 :: L450, (.z0, n448) :: R449), ?_, Or.inl ⟨(.mEL, .l22 :: L450, (.z0, n448) :: R449), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mEL (deltaL .l22 ((qL L450))) (deltaR .z0 (aClass n448) ((qR R449))) && lStepOk .l22 ((qL L450))) && rStepOk .z0 (aClass n448) ((qR R449))) = true := by
          generalize qL L450 = ql at *
          generalize qR R449 = qr at *
          generalize aClass n448 = ac at *
          have hRf : ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L450 = ql at *
      generalize qR R449 = qr at *
      generalize aClass n448 = ac at *
      have hRf : ((deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr17) ∨ (deltaR .z0 .a1 (deltaR .z0 ac (qr)) = .qr18)) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hRf with hcur | hRf
      · rw [hcur] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
      · rw [hRf] at hM
        cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (0 + 1)) :: ((.z0, n448) :: R449))) = qr_top at hM
      generalize qL L450 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_7 (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (0 + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, (0 + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R372 with _ | ⟨⟨s372, n448⟩, R449⟩
  · exact step_sub_mCRt_5 L hV
  · cases s372
    · exact step_sub_mCRt_6 n448 L R449 hV
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R449 = qr at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R449 = qr at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R449 = qr at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_8 (n470 : ℕ) (L : List LTok) (R471 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471)))) :
    let s : SegState := (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L474⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCRt, .l00 :: .l30 :: L474, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCRt, .l00 :: .l30 :: L474, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l30 ((qL L474)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l30 ((qL L474)) && lStepOk .l00 (deltaL .l30 ((qL L474))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L474 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCRt, .l00 :: .l31 :: L474, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCRt, .l00 :: .l31 :: L474, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l31 ((qL L474)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l31 ((qL L474)) && lStepOk .l00 (deltaL .l31 ((qL L474))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L474 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L474 = ql at *
      generalize qR R471 = qr at *
      generalize aClass n470 = ac at *
      have hRf : (deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCRt, .l00 :: .l50 :: L474, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCRt, .l00 :: .l50 :: L474, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCRt (deltaL .l00 (deltaL .l50 ((qL L474)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l50 ((qL L474)) && lStepOk .l00 (deltaL .l50 ((qL L474))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L474 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z1 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: R471))) = qr_top at hM
      generalize qL L474 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_9 (n470 : ℕ) (L : List LTok) (R471 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471)))) :
    let s : SegState := (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471)))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L489⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, .l00 :: .l30 :: L489, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCR, .l00 :: .l30 :: L489, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l30 ((qL L489)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l30 ((qL L489)) && lStepOk .l00 (deltaL .l30 ((qL L489))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L489 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, .l00 :: .l31 :: L489, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCR, .l00 :: .l31 :: L489, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l31 ((qL L489)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l31 ((qL L489)) && lStepOk .l00 (deltaL .l31 ((qL L489))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L489 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL L489 = ql at *
      generalize qR R471 = qr at *
      generalize aClass n470 = ac at *
      have hRf : (deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12) := by
        cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hRf] at hM
      cases ql; all_goals (try cases hl1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, .l00 :: .l50 :: L489, (.z0, n470) :: R471), ?_, Or.inl ⟨(.mCR, .l00 :: .l50 :: L489, (.z0, n470) :: R471), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .l00 (deltaL .l50 ((qL L489)))) (deltaR .z0 (aClass n470) ((qR R471))) && (lStepOk .l50 ((qL L489)) && lStepOk .l00 (deltaL .l50 ((qL L489))))) && rStepOk .z0 (aClass n470) ((qR R471))) = true := by
          generalize qL L489 = ql at *
          generalize qR R471 = qr at *
          generalize aClass n470 = ac at *
          have hRf : ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr15 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr14 ∧ rStepOk .z0 ac (qr) = true) ∨ ((deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr12 ∧ rStepOk .z0 ac (qr) = true) ∨ (deltaR .z0 .a2 (deltaR .z2 ac (qr)) = .qr12 ∧ (deltaR .z0 ac (qr)) = .qr13 ∧ rStepOk .z0 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: R471))) = qr_top at hM
      generalize qL L489 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_10 (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, ((0 + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R372 with _ | ⟨⟨s372, n470⟩, R471⟩
  · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, _⟩⟩
    try cases hr1; all_goals (try cases hM)
    all_goals (cases hM)
  · cases s372
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R471 = qr at *
      generalize aClass n470 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · exact step_sub_mCRt_8 n470 L R471 hV
    · exact step_sub_mCRt_9 n470 L R471 hV
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R471 = qr at *
      generalize aClass n470 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_11 (L : List LTok)
    (hV : ValidSeg (.mCRt, L, ((.z0, (((0 + 1) + 1) + 1)) :: []))) :
    let s : SegState := (.mCRt, L, ((.z0, (((0 + 1) + 1) + 1)) :: []))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L505⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L505 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · refine ⟨evalCfg (.mDL, .l31 :: L505, []), ?_, Or.inl ⟨(.mDL, .l31 :: L505, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mDL (deltaL .l31 ((qL L505))) (.qr0) && lStepOk .l31 ((qL L505))) = true := by
          generalize qL L505 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      generalize qL L505 = ql at *
      try cases hr1; all_goals (try cases hM)
      all_goals (cases ql; all_goals (try cases hl1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDL, .l50 :: L505, []), ?_, Or.inl ⟨(.mDL, .l50 :: L505, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
        have hok : (modeOk .mDL (deltaL .l50 ((qL L505))) (.qr0) && lStepOk .l50 ((qL L505))) = true := by
          generalize qL L505 = ql at *
          try cases hr1; all_goals (try cases hM)
          all_goals (cases ql; all_goals (try cases hl1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, (((0 + 1) + 1) + 1)) :: [])) = qr_top at hM
      generalize qL L505 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_12 (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (((0 + 1) + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, (((0 + 1) + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R372 with _ | ⟨⟨s372, n518⟩, R519⟩
  · exact step_sub_mCRt_11 L hV
  · cases s372
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R519 = qr at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R519 = qr at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R519 = qr at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R519 = qr at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCRt_13 (n504 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨tok2, L526⟩
  · dsimp only [ValidSeg, ValidL, qL] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
    cases qr_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mDL, .l30 :: L526, (.z1, n504) :: R372), ?_, Or.inl ⟨(.mDL, .l30 :: L526, (.z1, n504) :: R372), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDL (deltaL .l30 ((qL L526))) (deltaR .z1 (aClass n504) ((qR R372))) && lStepOk .l30 ((qL L526))) && rStepOk .z1 (aClass n504) ((qR R372))) = true := by
          generalize qL L526 = ql at *
          generalize qR R372 = qr at *
          generalize aClass n504 = ac at *
          have hRf : ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr4 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDL, .l31 :: L526, (.z1, n504) :: R372), ?_, Or.inl ⟨(.mDL, .l31 :: L526, (.z1, n504) :: R372), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDL (deltaL .l31 ((qL L526))) (deltaR .z1 (aClass n504) ((qR R372))) && lStepOk .l31 ((qL L526))) && rStepOk .z1 (aClass n504) ((qR R372))) = true := by
          generalize qL L526 = ql at *
          generalize qR R372 = qr at *
          generalize aClass n504 = ac at *
          have hRf : ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr4 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, .l12 :: L526, (.z0, 0) :: (.z0, n504) :: R372), ?_, Or.inl ⟨(.mAL, .l12 :: L526, (.z0, 0) :: (.z0, n504) :: R372), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .l12 ((qL L526))) (deltaR .z0 .a0 (deltaR .z0 (aClass n504) ((qR R372)))) && lStepOk .l12 ((qL L526))) && (rStepOk .z0 (aClass n504) ((qR R372)) && rStepOk .z0 .a0 (deltaR .z0 (aClass n504) ((qR R372))))) = true := by
          generalize qL L526 = ql at *
          generalize qR R372 = qr at *
          generalize aClass n504 = ac at *
          have hRf : ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr7 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr22 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true) ∨ (deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z0 .a0 (deltaR .z0 ac (qr))) = .qr6 ∧ (rStepOk .z0 ac (qr) && rStepOk .z0 .a0 (deltaR .z0 ac (qr))) = true))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDL, .l50 :: L526, (.z1, n504) :: R372), ?_, Or.inl ⟨(.mDL, .l50 :: L526, (.z1, n504) :: R372), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, lWord, oWord, oTail, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDL (deltaL .l50 ((qL L526))) (deltaR .z1 (aClass n504) ((qR R372))) && lStepOk .l50 ((qL L526))) && rStepOk .z1 (aClass n504) ((qR R372))) = true := by
          generalize qL L526 = ql at *
          generalize qR R372 = qr at *
          generalize aClass n504 = ac at *
          have hRf : ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr20 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr4 ∧ rStepOk .z1 ac (qr) = true) ∨ ((deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr21 ∧ rStepOk .z1 ac (qr) = true) ∨ (deltaR .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (qr) = .qr13 ∧ (deltaR .z1 ac (qr)) = .qr19 ∧ rStepOk .z1 ac (qr) = true)))) := by
            cases ac; all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hRf with hcur | hRf
          · rcases hcur with ⟨hqi, hqo, hbr⟩
            rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
            cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
          · rcases hRf with hcur | hRf
            · rcases hcur with ⟨hqi, hqo, hbr⟩
              rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
              cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
            · rcases hRf with hcur | hRf
              · rcases hcur with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
              · rcases hRf with ⟨hqi, hqo, hbr⟩
                rw [hqi] at hM; (try rw [hbr]); (try rw [hqo])
                cases ql; all_goals (try cases hl1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, qL] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qR (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: R372)) = qr_top at hM
      generalize qL L526 = ql at *
      cases ql; all_goals (try cases hl1)
      all_goals (cases qr_top; all_goals (cases hM))

theorem step_sub_mCRt_14 (n469 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (((n469 + 1) + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, (((n469 + 1) + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n469 with _ | n504
  · exact step_sub_mCRt_12 L R372 hV
  · exact step_sub_mCRt_13 n504 L R372 hV

theorem step_sub_mCRt_15 (n434 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, ((n434 + 1) + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, ((n434 + 1) + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n434 with _ | n469
  · exact step_sub_mCRt_10 L R372 hV
  · exact step_sub_mCRt_14 n469 L R372 hV

theorem step_sub_mCRt_16 (n373 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, (n373 + 1)) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, (n373 + 1)) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n373 with _ | n434
  · exact step_sub_mCRt_7 L R372 hV
  · exact step_sub_mCRt_15 n434 L R372 hV

theorem step_sub_mCRt_17 (n371 : ℕ) (L : List LTok) (R372 : List RRec)
    (hV : ValidSeg (.mCRt, L, ((.z0, n371) :: R372))) :
    let s : SegState := (.mCRt, L, ((.z0, n371) :: R372))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n371 with _ | n373
  · exact step_sub_mCRt_4 L R372 hV
  · exact step_sub_mCRt_16 n373 L R372 hV

theorem step_sound_mCRt (L : List LTok) (R : List RRec)
    (hV : ValidSeg (.mCRt, L, R)) :
    let s : SegState := (.mCRt, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨⟨s1, n371⟩, R372⟩
  · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · exact step_sub_mCRt_17 n371 L R372 hV
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R372 = qr at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R372 = qr at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R372 = qr at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases qr; all_goals (try cases hr1); all_goals (try cases hM))
      all_goals (cases hM)

theorem segmented_step_sound (m : SegMode) (L : List LTok) (R : List RRec)
    (hV : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mDL => exact step_sound_mDL L R hV
  | mEL => exact step_sound_mEL L R hV
  | mAL => exact step_sound_mAL L R hV
  | mCR => exact step_sound_mCR L R hV
  | mCRt => exact step_sound_mCRt L R hV

theorem segmented_system_closed (s : SegState) (hV : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s.1 s.2.1 s.2.2 hV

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
    ⟨[.mDL, .mEL, .mAL, .mCR, .mCRt], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA
