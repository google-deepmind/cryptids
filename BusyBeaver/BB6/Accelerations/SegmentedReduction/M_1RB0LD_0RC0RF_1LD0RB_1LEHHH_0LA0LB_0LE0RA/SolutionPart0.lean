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


end BusyBeaver.M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA
