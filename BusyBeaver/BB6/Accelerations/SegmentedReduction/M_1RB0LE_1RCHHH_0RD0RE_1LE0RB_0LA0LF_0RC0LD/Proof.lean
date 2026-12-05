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
# Busy Beaver Machine `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => none
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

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

/-- Five head modes of Active Holdout `797:#483` (`1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD`). -/
inductive SegMode where
  | mBR
  | mCR
  | mDR
  | mAL
  | mALt
deriving DecidableEq, Repr

/-- Left-record zero-delimiter width `s ∈ {0, 1, 2, 3}` representing `0^(s+1) ++ 1^(a+1)`. -/
inductive S4 where
  | z0 | z1 | z2 | z3

/-- Threshold-4 mod-4 residue class of `a : ℕ` (`0, 1, 2, 3`, then `4 + ((a - 4) % 4)`). -/
inductive AClass where
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7

/-- Thirteen bounded right-tape words `0^(z+1) ++ 1^(u+1)`. -/
inductive RTok where
  | r00 | r01 | r02
  | r10 | r11 | r12
  | r20 | r21 | r22
  | r30 | r31 | r40 | r50
deriving DecidableEq, Repr

/-- Minimized 25-state left-stack automaton. -/
inductive QL where
  | ql0 | ql1 | ql2 | ql3 | ql4 | ql5 | ql6 | ql7
  | ql8 | ql9 | ql10 | ql11 | ql12 | ql13 | ql14 | ql15
  | ql16 | ql17 | ql18 | ql19 | ql20 | ql21 | ql22 | ql23
  | qlDead

/-- Minimized 43-state right-stack automaton. -/
inductive QR where
  | qr0 | qr1 | qr2 | qr3 | qr4 | qr5 | qr6 | qr7
  | qr8 | qr9 | qr10 | qr11 | qr12 | qr13 | qr14 | qr15
  | qr16 | qr17 | qr18 | qr19 | qr20 | qr21 | qr22 | qr23
  | qr24 | qr25 | qr26 | qr27 | qr28 | qr29 | qr30 | qr31
  | qr32 | qr33 | qr34 | qr35 | qr36 | qr37 | qr38 | qr39
  | qr40 | qr41 | qrDead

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

def deltaL : S4 → AClass → QL → QL
  | .z0, .a0, q => match q with | .ql0 => .ql3 | .ql1 => .ql15 | .ql10 => .ql14 | .ql12 => .ql6 | .ql13 => .ql6 | .ql14 => .ql7 | .ql15 => .ql7 | .ql16 => .ql22 | .ql21 => .ql15 | .ql23 => .ql22 | _ => .qlDead
  | .z0, .a1, q => match q with | .ql0 => .ql23 | .ql1 => .ql11 | .ql10 => .ql11 | .ql12 => .ql18 | .ql13 => .ql18 | .ql14 => .ql17 | .ql15 => .ql17 | .ql21 => .ql11 | _ => .qlDead
  | .z0, .a2, q => match q with | .ql0 => .ql2 | .ql1 => .ql12 | .ql10 => .ql12 | .ql21 => .ql12 | _ => .qlDead
  | .z0, .a3, q => match q with | .ql0 => .ql16 | .ql1 => .ql5 | .ql10 => .ql5 | .ql21 => .ql5 | _ => .qlDead
  | .z0, .a4, q => match q with | .ql0 => .ql5 | .ql1 => .ql13 | .ql10 => .ql13 | .ql21 => .ql13 | _ => .qlDead
  | .z0, .a5, q => match q with | .ql0 => .ql13 | .ql1 => .ql5 | .ql10 => .ql5 | .ql21 => .ql5 | _ => .qlDead
  | .z0, .a6, q => match q with | .ql0 => .ql5 | .ql1 => .ql13 | .ql10 => .ql13 | .ql21 => .ql13 | _ => .qlDead
  | .z0, .a7, q => match q with | .ql0 => .ql13 | .ql1 => .ql5 | .ql10 => .ql5 | .ql21 => .ql5 | _ => .qlDead
  | .z1, .a0, q => match q with | .ql1 => .ql20 | .ql10 => .ql20 | .ql21 => .ql20 | _ => .qlDead
  | .z1, .a1, q => match q with | .ql0 => .ql4 | _ => .qlDead
  | .z1, .a2, q => match q with | .ql1 => .ql21 | .ql10 => .ql21 | .ql21 => .ql21 | _ => .qlDead
  | .z1, .a3, q => match q with | .ql0 => .ql19 | _ => .qlDead
  | .z1, .a4, q => match q with | .ql1 => .ql21 | .ql10 => .ql21 | .ql21 => .ql21 | _ => .qlDead
  | .z1, .a5, q => match q with | .ql0 => .ql21 | _ => .qlDead
  | .z1, .a6, q => match q with | .ql1 => .ql21 | .ql10 => .ql21 | .ql21 => .ql21 | _ => .qlDead
  | .z1, .a7, q => match q with | .ql0 => .ql21 | _ => .qlDead
  | .z2, .a0, q => match q with | .ql1 => .ql1 | .ql10 => .ql1 | .ql21 => .ql1 | _ => .qlDead
  | .z2, .a1, q => match q with | _ => .qlDead
  | .z2, .a2, q => match q with | .ql1 => .ql10 | .ql10 => .ql10 | .ql21 => .ql10 | _ => .qlDead
  | .z2, .a3, q => match q with | _ => .qlDead
  | .z2, .a4, q => match q with | .ql1 => .ql10 | .ql10 => .ql10 | .ql21 => .ql10 | _ => .qlDead
  | .z2, .a5, q => match q with | .ql0 => .ql10 | _ => .qlDead
  | .z2, .a6, q => match q with | .ql1 => .ql10 | .ql10 => .ql10 | .ql21 => .ql10 | _ => .qlDead
  | .z2, .a7, q => match q with | .ql0 => .ql10 | _ => .qlDead
  | .z3, .a0, q => match q with | .ql1 => .ql9 | .ql10 => .ql9 | .ql21 => .ql9 | _ => .qlDead
  | .z3, .a1, q => match q with | _ => .qlDead
  | .z3, .a2, q => match q with | .ql1 => .ql8 | .ql10 => .ql8 | .ql21 => .ql8 | _ => .qlDead
  | .z3, .a3, q => match q with | _ => .qlDead
  | .z3, .a4, q => match q with | .ql1 => .ql8 | .ql10 => .ql8 | .ql21 => .ql8 | _ => .qlDead
  | .z3, .a5, q => match q with | .ql0 => .ql8 | _ => .qlDead
  | .z3, .a6, q => match q with | .ql1 => .ql8 | .ql10 => .ql8 | .ql21 => .ql8 | _ => .qlDead
  | .z3, .a7, q => match q with | .ql0 => .ql8 | _ => .qlDead

def lStepOk : S4 → AClass → QL → Bool
  | .z0, .a0, q => match q with | .ql0 | .ql1 | .ql10 | .ql12 | .ql13 | .ql14 | .ql15 | .ql16 | .ql21 | .ql23 => true | _ => false
  | .z0, .a1, q => match q with | .ql0 | .ql1 | .ql10 | .ql12 | .ql13 | .ql14 | .ql15 | .ql21 => true | _ => false
  | .z0, .a2, q => match q with | .ql0 | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z0, .a3, q => match q with | .ql0 | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z0, .a4, q => match q with | .ql0 | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z0, .a5, q => match q with | .ql0 | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z0, .a6, q => match q with | .ql0 | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z0, .a7, q => match q with | .ql0 | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z1, .a0, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z1, .a1, q => match q with | .ql0 => true | _ => false
  | .z1, .a2, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z1, .a3, q => match q with | .ql0 => true | _ => false
  | .z1, .a4, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z1, .a5, q => match q with | .ql0 => true | _ => false
  | .z1, .a6, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z1, .a7, q => match q with | .ql0 => true | _ => false
  | .z2, .a0, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z2, .a1, _ => false
  | .z2, .a2, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z2, .a3, _ => false
  | .z2, .a4, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z2, .a5, q => match q with | .ql0 => true | _ => false
  | .z2, .a6, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z2, .a7, q => match q with | .ql0 => true | _ => false
  | .z3, .a0, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z3, .a1, _ => false
  | .z3, .a2, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z3, .a3, _ => false
  | .z3, .a4, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z3, .a5, q => match q with | .ql0 => true | _ => false
  | .z3, .a6, q => match q with | .ql1 | .ql10 | .ql21 => true | _ => false
  | .z3, .a7, q => match q with | .ql0 => true | _ => false

def deltaR : RTok → QR → QR
  | .r00, q => match q with | .qr0 => .qr15 | .qr1 => .qr32 | .qr12 => .qr32 | .qr14 => .qr22 | .qr15 => .qr21 | .qr16 => .qr22 | .qr17 => .qr20 | .qr18 => .qr22 | .qr19 => .qr19 | .qr20 => .qr19 | .qr21 => .qr19 | .qr22 => .qr19 | .qr23 => .qr32 | .qr24 => .qr20 | .qr25 => .qr20 | .qr26 => .qr41 | .qr27 => .qr41 | .qr28 => .qr41 | .qr29 => .qr41 | .qr30 => .qr41 | .qr31 => .qr41 | .qr32 => .qr19 | .qr33 => .qr19 | .qr34 => .qr40 | .qr35 => .qr32 | .qr36 => .qr40 | .qr37 => .qr20 | .qr38 => .qr33 | .qr39 => .qr33 | .qr40 => .qr19 | _ => .qrDead
  | .r01, q => match q with | .qr0 => .qr36 | .qr1 => .qr18 | .qr12 => .qr18 | .qr14 => .qr16 | .qr15 => .qr14 | .qr16 => .qr16 | .qr17 => .qr16 | .qr18 => .qr16 | .qr19 => .qr14 | .qr20 => .qr14 | .qr21 => .qr14 | .qr22 => .qr14 | .qr23 => .qr18 | .qr24 => .qr16 | .qr25 => .qr16 | .qr32 => .qr14 | .qr33 => .qr14 | .qr34 => .qr18 | .qr35 => .qr18 | .qr36 => .qr18 | .qr37 => .qr16 | .qr38 => .qr41 | .qr39 => .qr41 | .qr40 => .qr14 | _ => .qrDead
  | .r02, q => match q with | .qr0 => .qr41 | .qr1 => .qr34 | .qr12 => .qr34 | .qr14 => .qr34 | .qr15 => .qr34 | .qr16 => .qr34 | .qr17 => .qr34 | .qr18 => .qr34 | .qr19 => .qr34 | .qr20 => .qr34 | .qr21 => .qr34 | .qr22 => .qr34 | .qr23 => .qr34 | .qr24 => .qr34 | .qr25 => .qr34 | .qr32 => .qr34 | .qr33 => .qr34 | .qr34 => .qr34 | .qr35 => .qr34 | .qr36 => .qr34 | .qr37 => .qr34 | .qr40 => .qr34 | _ => .qrDead
  | .r10, q => match q with | .qr0 => .qr10 | .qr1 => .qr39 | .qr12 => .qr39 | .qr14 => .qr39 | .qr15 => .qr39 | .qr16 => .qr39 | .qr17 => .qr39 | .qr18 => .qr39 | .qr19 => .qr39 | .qr20 => .qr39 | .qr21 => .qr39 | .qr22 => .qr39 | .qr23 => .qr39 | .qr24 => .qr39 | .qr25 => .qr39 | .qr32 => .qr39 | .qr33 => .qr39 | .qr34 => .qr38 | .qr35 => .qr39 | .qr36 => .qr38 | .qr37 => .qr39 | .qr38 => .qr7 | .qr39 => .qr7 | .qr40 => .qr39 | _ => .qrDead
  | .r11, q => match q with | .qr0 => .qr6 | .qr1 => .qr8 | .qr12 => .qr8 | .qr14 => .qr11 | .qr15 => .qr13 | .qr16 => .qr11 | .qr17 => .qr11 | .qr18 => .qr11 | .qr19 => .qr13 | .qr20 => .qr13 | .qr21 => .qr13 | .qr22 => .qr13 | .qr23 => .qr8 | .qr24 => .qr11 | .qr25 => .qr11 | .qr32 => .qr13 | .qr33 => .qr13 | .qr34 => .qr8 | .qr35 => .qr8 | .qr36 => .qr8 | .qr37 => .qr11 | .qr40 => .qr13 | _ => .qrDead
  | .r12, q => match q with | .qr1 => .qr7 | .qr12 => .qr7 | .qr14 => .qr7 | .qr15 => .qr7 | .qr16 => .qr7 | .qr17 => .qr7 | .qr18 => .qr7 | .qr19 => .qr7 | .qr20 => .qr7 | .qr21 => .qr7 | .qr22 => .qr7 | .qr23 => .qr7 | .qr24 => .qr7 | .qr25 => .qr7 | .qr32 => .qr7 | .qr33 => .qr7 | .qr34 => .qr7 | .qr35 => .qr7 | .qr36 => .qr7 | .qr37 => .qr7 | .qr40 => .qr7 | _ => .qrDead
  | .r20, q => match q with | .qr0 => .qr27 | .qr1 => .qr37 | .qr12 => .qr37 | .qr14 => .qr25 | .qr15 => .qr24 | .qr16 => .qr25 | .qr17 => .qr25 | .qr18 => .qr25 | .qr19 => .qr24 | .qr20 => .qr24 | .qr21 => .qr24 | .qr22 => .qr24 | .qr23 => .qr37 | .qr24 => .qr25 | .qr25 => .qr25 | .qr32 => .qr24 | .qr33 => .qr24 | .qr34 => .qr17 | .qr35 => .qr37 | .qr36 => .qr17 | .qr37 => .qr25 | .qr38 => .qr5 | .qr39 => .qr5 | .qr40 => .qr24 | _ => .qrDead
  | .r21, q => match q with | .qr0 => .qr3 | .qr1 => .qr26 | .qr12 => .qr26 | .qr14 => .qr30 | .qr15 => .qr29 | .qr16 => .qr30 | .qr17 => .qr30 | .qr18 => .qr30 | .qr19 => .qr29 | .qr20 => .qr29 | .qr21 => .qr29 | .qr22 => .qr29 | .qr23 => .qr26 | .qr24 => .qr30 | .qr25 => .qr30 | .qr32 => .qr29 | .qr33 => .qr29 | .qr34 => .qr26 | .qr35 => .qr26 | .qr36 => .qr26 | .qr37 => .qr30 | .qr40 => .qr29 | _ => .qrDead
  | .r22, q => match q with | .qr1 => .qr5 | .qr12 => .qr5 | .qr14 => .qr5 | .qr15 => .qr5 | .qr16 => .qr5 | .qr17 => .qr5 | .qr18 => .qr5 | .qr19 => .qr5 | .qr20 => .qr5 | .qr21 => .qr5 | .qr22 => .qr5 | .qr23 => .qr5 | .qr24 => .qr5 | .qr25 => .qr5 | .qr32 => .qr5 | .qr33 => .qr5 | .qr34 => .qr5 | .qr35 => .qr5 | .qr36 => .qr5 | .qr37 => .qr5 | .qr40 => .qr5 | _ => .qrDead
  | .r30, q => match q with | .qr0 => .qr1 | .qr1 => .qr23 | .qr12 => .qr23 | .qr14 => .qr35 | .qr15 => .qr35 | .qr16 => .qr35 | .qr17 => .qr35 | .qr18 => .qr35 | .qr19 => .qr35 | .qr20 => .qr35 | .qr21 => .qr35 | .qr22 => .qr35 | .qr23 => .qr23 | .qr24 => .qr35 | .qr25 => .qr35 | .qr32 => .qr35 | .qr33 => .qr35 | .qr34 => .qr9 | .qr35 => .qr23 | .qr36 => .qr9 | .qr37 => .qr35 | .qr38 => .qr2 | .qr39 => .qr2 | .qr40 => .qr35 | _ => .qrDead
  | .r31, q => match q with | .qr0 => .qr2 | .qr1 => .qr12 | .qr12 => .qr12 | .qr14 => .qr12 | .qr15 => .qr12 | .qr16 => .qr12 | .qr17 => .qr12 | .qr18 => .qr12 | .qr19 => .qr12 | .qr20 => .qr12 | .qr21 => .qr12 | .qr22 => .qr12 | .qr23 => .qr12 | .qr24 => .qr12 | .qr25 => .qr12 | .qr32 => .qr12 | .qr33 => .qr12 | .qr34 => .qr12 | .qr35 => .qr12 | .qr36 => .qr12 | .qr37 => .qr12 | .qr40 => .qr12 | _ => .qrDead
  | .r40, q => match q with | .qr0 => .qr4 | .qr1 => .qr4 | .qr12 => .qr4 | .qr14 => .qr31 | .qr15 => .qr31 | .qr16 => .qr31 | .qr17 => .qr31 | .qr18 => .qr31 | .qr19 => .qr31 | .qr20 => .qr31 | .qr21 => .qr31 | .qr22 => .qr31 | .qr23 => .qr4 | .qr24 => .qr31 | .qr25 => .qr31 | .qr32 => .qr31 | .qr33 => .qr31 | .qr34 => .qr28 | .qr35 => .qr4 | .qr36 => .qr28 | .qr37 => .qr31 | .qr40 => .qr31 | _ => .qrDead
  | .r50, q => match q with | .qr14 => .qr12 | .qr15 => .qr12 | .qr16 => .qr12 | .qr17 => .qr12 | .qr18 => .qr12 | .qr19 => .qr12 | .qr20 => .qr12 | .qr21 => .qr12 | .qr22 => .qr12 | .qr24 => .qr12 | .qr25 => .qr12 | .qr32 => .qr12 | .qr33 => .qr12 | .qr34 => .qr12 | .qr36 => .qr12 | .qr37 => .qr12 | .qr40 => .qr12 | _ => .qrDead

def rStepOk : RTok → QR → Bool
  | .r00, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 => true | _ => false
  | .r01, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 => true | _ => false
  | .r02, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
  | .r10, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 => true | _ => false
  | .r11, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
  | .r12, q => match q with | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
  | .r20, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 => true | _ => false
  | .r21, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
  | .r22, q => match q with | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
  | .r30, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 => true | _ => false
  | .r31, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
  | .r40, q => match q with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
  | .r50, q => match q with | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr36 | .qr37 | .qr40 => true | _ => false

def modeOk : SegMode → QL → QR → Bool
  | .mBR, ql, qr => match ql with
    | .ql0 => match qr with | .qr12 => true | _ => false
    | .ql2 => match qr with | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr24 | .qr25 | .qr37 => true | _ => false
    | .ql3 => match qr with | .qr0 | .qr20 | .qr21 | .qr22 | .qr25 => true | _ => false
    | .ql4 => match qr with | .qr1 | .qr2 | .qr12 | .qr23 | .qr35 => true | _ => false
    | .ql5 => match qr with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql6 => match qr with | .qr24 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr30 | .qr31 => true | _ => false
    | .ql7 => match qr with | .qr24 | .qr25 | .qr26 | .qr28 | .qr29 | .qr30 | .qr31 => true | _ => false
    | .ql8 => match qr with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
    | .ql9 => match qr with | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
    | .ql10 => match qr with | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
    | .ql11 => match qr with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql19 => match qr with | .qr1 | .qr2 | .qr12 | .qr23 | .qr35 => true | _ => false
    | .ql20 => match qr with | .qr1 | .qr2 | .qr12 | .qr23 | .qr35 => true | _ => false
    | .ql21 => match qr with | .qr1 | .qr2 | .qr12 | .qr23 | .qr35 => true | _ => false
    | _ => false
  | .mCR, ql, qr => match ql with
    | .ql0 => match qr with | .qr27 | .qr28 | .qr30 | .qr31 => true | _ => false
    | .ql12 => match qr with | .qr0 | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr29 | .qr30 | .qr31 | .qr32 | .qr35 | .qr37 | .qr38 | .qr39 | .qr40 => true | _ => false
    | .ql13 => match qr with | .qr0 | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr29 | .qr30 | .qr31 | .qr32 | .qr35 | .qr37 | .qr38 | .qr39 | .qr40 => true | _ => false
    | .ql14 => match qr with | .qr0 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr29 | .qr30 | .qr31 | .qr32 | .qr35 | .qr38 | .qr39 | .qr40 => true | _ => false
    | .ql15 => match qr with | .qr0 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr29 | .qr30 | .qr31 | .qr32 | .qr35 | .qr38 | .qr39 | .qr40 => true | _ => false
    | .ql16 => match qr with | .qr4 | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr23 | .qr31 | .qr35 | .qr38 | .qr39 => true | _ => false
    | _ => false
  | .mDR, ql, qr => match ql with
    | .ql0 => match qr with | .qr9 | .qr10 | .qr11 | .qr35 => true | _ => false
    | .ql3 => match qr with | .qr8 | .qr9 | .qr11 | .qr13 | .qr35 => true | _ => false
    | .ql6 => match qr with | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr35 | .qr39 => true | _ => false
    | .ql7 => match qr with | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr35 | .qr39 => true | _ => false
    | .ql12 => match qr with | .qr0 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr19 | .qr20 | .qr21 | .qr22 | .qr32 | .qr35 | .qr39 | .qr40 => true | _ => false
    | .ql13 => match qr with | .qr0 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr24 | .qr25 | .qr32 | .qr35 | .qr39 | .qr40 => true | _ => false
    | .ql14 => match qr with | .qr0 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr19 | .qr20 | .qr21 | .qr22 | .qr32 | .qr35 | .qr39 | .qr40 => true | _ => false
    | .ql15 => match qr with | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr19 | .qr20 | .qr21 | .qr22 | .qr32 | .qr35 | .qr39 | .qr40 => true | _ => false
    | .ql16 => match qr with | .qr19 | .qr20 | .qr21 | .qr22 | .qr32 | .qr40 => true | _ => false
    | .ql17 => match qr with | .qr14 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr24 | .qr25 => true | _ => false
    | .ql18 => match qr with | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr24 | .qr25 => true | _ => false
    | .ql19 => match qr with | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
    | .ql20 => match qr with | .qr0 | .qr1 | .qr7 | .qr11 | .qr12 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr40 => true | _ => false
    | .ql21 => match qr with | .qr0 | .qr1 | .qr6 | .qr7 | .qr11 | .qr12 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 => true | _ => false
    | .ql22 => match qr with | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr13 | .qr35 | .qr39 => true | _ => false
    | .ql23 => match qr with | .qr0 | .qr20 | .qr22 => true | _ => false
    | _ => false
  | .mAL, ql, qr => match ql with
    | .ql0 => match qr with | .qr20 | .qr21 | .qr22 | .qr25 => true | _ => false
    | .ql12 => match qr with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql13 => match qr with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql14 => match qr with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql15 => match qr with | .qr0 | .qr1 | .qr12 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql16 => match qr with | .qr0 | .qr14 | .qr16 | .qr18 | .qr20 | .qr33 | .qr34 | .qr36 | .qr41 => true | _ => false
    | .ql20 => match qr with | .qr24 | .qr25 | .qr26 | .qr28 | .qr29 | .qr30 | .qr31 => true | _ => false
    | .ql21 => match qr with | .qr24 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr30 | .qr31 => true | _ => false
    | .ql23 => match qr with | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr24 | .qr25 | .qr37 => true | _ => false
    | _ => false
  | .mALt, ql, qr => match ql with
    | .ql3 => match qr with | .qr20 | .qr22 => true | _ => false
    | .ql6 => match qr with | .qr19 | .qr20 | .qr21 | .qr22 | .qr40 => true | _ => false
    | .ql7 => match qr with | .qr19 | .qr20 | .qr21 | .qr22 | .qr40 => true | _ => false
    | .ql12 => match qr with | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr24 | .qr25 | .qr32 => true | _ => false
    | .ql13 => match qr with | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr24 | .qr25 | .qr32 | .qr33 | .qr34 | .qr36 => true | _ => false
    | .ql14 => match qr with | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr24 | .qr25 => true | _ => false
    | .ql15 => match qr with | .qr14 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr24 | .qr25 => true | _ => false
    | .ql16 => match qr with | .qr14 | .qr16 | .qr17 | .qr18 | .qr24 | .qr25 => true | _ => false
    | .ql17 => match qr with | .qr14 | .qr16 | .qr33 | .qr34 => true | _ => false
    | .ql18 => match qr with | .qr14 | .qr16 | .qr33 | .qr34 | .qr36 => true | _ => false
    | .ql22 => match qr with | .qr19 | .qr20 | .qr21 | .qr22 | .qr40 => true | _ => false
    | .ql23 => match qr with | .qr15 | .qr16 | .qr17 | .qr24 | .qr25 => true | _ => false
    | _ => false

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

@[simp]
def rWord : RTok → List (Fin 2)
  | .r00 => [0, 1]
  | .r01 => [0, 1, 1]
  | .r02 => [0, 1, 1, 1]
  | .r10 => [0, 0, 1]
  | .r11 => [0, 0, 1, 1]
  | .r12 => [0, 0, 1, 1, 1]
  | .r20 => [0, 0, 0, 1]
  | .r21 => [0, 0, 0, 1, 1]
  | .r22 => [0, 0, 0, 1, 1, 1]
  | .r30 => [0, 0, 0, 0, 1]
  | .r31 => [0, 0, 0, 0, 1, 1]
  | .r40 => [0, 0, 0, 0, 0, 1]
  | .r50 => [0, 0, 0, 0, 0, 0, 1]

abbrev LRec := S4 × ℕ

@[simp]
def oRecWord (p : LRec) : List (Fin 2) := oWord p.1 p.2

@[simp]
def encLeft : List LRec → zB
  | [] => default
  | p :: L => oWord p.1 p.2 +> encLeft L

@[simp]
def encRight : List RTok → zB
  | [] => default
  | tok :: R => rWord tok +> encRight R

@[simp]
def qL : List LRec → QL
  | [] => .ql0
  | p :: Lt => deltaL p.1 (aClass p.2) (qL Lt)

@[simp]
def ValidL : List LRec → Prop
  | [] => True
  | p :: Lt => lStepOk p.1 (aClass p.2) (qL Lt) = true ∧ ValidL Lt

@[simp]
def qR : List RTok → QR
  | [] => .qr0
  | tok :: Rt => deltaR tok (qR Rt)

@[simp]
def ValidR : List RTok → Prop
  | [] => True
  | tok :: Rt => rStepOk tok (qR Rt) = true ∧ ValidR Rt

abbrev SegState := SegMode × List LRec × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (s : SegState) : Prop :=
  modeOk s.1 (qL s.2.1) (qR s.2.2) = true ∧ ValidL s.2.1 ∧ ValidR s.2.2

@[simp]
def topHeadL : List LRec → List (Fin 2)
  | [] => []
  | (.z0, _) :: _ => [0, 1]
  | (.z1, _) :: _ => [0, 0, 1]
  | (.z2, _) :: _ => [0, 0, 0, 1]
  | (.z3, _) :: _ => [0, 0, 0, 0, 1]

@[simp]
def topTailOnesL : List LRec → ℕ
  | [] => 0
  | (_, a) :: _ => a

@[simp]
def restWordsL : List LRec → List (List (Fin 2))
  | [] => []
  | _ :: Lt => Lt.map oRecWord

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.gadget (topHeadL s.2.1), .reg [1] (topTailOnesL s.2.1), .finWord (restWordsL s.2.1)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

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

theorem evalSegRegion_oRecWord (L : List LRec) :
    evalSegRegion (.finWord (L.map oRecWord)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons p rest ih =>
    simp only [List.map_cons, evalSegRegion, oRecWord, encLeft, ← ih]
    exact append_assoc_blank (oWord p.1 p.2) (evalSegRegion (.finWord (rest.map oRecWord))) default

theorem evalSegRegion_rWord (R : List RTok) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons tok rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord tok) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List LRec) (R : List RTok) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L := by
  rcases L with _ | ⟨⟨s, a⟩, Lt⟩
  · simp [segsL, topHeadL, topTailOnesL, restWordsL, evalSegmentedHalf, evalSegRegion, encLeft, listblank_append_nil]
  · simp only [segsL, topHeadL, topTailOnesL, restWordsL, evalSegmentedHalf, evalSegRegion]
    rw [evalSegRegion_oRecWord Lt, pow_one_eq_oTail a]
    cases s <;> simp [topHeadL, oWord, encLeft, ListBlank.append]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List LRec) (R : List RTok) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem noFactor_L_one (u : zB) (hu : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] u) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((1 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [0, 0, 0, 0, 0, 1] (1 : Fin 2) u hu 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_L_oTail (a : ℕ) (u : zB) (hu : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] u) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (oTail a +> u) := by
  induction a with
  | zero => exact hu
  | succ a ih => simpa only [oTail, ListBlank.append] using noFactor_L_one _ ih

theorem noFactor_L_oWord (s : S4) (a : ℕ) (u : zB)
    (hu : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] u) :
    WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (oWord s a +> u) := by
  have hb : WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] ((1 : Fin 2) >> (oTail a +> u)) :=
    noFactor_L_one _ (noFactor_L_oTail a u hu)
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

theorem noFactor_L_encLeft :
    ∀ L : List LRec, WordRunStack.NoFactor [0, 0, 0, 0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 0, 0, 0, 1] 5 (by decide) (by decide)
  | (s, a) :: L => noFactor_L_oWord s a (encLeft L) (noFactor_L_encLeft L)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 0, 0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_L_encLeft L)

theorem encRight_nth_zero : ∀ R : List RTok, (encRight R).nth 0 = 0
  | [] => rfl
  | tok :: R => by cases tok <;> simp only [encRight, rWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_R_zero (u : zB) (hu : WordRunStack.NoFactor [1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] (0 : Fin 2) u hu 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_R_ones (u : zB) (hu0 : u.nth 0 = 0)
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

theorem noFactor_R_rWord (tok : RTok) (u : zB) (hu0 : u.nth 0 = 0)
    (hu : WordRunStack.NoFactor [1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1] (rWord tok +> u) := by
  rcases noFactor_R_ones u hu0 hu with ⟨h1, h2, h3⟩
  cases tok <;> simp only [rWord, ListBlank.append] <;>
    (repeat apply noFactor_R_zero) <;> assumption

theorem noFactor_R_encRight :
    ∀ R : List RTok, WordRunStack.NoFactor [1, 1, 1, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [1, 1, 1, 1] 0 (by decide) (by decide)
  | tok :: R => noFactor_R_rWord tok (encRight R) (encRight_nth_zero R) (noFactor_R_encRight R)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 1, 1, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_R_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List LRec → List RTok → Cfg (Fin 2) (Fin 6)
  | .mBR, L, R => (applyView (.tail []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mDR, L, R => (applyView (.id []) (encLeft L)) {{3}}> (applyView (.id []) (encRight R))
  | .mAL, L, R => (applyView (.id []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))
  | .mALt, L, R => (applyView (.tail []) (encLeft L)) <{{0}} (applyView (.id []) (encRight R))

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
  | mBR =>
    refine ⟨1, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mAL =>
    refine ⟨0, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mALt =>
    refine ⟨0, .tail [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

theorem reachPlus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

@[simp]
def s₀ : SegState := (.mBR, [(.z0, 0)], [])

theorem valid_s₀ : ValidSeg s₀ := ⟨rfl, ⟨rfl, trivial⟩, trivial⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, evalSegCfg, applyView, encLeft, encRight, oWord, oTail,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

@[simp]
def pushL_r10 : List LRec → List LRec
  | [] => [(.z2, 0)]
  | (.z0, a) :: Lt => (.z2, a + 1) :: Lt
  | (.z1, a) :: Lt => (.z2, 0) :: (.z0, a) :: Lt
  | (.z2, a) :: Lt => (.z2, 0) :: (.z1, a) :: Lt
  | (.z3, a) :: Lt => (.z2, 0) :: (.z2, a) :: Lt

theorem step_mBR_r10 (L : List LRec) (Rt : List RTok) :
    (evalCfg (.mBR, L, .r10 :: Rt)) [target_tm]⊢⁺
      (evalCfg (.mBR, pushL_r10 L, Rt)) := by
  rcases L with _ | ⟨⟨s, a⟩, Lt⟩
  · simp only [pushL_r10, evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord,
      ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
      zero_cons_default, default_head, default_tail]
    execute
  · cases s <;>
      (simp only [pushL_r10, evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
        zero_cons_default, default_head, default_tail]; execute)

theorem ok_mBR_r10 (L : List LRec) (Rt : List RTok)
    (hV : ValidSeg (.mBR, L, .r10 :: Rt)) :
    ValidSeg (.mBR, pushL_r10 L, Rt) := by
  rcases L with _ | ⟨⟨s, a⟩, Lt⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushL_r10, aClass] at hV ⊢
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR Rt = qr at *
    cases qr; all_goals (try cases hr1); all_goals (try cases hM)
    all_goals (exact ⟨rfl, ⟨rfl, trivial⟩, hR⟩)
  · cases s
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushL_r10, aClass] at hV ⊢
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mBR (deltaL .z2 (aSucc (aClass a)) (qL Lt)) (qR Rt) &&
          lStepOk .z2 (aSucc (aClass a)) (qL Lt)) = true := by
        generalize aClass a = ac at *; generalize qL Lt = ql at *; generalize qR Rt = qr at *
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM))
      simp only [Bool.and_eq_true] at hok
      exact ⟨hok.1, ⟨hok.2, hL⟩, hR⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushL_r10, aClass] at hV ⊢
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      have hok : ((modeOk .mBR (deltaL .z2 .a0 (deltaL .z0 (aClass a) (qL Lt))) (qR Rt) &&
          lStepOk .z2 .a0 (deltaL .z0 (aClass a) (qL Lt))) &&
          lStepOk .z0 (aClass a) (qL Lt)) = true := by
        generalize aClass a = ac at *; generalize qL Lt = ql at *; generalize qR Rt = qr at *
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM))
      simp only [Bool.and_eq_true] at hok
      exact ⟨hok.1.1, ⟨hok.1.2, ⟨hok.2, hL⟩⟩, hR⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushL_r10, aClass] at hV ⊢
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      have hok : ((modeOk .mBR (deltaL .z2 .a0 (deltaL .z1 (aClass a) (qL Lt))) (qR Rt) &&
          lStepOk .z2 .a0 (deltaL .z1 (aClass a) (qL Lt))) &&
          lStepOk .z1 (aClass a) (qL Lt)) = true := by
        generalize aClass a = ac at *; generalize qL Lt = ql at *; generalize qR Rt = qr at *
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM))
      simp only [Bool.and_eq_true] at hok
      exact ⟨hok.1.1, ⟨hok.1.2, ⟨hok.2, hL⟩⟩, hR⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, pushL_r10, aClass] at hV ⊢
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      have hok : ((modeOk .mBR (deltaL .z2 .a0 (deltaL .z2 (aClass a) (qL Lt))) (qR Rt) &&
          lStepOk .z2 .a0 (deltaL .z2 (aClass a) (qL Lt))) &&
          lStepOk .z2 (aClass a) (qL Lt)) = true := by
        generalize aClass a = ac at *; generalize qL Lt = ql at *; generalize qR Rt = qr at *
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM))
      simp only [Bool.and_eq_true] at hok
      exact ⟨hok.1.1, ⟨hok.1.2, ⟨hok.2, hL⟩⟩, hR⟩

theorem drain_mBR_r10 (L : List LRec) (Rt : List RTok)
    (hV : ValidSeg (.mBR, L, .r10 :: Rt)) :
    ∃ cfg', ((evalCfg (.mBR, L, .r10 :: Rt)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Rt generalizing L with
  | nil =>
    exact ⟨evalCfg (.mBR, pushL_r10 L, []), step_mBR_r10 L [],
      Or.inl ⟨(.mBR, pushL_r10 L, []), ok_mBR_r10 L [] hV, rfl⟩⟩
  | cons tok Rt2 ih =>
    have h1 := step_mBR_r10 L (tok :: Rt2)
    have hV' := ok_mBR_r10 L (tok :: Rt2) hV
    if htok : tok = .r10 then
      subst htok
      rcases ih (pushL_r10 L) hV' with ⟨cfg', h2, hout⟩
      exact ⟨cfg', reachPlus_trans h1 h2, hout⟩
    else
      exact ⟨evalCfg (.mBR, pushL_r10 L, tok :: Rt2), h1,
        Or.inl ⟨(.mBR, pushL_r10 L, tok :: Rt2), hV', rfl⟩⟩

theorem step_sub_mBR_0 (R : List RTok)
    (hV : ValidSeg (.mBR, [], R)) :
    let s : SegState := (.mBR, [], R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R10⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · exact drain_mBR_r10 ([]) R10 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL ([]) = ql_top at hM
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL ([]) = ql_top at hM
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL ([]) = ql_top at hM
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: [], .r11 :: R10), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: [], .r11 :: R10), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (.ql0)) (deltaR .r11 ((qR R10))) && lStepOk .z0 .a0 (.ql0)) && rStepOk .r11 ((qR R10))) = true := by
          generalize qR R10 = qr at *
          cases qr; all_goals (try cases hr1)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qR R10 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: [], .r30 :: R10), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: [], .r30 :: R10), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (.ql0)) (deltaR .r30 ((qR R10))) && lStepOk .z0 .a0 (.ql0)) && rStepOk .r30 ((qR R10))) = true := by
          generalize qR R10 = qr at *
          cases qr; all_goals (try cases hr1)
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, trivial⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_1 (n23 : ℕ) (L24 : List LRec) (R25 : List RTok)
    (hV : ValidSeg (.mBR, ((.z0, n23) :: L24), (.r00 :: R25))) :
    let s : SegState := (.mBR, ((.z0, n23) :: L24), (.r00 :: R25))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R25 with _ | ⟨tok25, R26⟩
  · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, []), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (.qr0) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hLf with hcur | hLf
        · rw [hcur] at hM
          try cases hr1; all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            try cases hr1; all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              try cases hr1; all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                try cases hr1; all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  try cases hr1; all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases tok25
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r00 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r00 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r00 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r00 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r01 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r01 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r01 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r01 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r02 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r02 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r02 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r02 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r10 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r10 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r10 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r10 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R26 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R26 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r20 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r20 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r20 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r20 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r21 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r21 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r21 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r21 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R26 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r30 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r30 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r30 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r30 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r31 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r31 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r31 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r31 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r40 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r40 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r40 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r40 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, (n23 + 1)) :: L24, .r50 :: R26), ?_, Or.inl ⟨(.mAL, (.z0, (n23 + 1)) :: L24, .r50 :: R26), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r50 ((qR R26))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r50 ((qR R26))) = true := by
          generalize qR R26 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_2 (n23 : ℕ) (L24 : List LRec) (R25 : List RTok)
    (hV : ValidSeg (.mBR, ((.z0, n23) :: L24), (.r01 :: R25))) :
    let s : SegState := (.mBR, ((.z0, n23) :: L24), (.r01 :: R25))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R25 with _ | ⟨tok39, R40⟩
  · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, []), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (.qr0) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hLf with hcur | hLf
        · rw [hcur] at hM
          try cases hr1; all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            try cases hr1; all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              try cases hr1; all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                try cases hr1; all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  try cases hr1; all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases tok39
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r10 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r10 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r10 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r10 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r11 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r11 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r11 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r11 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r12 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r12 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r12 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r12 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r20 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r20 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r20 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r20 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r30 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r30 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r30 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r30 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r40 :: R40), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r40 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r40 ((qR R40))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r40 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z1, (n23 + 1)) :: L24, .r31 :: R40), ?_, Or.inl ⟨(.mDR, (.z1, (n23 + 1)) :: L24, .r31 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aSucc (aClass n23)) ((qL L24))) (deltaR .r31 ((qR R40))) && lStepOk .z1 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r31 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql21 ∧ lStepOk .z1 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql19 ∧ lStepOk .z1 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql21 ∧ lStepOk .z1 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R40 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z1, (n23 + 1)) :: L24, .r50 :: R40), ?_, Or.inl ⟨(.mDR, (.z1, (n23 + 1)) :: L24, .r50 :: R40), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aSucc (aClass n23)) ((qL L24))) (deltaR .r50 ((qR R40))) && lStepOk .z1 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r50 ((qR R40))) = true := by
          generalize qR R40 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql21 ∧ lStepOk .z1 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql19 ∧ lStepOk .z1 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z1 (aSucc ac) (ql)) = .ql21 ∧ lStepOk .z1 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_3 (n23 : ℕ) (L24 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, ((.z0, n23) :: L24), R)) :
    let s : SegState := (.mBR, ((.z0, n23) :: L24), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R25⟩
  · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, []), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (.qr0) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
        rcases hLf with hcur | hLf
        · rcases hcur with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          first | rfl | cases hM
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases hM
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases hM
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases hM
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  first | rfl | cases hM
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
  · cases tok2
    · exact step_sub_mBR_1 n23 L24 R25 hV
    · exact step_sub_mBR_2 n23 L24 R25 hV
    · refine ⟨evalCfg (.mCR, (.z0, (n23 + 1)) :: L24, .r00 :: R25), ?_, Or.inl ⟨(.mCR, (.z0, (n23 + 1)) :: L24, .r00 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r00 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r00 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · exact drain_mBR_r10 (((.z0, n23) :: L24)) R25 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R25 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R25 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r00 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r00 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r00 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r00 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql23 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql18 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql17 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql16 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r01 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r01 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r01 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r01 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql18 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql17 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql11) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, n23) :: L24)) = ql_top at hM
      generalize qR R25 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r10 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r10 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r10 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r10 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r11 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r11 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r11 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r11 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r20 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r20 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r20 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r20 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql18 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql17 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql11) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, (n23 + 1)) :: L24, .r30 :: R25), ?_, Or.inl ⟨(.mDR, (.z0, (n23 + 1)) :: L24, .r30 :: R25), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 (aSucc (aClass n23)) ((qL L24))) (deltaR .r30 ((qR R25))) && lStepOk .z0 (aSucc (aClass n23)) ((qL L24))) && rStepOk .r30 ((qR R25))) = true := by
          generalize qR R25 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql11 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql2) ∨ (deltaL .z0 ac (ql) = .ql5 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_4 (n23 : ℕ) (L24 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, ((.z1, n23) :: L24), R)) :
    let s : SegState := (.mBR, ((.z1, n23) :: L24), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R66⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L24 = ql at *
    generalize aClass n23 = ac at *
    have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
      cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
    rcases hLf with hcur | hLf
    · rw [hcur] at hM
      cases hM
    · rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases hM
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases hM
        · rw [hLf] at hM
          cases hM
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rw [hLf] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rw [hLf] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rw [hLf] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · exact drain_mBR_r10 (((.z1, n23) :: L24)) R66 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z1, n23) :: L24)) = ql_top at hM
      generalize qR R66 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z1, n23) :: L24)) = ql_top at hM
      generalize qR R66 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rw [hLf] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rw [hLf] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z1, n23) :: L24)) = ql_top at hM
      generalize qR R66 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r10 :: R66), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r10 :: R66), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R66))) && (lStepOk .z0 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R66))) = true := by
          generalize qR R66 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql4 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r11 :: R66), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r11 :: R66), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R66))) && (lStepOk .z0 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R66))) = true := by
          generalize qR R66 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql4 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R66 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z1 ac (ql) = .ql20) ∨ ((deltaL .z1 ac (ql) = .ql4) ∨ ((deltaL .z1 ac (ql) = .ql21) ∨ (deltaL .z1 ac (ql) = .ql19)))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr rfl))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rw [hLf] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r30 :: R66), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z0, n23) :: L24, .r30 :: R66), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R66))) && (lStepOk .z0 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R66))) = true := by
          generalize qR R66 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql4 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_5 (n23 : ℕ) (L24 : List LRec) (R81 : List RTok)
    (hV : ValidSeg (.mBR, ((.z2, n23) :: L24), (.r00 :: R81))) :
    let s : SegState := (.mBR, ((.z2, n23) :: L24), (.r00 :: R81))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R81 with _ | ⟨tok81, R82⟩
  · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, []), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
        rcases hLf with ⟨hqi, hqo, hbl⟩
        rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
        try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok81
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r01 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r01 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r01 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r01 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r02 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r02 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r02 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r02 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R82 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R82 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r20 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r20 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r20 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r20 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R82 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R82 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r31 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r31 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r31 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r31 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R82 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r50 :: R82), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z1, n23) :: L24, .r50 :: R82), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r50 ((qR R82))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r50 ((qR R82))) = true := by
          generalize qR R82 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_6 (n23 : ℕ) (L24 : List LRec) (R81 : List RTok)
    (hV : ValidSeg (.mBR, ((.z2, n23) :: L24), (.r01 :: R81))) :
    let s : SegState := (.mBR, ((.z2, n23) :: L24), (.r01 :: R81))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R81 with _ | ⟨tok95, R96⟩
  · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, []), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
        rcases hLf with ⟨hqi, hqo, hbl⟩
        rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
        try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok95
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r11 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r11 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r12 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r12 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r12 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r12 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R96 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r40 :: R96), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r40 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r40 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r40 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z1, 0) :: (.z1, n23) :: L24, .r31 :: R96), ?_, Or.inl ⟨(.mDR, (.z1, 0) :: (.z1, n23) :: L24, .r31 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r31 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z1 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r31 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z1 .a0 (deltaL .z1 ac (ql))) = .ql20 ∧ (lStepOk .z1 ac (ql) && lStepOk .z1 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R96 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z1, 0) :: (.z1, n23) :: L24, .r50 :: R96), ?_, Or.inl ⟨(.mDR, (.z1, 0) :: (.z1, n23) :: L24, .r50 :: R96), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r50 ((qR R96))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z1 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r50 ((qR R96))) = true := by
          generalize qR R96 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z1 .a0 (deltaL .z1 ac (ql))) = .ql20 ∧ (lStepOk .z1 ac (ql) && lStepOk .z1 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_7 (n23 : ℕ) (L24 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, ((.z2, n23) :: L24), R)) :
    let s : SegState := (.mBR, ((.z2, n23) :: L24), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R81⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
    generalize qL L24 = ql at *
    generalize aClass n23 = ac at *
    have hLf : (deltaL .z2 ac (ql) = .ql10) := by
      cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (first | exact rfl | cases hM)
    rw [hLf] at hM
    cases hM
  · cases tok2
    · exact step_sub_mBR_5 n23 L24 R81 hV
    · exact step_sub_mBR_6 n23 L24 R81 hV
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R81), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · exact drain_mBR_r10 (((.z2, n23) :: L24)) R81 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R81 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R81 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R81), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r00 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R81 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z2, n23) :: L24)) = ql_top at hM
      generalize qR R81 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R81), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r10 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r11 :: R81), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r11 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R81 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : (deltaL .z2 ac (ql) = .ql10) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R81), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z1, n23) :: L24, .r30 :: R81), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R81))) && (lStepOk .z1 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z1 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R81))) = true := by
          generalize qR R81 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : (deltaL .z2 ac (ql) = .ql10 ∧ (deltaL .z0 .a0 (deltaL .z1 ac (ql))) = .ql15 ∧ (lStepOk .z1 ac (ql) && lStepOk .z0 .a0 (deltaL .z1 ac (ql))) = true) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact ⟨rfl, rfl, rfl⟩ | cases hM)
          rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_8 (n23 : ℕ) (L24 : List LRec) (R122 : List RTok)
    (hV : ValidSeg (.mBR, ((.z3, n23) :: L24), (.r00 :: R122))) :
    let s : SegState := (.mBR, ((.z3, n23) :: L24), (.r00 :: R122))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R122 with _ | ⟨tok122, R123⟩
  · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hLf with hcur | hLf
        · rcases hcur with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          try cases hr1; all_goals (first | rfl | cases hM)
        · rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok122
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r01 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r01 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r01 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r01 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r02 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r02 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r02 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r02 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R123 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R123 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r20 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r20 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r20 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r20 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R123 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R123 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r31 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r31 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r31 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r31 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R123 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r50 :: R123), ?_, Or.inl ⟨(.mAL, (.z0, 0) :: (.z2, n23) :: L24, .r50 :: R123), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r50 ((qR R123))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r50 ((qR R123))) = true := by
          generalize qR R123 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_9 (n23 : ℕ) (L24 : List LRec) (R122 : List RTok)
    (hV : ValidSeg (.mBR, ((.z3, n23) :: L24), (.r01 :: R122))) :
    let s : SegState := (.mBR, ((.z3, n23) :: L24), (.r01 :: R122))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R122 with _ | ⟨tok136, R137⟩
  · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, _⟩⟩
      have hok : (modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hLf with hcur | hLf
        · rcases hcur with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          try cases hr1; all_goals (first | rfl | cases hM)
        · rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          try cases hr1; all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok136
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r11 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r11 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r12 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r12 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r12 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r12 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qR R137 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r40 :: R137), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r40 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r40 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r40 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z1, 0) :: (.z2, n23) :: L24, .r31 :: R137), ?_, Or.inl ⟨(.mDR, (.z1, 0) :: (.z2, n23) :: L24, .r31 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r31 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z1 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r31 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z1 .a0 (deltaL .z2 ac (ql))) = .ql20 ∧ (lStepOk .z2 ac (ql) && lStepOk .z1 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z1 .a0 (deltaL .z2 ac (ql))) = .ql20 ∧ (lStepOk .z2 ac (ql) && lStepOk .z1 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, ⟨hr2, hR⟩⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R137 = qr at *
      cases qr; all_goals (try cases hr2); all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z1, 0) :: (.z2, n23) :: L24, .r50 :: R137), ?_, Or.inl ⟨(.mDR, (.z1, 0) :: (.z2, n23) :: L24, .r50 :: R137), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, ⟨hr2, hR⟩⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r50 ((qR R137))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z1 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r50 ((qR R137))) = true := by
          generalize qR R137 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z1 .a0 (deltaL .z2 ac (ql))) = .ql20 ∧ (lStepOk .z2 ac (ql) && lStepOk .z1 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z1 .a0 (deltaL .z2 ac (ql))) = .ql20 ∧ (lStepOk .z2 ac (ql) && lStepOk .z1 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr2); all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sub_mBR_10 (n23 : ℕ) (L24 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, ((.z3, n23) :: L24), R)) :
    let s : SegState := (.mBR, ((.z3, n23) :: L24), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R122⟩
  · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, []), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      have hok : (modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (.qr0) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) = true := by
        generalize qL L24 = ql at *
        generalize aClass n23 = ac at *
        have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
          cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
          all_goals (first | exact (Or.inl rfl) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
        rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases hM
        · rcases hLf with ⟨hqi, hqo, hbl⟩
          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
          first | rfl | cases hM
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, trivial⟩
  · cases tok2
    · exact step_sub_mBR_8 n23 L24 R122 hV
    · exact step_sub_mBR_9 n23 L24 R122 hV
    · refine ⟨evalCfg (.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R122), ?_, Or.inl ⟨(.mCR, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · exact drain_mBR_r10 (((.z3, n23) :: L24)) R122 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R122 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R122 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R122), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r00 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r00 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r00 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R122 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z3, n23) :: L24)) = ql_top at hM
      generalize qR R122 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R122), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r10 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r10 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r10 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r11 :: R122), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r11 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r11 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r11 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R122 = qr at *
      generalize qL L24 = ql at *
      generalize aClass n23 = ac at *
      have hLf : ((deltaL .z3 ac (ql) = .ql9) ∨ (deltaL .z3 ac (ql) = .ql8)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R122), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z2, n23) :: L24, .r30 :: R122), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24)))) (deltaR .r30 ((qR R122))) && (lStepOk .z2 (aClass n23) ((qL L24)) && lStepOk .z0 .a0 (deltaL .z2 (aClass n23) ((qL L24))))) && rStepOk .r30 ((qR R122))) = true := by
          generalize qR R122 = qr at *
          generalize qL L24 = ql at *
          generalize aClass n23 = ac at *
          have hLf : ((deltaL .z3 ac (ql) = .ql9 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql15 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true) ∨ (deltaL .z3 ac (ql) = .ql8 ∧ (deltaL .z0 .a0 (deltaL .z2 ac (ql))) = .ql14 ∧ (lStepOk .z2 ac (ql) && lStepOk .z0 .a0 (deltaL .z2 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩

theorem step_sound_mBR (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mBR, L, R)) :
    let s : SegState := (.mBR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n23⟩, L24⟩
  · exact step_sub_mBR_0 R hV
  · cases s1
    · exact step_sub_mBR_3 n23 L24 R hV
    · exact step_sub_mBR_4 n23 L24 R hV
    · exact step_sub_mBR_7 n23 L24 R hV
    · exact step_sub_mBR_10 n23 L24 R hV

theorem step_sub_mCR_0 (L : List LRec)
    (hV : ValidSeg (.mCR, L, [])) :
    let s : SegState := (.mCR, L, [])
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n161⟩, L162⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n161) :: L162, []), ?_, Or.inl ⟨(.mDR, (.z1, n161) :: L162, []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : (modeOk .mDR (deltaL .z1 (aClass n161) ((qL L162))) (.qr0) && lStepOk .z1 (aClass n161) ((qL L162))) = true := by
          generalize qL L162 = ql at *
          generalize aClass n161 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            first | rfl | cases hM
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              first | rfl | cases hM
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases hM
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  first | rfl | cases hM
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, trivial⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L162 = ql at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L162 = ql at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L162 = ql at *
      generalize aClass n161 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_1 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r00 :: R169))) :
    let s : SegState := (.mCR, L, (.r00 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n170⟩, L171⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R169 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mBR, (.z3, n170) :: L171, R169), ?_, Or.inl ⟨(.mBR, (.z3, n170) :: L171, R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mBR (deltaL .z3 (aClass n170) ((qL L171))) ((qR R169)) && lStepOk .z3 (aClass n170) ((qL L171))) = true := by
          generalize qR R169 = qr at *
          generalize qL L171 = ql at *
          generalize aClass n170 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z3 ac (ql)) = .ql9 ∧ lStepOk .z3 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z3 ac (ql)) = .ql9 ∧ lStepOk .z3 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z3 ac (ql)) = .ql8 ∧ lStepOk .z3 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z3 ac (ql)) = .ql8 ∧ lStepOk .z3 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, hR⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L171 = ql at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L171 = ql at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L171 = ql at *
      generalize aClass n170 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_2 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r01 :: R169))) :
    let s : SegState := (.mCR, L, (.r01 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n179⟩, L180⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R169 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨(encLeft ((.z2, n179) :: L180)) {{1}}> ((1 : Fin 2) >> encRight R169), ?_, Or.inr (by simp only [Turing.ListBlank.head_cons]; rfl)⟩
      simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L180 = ql at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L180 = ql at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L180 = ql at *
      generalize aClass n179 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_3 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r10 :: R169))) :
    let s : SegState := (.mCR, L, (.r10 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n189⟩, L190⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R169 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n189) :: L190, .r00 :: R169), ?_, Or.inl ⟨(.mDR, (.z1, n189) :: L190, .r00 :: R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aClass n189) ((qL L190))) (deltaR .r00 ((qR R169))) && lStepOk .z1 (aClass n189) ((qL L190))) && rStepOk .r00 ((qR R169))) = true := by
          generalize qR R169 = qr at *
          generalize qL L190 = ql at *
          generalize aClass n189 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L190 = ql at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L190 = ql at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L190 = ql at *
      generalize aClass n189 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_4 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r11 :: R169))) :
    let s : SegState := (.mCR, L, (.r11 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n198⟩, L199⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R169 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n198) :: L199, .r01 :: R169), ?_, Or.inl ⟨(.mDR, (.z1, n198) :: L199, .r01 :: R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aClass n198) ((qL L199))) (deltaR .r01 ((qR R169))) && lStepOk .z1 (aClass n198) ((qL L199))) && rStepOk .r01 ((qR R169))) = true := by
          generalize qR R169 = qr at *
          generalize qL L199 = ql at *
          generalize aClass n198 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L199 = ql at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L199 = ql at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L199 = ql at *
      generalize aClass n198 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_5 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r12 :: R169))) :
    let s : SegState := (.mCR, L, (.r12 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n207⟩, L208⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R169 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n207) :: L208, .r02 :: R169), ?_, Or.inl ⟨(.mDR, (.z1, n207) :: L208, .r02 :: R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aClass n207) ((qL L208))) (deltaR .r02 ((qR R169))) && lStepOk .z1 (aClass n207) ((qL L208))) && rStepOk .r02 ((qR R169))) = true := by
          generalize qR R169 = qr at *
          generalize qL L208 = ql at *
          generalize aClass n207 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L208 = ql at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L208 = ql at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L208 = ql at *
      generalize aClass n207 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_6 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r20 :: R169))) :
    let s : SegState := (.mCR, L, (.r20 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n216⟩, L217⟩
  · refine ⟨evalCfg (.mDR, [], .r10 :: R169), ?_, Or.inl ⟨(.mDR, [], .r10 :: R169), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mDR (.ql0) (deltaR .r10 ((qR R169))) && rStepOk .r10 ((qR R169))) = true := by
        generalize qR R169 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n216) :: L217, .r10 :: R169), ?_, Or.inl ⟨(.mDR, (.z1, n216) :: L217, .r10 :: R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aClass n216) ((qL L217))) (deltaR .r10 ((qR R169))) && lStepOk .z1 (aClass n216) ((qL L217))) && rStepOk .r10 ((qR R169))) = true := by
          generalize qR R169 = qr at *
          generalize qL L217 = ql at *
          generalize aClass n216 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L217 = ql at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L217 = ql at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L217 = ql at *
      generalize aClass n216 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_7 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r21 :: R169))) :
    let s : SegState := (.mCR, L, (.r21 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n225⟩, L226⟩
  · refine ⟨evalCfg (.mDR, [], .r11 :: R169), ?_, Or.inl ⟨(.mDR, [], .r11 :: R169), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mDR (.ql0) (deltaR .r11 ((qR R169))) && rStepOk .r11 ((qR R169))) = true := by
        generalize qR R169 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n225) :: L226, .r11 :: R169), ?_, Or.inl ⟨(.mDR, (.z1, n225) :: L226, .r11 :: R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aClass n225) ((qL L226))) (deltaR .r11 ((qR R169))) && lStepOk .z1 (aClass n225) ((qL L226))) && rStepOk .r11 ((qR R169))) = true := by
          generalize qR R169 = qr at *
          generalize qL L226 = ql at *
          generalize aClass n225 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L226 = ql at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L226 = ql at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L226 = ql at *
      generalize aClass n225 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_8 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r22 :: R169))) :
    let s : SegState := (.mCR, L, (.r22 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n234⟩, L235⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R169 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n234) :: L235, .r12 :: R169), ?_, Or.inl ⟨(.mDR, (.z1, n234) :: L235, .r12 :: R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aClass n234) ((qL L235))) (deltaR .r12 ((qR R169))) && lStepOk .z1 (aClass n234) ((qL L235))) && rStepOk .r12 ((qR R169))) = true := by
          generalize qR R169 = qr at *
          generalize qL L235 = ql at *
          generalize aClass n234 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L235 = ql at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L235 = ql at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L235 = ql at *
      generalize aClass n234 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_9 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r30 :: R169))) :
    let s : SegState := (.mCR, L, (.r30 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n243⟩, L244⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R169 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n243) :: L244, .r20 :: R169), ?_, Or.inl ⟨(.mDR, (.z1, n243) :: L244, .r20 :: R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aClass n243) ((qL L244))) (deltaR .r20 ((qR R169))) && lStepOk .z1 (aClass n243) ((qL L244))) && rStepOk .r20 ((qR R169))) = true := by
          generalize qR R169 = qr at *
          generalize qL L244 = ql at *
          generalize aClass n243 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L244 = ql at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L244 = ql at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L244 = ql at *
      generalize aClass n243 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mCR_10 (L : List LRec) (R169 : List RTok)
    (hV : ValidSeg (.mCR, L, (.r40 :: R169))) :
    let s : SegState := (.mCR, L, (.r40 :: R169))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n253⟩, L254⟩
  · refine ⟨evalCfg (.mDR, [], .r30 :: R169), ?_, Or.inl ⟨(.mDR, [], .r30 :: R169), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mDR (.ql0) (deltaR .r30 ((qR R169))) && rStepOk .r30 ((qR R169))) = true := by
        generalize qR R169 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbr0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mDR, (.z1, n253) :: L254, .r30 :: R169), ?_, Or.inl ⟨(.mDR, (.z1, n253) :: L254, .r30 :: R169), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z1 (aClass n253) ((qL L254))) (deltaR .r30 ((qR R169))) && lStepOk .z1 (aClass n253) ((qL L254))) && rStepOk .r30 ((qR R169))) = true := by
          generalize qR R169 = qr at *
          generalize qL L254 = ql at *
          generalize aClass n253 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L254 = ql at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L254 = ql at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L254 = ql at *
      generalize aClass n253 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sound_mCR (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mCR, L, R)) :
    let s : SegState := (.mCR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R169⟩
  · exact step_sub_mCR_0 L hV
  · cases tok2
    · exact step_sub_mCR_1 L R169 hV
    · exact step_sub_mCR_2 L R169 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R169 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · exact step_sub_mCR_3 L R169 hV
    · exact step_sub_mCR_4 L R169 hV
    · exact step_sub_mCR_5 L R169 hV
    · exact step_sub_mCR_6 L R169 hV
    · exact step_sub_mCR_7 L R169 hV
    · exact step_sub_mCR_8 L R169 hV
    · exact step_sub_mCR_9 L R169 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R169 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · exact step_sub_mCR_10 L R169 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R169 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mDR_0 (L : List LRec)
    (hV : ValidSeg (.mDR, L, [])) :
    let s : SegState := (.mDR, L, [])
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n262⟩, L263⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n262) :: L263, .r00 :: []), ?_, Or.inl ⟨(.mALt, (.z0, n262) :: L263, .r00 :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n262) ((qL L263))) (deltaR .r00 (.qr0)) && lStepOk .z0 (aClass n262) ((qL L263))) && rStepOk .r00 (.qr0)) = true := by
          generalize qL L263 = ql at *
          generalize aClass n262 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23 ∧ (deltaL .z0 ac (ql)) = .ql23 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases hM
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases hM
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases hM
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases hM
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases hM
                    · rcases hLf with hcur | hLf
                      · rcases hcur with ⟨hqi, hqo, hbl⟩
                        rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                        first | rfl | cases hM
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases hM
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases hM
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              first | rfl | cases hM
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases hM
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                first | rfl | cases hM
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n262) :: L263, .r00 :: []), ?_, Or.inl ⟨(.mAL, (.z0, n262) :: L263, .r00 :: []), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n262) ((qL L263))) (deltaR .r00 (.qr0)) && lStepOk .z0 (aClass n262) ((qL L263))) && rStepOk .r00 (.qr0)) = true := by
          generalize qL L263 = ql at *
          generalize aClass n262 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            first | rfl | cases hM
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              first | rfl | cases hM
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                first | rfl | cases hM
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases hM
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  first | rfl | cases hM
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, trivial⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L263 = ql at *
      generalize aClass n262 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L263 = ql at *
      generalize aClass n262 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_1 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r00 :: R270))) :
    let s : SegState := (.mDR, L, (.r00 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n271⟩, L272⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n271) :: L272, .r01 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n271) :: L272, .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n271) ((qL L272))) (deltaR .r01 ((qR R270))) && lStepOk .z0 (aClass n271) ((qL L272))) && rStepOk .r01 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L272 = ql at *
          generalize aClass n271 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23 ∧ (deltaL .z0 ac (ql)) = .ql23 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql18 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql17 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rcases hcur with ⟨hqi, hqo, hbl⟩
                        rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                        cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                      · rcases hLf with hcur | hLf
                        · rcases hcur with ⟨hqi, hqo, hbl⟩
                          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                        · rcases hLf with hcur | hLf
                          · rcases hcur with ⟨hqi, hqo, hbl⟩
                            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                            · rcases hLf with hcur | hLf
                              · rcases hcur with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n271) :: L272, .r01 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n271) :: L272, .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n271) ((qL L272))) (deltaR .r01 ((qR R270))) && lStepOk .z0 (aClass n271) ((qL L272))) && rStepOk .r01 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L272 = ql at *
          generalize aClass n271 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L272 = ql at *
      generalize aClass n271 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L272 = ql at *
      generalize aClass n271 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_2 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r01 :: R270))) :
    let s : SegState := (.mDR, L, (.r01 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n280⟩, L281⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n280) :: L281, .r02 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n280) :: L281, .r02 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n280) ((qL L281))) (deltaR .r02 ((qR R270))) && lStepOk .z0 (aClass n280) ((qL L281))) && rStepOk .r02 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L281 = ql at *
          generalize aClass n280 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql18 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql17 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rcases hcur with ⟨hqi, hqo, hbl⟩
                          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                        · rcases hLf with hcur | hLf
                          · rcases hcur with ⟨hqi, hqo, hbl⟩
                            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                          · rcases hLf with hcur | hLf
                            · rw [hcur] at hM
                              cases qr; all_goals (try cases hr1); all_goals (cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n280) :: L281, .r02 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n280) :: L281, .r02 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n280) ((qL L281))) (deltaR .r02 ((qR R270))) && lStepOk .z0 (aClass n280) ((qL L281))) && rStepOk .r02 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L281 = ql at *
          generalize aClass n280 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L281 = ql at *
      generalize aClass n280 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L281 = ql at *
      generalize aClass n280 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_3 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r02 :: R270))) :
    let s : SegState := (.mDR, L, (.r02 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n289⟩, L290⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R270 = qr at *
      generalize qL L290 = ql at *
      generalize aClass n289 = ac at *
      have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13)))))))))))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rw [hLf] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mCR, (.z0, ((n289 + 1) + 1)) :: L290, .r01 :: R270), ?_, Or.inl ⟨(.mCR, (.z0, ((n289 + 1) + 1)) :: L290, .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aSucc (aSucc (aClass n289))) ((qL L290))) (deltaR .r01 ((qR R270))) && lStepOk .z0 (aSucc (aSucc (aClass n289))) ((qL L290))) && rStepOk .r01 ((qR R270))) = true := by
          generalize qR R270 = qr at *
          generalize qL L290 = ql at *
          generalize aClass n289 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 (aSucc (aSucc ac)) (ql)) = .ql12 ∧ lStepOk .z0 (aSucc (aSucc ac)) (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 (aSucc (aSucc ac)) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc (aSucc ac)) (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 (aSucc (aSucc ac)) (ql)) = .ql13 ∧ lStepOk .z0 (aSucc (aSucc ac)) (ql) = true))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L290 = ql at *
      generalize aClass n289 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L290 = ql at *
      generalize aClass n289 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_4 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r10 :: R270))) :
    let s : SegState := (.mDR, L, (.r10 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n298⟩, L299⟩
  · refine ⟨evalCfg (.mAL, [], .r00 :: .r00 :: R270), ?_, Or.inl ⟨(.mAL, [], .r00 :: .r00 :: R270), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .r00 (deltaR .r00 ((qR R270)))) && (rStepOk .r00 ((qR R270)) && rStepOk .r00 (deltaR .r00 ((qR R270))))) = true := by
        generalize qR R270 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n298) :: L299, .r00 :: .r00 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n298) :: L299, .r00 :: .r00 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n298) ((qL L299))) (deltaR .r00 (deltaR .r00 ((qR R270)))) && lStepOk .z0 (aClass n298) ((qL L299))) && (rStepOk .r00 ((qR R270)) && rStepOk .r00 (deltaR .r00 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L299 = ql at *
          generalize aClass n298 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql6 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql7 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql22 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with hcur | hLf
                    · rcases hcur with ⟨hqi, hqo, hbl⟩
                      rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                      cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n298) :: L299, .r00 :: .r00 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n298) :: L299, .r00 :: .r00 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n298) ((qL L299))) (deltaR .r00 (deltaR .r00 ((qR R270)))) && lStepOk .z0 (aClass n298) ((qL L299))) && (rStepOk .r00 ((qR R270)) && rStepOk .r00 (deltaR .r00 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L299 = ql at *
          generalize aClass n298 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L299 = ql at *
      generalize aClass n298 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L299 = ql at *
      generalize aClass n298 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_5 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r11 :: R270))) :
    let s : SegState := (.mDR, L, (.r11 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n307⟩, L308⟩
  · refine ⟨evalCfg (.mAL, [], .r00 :: .r01 :: R270), ?_, Or.inl ⟨(.mAL, [], .r00 :: .r01 :: R270), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .r00 (deltaR .r01 ((qR R270)))) && (rStepOk .r01 ((qR R270)) && rStepOk .r00 (deltaR .r01 ((qR R270))))) = true := by
        generalize qR R270 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n307) :: L308, .r00 :: .r01 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n307) :: L308, .r00 :: .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n307) ((qL L308))) (deltaR .r00 (deltaR .r01 ((qR R270)))) && lStepOk .z0 (aClass n307) ((qL L308))) && (rStepOk .r01 ((qR R270)) && rStepOk .r00 (deltaR .r01 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L308 = ql at *
          generalize aClass n307 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 ac (ql)) = .ql3 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql6 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql7 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql22 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with hcur | hLf
                    · rcases hcur with ⟨hqi, hqo, hbl⟩
                      rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                      cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n307) :: L308, .r00 :: .r01 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n307) :: L308, .r00 :: .r01 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n307) ((qL L308))) (deltaR .r00 (deltaR .r01 ((qR R270)))) && lStepOk .z0 (aClass n307) ((qL L308))) && (rStepOk .r01 ((qR R270)) && rStepOk .r00 (deltaR .r01 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L308 = ql at *
          generalize aClass n307 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L308 = ql at *
      generalize aClass n307 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L308 = ql at *
      generalize aClass n307 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_6 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r12 :: R270))) :
    let s : SegState := (.mDR, L, (.r12 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n316⟩, L317⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n316) :: L317, .r00 :: .r02 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n316) :: L317, .r00 :: .r02 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n316) ((qL L317))) (deltaR .r00 (deltaR .r02 ((qR R270)))) && lStepOk .z0 (aClass n316) ((qL L317))) && (rStepOk .r02 ((qR R270)) && rStepOk .r00 (deltaR .r02 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L317 = ql at *
          generalize aClass n316 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql6 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql7 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql22 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with hcur | hLf
                    · rcases hcur with ⟨hqi, hqo, hbl⟩
                      rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                      cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rcases hLf with hcur | hLf
                            · rw [hcur] at hM
                              cases qr; all_goals (try cases hr1); all_goals (cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rw [hLf] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n316) :: L317, .r00 :: .r02 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n316) :: L317, .r00 :: .r02 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n316) ((qL L317))) (deltaR .r00 (deltaR .r02 ((qR R270)))) && lStepOk .z0 (aClass n316) ((qL L317))) && (rStepOk .r02 ((qR R270)) && rStepOk .r00 (deltaR .r02 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L317 = ql at *
          generalize aClass n316 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L317 = ql at *
      generalize aClass n316 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L317 = ql at *
      generalize aClass n316 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_7 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r20 :: R270))) :
    let s : SegState := (.mDR, L, (.r20 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n325⟩, L326⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n325) :: L326, .r00 :: .r10 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n325) :: L326, .r00 :: .r10 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n325) ((qL L326))) (deltaR .r00 (deltaR .r10 ((qR R270)))) && lStepOk .z0 (aClass n325) ((qL L326))) && (rStepOk .r10 ((qR R270)) && rStepOk .r00 (deltaR .r10 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L326 = ql at *
          generalize aClass n325 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql18 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql17 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rcases hcur with ⟨hqi, hqo, hbl⟩
                          rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                          cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                        · rcases hLf with hcur | hLf
                          · rcases hcur with ⟨hqi, hqo, hbl⟩
                            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                          · rcases hLf with hcur | hLf
                            · rw [hcur] at hM
                              cases qr; all_goals (try cases hr1); all_goals (cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n325) :: L326, .r00 :: .r10 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n325) :: L326, .r00 :: .r10 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n325) ((qL L326))) (deltaR .r00 (deltaR .r10 ((qR R270)))) && lStepOk .z0 (aClass n325) ((qL L326))) && (rStepOk .r10 ((qR R270)) && rStepOk .r00 (deltaR .r10 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L326 = ql at *
          generalize aClass n325 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L326 = ql at *
      generalize aClass n325 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L326 = ql at *
      generalize aClass n325 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_8 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r30 :: R270))) :
    let s : SegState := (.mDR, L, (.r30 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n336⟩, L337⟩
  · refine ⟨evalCfg (.mAL, [], .r00 :: .r20 :: R270), ?_, Or.inl ⟨(.mAL, [], .r00 :: .r20 :: R270), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      have hok : (modeOk .mAL (.ql0) (deltaR .r00 (deltaR .r20 ((qR R270)))) && (rStepOk .r20 ((qR R270)) && rStepOk .r00 (deltaR .r20 ((qR R270))))) = true := by
        generalize qR R270 = qr at *
        cases qr; all_goals (try cases hr1)
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, ⟨hbr0, hbr1⟩⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, trivial, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
  · cases s1
    · refine ⟨evalCfg (.mALt, (.z0, n336) :: L337, .r00 :: .r20 :: R270), ?_, Or.inl ⟨(.mALt, (.z0, n336) :: L337, .r00 :: .r20 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n336) ((qL L337))) (deltaR .r00 (deltaR .r20 ((qR R270)))) && lStepOk .z0 (aClass n336) ((qL L337))) && (rStepOk .r20 ((qR R270)) && rStepOk .r00 (deltaR .r20 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L337 = ql at *
          generalize aClass n336 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql3 ∧ (deltaL .z0 ac (ql)) = .ql3 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql6 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql7 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql22 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))))))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with hcur | hLf
                    · rcases hcur with ⟨hqi, hqo, hbl⟩
                      rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                      cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rcases hLf with hcur | hLf
                            · rcases hcur with ⟨hqi, hqo, hbl⟩
                              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                            · rcases hLf with hcur | hLf
                              · rw [hcur] at hM
                                cases qr; all_goals (try cases hr1); all_goals (cases hM)
                              · rcases hLf with ⟨hqi, hqo, hbl⟩
                                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n336) :: L337, .r00 :: .r20 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n336) :: L337, .r00 :: .r20 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n336) ((qL L337))) (deltaR .r00 (deltaR .r20 ((qR R270)))) && lStepOk .z0 (aClass n336) ((qL L337))) && (rStepOk .r20 ((qR R270)) && rStepOk .r00 (deltaR .r20 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L337 = ql at *
          generalize aClass n336 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L337 = ql at *
      generalize aClass n336 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L337 = ql at *
      generalize aClass n336 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_9 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r31 :: R270))) :
    let s : SegState := (.mDR, L, (.r31 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n345⟩, L346⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R270 = qr at *
      generalize qL L346 = ql at *
      generalize aClass n345 = ac at *
      have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13)))))))))))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rw [hLf] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, (.z0, n345) :: L346, .r00 :: .r21 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n345) :: L346, .r00 :: .r21 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n345) ((qL L346))) (deltaR .r00 (deltaR .r21 ((qR R270)))) && lStepOk .z0 (aClass n345) ((qL L346))) && (rStepOk .r21 ((qR R270)) && rStepOk .r00 (deltaR .r21 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L346 = ql at *
          generalize aClass n345 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L346 = ql at *
      generalize aClass n345 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L346 = ql at *
      generalize aClass n345 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mDR_10 (L : List LRec) (R270 : List RTok)
    (hV : ValidSeg (.mDR, L, (.r50 :: R270))) :
    let s : SegState := (.mDR, L, (.r50 :: R270))
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n355⟩, L356⟩
  · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
    generalize qR R270 = qr at *
    cases qr; all_goals (try cases hr1)
    all_goals (cases hM)
  · cases s1
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
      generalize qR R270 = qr at *
      generalize qL L356 = ql at *
      generalize aClass n355 = ac at *
      have hLf : ((deltaL .z0 ac (ql) = .ql3) ∨ ((deltaL .z0 ac (ql) = .ql15) ∨ ((deltaL .z0 ac (ql) = .ql14) ∨ ((deltaL .z0 ac (ql) = .ql6) ∨ ((deltaL .z0 ac (ql) = .ql7) ∨ ((deltaL .z0 ac (ql) = .ql22) ∨ ((deltaL .z0 ac (ql) = .ql23) ∨ ((deltaL .z0 ac (ql) = .ql18) ∨ ((deltaL .z0 ac (ql) = .ql17) ∨ ((deltaL .z0 ac (ql) = .ql12) ∨ ((deltaL .z0 ac (ql) = .ql16) ∨ (deltaL .z0 ac (ql) = .ql13)))))))))))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr (Or.inl rfl))) | exact (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rcases hLf with hcur | hLf
          · rw [hcur] at hM
            cases qr; all_goals (try cases hr1); all_goals (cases hM)
          · rcases hLf with hcur | hLf
            · rw [hcur] at hM
              cases qr; all_goals (try cases hr1); all_goals (cases hM)
            · rcases hLf with hcur | hLf
              · rw [hcur] at hM
                cases qr; all_goals (try cases hr1); all_goals (cases hM)
              · rcases hLf with hcur | hLf
                · rw [hcur] at hM
                  cases qr; all_goals (try cases hr1); all_goals (cases hM)
                · rcases hLf with hcur | hLf
                  · rw [hcur] at hM
                    cases qr; all_goals (try cases hr1); all_goals (cases hM)
                  · rcases hLf with hcur | hLf
                    · rw [hcur] at hM
                      cases qr; all_goals (try cases hr1); all_goals (cases hM)
                    · rcases hLf with hcur | hLf
                      · rw [hcur] at hM
                        cases qr; all_goals (try cases hr1); all_goals (cases hM)
                      · rcases hLf with hcur | hLf
                        · rw [hcur] at hM
                          cases qr; all_goals (try cases hr1); all_goals (cases hM)
                        · rcases hLf with hcur | hLf
                          · rw [hcur] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
                          · rw [hLf] at hM
                            cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · refine ⟨evalCfg (.mAL, (.z0, n355) :: L356, .r00 :: .r40 :: R270), ?_, Or.inl ⟨(.mAL, (.z0, n355) :: L356, .r00 :: .r40 :: R270), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n355) ((qL L356))) (deltaR .r00 (deltaR .r40 ((qR R270)))) && lStepOk .z0 (aClass n355) ((qL L356))) && (rStepOk .r40 ((qR R270)) && rStepOk .r00 (deltaR .r40 ((qR R270))))) = true := by
          generalize qR R270 = qr at *
          generalize qL L356 = ql at *
          generalize aClass n355 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z1 ac (ql) = .ql19 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L356 = ql at *
      generalize aClass n355 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L356 = ql at *
      generalize aClass n355 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sound_mDR (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mDR, L, R)) :
    let s : SegState := (.mDR, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R270⟩
  · exact step_sub_mDR_0 L hV
  · cases tok2
    · exact step_sub_mDR_1 L R270 hV
    · exact step_sub_mDR_2 L R270 hV
    · exact step_sub_mDR_3 L R270 hV
    · exact step_sub_mDR_4 L R270 hV
    · exact step_sub_mDR_5 L R270 hV
    · exact step_sub_mDR_6 L R270 hV
    · exact step_sub_mDR_7 L R270 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R270 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R270 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · exact step_sub_mDR_8 L R270 hV
    · exact step_sub_mDR_9 L R270 hV
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (L) = ql_top at hM
      generalize qR R270 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · exact step_sub_mDR_10 L R270 hV

theorem step_sound_mAL (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mAL, L, R)) :
    let s : SegState := (.mAL, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n363⟩, L364⟩
  · refine ⟨evalCfg (.mBR, (.z0, 0) :: [], R), ?_, Or.inl ⟨(.mBR, (.z0, 0) :: [], R), ?_, rfl⟩⟩
    · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
      execute
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, _, hR⟩
      have hok : (modeOk .mBR (deltaL .z0 .a0 (.ql0)) ((qR R)) && lStepOk .z0 .a0 (.ql0)) = true := by
        generalize qR R = qr at *
        cases qr
        all_goals (first | rfl | cases hM)
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hm_out, hbl0⟩
      simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
      exact ⟨hm_out, ⟨hbl0, trivial⟩, hR⟩
  · cases s1
    · refine ⟨evalCfg (.mBR, (.z0, (n363 + 1)) :: L364, R), ?_, Or.inl ⟨(.mBR, (.z0, (n363 + 1)) :: L364, R), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, hR⟩
        have hok : (modeOk .mBR (deltaL .z0 (aSucc (aClass n363)) ((qL L364))) ((qR R)) && lStepOk .z0 (aSucc (aClass n363)) ((qL L364))) = true := by
          generalize qR R = qr at *
          generalize qL L364 = ql at *
          generalize aClass n363 = ac at *
          have hLf : ((deltaL .z0 ac (ql) = .ql15 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql11 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql14 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql11 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql23 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql2 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql12 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql5 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ ((deltaL .z0 ac (ql) = .ql16 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql5 ∧ lStepOk .z0 (aSucc ac) (ql) = true) ∨ (deltaL .z0 ac (ql) = .ql13 ∧ (deltaL .z0 (aSucc ac) (ql)) = .ql5 ∧ lStepOk .z0 (aSucc ac) (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbl0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, hR⟩
    · refine ⟨evalCfg (.mBR, (.z0, 0) :: (.z0, n363) :: L364, R), ?_, Or.inl ⟨(.mBR, (.z0, 0) :: (.z0, n363) :: L364, R), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, hR⟩
        have hok : (modeOk .mBR (deltaL .z0 .a0 (deltaL .z0 (aClass n363) ((qL L364)))) ((qR R)) && (lStepOk .z0 (aClass n363) ((qL L364)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n363) ((qL L364))))) = true := by
          generalize qR R = qr at *
          generalize qL L364 = ql at *
          generalize aClass n363 = ac at *
          have hLf : ((deltaL .z1 ac (ql) = .ql20 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z1 ac (ql) = .ql21 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, ⟨hbl0, hbl1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, hR⟩
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L364 = ql at *
      generalize aClass n363 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L364 = ql at *
      generalize aClass n363 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_0 (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: []), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: []), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R374⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, 0) :: [])) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mAL, [], .r20 :: R374), ?_, Or.inl ⟨(.mAL, [], .r20 :: R374), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mAL (.ql0) (deltaR .r20 ((qR R374))) && rStepOk .r20 ((qR R374))) = true := by
          generalize qR R374 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R374 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R374 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R374 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: [])) = ql_top at hM
      generalize qR R374 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_1 (n387 : ℕ) (L388 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: ((.z0, n387) :: L388)), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: ((.z0, n387) :: L388)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R389⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mALt, (.z0, n387) :: L388, .r20 :: R389), ?_, Or.inl ⟨(.mALt, (.z0, n387) :: L388, .r20 :: R389), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n387) ((qL L388))) (deltaR .r20 ((qR R389))) && lStepOk .z0 (aClass n387) ((qL L388))) && rStepOk .r20 ((qR R389))) = true := by
          generalize qR R389 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql23 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22 ∧ (deltaL .z0 ac (ql)) = .ql16 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) | exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with hcur | hLf
                · rcases hcur with ⟨hqi, hqo, hbl⟩
                  rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                  cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                · rcases hLf with hcur | hLf
                  · rcases hcur with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
                  · rcases hLf with ⟨hqi, hqo, hbl⟩
                    rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                    cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R389 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22) ∨ (deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rw [hLf] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R389 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22) ∨ (deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rw [hLf] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R389 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql7) ∨ ((deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql22) ∨ (deltaL .z0 .a0 (deltaL .z0 ac (ql)) = .ql6))) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr (Or.inl rfl)) | exact (Or.inr (Or.inr rfl)) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rcases hLf with hcur | hLf
        · rw [hcur] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
        · rw [hLf] at hM
          cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z0, n387) :: L388))) = ql_top at hM
      generalize qR R389 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_2 (n387 : ℕ) (L388 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: ((.z1, n387) :: L388)), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: ((.z1, n387) :: L388)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R404⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mAL, (.z0, n387) :: L388, .r20 :: R404), ?_, Or.inl ⟨(.mAL, (.z0, n387) :: L388, .r20 :: R404), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n387) ((qL L388))) (deltaR .r20 ((qR R404))) && lStepOk .z0 (aClass n387) ((qL L388))) && rStepOk .r20 ((qR R404))) = true := by
          generalize qR R404 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n387) :: L388, .r21 :: R404), ?_, Or.inl ⟨(.mAL, (.z0, n387) :: L388, .r21 :: R404), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n387) ((qL L388))) (deltaR .r21 ((qR R404))) && lStepOk .z0 (aClass n387) ((qL L388))) && rStepOk .r21 ((qR R404))) = true := by
          generalize qR R404 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R404 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : (deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, n387) :: L388, .r40 :: R404), ?_, Or.inl ⟨(.mAL, (.z0, n387) :: L388, .r40 :: R404), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n387) ((qL L388))) (deltaR .r40 ((qR R404))) && lStepOk .z0 (aClass n387) ((qL L388))) && rStepOk .r40 ((qR R404))) = true := by
          generalize qR R404 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z1 ac (ql)) = .ql15 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z1, n387) :: L388))) = ql_top at hM
      generalize qR R404 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_3 (n387 : ℕ) (L388 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: ((.z2, n387) :: L388)), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: ((.z2, n387) :: L388)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R419⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mAL, (.z1, n387) :: L388, .r20 :: R419), ?_, Or.inl ⟨(.mAL, (.z1, n387) :: L388, .r20 :: R419), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z1 (aClass n387) ((qL L388))) (deltaR .r20 ((qR R419))) && lStepOk .z1 (aClass n387) ((qL L388))) && rStepOk .r20 ((qR R419))) = true := by
          generalize qR R419 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mAL, (.z1, n387) :: L388, .r21 :: R419), ?_, Or.inl ⟨(.mAL, (.z1, n387) :: L388, .r21 :: R419), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z1 (aClass n387) ((qL L388))) (deltaR .r21 ((qR R419))) && lStepOk .z1 (aClass n387) ((qL L388))) && rStepOk .r21 ((qR R419))) = true := by
          generalize qR R419 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R419 = qr at *
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      have hLf : ((deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql15) ∨ (deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql14)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z1, n387) :: L388, .r40 :: R419), ?_, Or.inl ⟨(.mAL, (.z1, n387) :: L388, .r40 :: R419), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z1 (aClass n387) ((qL L388))) (deltaR .r40 ((qR R419))) && lStepOk .z1 (aClass n387) ((qL L388))) && rStepOk .r40 ((qR R419))) = true := by
          generalize qR R419 = qr at *
          generalize qL L388 = ql at *
          generalize aClass n387 = ac at *
          have hLf : ((deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql15 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 .a0 (deltaL .z2 ac (ql)) = .ql14 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, 0) :: ((.z2, n387) :: L388))) = ql_top at hM
      generalize qR R419 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_4 (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, 0) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, 0) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L372 with _ | ⟨⟨s372, n387⟩, L388⟩
  · exact step_sub_mALt_0 R hV
  · cases s372
    · exact step_sub_mALt_1 n387 L388 R hV
    · exact step_sub_mALt_2 n387 L388 R hV
    · exact step_sub_mALt_3 n387 L388 R hV
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L388 = ql at *
      generalize aClass n387 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_5 (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (0 + 1)) :: []), R)) :
    let s : SegState := (.mALt, ((.z0, (0 + 1)) :: []), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R435⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, [], .r20 :: R435), ?_, Or.inl ⟨(.mCR, [], .r20 :: R435), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mCR (.ql0) (deltaR .r20 ((qR R435))) && rStepOk .r20 ((qR R435))) = true := by
          generalize qR R435 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, [], .r21 :: R435), ?_, Or.inl ⟨(.mCR, [], .r21 :: R435), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mCR (.ql0) (deltaR .r21 ((qR R435))) && rStepOk .r21 ((qR R435))) = true := by
          generalize qR R435 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R435 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mCR, [], .r40 :: R435), ?_, Or.inl ⟨(.mCR, [], .r40 :: R435), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mCR (.ql0) (deltaR .r40 ((qR R435))) && rStepOk .r40 ((qR R435))) = true := by
          generalize qR R435 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: [])) = ql_top at hM
      generalize qR R435 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_6 (n448 : ℕ) (L449 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (0 + 1)) :: ((.z0, n448) :: L449)), R)) :
    let s : SegState := (.mALt, ((.z0, (0 + 1)) :: ((.z0, n448) :: L449)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R450⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mCR, (.z0, n448) :: L449, .r20 :: R450), ?_, Or.inl ⟨(.mCR, (.z0, n448) :: L449, .r20 :: R450), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aClass n448) ((qL L449))) (deltaR .r20 ((qR R450))) && lStepOk .z0 (aClass n448) ((qL L449))) && rStepOk .r20 ((qR R450))) = true := by
          generalize qR R450 = qr at *
          generalize qL L449 = ql at *
          generalize aClass n448 = ac at *
          have hLf : ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, n448) :: L449, .r21 :: R450), ?_, Or.inl ⟨(.mCR, (.z0, n448) :: L449, .r21 :: R450), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aClass n448) ((qL L449))) (deltaR .r21 ((qR R450))) && lStepOk .z0 (aClass n448) ((qL L449))) && rStepOk .r21 ((qR R450))) = true := by
          generalize qR R450 = qr at *
          generalize qL L449 = ql at *
          generalize aClass n448 = ac at *
          have hLf : ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mCR, (.z0, n448) :: L449, .r22 :: R450), ?_, Or.inl ⟨(.mCR, (.z0, n448) :: L449, .r22 :: R450), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mCR (deltaL .z0 (aClass n448) ((qL L449))) (deltaR .r22 ((qR R450))) && lStepOk .z0 (aClass n448) ((qL L449))) && rStepOk .r22 ((qR R450))) = true := by
          generalize qR R450 = qr at *
          generalize qL L449 = ql at *
          generalize aClass n448 = ac at *
          have hLf : ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R450 = qr at *
      generalize qL L449 = ql at *
      generalize aClass n448 = ac at *
      have hLf : ((deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql17) ∨ (deltaL .z0 .a1 (deltaL .z0 ac (ql)) = .ql18)) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact (Or.inl rfl) | exact (Or.inr rfl) | cases hM)
      rcases hLf with hcur | hLf
      · rw [hcur] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
      · rw [hLf] at hM
        cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (0 + 1)) :: ((.z0, n448) :: L449))) = ql_top at hM
      generalize qR R450 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_7 (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (0 + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, (0 + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L372 with _ | ⟨⟨s372, n448⟩, L449⟩
  · exact step_sub_mALt_5 R hV
  · cases s372
    · exact step_sub_mALt_6 n448 L449 R hV
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L449 = ql at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L449 = ql at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L449 = ql at *
      generalize aClass n448 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_8 (n470 : ℕ) (L471 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471)), R)) :
    let s : SegState := (.mALt, ((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R474⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mALt, (.z0, n470) :: L471, .r00 :: .r30 :: R474), ?_, Or.inl ⟨(.mALt, (.z0, n470) :: L471, .r00 :: .r30 :: R474), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r30 ((qR R474)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r30 ((qR R474)) && rStepOk .r00 (deltaR .r30 ((qR R474))))) = true := by
          generalize qR R474 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mALt, (.z0, n470) :: L471, .r00 :: .r31 :: R474), ?_, Or.inl ⟨(.mALt, (.z0, n470) :: L471, .r00 :: .r31 :: R474), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r31 ((qR R474)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r31 ((qR R474)) && rStepOk .r00 (deltaR .r31 ((qR R474))))) = true := by
          generalize qR R474 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R474 = qr at *
      generalize qL L471 = ql at *
      generalize aClass n470 = ac at *
      have hLf : (deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mALt, (.z0, n470) :: L471, .r00 :: .r50 :: R474), ?_, Or.inl ⟨(.mALt, (.z0, n470) :: L471, .r00 :: .r50 :: R474), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mALt (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r50 ((qR R474)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r50 ((qR R474)) && rStepOk .r00 (deltaR .r50 ((qR R474))))) = true := by
          generalize qR R474 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z1 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr ⟨rfl, rfl, rfl⟩) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z1, n470) :: L471))) = ql_top at hM
      generalize qR R474 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_9 (n470 : ℕ) (L471 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471)), R)) :
    let s : SegState := (.mALt, ((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471)), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R489⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mAL, (.z0, n470) :: L471, .r00 :: .r30 :: R489), ?_, Or.inl ⟨(.mAL, (.z0, n470) :: L471, .r00 :: .r30 :: R489), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r30 ((qR R489)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r30 ((qR R489)) && rStepOk .r00 (deltaR .r30 ((qR R489))))) = true := by
          generalize qR R489 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · refine ⟨evalCfg (.mAL, (.z0, n470) :: L471, .r00 :: .r31 :: R489), ?_, Or.inl ⟨(.mAL, (.z0, n470) :: L471, .r00 :: .r31 :: R489), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r31 ((qR R489)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r31 ((qR R489)) && rStepOk .r00 (deltaR .r31 ((qR R489))))) = true := by
          generalize qR R489 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
      generalize qR R489 = qr at *
      generalize qL L471 = ql at *
      generalize aClass n470 = ac at *
      have hLf : (deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12) := by
        cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
        all_goals (first | exact rfl | cases hM)
      rw [hLf] at hM
      cases qr; all_goals (try cases hr1); all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mAL, (.z0, n470) :: L471, .r00 :: .r50 :: R489), ?_, Or.inl ⟨(.mAL, (.z0, n470) :: L471, .r00 :: .r50 :: R489), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mAL (deltaL .z0 (aClass n470) ((qL L471))) (deltaR .r00 (deltaR .r50 ((qR R489)))) && lStepOk .z0 (aClass n470) ((qL L471))) && (rStepOk .r50 ((qR R489)) && rStepOk .r00 (deltaR .r50 ((qR R489))))) = true := by
          generalize qR R489 = qr at *
          generalize qL L471 = ql at *
          generalize aClass n470 = ac at *
          have hLf : ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql15 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql14 ∧ lStepOk .z0 ac (ql) = true) ∨ ((deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql12 ∧ lStepOk .z0 ac (ql) = true) ∨ (deltaL .z0 .a2 (deltaL .z2 ac (ql)) = .ql12 ∧ (deltaL .z0 ac (ql)) = .ql13 ∧ lStepOk .z0 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, ⟨hbr0, hbr1⟩⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr1, ⟨hbr0, hR⟩⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((0 + 1) + 1)) :: ((.z2, n470) :: L471))) = ql_top at hM
      generalize qR R489 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_10 (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((0 + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, ((0 + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L372 with _ | ⟨⟨s372, n470⟩, L471⟩
  · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, ⟨hl1, _⟩, _⟩
    try cases hl1; all_goals (try cases hM)
    all_goals (cases hM)
  · cases s372
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L471 = ql at *
      generalize aClass n470 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · exact step_sub_mALt_8 n470 L471 R hV
    · exact step_sub_mALt_9 n470 L471 R hV
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L471 = ql at *
      generalize aClass n470 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_11 (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (((0 + 1) + 1) + 1)) :: []), R)) :
    let s : SegState := (.mALt, ((.z0, (((0 + 1) + 1) + 1)) :: []), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R505⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R505 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · refine ⟨evalCfg (.mBR, [], .r31 :: R505), ?_, Or.inl ⟨(.mBR, [], .r31 :: R505), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mBR (.ql0) (deltaR .r31 ((qR R505))) && rStepOk .r31 ((qR R505))) = true := by
          generalize qR R505 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
      generalize qR R505 = qr at *
      try cases hl1; all_goals (try cases hM)
      all_goals (cases qr; all_goals (try cases hr1))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mBR, [], .r50 :: R505), ?_, Or.inl ⟨(.mBR, [], .r50 :: R505), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, _⟩, ⟨hr1, hR⟩⟩
        have hok : (modeOk .mBR (.ql0) (deltaR .r50 ((qR R505))) && rStepOk .r50 ((qR R505))) = true := by
          generalize qR R505 = qr at *
          try cases hl1; all_goals (try cases hM)
          all_goals (cases qr; all_goals (try cases hr1))
          all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨hm_out, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, trivial, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, (((0 + 1) + 1) + 1)) :: [])) = ql_top at hM
      generalize qR R505 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_12 (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (((0 + 1) + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, (((0 + 1) + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L372 with _ | ⟨⟨s372, n518⟩, L519⟩
  · exact step_sub_mALt_11 R hV
  · cases s372
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L519 = ql at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L519 = ql at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L519 = ql at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, ⟨hl2, hL⟩⟩, _⟩
      generalize qL L519 = ql at *
      generalize aClass n518 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl2); all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem step_sub_mALt_13 (n504 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases R with _ | ⟨tok2, R526⟩
  · dsimp only [ValidSeg, ValidR, qR] at hV
    rcases hV with ⟨hM, _, _⟩
    generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
    cases ql_top; all_goals (cases hM)
  · cases tok2
    · refine ⟨evalCfg (.mBR, (.z1, n504) :: L372, .r30 :: R526), ?_, Or.inl ⟨(.mBR, (.z1, n504) :: L372, .r30 :: R526), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mBR (deltaL .z1 (aClass n504) ((qL L372))) (deltaR .r30 ((qR R526))) && lStepOk .z1 (aClass n504) ((qL L372))) && rStepOk .r30 ((qR R526))) = true := by
          generalize qR R526 = qr at *
          generalize qL L372 = ql at *
          generalize aClass n504 = ac at *
          have hLf : ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql4 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mBR, (.z1, n504) :: L372, .r31 :: R526), ?_, Or.inl ⟨(.mBR, (.z1, n504) :: L372, .r31 :: R526), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mBR (deltaL .z1 (aClass n504) ((qL L372))) (deltaR .r31 ((qR R526))) && lStepOk .z1 (aClass n504) ((qL L372))) && rStepOk .r31 ((qR R526))) = true := by
          generalize qR R526 = qr at *
          generalize qL L372 = ql at *
          generalize aClass n504 = ac at *
          have hLf : ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql4 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · refine ⟨evalCfg (.mDR, (.z0, 0) :: (.z0, n504) :: L372, .r12 :: R526), ?_, Or.inl ⟨(.mDR, (.z0, 0) :: (.z0, n504) :: L372, .r12 :: R526), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mDR (deltaL .z0 .a0 (deltaL .z0 (aClass n504) ((qL L372)))) (deltaR .r12 ((qR R526))) && (lStepOk .z0 (aClass n504) ((qL L372)) && lStepOk .z0 .a0 (deltaL .z0 (aClass n504) ((qL L372))))) && rStepOk .r12 ((qR R526))) = true := by
          generalize qR R526 = qr at *
          generalize qL L372 = ql at *
          generalize aClass n504 = ac at *
          have hLf : ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql7 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql22 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true) ∨ (deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z0 .a0 (deltaL .z0 ac (ql))) = .ql6 ∧ (lStepOk .z0 ac (ql) && lStepOk .z0 .a0 (deltaL .z0 ac (ql))) = true))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, ⟨hbl0, hbl1⟩⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl1, ⟨hbl0, hL⟩⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · refine ⟨evalCfg (.mBR, (.z1, n504) :: L372, .r50 :: R526), ?_, Or.inl ⟨(.mBR, (.z1, n504) :: L372, .r50 :: R526), ?_, rfl⟩⟩
      · simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oWord, oTail, rWord, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
        execute
      · dsimp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
        rcases hV with ⟨hM, ⟨hl1, hL⟩, ⟨hr1, hR⟩⟩
        have hok : ((modeOk .mBR (deltaL .z1 (aClass n504) ((qL L372))) (deltaR .r50 ((qR R526))) && lStepOk .z1 (aClass n504) ((qL L372))) && rStepOk .r50 ((qR R526))) = true := by
          generalize qR R526 = qr at *
          generalize qL L372 = ql at *
          generalize aClass n504 = ac at *
          have hLf : ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql20 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql4 ∧ lStepOk .z1 ac (ql) = true) ∨ ((deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql21 ∧ lStepOk .z1 ac (ql) = true) ∨ (deltaL .z0 (aSucc (aSucc (aSucc (aSucc ac)))) (ql) = .ql13 ∧ (deltaL .z1 ac (ql)) = .ql19 ∧ lStepOk .z1 ac (ql) = true)))) := by
            cases ac; all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
            all_goals (first | exact (Or.inl ⟨rfl, rfl, rfl⟩) | exact (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) | exact (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) | exact (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) | cases hM)
          rcases hLf with hcur | hLf
          · rcases hcur with ⟨hqi, hqo, hbl⟩
            rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
            cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
          · rcases hLf with hcur | hLf
            · rcases hcur with ⟨hqi, hqo, hbl⟩
              rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
              cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
            · rcases hLf with hcur | hLf
              · rcases hcur with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
              · rcases hLf with ⟨hqi, hqo, hbl⟩
                rw [hqi] at hM; (try rw [hbl]); (try rw [hqo])
                cases qr; all_goals (try cases hr1); all_goals (first | rfl | cases hM)
        simp only [Bool.and_eq_true] at hok
        rcases hok with ⟨⟨hm_out, hbl0⟩, hbr0⟩
        simp only [ValidSeg, ValidL, ValidR, qL, qR, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7]
        exact ⟨hm_out, ⟨hbl0, hL⟩, ⟨hbr0, hR⟩⟩
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))
    · dsimp only [ValidSeg, ValidR, qR] at hV
      rcases hV with ⟨hM, _, ⟨hr1, hR⟩⟩
      generalize qL (((.z0, ((((n504 + 1) + 1) + 1) + 1)) :: L372)) = ql_top at hM
      generalize qR R526 = qr at *
      cases qr; all_goals (try cases hr1)
      all_goals (cases ql_top; all_goals (cases hM))

theorem step_sub_mALt_14 (n469 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (((n469 + 1) + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, (((n469 + 1) + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n469 with _ | n504
  · exact step_sub_mALt_12 L372 R hV
  · exact step_sub_mALt_13 n504 L372 R hV

theorem step_sub_mALt_15 (n434 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, ((n434 + 1) + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, ((n434 + 1) + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n434 with _ | n469
  · exact step_sub_mALt_10 L372 R hV
  · exact step_sub_mALt_14 n469 L372 R hV

theorem step_sub_mALt_16 (n373 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, (n373 + 1)) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, (n373 + 1)) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n373 with _ | n434
  · exact step_sub_mALt_7 L372 R hV
  · exact step_sub_mALt_15 n434 L372 R hV

theorem step_sub_mALt_17 (n371 : ℕ) (L372 : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, ((.z0, n371) :: L372), R)) :
    let s : SegState := (.mALt, ((.z0, n371) :: L372), R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases n371 with _ | n373
  · exact step_sub_mALt_4 L372 R hV
  · exact step_sub_mALt_16 n373 L372 R hV

theorem step_sound_mALt (L : List LRec) (R : List RTok)
    (hV : ValidSeg (.mALt, L, R)) :
    let s : SegState := (.mALt, L, R)
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases L with _ | ⟨⟨s1, n371⟩, L372⟩
  · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
    rcases hV with ⟨hM, _, _⟩
    cases hM
  · cases s1
    · exact step_sub_mALt_17 n371 L372 R hV
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L372 = ql at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L372 = ql at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)
    · dsimp only [ValidSeg, ValidL, qL, aClass, aSucc_c0, aSucc_c1, aSucc_c2, aSucc_c3, aSucc_c4, aSucc_c5, aSucc_c6, aSucc_c7] at hV
      rcases hV with ⟨hM, ⟨hl1, hL⟩, _⟩
      generalize qL L372 = ql at *
      generalize aClass n371 = ac at *
      cases ac
      all_goals (cases ql; all_goals (try cases hl1); all_goals (try cases hM))
      all_goals (cases hM)

theorem segmented_step_sound (m : SegMode) (L : List LRec) (R : List RTok)
    (hV : ValidSeg (m, L, R)) :
    ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mBR => exact step_sound_mBR L R hV
  | mCR => exact step_sound_mCR L R hV
  | mDR => exact step_sound_mDR L R hV
  | mAL => exact step_sound_mAL L R hV
  | mALt => exact step_sound_mALt L R hV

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
    ⟨[.mBR, .mCR, .mDR, .mAL, .mALt], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, valid_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD
