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
# Busy Beaver Machine `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 4, Stmt.write 0 Dir.left)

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
local macro "execute16" : tactic =>
  `(tactic| (execute; execute))

/-- Four boundary-aligned head modes of Active Holdout `797:#312` (`1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE`). -/
inductive SegMode where
  | mBR
  | mCR
  | mBL
  | mFL
deriving DecidableEq, Repr

/-- Nine bounded right-tape run words `1^(d+1) ++ 0^(z+1)` for `d, z ∈ {0, 1, 2}`. -/
inductive RTok where
  | r00 | r01 | r02
  | r10 | r11 | r12
  | r20 | r21 | r22
deriving DecidableEq, Repr

/-- Thresholded unary parameter class `min(a, 4)` for left-stack entries `a : ℕ`. -/
inductive LSym where
  | s0 | s1 | s2 | s3 | s4
deriving DecidableEq, Repr

/-- Minimized 25-state left-stack automaton. -/
inductive QL where
  | ql0 | ql1 | ql2 | ql3 | ql4 | ql5 | ql6 | ql7
  | ql8 | ql9 | ql10 | ql11 | ql12 | ql13 | ql14 | ql15
  | ql16 | ql17 | ql18 | ql19 | ql20 | ql21 | ql22 | ql23
  | qlDead
deriving DecidableEq, Repr

/-- Minimized 44-state right-stack automaton. -/
inductive QR where
  | qr0 | qr1 | qr2 | qr3 | qr4 | qr5 | qr6 | qr7
  | qr8 | qr9 | qr10 | qr11 | qr12 | qr13 | qr14 | qr15
  | qr16 | qr17 | qr18 | qr19 | qr20 | qr21 | qr22 | qr23
  | qr24 | qr25 | qr26 | qr27 | qr28 | qr29 | qr30 | qr31
  | qr32 | qr33 | qr34 | qr35 | qr36 | qr37 | qr38 | qr39
  | qr40 | qr41 | qr42 | qrDead
deriving DecidableEq, Repr

@[simp]
def lSym : ℕ → LSym
  | 0 => .s0
  | 1 => .s1
  | 2 => .s2
  | 3 => .s3
  | _ + 4 => .s4

@[simp]
def deltaL : LSym → QL → QL
  | .s0, q => match q with | .ql0 => .ql13 | .ql1 => .ql22 | .ql2 => .ql20 | .ql3 => .ql23 | .ql4 => .ql22 | .ql5 => .ql22 | .ql6 => .ql22 | .ql7 => .ql21 | .ql8 => .ql21 | .ql9 => .ql21 | .ql10 => .ql5 | .ql11 => .ql4 | .ql12 => .ql1 | .ql14 => .ql6 | .ql15 => .ql6 | .ql16 => .ql6 | .ql17 => .ql6 | .ql18 => .ql6 | .ql19 => .ql5 | .ql20 => .ql22 | .ql21 => .ql22 | .ql22 => .ql22 | .ql23 => .ql22 | _ => .qlDead
  | .s1, q => match q with | .ql0 => .ql3 | .ql10 => .ql17 | .ql11 => .ql18 | .ql12 => .ql16 | .ql14 => .ql17 | .ql15 => .ql17 | .ql16 => .ql17 | .ql17 => .ql17 | .ql18 => .ql17 | .ql19 => .ql17 | _ => .qlDead
  | .s2, q => match q with | .ql0 => .ql12 | .ql10 => .ql7 | .ql11 => .ql8 | .ql12 => .ql9 | .ql14 => .ql7 | .ql15 => .ql7 | .ql16 => .ql7 | .ql17 => .ql7 | .ql18 => .ql7 | .ql19 => .ql7 | _ => .qlDead
  | .s3, q => match q with | .ql0 => .ql2 | .ql10 => .ql17 | .ql11 => .ql14 | .ql12 => .ql15 | .ql14 => .ql17 | .ql15 => .ql17 | .ql16 => .ql17 | .ql17 => .ql17 | .ql18 => .ql17 | .ql19 => .ql17 | _ => .qlDead
  | .s4, q => match q with | .ql0 => .ql11 | .ql10 => .ql19 | .ql11 => .ql19 | .ql12 => .ql10 | .ql14 => .ql19 | .ql15 => .ql19 | .ql16 => .ql19 | .ql17 => .ql19 | .ql18 => .ql19 | .ql19 => .ql19 | _ => .qlDead

@[simp]
def lStepOk : LSym → QL → Bool
  | .s0, q => match q with | .ql0 | .ql2 | .ql3 | .ql5 | .ql6 | .ql7 | .ql8 | .ql9 | .ql10 | .ql11 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 => true | _ => false
  | .s1, q => match q with | .ql0 | .ql10 | .ql11 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 => true | _ => false
  | .s2, q => match q with | .ql0 | .ql10 | .ql11 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 => true | _ => false
  | .s3, q => match q with | .ql0 | .ql10 | .ql11 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 => true | _ => false
  | .s4, q => match q with | .ql0 | .ql10 | .ql11 | .ql12 | .ql14 | .ql15 | .ql16 | .ql17 | .ql18 | .ql19 => true | _ => false

@[simp]
def deltaR : RTok → QR → QR
  | .r00, q => match q with | .qr0 => .qr15 | .qr3 => .qr26 | .qr4 => .qr26 | .qr5 => .qr26 | .qr6 => .qr26 | .qr7 => .qr26 | .qr9 => .qr26 | .qr10 => .qr17 | .qr11 => .qr18 | .qr12 => .qr27 | .qr13 => .qr34 | .qr15 => .qr20 | .qr16 => .qr13 | .qr17 => .qr13 | .qr18 => .qr25 | .qr19 => .qr13 | .qr20 => .qr13 | .qr21 => .qr13 | .qr23 => .qr35 | .qr24 => .qr35 | .qr25 => .qr34 | .qr26 => .qr34 | .qr27 => .qr13 | .qr29 => .qr13 | .qr30 => .qr35 | .qr31 => .qr35 | .qr32 => .qr35 | .qr33 => .qr35 | .qr34 => .qr34 | .qr35 => .qr34 | .qr36 => .qr35 | .qr37 => .qr17 | .qr38 => .qr16 | .qr39 => .qr29 | .qr40 => .qr19 | .qr41 => .qr21 | _ => .qrDead
  | .r01, q => match q with | .qr3 => .qr4 | .qr4 => .qr4 | .qr5 => .qr4 | .qr6 => .qr4 | .qr7 => .qr4 | .qr9 => .qr4 | .qr10 => .qr36 | .qr11 => .qr36 | .qr12 => .qr36 | .qr13 => .qr3 | .qr15 => .qr30 | .qr16 => .qr7 | .qr17 => .qr7 | .qr18 => .qr6 | .qr19 => .qr7 | .qr20 => .qr5 | .qr21 => .qr7 | .qr23 => .qr8 | .qr24 => .qr8 | .qr25 => .qr3 | .qr26 => .qr9 | .qr27 => .qr7 | .qr29 => .qr7 | .qr30 => .qr9 | .qr31 => .qr8 | .qr32 => .qr8 | .qr33 => .qr8 | .qr34 => .qr3 | .qr35 => .qr9 | .qr36 => .qr9 | .qr37 => .qr36 | .qr38 => .qr36 | .qr39 => .qr36 | .qr40 => .qr36 | .qr41 => .qr36 | _ => .qrDead
  | .r02, q => match q with | .qr3 => .qr31 | .qr4 => .qr31 | .qr5 => .qr31 | .qr6 => .qr31 | .qr7 => .qr31 | .qr9 => .qr31 | .qr13 => .qr24 | .qr15 => .qr22 | .qr16 => .qr31 | .qr17 => .qr31 | .qr18 => .qr33 | .qr19 => .qr31 | .qr20 => .qr32 | .qr21 => .qr31 | .qr23 => .qr22 | .qr24 => .qr22 | .qr25 => .qr24 | .qr26 => .qr23 | .qr27 => .qr31 | .qr29 => .qr31 | .qr30 => .qr23 | .qr31 => .qr22 | .qr32 => .qr22 | .qr33 => .qr22 | .qr34 => .qr24 | .qr35 => .qr23 | .qr36 => .qr23 | _ => .qrDead
  | .r10, q => match q with | .qr0 => .qr11 | .qr3 => .qr37 | .qr4 => .qr37 | .qr5 => .qr37 | .qr6 => .qr37 | .qr7 => .qr37 | .qr9 => .qr37 | .qr10 => .qr39 | .qr11 => .qr41 | .qr12 => .qr39 | .qr13 => .qr38 | .qr15 => .qr40 | .qr16 => .qr38 | .qr17 => .qr38 | .qr18 => .qr38 | .qr19 => .qr38 | .qr20 => .qr38 | .qr21 => .qr38 | .qr23 => .qr37 | .qr24 => .qr37 | .qr25 => .qr38 | .qr26 => .qr38 | .qr27 => .qr38 | .qr29 => .qr38 | .qr30 => .qr37 | .qr31 => .qr37 | .qr32 => .qr37 | .qr33 => .qr37 | .qr34 => .qr38 | .qr35 => .qr38 | .qr36 => .qr37 | .qr37 => .qr39 | .qr38 => .qr39 | .qr39 => .qr39 | .qr40 => .qr39 | .qr41 => .qr39 | _ => .qrDead
  | .r11, q => match q with | .qr3 => .qr12 | .qr4 => .qr12 | .qr5 => .qr12 | .qr6 => .qr12 | .qr7 => .qr12 | .qr9 => .qr12 | .qr10 => .qr10 | .qr11 => .qr10 | .qr12 => .qr10 | .qr15 => .qr10 | .qr16 => .qr12 | .qr17 => .qr12 | .qr18 => .qr12 | .qr19 => .qr12 | .qr20 => .qr12 | .qr21 => .qr12 | .qr27 => .qr12 | .qr29 => .qr12 | .qr37 => .qr10 | .qr38 => .qr10 | .qr39 => .qr10 | .qr40 => .qr10 | .qr41 => .qr10 | _ => .qrDead
  | .r12, q => match q with | .qr3 => .qr11 | .qr4 => .qr11 | .qr5 => .qr11 | .qr6 => .qr11 | .qr7 => .qr11 | .qr9 => .qr11 | .qr16 => .qr11 | .qr17 => .qr11 | .qr18 => .qr11 | .qr19 => .qr11 | .qr20 => .qr11 | .qr21 => .qr11 | .qr27 => .qr11 | .qr29 => .qr11 | _ => .qrDead
  | .r20, q => match q with | .qr0 => .qr28 | .qr3 => .qr14 | .qr4 => .qr14 | .qr5 => .qr14 | .qr6 => .qr14 | .qr7 => .qr14 | .qr9 => .qr14 | .qr10 => .qr42 | .qr11 => .qr2 | .qr12 => .qr42 | .qr13 => .qr2 | .qr15 => .qr14 | .qr16 => .qr2 | .qr17 => .qr2 | .qr18 => .qr2 | .qr19 => .qr2 | .qr20 => .qr2 | .qr21 => .qr2 | .qr23 => .qr14 | .qr24 => .qr14 | .qr25 => .qr2 | .qr26 => .qr2 | .qr27 => .qr2 | .qr29 => .qr2 | .qr30 => .qr14 | .qr31 => .qr14 | .qr32 => .qr14 | .qr33 => .qr14 | .qr34 => .qr2 | .qr35 => .qr2 | .qr36 => .qr14 | .qr37 => .qr42 | .qr38 => .qr42 | .qr39 => .qr42 | .qr40 => .qr42 | .qr41 => .qr42 | _ => .qrDead
  | .r21, q => match q with | .qr3 => .qr1 | .qr4 => .qr1 | .qr5 => .qr1 | .qr6 => .qr1 | .qr7 => .qr1 | .qr9 => .qr1 | .qr10 => .qr14 | .qr11 => .qr14 | .qr12 => .qr14 | .qr15 => .qr14 | .qr16 => .qr1 | .qr17 => .qr1 | .qr18 => .qr1 | .qr19 => .qr1 | .qr20 => .qr1 | .qr21 => .qr1 | .qr27 => .qr1 | .qr29 => .qr1 | .qr37 => .qr14 | .qr38 => .qr14 | .qr39 => .qr14 | .qr40 => .qr14 | .qr41 => .qr14 | _ => .qrDead
  | .r22, q => match q with | .qr3 => .qr28 | .qr4 => .qr28 | .qr5 => .qr28 | .qr6 => .qr28 | .qr7 => .qr28 | .qr9 => .qr28 | .qr16 => .qr28 | .qr17 => .qr28 | .qr18 => .qr28 | .qr19 => .qr28 | .qr20 => .qr28 | .qr21 => .qr28 | .qr27 => .qr28 | .qr29 => .qr28 | _ => .qrDead

@[simp]
def rStepOk : RTok → QR → Bool
  | .r00, q => match q with | .qr0 | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
  | .r01, q => match q with | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
  | .r02, q => match q with | .qr4 | .qr5 | .qr6 | .qr7 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 => true | _ => false
  | .r10, q => match q with | .qr0 | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
  | .r11, q => match q with | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
  | .r12, q => match q with | .qr4 | .qr5 | .qr6 | .qr7 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 => true | _ => false
  | .r20, q => match q with | .qr0 | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
  | .r21, q => match q with | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
  | .r22, q => match q with | .qr4 | .qr5 | .qr6 | .qr7 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 => true | _ => false

@[simp]
def modeOk : SegMode → QL → QR → Bool
  | .mBR, ql, qr => match ql with
    | .ql1 => match qr with | .qr1 | .qr2 | .qr14 | .qr42 => true | _ => false
    | .ql2 => match qr with | .qr2 | .qr4 | .qr7 | .qr15 | .qr42 => true | _ => false
    | .ql3 => match qr with | .qr4 | .qr5 | .qr7 | .qr42 => true | _ => false
    | .ql4 => match qr with | .qr1 | .qr2 | .qr14 | .qr28 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 | .qr42 => true | _ => false
    | .ql5 => match qr with | .qr1 | .qr2 | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 | .qr42 => true | _ => false
    | .ql6 => match qr with | .qr1 | .qr2 | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 | .qr42 => true | _ => false
    | .ql7 => match qr with | .qr1 | .qr2 | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr12 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr30 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 | .qr42 => true | _ => false
    | .ql8 => match qr with | .qr1 | .qr2 | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr12 | .qr14 | .qr28 | .qr30 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 | .qr42 => true | _ => false
    | .ql9 => match qr with | .qr2 | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr14 | .qr28 | .qr42 => true | _ => false
    | .ql10 => match qr with | .qr2 | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr14 | .qr28 | .qr30 | .qr42 => true | _ => false
    | .ql11 => match qr with | .qr2 | .qr3 | .qr4 | .qr6 | .qr7 | .qr42 => true | _ => false
    | .ql12 => match qr with | .qr4 | .qr7 => true | _ => false
    | .ql14 => match qr with | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr30 => true | _ => false
    | .ql15 => match qr with | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr30 => true | _ => false
    | .ql16 => match qr with | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 => true | _ => false
    | .ql17 => match qr with | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr30 => true | _ => false
    | .ql18 => match qr with | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr30 => true | _ => false
    | .ql19 => match qr with | .qr1 | .qr2 | .qr3 | .qr4 | .qr5 | .qr6 | .qr7 | .qr8 | .qr9 | .qr10 | .qr11 | .qr12 | .qr13 | .qr14 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr28 | .qr29 | .qr30 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 | .qr42 => true | _ => false
    | _ => false
  | .mCR, ql, qr => match ql with
    | .ql1 => match qr with | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql2 => match qr with | .qr24 | .qr31 | .qr33 => true | _ => false
    | .ql3 => match qr with | .qr31 => true | _ => false
    | .ql4 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql5 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql6 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql7 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql8 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql9 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql10 => match qr with | .qr10 | .qr11 | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr22 | .qr23 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql11 => match qr with | .qr16 | .qr21 | .qr24 | .qr29 | .qr31 | .qr33 | .qr38 | .qr39 | .qr41 => true | _ => false
    | .ql12 => match qr with | .qr16 | .qr21 | .qr29 | .qr31 | .qr39 => true | _ => false
    | .ql13 => match qr with | .qr29 | .qr31 | .qr32 => true | _ => false
    | .ql14 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql15 => match qr with | .qr10 | .qr11 | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql16 => match qr with | .qr10 | .qr12 | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql17 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql18 => match qr with | .qr10 | .qr11 | .qr12 | .qr13 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr26 | .qr27 | .qr29 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql19 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr10 | .qr11 | .qr12 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr22 | .qr23 | .qr24 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | _ => false
  | .mBL, ql, qr => match ql with
    | .ql0 => match qr with | .qr29 | .qr31 | .qr32 => true | _ => false
    | .ql1 => match qr with | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql2 => match qr with | .qr31 => true | _ => false
    | .ql3 => match qr with | .qr31 => true | _ => false
    | .ql4 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql5 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql6 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql7 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql8 => match qr with | .qr22 | .qr23 | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql9 => match qr with | .qr24 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql10 => match qr with | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql11 => match qr with | .qr16 | .qr21 | .qr29 | .qr31 => true | _ => false
    | .ql12 => match qr with | .qr16 | .qr21 | .qr29 | .qr31 => true | _ => false
    | .ql13 => match qr with | .qr31 => true | _ => false
    | .ql14 => match qr with | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr22 | .qr23 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql15 => match qr with | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql16 => match qr with | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql17 => match qr with | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr22 | .qr23 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql18 => match qr with | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr22 | .qr23 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 => true | _ => false
    | .ql19 => match qr with | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr22 | .qr23 | .qr24 | .qr29 | .qr31 | .qr32 | .qr33 => true | _ => false
    | _ => false
  | .mFL, ql, qr => match ql with
    | .ql1 => match qr with | .qr12 | .qr39 => true | _ => false
    | .ql2 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr20 | .qr27 | .qr29 => true | _ => false
    | .ql3 => match qr with | .qr19 | .qr27 | .qr29 => true | _ => false
    | .ql4 => match qr with | .qr12 | .qr38 | .qr39 | .qr41 => true | _ => false
    | .ql5 => match qr with | .qr10 | .qr11 | .qr12 | .qr15 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql6 => match qr with | .qr10 | .qr11 | .qr12 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql7 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql8 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql9 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql10 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr13 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql11 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr16 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql12 => match qr with | .qr27 | .qr29 => true | _ => false
    | .ql13 => match qr with | .qr7 => true | _ => false
    | .ql14 => match qr with | .qr13 | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql15 => match qr with | .qr13 | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql16 => match qr with | .qr13 | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql17 => match qr with | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 => true | _ => false
    | .ql18 => match qr with | .qr13 | .qr16 | .qr17 | .qr18 | .qr19 | .qr21 | .qr27 | .qr29 => true | _ => false
    | .ql19 => match qr with | .qr4 | .qr5 | .qr6 | .qr7 | .qr13 | .qr15 | .qr16 | .qr17 | .qr18 | .qr19 | .qr20 | .qr21 | .qr25 | .qr26 | .qr27 | .qr29 | .qr30 | .qr31 | .qr32 | .qr33 | .qr34 | .qr35 | .qr36 => true | _ => false
    | .ql20 => match qr with | .qr12 | .qr15 | .qr39 => true | _ => false
    | .ql21 => match qr with | .qr10 | .qr11 | .qr12 | .qr15 | .qr37 | .qr38 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql22 => match qr with | .qr12 | .qr15 | .qr39 | .qr40 | .qr41 => true | _ => false
    | .ql23 => match qr with | .qr12 | .qr39 | .qr40 => true | _ => false
    | _ => false

/-- Unary one-run `1^(a+1) ++ [0]` used inside left-tape blocks. -/
@[simp]
def oRun : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | a + 1 => 1 :: oRun a

/-- Bounded right-tape run word `1^(d+1) ++ 0^(z+1)`. -/
@[simp]
def rWord : RTok → List (Fin 2)
  | .r00 => [1, 0]
  | .r01 => [1, 0, 0]
  | .r02 => [1, 0, 0, 0]
  | .r10 => [1, 1, 0]
  | .r11 => [1, 1, 0, 0]
  | .r12 => [1, 1, 0, 0, 0]
  | .r20 => [1, 1, 1, 0]
  | .r21 => [1, 1, 1, 0, 0]
  | .r22 => [1, 1, 1, 0, 0, 0]

@[simp]
def encLeft : List ℕ → zB
  | [] => default
  | a :: L => oRun a +> encLeft L

@[simp]
def encRight : List RTok → zB
  | [] => default
  | tok :: R => rWord tok +> encRight R

@[simp]
def qL : List ℕ → QL
  | [] => .ql0
  | a :: Lt => deltaL (lSym a) (qL Lt)

@[simp]
def ValidL : List ℕ → Prop
  | [] => True
  | a :: Lt => lStepOk (lSym a) (qL Lt) = true ∧ ValidL Lt

@[simp]
def qR : List RTok → QR
  | [] => .qr0
  | tok :: Rt => deltaR tok (qR Rt)

@[simp]
def ValidR : List RTok → Prop
  | [] => True
  | tok :: Rt => rStepOk tok (qR Rt) = true ∧ ValidR Rt

abbrev SegState := SegMode × List ℕ × List RTok

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def ValidSeg (s : SegState) : Prop :=
  modeOk s.1 (qL s.2.1) (qR s.2.2) = true ∧ ValidL s.2.1 ∧ ValidR s.2.2

@[simp]
def topOnesL : List ℕ → ℕ
  | [] => 0
  | a :: _ => a + 1

@[simp]
def restWordsL : List ℕ → List (List (Fin 2))
  | [] => []
  | _ :: Lt => [0] :: Lt.map oRun

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] (topOnesL s.2.1), .finWord (restWordsL s.2.1)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (s.2.2.map rWord)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem pow_one_append_zero : ∀ a : ℕ,
    (([1] : List (Fin 2)) ^ (a + 1)) ++ [0] = oRun a
  | 0 => by simp [HPow.hPow, List.replicate, List.flatten]
  | a + 1 => by
    have ih := pow_one_append_zero a
    simp only [HPow.hPow, List.replicate, List.flatten, List.append_eq, List.cons_append, List.nil_append] at ih ⊢
    simpa only [oRun] using congrArg ((1 : Fin 2) :: ·) ih

theorem evalSegRegion_oRun (L : List ℕ) :
    evalSegRegion (.finWord (L.map oRun)) +> (default : zB) = encLeft L := by
  induction L with
  | nil => simp [evalSegRegion, encLeft, listblank_append_nil]
  | cons a rest ih =>
    simp only [List.map_cons, evalSegRegion, encLeft, ← ih]
    exact append_assoc_blank (oRun a) (evalSegRegion (.finWord (rest.map oRun))) default

theorem evalSegRegion_rWord (R : List RTok) :
    evalSegRegion (.finWord (R.map rWord)) +> (default : zB) = encRight R := by
  induction R with
  | nil => simp [evalSegRegion, encRight, listblank_append_nil]
  | cons tok rest ih =>
    simp only [List.map_cons, evalSegRegion, encRight, ← ih]
    exact append_assoc_blank (rWord tok) (evalSegRegion (.finWord (rest.map rWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (L : List ℕ) (R : List RTok) :
    evalSegmentedHalf (segsL (m, L, R)) = encLeft L := by
  cases L with
  | nil => simp [segsL, topOnesL, restWordsL, evalSegmentedHalf, evalSegRegion, encLeft, listblank_append_nil]
  | cons a Lt =>
    simp only [segsL, topOnesL, restWordsL, evalSegmentedHalf, evalSegRegion]
    rw [append_assoc_blank [0] (evalSegRegion (.finWord (Lt.map oRun))) default,
        evalSegRegion_oRun Lt,
        ← append_assoc_blank (([1] : List (Fin 2)) ^ (a + 1)) [0] (encLeft Lt),
        pow_one_append_zero a, encLeft]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (L : List ℕ) (R : List RTok) :
    evalSegmentedHalf (segsR (m, L, R)) = encRight R :=
  evalSegRegion_rWord R

theorem encLeft_nth_zero (a : ℕ) (L : List ℕ) :
    (encLeft (a :: L)).nth 0 = 1 := by
  cases a <;> simp only [encLeft, oRun, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_oRun_nil (a : ℕ) :
    WordRunStack.NoFactor [0, 0, 1] (oRun a +> (default : zB)) := by
  have hd : WordRunStack.NoFactor [0, 0, 1] (default : zB) :=
    WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  induction a with
  | zero =>
    simp only [oRun, ListBlank.append, zero_cons_default]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) default hd 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ a ih =>
    simp only [oRun, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0
      (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_oRun_cons (a : ℕ) (t : zB) (ht0 : t.nth 0 = 1)
    (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (oRun a +> t) := by
  induction a with
  | zero =>
    simp only [oRun, ListBlank.append]
    have h0 : WordRunStack.NoFactor [0, 0, 1] ((0 : Fin 2) >> t) :=
      WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) t ht 1 (by decide)
        (by rw [WordRunStack.nth_cons_succ, ht0]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ h0 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ a ih =>
    simp only [oRun, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encLeft :
    ∀ L : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLeft L)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | [a] => noFactor_001_oRun_nil a
  | a :: b :: L =>
    noFactor_001_oRun_cons a (encLeft (b :: L)) (encLeft_nth_zero b L)
      (noFactor_001_encLeft (b :: L))

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, L, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft L)

theorem noFactor_1111_zero (u : zB) (hu : WordRunStack.NoFactor [1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1] ((0 : Fin 2) >> u) :=
  WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] (0 : Fin 2) u hu 0 (by decide)
    (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_1111_ones_zero (u : zB) (hu : WordRunStack.NoFactor [1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1] ([1, 0] +> u) ∧
    WordRunStack.NoFactor [1, 1, 1, 1] ([1, 1, 0] +> u) ∧
    WordRunStack.NoFactor [1, 1, 1, 1] ([1, 1, 1, 0] +> u) := by
  simp only [ListBlank.append]
  have hz := noFactor_1111_zero u hu
  have h1 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (0 : Fin 2) >> u) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ hz 1 (by decide)
      (by rw [WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  have h2 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> u) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h1 2 (by decide)
      (by rw [WordRunStack.nth_cons_two, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  have h3 : WordRunStack.NoFactor [1, 1, 1, 1] ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> u) :=
    WordRunStack.noFactor_cons_of_nth_ne [1, 1, 1, 1] 1 _ h2 3 (by decide)
      (by rw [WordRunStack.nth_cons_three, WordRunStack.nth_cons_two, WordRunStack.nth_cons_one, WordRunStack.nth_cons_zero]; decide)
  exact ⟨h1, h2, h3⟩

theorem noFactor_1111_rWord (tok : RTok) (u : zB) (hu : WordRunStack.NoFactor [1, 1, 1, 1] u) :
    WordRunStack.NoFactor [1, 1, 1, 1] (rWord tok +> u) := by
  have hz1 := noFactor_1111_zero u hu
  have hz2 := noFactor_1111_zero ((0 : Fin 2) >> u) hz1
  cases tok with
  | r00 => exact (noFactor_1111_ones_zero u hu).1
  | r01 => simpa [rWord, ListBlank.append] using (noFactor_1111_ones_zero ((0 : Fin 2) >> u) hz1).1
  | r02 => simpa [rWord, ListBlank.append] using (noFactor_1111_ones_zero ((0 : Fin 2) >> (0 : Fin 2) >> u) hz2).1
  | r10 => exact (noFactor_1111_ones_zero u hu).2.1
  | r11 => simpa [rWord, ListBlank.append] using (noFactor_1111_ones_zero ((0 : Fin 2) >> u) hz1).2.1
  | r12 => simpa [rWord, ListBlank.append] using (noFactor_1111_ones_zero ((0 : Fin 2) >> (0 : Fin 2) >> u) hz2).2.1
  | r20 => exact (noFactor_1111_ones_zero u hu).2.2
  | r21 => simpa [rWord, ListBlank.append] using (noFactor_1111_ones_zero ((0 : Fin 2) >> u) hz1).2.2
  | r22 => simpa [rWord, ListBlank.append] using (noFactor_1111_ones_zero ((0 : Fin 2) >> (0 : Fin 2) >> u) hz2).2.2

theorem noFactor_1111_encRight :
    ∀ R : List RTok, WordRunStack.NoFactor [1, 1, 1, 1] (encRight R)
  | [] => WordRunStack.noFactor_default [1, 1, 1, 1] 0 (by decide) (by decide)
  | tok :: R => noFactor_1111_rWord tok (encRight R) (noFactor_1111_encRight R)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [1, 1, 1, 1]
    (fun ⟨_, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_1111_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → List ℕ → List RTok → Cfg (Fin 2) (Fin 6)
  | .mBR, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mCR, L, R => (applyView (.id []) (encLeft L)) {{2}}> (applyView (.id []) (encRight R))
  | .mBL, L, R => (applyView (.id []) (encLeft L)) <{{1}} (applyView (.id []) (encRight R))
  | .mFL, L, R => (applyView (.id []) (encLeft L)) <{{5}} (applyView (.id []) (encRight R))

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
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCR =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mBL =>
    refine ⟨1, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mFL =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, L, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

@[simp]
def zeroTrailing : RTok → RTok
  | .r00 | .r01 | .r02 => .r00
  | .r10 | .r11 | .r12 => .r10
  | .r20 | .r21 | .r22 => .r20

@[simp]
def consRTok (tok : RTok) : List RTok → List RTok
  | [] => [zeroTrailing tok]
  | t :: Rt => tok :: t :: Rt

theorem encRight_consRTok (tok : RTok) (R : List RTok) :
    encRight (consRTok tok R) = rWord tok +> encRight R := by
  cases R with
  | nil => cases tok <;> simp [consRTok, zeroTrailing, encRight, rWord, ListBlank.append, zero_cons_default]
  | cons _ _ => rfl

theorem deltaL_ne_ql0 (sym : LSym) (q : QL) : deltaL sym q ≠ .ql0 := by
  cases sym <;> cases q <;> decide

theorem qL_cons_ne_ql0 (b : ℕ) (Lt2 : List ℕ) : qL (b :: Lt2) ≠ .ql0 :=
  deltaL_ne_ql0 (lSym b) (qL Lt2)

theorem deltaR_ne_qr0 (tok : RTok) (q : QR) : deltaR tok q ≠ .qr0 := by
  cases tok <;> cases q <;> decide

theorem qR_cons_ne_qr0 (tok : RTok) (R : List RTok) : qR (tok :: R) ≠ .qr0 :=
  deltaR_ne_qr0 tok (qR R)

@[simp]
def deltaRNorm (tok : RTok) (q : QR) : QR :=
  match q with
  | .qr0 => deltaR (zeroTrailing tok) .qr0
  | _ => deltaR tok q

@[simp]
def rStepOkNorm (tok : RTok) (q : QR) : Bool :=
  match q with
  | .qr0 => rStepOk (zeroTrailing tok) .qr0
  | _ => rStepOk tok q

theorem qR_consRTok (tok : RTok) (R : List RTok) :
    qR (consRTok tok R) = deltaRNorm tok (qR R) := by
  cases R with
  | nil => rfl
  | cons t Rt =>
    simp only [consRTok, qR]
    have hne := qR_cons_ne_qr0 t Rt
    cases hq : qR (t :: Rt) <;> simp_all [deltaRNorm]

theorem validR_consRTok (tok : RTok) (R : List RTok) :
    ValidR (consRTok tok R) ↔ (rStepOkNorm tok (qR R) = true ∧ ValidR R) := by
  cases R with
  | nil => simp [consRTok, ValidR, qR, rStepOkNorm]
  | cons t Rt =>
    simp only [consRTok, ValidR]
    have hne := qR_cons_ne_qr0 t Rt
    cases hq : qR (t :: Rt) <;> simp_all [rStepOkNorm]

theorem reachPlus_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) :
    c₁ [target_tm]⊢⁺ c₃ :=
  stepPlus_stepStar_stepPlus h₁ (stepPlus_stepStar h₂)

@[simp]
def s₀ : SegState := (.mBR, [3], [.r00])

theorem valid_s₀ : ValidSeg s₀ := ⟨rfl, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [evalCfg, s₀, evalSegCfg, applyView, encLeft, encRight, oRun, rWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute16

theorem step_mFL_zero_cons (Lsub : List ℕ) (R : List RTok) :
    (evalCfg (.mFL, 0 :: Lsub, R)) [target_tm]⊢⁺
      (evalCfg (.mFL, Lsub, .r00 :: R)) := by
  simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oRun, rWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default,
    default_head, default_tail]
  execute

theorem ok_mFL_zero_cons (Lsub : List ℕ) (R : List RTok)
    (hneL : qL Lsub ≠ .ql0)
    (hV : ValidSeg (.mFL, 0 :: Lsub, R)) :
    ValidSeg (.mFL, Lsub, .r00 :: R) := by
  dsimp only [ValidSeg, ValidL, ValidR, qL, qR, lSym] at hV ⊢
  rcases hV with ⟨hM, ⟨hl1, hL⟩, hR⟩
  have hok : (modeOk .mFL (qL Lsub) (deltaR .r00 (qR R)) && rStepOk .r00 (qR R)) = true := by
    generalize qR R = qr at *
    generalize qL Lsub = ql at *
    cases ql; all_goals (try cases hl1); all_goals (try exact absurd rfl hneL); all_goals (try cases hM)
    all_goals (cases qr; all_goals (first | rfl | cases hM))
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨hm_out, hbr0⟩
  exact ⟨hm_out, hL, ⟨hbr0, hR⟩⟩

theorem drain_mFL_zeros (Lt : List ℕ) (R : List RTok)
    (hV : ValidSeg (.mFL, 0 :: Lt, R)) :
    ∃ cfg', ((evalCfg (.mFL, 0 :: Lt, R)) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  induction Lt generalizing R with
  | nil =>
    refine ⟨(default : zB) <{{5}} (rWord .r00 +> encRight R), ?_, Or.inr rfl⟩
    simp only [evalCfg, evalSegCfg, applyView, encLeft, encRight, oRun, rWord, ListBlank.append,
      Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, zero_cons_default,
      default_head, default_tail]
    execute
  | cons b Lt2 ih =>
    cases b with
    | zero =>
      have hne : qL (0 :: Lt2) ≠ .ql0 := qL_cons_ne_ql0 0 Lt2
      have hV' : ValidSeg (.mFL, 0 :: Lt2, .r00 :: R) := ok_mFL_zero_cons (0 :: Lt2) R hne hV
      have h1 : (evalCfg (.mFL, 0 :: 0 :: Lt2, R)) [target_tm]⊢⁺
          (evalCfg (.mFL, 0 :: Lt2, .r00 :: R)) := step_mFL_zero_cons (0 :: Lt2) R
      rcases ih (.r00 :: R) hV' with ⟨cfg', h2, hout⟩
      exact ⟨cfg', reachPlus_trans h1 h2, hout⟩
    | succ a =>
      have hne : qL ((a + 1) :: Lt2) ≠ .ql0 := qL_cons_ne_ql0 (a + 1) Lt2
      have hV' : ValidSeg (.mFL, (a + 1) :: Lt2, .r00 :: R) :=
        ok_mFL_zero_cons ((a + 1) :: Lt2) R hne hV
      exact ⟨evalCfg (.mFL, (a + 1) :: Lt2, .r00 :: R),
        step_mFL_zero_cons ((a + 1) :: Lt2) R,
        Or.inl ⟨(.mFL, (a + 1) :: Lt2, .r00 :: R), hV', rfl⟩⟩


end BusyBeaver.M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE
