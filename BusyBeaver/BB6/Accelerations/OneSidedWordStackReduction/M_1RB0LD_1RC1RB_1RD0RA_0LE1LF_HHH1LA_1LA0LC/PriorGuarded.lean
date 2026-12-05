/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- ============================================================================
-- Section 1: Purely Symbolic Guarded List-Counter System (`sys`)
-- ============================================================================

/-- Seven nullary head modes of Holdout this machine (`1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC`):
    `mSEP0/mSEP1` (state `A=0`, facing right), `mC` (state `C=2`, facing right with `[1,1,1]`
    left cushion), `mE10/mE11` (state `E=4`, facing left), `mF10/mF11` (state `F=5`, facing left).
    Eliminates 2 raw TM states: `B` (`1`) and `D` (`3`). -/
inductive ListCounterMode
  | mSEP0
  | mSEP1
  | mC
  | mE10
  | mE11
  | mF10
  | mF11
  deriving DecidableEq, Repr

/-- Left stack record tags (ALL `stride = 1`, ZERO `stride = 0` tokens):
    - `L0`:  `[0] ^ (d + 1)` (cannot be bottom, cannot precede `L0`, cannot precede `L1(2)`)
    - `L1`:  `[1] ^ (d + 1)` (cannot precede `L1`)
    - `L03`: `[0, 1, 1, 1] ^ (d + 1)` (cannot precede `L03` or `L1`) -/
inductive TokL
  | L0
  | L1
  | L03
  deriving DecidableEq, Repr

/-- Right stack record tags (strictly `NoFactor [1, 1, 1]`, `NoAdjStride0`, `NoTripleCommute`):
    - `R0`:  `[0] ^ (d + 1)` (`stride = 1`, cannot be bottom, cannot precede `R0`)
    - `R1`:  `[1, 0]` (`stride = 0`, `d = 0`, forbidden at top of `R`, cannot precede `R1`)
    - `R11`: `[1, 0, 1, 0] ^ (d + 1)` (`stride = 1`, cannot precede `R1` or `R11`)
    - `R2`:  `[1, 1, 0] ^ (d + 1)` (`stride = 1`, cannot precede `R2`) -/
inductive TokR
  | R0
  | R1
  | R11
  | R2
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L0  => [0]
    | .L1  => [1]
    | .L03 => [0, 1, 1, 1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R0  => [0]
    | .R1  => [1, 0]
    | .R11 => [1, 0, 1, 0]
    | .R2  => [1, 1, 0]
  sfx := fun _ => []
  stride
    | .R0  => 1
    | .R1  => 0
    | .R11 => 1
    | .R2  => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.L03, _)] => true
  | (.L0, _) :: (t₂, d₂) :: rest =>
      t₂ != .L0 && !(t₂ == .L1 && d₂ == 2) && validL ((t₂, d₂) :: rest)
  | (.L1, _) :: (t₂, d₂) :: rest =>
      t₂ != .L1 && validL ((t₂, d₂) :: rest)
  | (.L03, _) :: (t₂, d₂) :: rest =>
      t₂ != .L03 && t₂ != .L1 && validL ((t₂, d₂) :: rest)

def validRInner : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, d)] => d == 0
  | [(.R11, _)] => true
  | [(.R2, _)] => true
  | (.R0, _) :: r₂ :: rest => r₂.1 != .R0 && validRInner (r₂ :: rest)
  | (.R1, d) :: r₂ :: rest => d == 0 && r₂.1 != .R1 && validRInner (r₂ :: rest)
  | (.R11, _) :: r₂ :: rest => r₂.1 != .R1 && r₂.1 != .R11 && validRInner (r₂ :: rest)
  | (.R2, _) :: r₂ :: rest => r₂.1 != .R2 && validRInner (r₂ :: rest)

def validR : List (TokR × ℕ) → Bool
  | (.R1, _) :: _ => false
  | R => validRInner R

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R

-- Non-dependent counter decrements
def decL0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L0, d) :: rest

def decL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L1, d) :: rest

def decL03 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L03, d) :: rest

-- O(1) push primitives on L
def pushL03 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | m + 1, (.L03, d) :: rest => (.L03, d + m + 1) :: rest
  | m + 1, L => (.L03, m) :: L

def pushL0_one : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L1, 2) :: rest => pushL03 1 rest
  | r :: rest => (.L0, 0) :: r :: rest

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, L => (.L1, n) :: L

def pushL_10 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 1 (pushL0_one L)
def pushL_11 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 2 L
def pushL_110 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 2 (pushL0_one L)
def pushL_111 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 3 L
def pushL_1110 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 3 (pushL0_one L)
def pushL_1111 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 4 L
def pushL_11110 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 4 (pushL0_one L)

def pushL3Rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | m + 1, L => (.L1, 2) :: pushL03 m (pushL0_one L)

-- O(1) push primitives on R
def pushR0_two : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 2) :: rest
  | r :: rest => (.R0, 1) :: r :: rest

def pushR11 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R11, d) :: rest => (.R11, d + k + 1) :: rest
  | rest => (.R11, k) :: rest

def pushR2_one : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R2, d) :: rest => (.R2, d + 1) :: rest
  | rest => (.R2, 0) :: rest

def pushR010Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | m + 1, R => (.R0, 1) :: (.R1, 0) :: pushR010Rep m R

def mkSEP (L : List (TokL × ℕ)) : List (TokR × ℕ) → GLCState ListCounterMode TokL TokR
  | (.R1, _) :: rest => ⟨.mSEP1, L, rest⟩
  | R => ⟨.mSEP0, L, R⟩

def mkE1 (L : List (TokL × ℕ)) : List (TokR × ℕ) → GLCState ListCounterMode TokL TokR
  | (.R1, _) :: rest => ⟨.mE11, L, rest⟩
  | R => ⟨.mE10, L, R⟩

def popLZeroE1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GLCState ListCounterMode TokL TokR :=
  if has1 then ⟨.mSEP0, pushL_111 L1, R⟩ else ⟨.mC, L1, R⟩

def popLZeroF1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GLCState ListCounterMode TokL TokR :=
  if has1 then ⟨.mSEP0, pushL_1111 L1, R⟩ else ⟨.mC, pushL1 1 L1, R⟩

def stepMC (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mE10, pushL_111 L, []⟩
  | (.R11, d) :: rest => some ⟨.mSEP1, pushL3Rep d (pushL_111 L), rest⟩
  | (.R0, 0) :: rest => some (mkSEP (pushL_11 L) rest)
  | (.R0, 1) :: rest => some (mkE1 (pushL_111 L) rest)
  | (.R0, d + 2) :: rest => some ⟨.mE10, pushL_111 L, (.R0, d) :: rest⟩
  | (.R2, 0) :: rest => some ⟨.mE10, pushL_11 L, pushR0_two rest⟩
  | (.R2, d + 1) :: rest => some ⟨.mE10, pushL_11 L, (.R0, 1) :: (.R2, d) :: rest⟩
  | (.R1, _) :: _ => none

def stepMSEP0 (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mE10, pushL_110 L, []⟩
  | (.R11, d) :: rest => some ⟨.mSEP0, pushL3Rep (d + 1) L, rest⟩
  | (.R0, 0) :: (.R1, _) :: rest2 => some (mkSEP (pushL_110 L) rest2)
  | (.R0, 0) :: (.R11, d2) :: rest2 => some ⟨.mSEP1, pushL3Rep d2 (pushL_110 L), rest2⟩
  | (.R0, 0) :: (.R2, 0) :: rest2 => some ⟨.mE10, pushL_10 L, pushR0_two rest2⟩
  | (.R0, 0) :: (.R2, d2 + 1) :: rest2 => some ⟨.mE10, pushL_10 L, (.R0, 1) :: (.R2, d2) :: rest2⟩
  | (.R0, 1) :: rest => some (mkSEP (pushL_10 L) rest)
  | (.R0, 2) :: rest => some (mkE1 (pushL_110 L) rest)
  | (.R0, d + 3) :: rest => some ⟨.mE10, pushL_110 L, (.R0, d) :: rest⟩
  | (.R2, 0) :: [] => some ⟨.mE10, pushL_11110 L, []⟩
  | (.R2, 0) :: (.R1, _) :: rest2 => some (mkSEP (pushL_11110 L) rest2)
  | (.R2, 0) :: (.R11, d2) :: rest2 => some ⟨.mSEP1, pushL3Rep d2 (pushL_11110 L), rest2⟩
  | (.R2, 0) :: (.R0, 0) :: rest2 => some (mkSEP (pushL_1110 L) rest2)
  | (.R2, 0) :: (.R0, 1) :: rest2 => some (mkE1 (pushL_11110 L) rest2)
  | (.R2, 0) :: (.R0, d2 + 2) :: rest2 => some ⟨.mE10, pushL_11110 L, (.R0, d2) :: rest2⟩
  | (.R2, 1) :: rest => some ⟨.mE10, pushL_1110 L, pushR0_two rest⟩
  | (.R2, d + 2) :: rest => some ⟨.mE10, pushL_1110 L, (.R0, 1) :: (.R2, d) :: rest⟩
  | _ => none

def stepMSEP1 (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mE10, pushL_1110 L, []⟩
  | (.R11, d) :: rest => some ⟨.mSEP1, pushL3Rep (d + 1) L, rest⟩
  | (.R0, 0) :: rest => some (mkSEP (pushL_110 L) rest)
  | (.R0, 1) :: rest => some (mkE1 (pushL_1110 L) rest)
  | (.R0, d + 2) :: rest => some ⟨.mE10, pushL_1110 L, (.R0, d) :: rest⟩
  | (.R2, 0) :: rest => some ⟨.mE10, pushL_110 L, pushR0_two rest⟩
  | (.R2, d + 1) :: rest => some ⟨.mE10, pushL_110 L, (.R0, 1) :: (.R2, d) :: rest⟩
  | (.R1, _) :: _ => none

def sweepE1_1110 (has1 : Bool) (d_l03 : ℕ) (rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  let m_out := if has1 then ListCounterMode.mE11 else ListCounterMode.mE10
  let R_out := pushR11 (d_l03 + 1) R
  match rest with
  | [] => some ⟨m_out, [], R_out⟩
  | (.L0, 0) :: rest2 => some ⟨m_out, rest2, R_out⟩
  | (.L0, 1) :: rest2 => some ⟨m_out, (.L0, 0) :: rest2, R_out⟩
  | (.L0, r0 + 2) :: rest2 => some (popLZeroE1 has1 ((.L0, r0) :: rest2) R_out)
  | _ => none

def stepE1_L1_2_tail (has1 : Bool) (tail : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  let m_out := if has1 then ListCounterMode.mE11 else ListCounterMode.mE10
  match tail with
  | [] => some ⟨m_out, [], pushR11 0 R⟩
  | (.L0, 0) :: rest => some ⟨m_out, rest, pushR11 0 R⟩
  | (.L0, 1) :: rest => some ⟨m_out, (.L0, 0) :: rest, pushR11 0 R⟩
  | (.L0, d + 2) :: rest => some (popLZeroE1 has1 ((.L0, d) :: rest) (pushR11 0 R))
  | (.L03, d) :: rest => sweepE1_1110 has1 d rest R
  | (.L1, _) :: _ => none

def stepF1_L1_2_tail (has1 : Bool) (tail : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  let R_ext := if has1 then (.R1, 0) :: R else R
  let R1 := pushR2_one R_ext
  match tail with
  | [] => some ⟨.mE11, [], R1⟩
  | (.L0, 0) :: rest => some ⟨.mE11, rest, R1⟩
  | (.L0, 1) :: rest => some ⟨.mE11, (.L0, 0) :: rest, R1⟩
  | (.L0, d + 2) :: rest => some (popLZeroE1 true ((.L0, d) :: rest) R1)
  | (.L03, 0) :: rest => stepE1_L1_2_tail true rest R1
  | (.L03, d + 1) :: rest => sweepE1_1110 true d rest R1
  | (.L1, _) :: _ => none

def stepE1_L1_one (has1 : Bool) (rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match rest with
  | [] => some (if has1 then ⟨.mF10, [], pushR11 0 R⟩ else ⟨.mF11, [], R⟩)
  | (.L0, 0) :: rest2 =>
      some (if has1 then ⟨.mF10, rest2, pushR11 0 R⟩ else ⟨.mF11, rest2, R⟩)
  | (.L0, 1) :: rest2 =>
      some (if has1 then ⟨.mF10, (.L0, 0) :: rest2, pushR11 0 R⟩
            else ⟨.mF11, (.L0, 0) :: rest2, R⟩)
  | (.L0, d2 + 2) :: rest2 =>
      some (if has1 then popLZeroF1 false ((.L0, d2) :: rest2) (pushR11 0 R)
            else popLZeroF1 true ((.L0, d2) :: rest2) R)
  | (.L03, d2) :: rest2 =>
      let tail := decL03 d2 rest2
      if has1 then stepF1_L1_2_tail false tail (pushR11 0 R)
      else stepF1_L1_2_tail true tail R
  | (.L1, _) :: _ => none

def stepE1_L1_ge1 (has1 : Bool) (d : ℕ) (rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match d with
  | 0 => stepE1_L1_one has1 rest R
  | 1 => stepE1_L1_2_tail has1 rest R
  | e + 2 =>
      some ⟨if has1 then .mSEP1 else .mSEP0, pushL_1110 (decL1 e rest), R⟩

def stepME1 (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match L with
  | [] => some (popLZeroE1 has1 [] R)
  | (.L0, d) :: rest => some (popLZeroE1 has1 (decL0 d rest) R)
  | (.L03, d) :: rest => some (popLZeroE1 has1 ((.L1, 2) :: decL03 d rest) R)
  | (.L1, d + 1) :: rest => stepE1_L1_ge1 has1 d rest R
  | (.L1, 0) :: rest =>
      let nR := if has1 then (.R0, 0) :: pushR11 0 R else (.R0, 0) :: (.R1, 0) :: R
      match rest with
      | (.L0, 0) :: (.L1, 0) :: rest3 => some ⟨.mE10, rest3, nR⟩
      | (.L0, 0) :: (.L1, 1) :: rest3 => some ⟨.mE10, (.L1, 0) :: rest3, nR⟩
      | (.L0, 0) :: (.L1, e + 2) :: rest3 => stepE1_L1_ge1 false e rest3 nR
      | (.L03, 0) :: [] => some ⟨.mF11, [], nR⟩
      | (.L03, 0) :: (.L0, 0) :: rest3 => some ⟨.mF11, rest3, nR⟩
      | (.L03, 0) :: (.L0, 1) :: rest3 => some ⟨.mF11, (.L0, 0) :: rest3, nR⟩
      | (.L03, 0) :: (.L0, r0 + 2) :: rest3 => some (popLZeroF1 true ((.L0, r0) :: rest3) nR)
      | (.L03, e + 1) :: rest2 => stepF1_L1_2_tail true (decL03 e rest2) nR
      | _ => none

def stepMF1 (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  let R_ext := if has1 then (.R1, 0) :: R else R
  match L with
  | [] => some (popLZeroF1 has1 [] R)
  | (.L0, d) :: rest => some (popLZeroF1 has1 (decL0 d rest) R)
  | (.L03, d) :: rest => some (popLZeroF1 has1 ((.L1, 2) :: decL03 d rest) R)
  | (.L1, 0) :: rest =>
      let nR := (.R0, 0) :: pushR2_one R_ext
      match rest with
      | (.L0, 0) :: (.L1, 0) :: rest3 => some ⟨.mE10, rest3, nR⟩
      | (.L0, 0) :: (.L1, 1) :: rest3 => some ⟨.mE10, (.L1, 0) :: rest3, nR⟩
      | (.L0, 0) :: (.L1, e + 2) :: rest3 => stepE1_L1_ge1 false e rest3 nR
      | (.L03, d2) :: rest2 => stepE1_L1_one false (decL03 d2 rest2) nR
      | _ => none
  | (.L1, 1) :: rest =>
      let R1 := pushR2_one R_ext
      match rest with
      | [] => some ⟨.mF10, [], R1⟩
      | (.L0, 0) :: rest2 => some ⟨.mF10, rest2, R1⟩
      | (.L0, d2 + 1) :: rest2 => some ⟨.mC, pushL1 1 (decL0 d2 rest2), R1⟩
      | (.L03, d2) :: rest2 => stepF1_L1_2_tail false (decL03 d2 rest2) R1
      | (.L1, _) :: _ => none
  | (.L1, 2) :: rest => stepF1_L1_2_tail has1 rest R
  | (.L1, d + 3) :: rest =>
      let nR0 := if has1 then (.R0, 1) :: (.R1, 0) :: R else pushR0_two R
      some ⟨.mF11, decL1 (d % 4) rest, pushR010Rep (d / 4) nR0⟩

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mSEP0 => stepMSEP0 s.L s.R
  | .mSEP1 => stepMSEP1 s.L s.R
  | .mC    => stepMC s.L s.R
  | .mE10  => stepME1 false s.L s.R
  | .mE11  => stepME1 true s.L s.R
  | .mF10  => stepMF1 false s.L s.R
  | .mF11  => stepMF1 true s.L s.R

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mE10, [(.L1, 1)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def modeIsRight : ListCounterMode → Bool
  | .mSEP0 => true
  | .mSEP1 => true
  | .mC    => true
  | .mE10  => false
  | .mE11  => false
  | .mF10  => false
  | .mF11  => false

def modePfxL : ListCounterMode → List (Fin 2)
  | .mSEP0 => [0]
  | .mSEP1 => [0]
  | .mC    => [1, 1, 1]
  | .mE10  => [1]
  | .mE11  => [1]
  | .mF10  => [0]
  | .mF11  => [0]

def modePfxR : ListCounterMode → List (Fin 2)
  | .mSEP0 => [0]
  | .mSEP1 => [0, 1, 0]
  | .mC    => []
  | .mE10  => [0]
  | .mE11  => [0, 1, 0]
  | .mF10  => [1, 0]
  | .mF11  => [1, 0, 1, 0]

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encCounterHalf specL s.L
  let r := encCounterHalf specR s.R
  match s.mode with
  | .mSEP0 => (modePfxL .mSEP0 +> l) {{0}}> (modePfxR .mSEP0 +> r)
  | .mSEP1 => (modePfxL .mSEP1 +> l) {{0}}> (modePfxR .mSEP1 +> r)
  | .mC    => (modePfxL .mC    +> l) {{2}}> (modePfxR .mC    +> r)
  | .mE10  => (modePfxL .mE10  +> l) <{{4}} (modePfxR .mE10  +> r)
  | .mE11  => (modePfxL .mE11  +> l) <{{4}} (modePfxR .mE11  +> r)
  | .mF10  => (modePfxL .mF10  +> l) <{{5}} (modePfxR .mF10  +> r)
  | .mF11  => (modePfxL .mF11  +> l) <{{5}} (modePfxR .mF11  +> r)

-- ============================================================================
-- Section 2: Tape / ListBlank & Bit-Length Algebraic Helpers
-- ============================================================================

private theorem list_pow_zero (w : List (Fin 2)) : w ^ 0 = [] := rfl
private theorem list_pow_one (w : List (Fin 2)) : w ^ 1 = w := List.append_nil w
private theorem list_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl

private theorem list_pow_add (w : List (Fin 2)) (a b : ℕ) : w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ a ih => simp [Nat.succ_add, list_pow_succ_left, ih, List.append_assoc]

private theorem list_pow_mul_4_1 (q : ℕ) :
    ([1] : List (Fin 2)) ^ (4 * q) = ([1, 1, 1, 1] : List (Fin 2)) ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 4 * (q + 1) = 4 + 4 * q by omega, list_pow_add, ih, list_pow_succ_left]
      rfl

private theorem append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ListBlank.append, ih]

private theorem zero_cons_default_lb :
    (0 : Fin 2) >> (default : ListBlank (Fin 2)) = (default : ListBlank (Fin 2)) := by
  ext n; cases n <;> rfl

private theorem zeros_pow_default_lb (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [list_pow_succ_left, append_assoc_lb, ih]
      exact zero_cons_default_lb

private theorem cons_inj_lb {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ := by
  have h1 : (a >> t₁).head = (b >> t₂).head := congrArg ListBlank.head h
  have h2 : (a >> t₁).tail = (b >> t₂).tail := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private theorem default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail : (default : ListBlank (Fin 2)).tail = default := rfl
private theorem encL_nil : encCounterHalf specL [] = default := rfl
private theorem encR_nil : encCounterHalf specR [] = default := rfl

private theorem lb_pow_0_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_1_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_0111_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_1010_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0, 1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 0, 1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_110_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 0] : List (Fin 2)) ^ d) +> t) := rfl

private theorem encL_L0 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: L) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encL_L1 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: L) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encL_L03 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L03, d) :: L) =
      (([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL L := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encR_R0 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d) :: R) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encR_R1 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: R) =
      (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encR_R11 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R11, d) :: R) =
      (([1, 0, 1, 0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encR_R2 (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R2, d) :: R) =
      (([1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR R := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encL_L0_zero (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, 0) :: L) = (0 : Fin 2) >> encCounterHalf specL L := by
  rw [encL_L0]; rfl
private theorem encL_L0_succ (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d + 1) :: L) =
      (0 : Fin 2) >> encCounterHalf specL ((.L0, d) :: L) := by
  rw [encL_L0, encL_L0, lb_pow_0_succ]
private theorem encL_L1_zero (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, 0) :: L) = (1 : Fin 2) >> encCounterHalf specL L := by
  rw [encL_L1]; rfl
private theorem encL_L1_succ (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d + 1) :: L) =
      (1 : Fin 2) >> encCounterHalf specL ((.L1, d) :: L) := by
  rw [encL_L1, encL_L1, lb_pow_1_succ]
private theorem encL_L03_zero (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L03, 0) :: L) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  rw [encL_L03]; rfl
private theorem encL_L03_succ (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L03, d + 1) :: L) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encCounterHalf specL ((.L03, d) :: L) := by
  rw [encL_L03, encL_L03, lb_pow_0111_succ]

private theorem encR_R0_zero (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, 0) :: R) = (0 : Fin 2) >> encCounterHalf specR R := by
  rw [encR_R0]; rfl
private theorem encR_R0_succ (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d + 1) :: R) =
      (0 : Fin 2) >> encCounterHalf specR ((.R0, d) :: R) := by
  rw [encR_R0, encR_R0, lb_pow_0_succ]
private theorem encR_R11_zero (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R11, 0) :: R) =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  rw [encR_R11]; rfl
private theorem encR_R11_succ (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R11, d + 1) :: R) =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        encCounterHalf specR ((.R11, d) :: R) := by
  rw [encR_R11, encR_R11, lb_pow_1010_succ]
private theorem encR_R2_zero (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R2, 0) :: R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  rw [encR_R2]; rfl
private theorem encR_R2_succ (d : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR ((.R2, d + 1) :: R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR ((.R2, d) :: R) := by
  rw [encR_R2, encR_R2, lb_pow_110_succ]

private theorem encL_decL0 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: L) = (0 : Fin 2) >> encCounterHalf specL (decL0 d L) := by
  cases d with
  | zero => exact encL_L0_zero L
  | succ d' => exact encL_L0_succ d' L

private theorem encL_decL1 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (decL1 d L) =
      (([1] : List (Fin 2)) ^ d) +> encCounterHalf specL L := by
  cases d with
  | zero => rfl
  | succ d' => exact encL_L1 d' L

private theorem encL_decL03 (d : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L03, d) :: L) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encCounterHalf specL (decL03 d L) := by
  cases d with
  | zero => exact encL_L03_zero L
  | succ d' => exact encL_L03_succ d' L

private theorem len_list_pow (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero]
  | succ n ih => simp only [list_pow_succ_left, List.length_append, ih, Nat.succ_mul]; omega

private theorem recLenL_L0 (d : ℕ) : recordBitLen specL (.L0, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specL, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]; omega
private theorem recLenL_L1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specL, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]; omega
private theorem recLenL_L03 (d : ℕ) : recordBitLen specL (.L03, d) = 4 * (d + 1) := by
  simp only [recordBitLen, evalCounterRecord, specL, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]; omega
private theorem recLenR_R0 (d : ℕ) : recordBitLen specR (.R0, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]; omega
private theorem recLenR_R1 (d : ℕ) : recordBitLen specR (.R1, d) = 2 := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]; omega
private theorem recLenR_R11 (d : ℕ) : recordBitLen specR (.R11, d) = 4 * (d + 1) := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]; omega
private theorem recLenR_R2 (d : ℕ) : recordBitLen specR (.R2, d) = 3 * (d + 1) := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil,
    len_list_pow, List.length_cons, List.length_nil]; omega

private theorem stackLen_append {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) :
    stackRecordBitLen spec (u ++ v) = stackRecordBitLen spec u + stackRecordBitLen spec v := by
  induction u with
  | nil => simp [stackRecordBitLen]
  | cons r rs ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

-- Exact `glcEffCushionLen` evaluations for all 7 modes
private theorem glcEffL_0_nil : glcEffCushionLen ([0] : List (Fin 2)) ([] : List (TokL × ℕ)) = 0 := rfl
private theorem glcEffL_0_cons (r : TokL × ℕ) (L : List (TokL × ℕ)) :
    glcEffCushionLen ([0] : List (Fin 2)) (r :: L) = 1 := rfl
private theorem glcEffL_1 (L : List (TokL × ℕ)) : glcEffCushionLen ([1] : List (Fin 2)) L = 1 := by
  cases L <;> rfl
private theorem glcEffL_111 (L : List (TokL × ℕ)) :
    glcEffCushionLen ([1, 1, 1] : List (Fin 2)) L = 3 := by
  cases L <;> rfl
private theorem glcEffR_nil (R : List (TokR × ℕ)) :
    glcEffCushionLen ([] : List (Fin 2)) R = 0 := rfl
private theorem glcEffR_0_nil : glcEffCushionLen ([0] : List (Fin 2)) ([] : List (TokR × ℕ)) = 0 := rfl
private theorem glcEffR_0_cons (r : TokR × ℕ) (R : List (TokR × ℕ)) :
    glcEffCushionLen ([0] : List (Fin 2)) (r :: R) = 1 := rfl
private theorem glcEffR_10_nil :
    glcEffCushionLen ([1, 0] : List (Fin 2)) ([] : List (TokR × ℕ)) = 1 := rfl
private theorem glcEffR_10_cons (r : TokR × ℕ) (R : List (TokR × ℕ)) :
    glcEffCushionLen ([1, 0] : List (Fin 2)) (r :: R) = 2 := rfl
private theorem glcEffR_010_nil :
    glcEffCushionLen ([0, 1, 0] : List (Fin 2)) ([] : List (TokR × ℕ)) = 2 := rfl
private theorem glcEffR_010_cons (r : TokR × ℕ) (R : List (TokR × ℕ)) :
    glcEffCushionLen ([0, 1, 0] : List (Fin 2)) (r :: R) = 3 := rfl
private theorem glcEffR_1010_nil :
    glcEffCushionLen ([1, 0, 1, 0] : List (Fin 2)) ([] : List (TokR × ℕ)) = 3 := rfl
private theorem glcEffR_1010_cons (r : TokR × ℕ) (R : List (TokR × ℕ)) :
    glcEffCushionLen ([1, 0, 1, 0] : List (Fin 2)) (r :: R) = 4 := rfl

private theorem glcEffL_0_eq (L : List (TokL × ℕ)) :
    glcEffCushionLen ([0] : List (Fin 2)) L = if L = [] then 0 else 1 := by
  cases L <;> rfl
private theorem glcEffR_0_eq (R : List (TokR × ℕ)) :
    glcEffCushionLen ([0] : List (Fin 2)) R = if R = [] then 0 else 1 := by
  cases R <;> rfl
private theorem glcEffR_10_eq (R : List (TokR × ℕ)) :
    glcEffCushionLen ([1, 0] : List (Fin 2)) R = if R = [] then 1 else 2 := by
  cases R <;> rfl
private theorem glcEffR_010_eq (R : List (TokR × ℕ)) :
    glcEffCushionLen ([0, 1, 0] : List (Fin 2)) R = if R = [] then 2 else 3 := by
  cases R <;> rfl
private theorem glcEffR_1010_eq (R : List (TokR × ℕ)) :
    glcEffCushionLen ([1, 0, 1, 0] : List (Fin 2)) R = if R = [] then 3 else 4 := by
  cases R <;> rfl

-- Helper converting `pow [1,1,1,0]` to `[1,1,1] ++ [0,1,1,1]^m ++ [0]`
private theorem pow_1110_shift (m : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 1, 0] : List (Fin 2)) ^ (m + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> t)) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ_left ([1, 1, 1, 0] : List (Fin 2)) (m + 1), append_assoc_lb]
      change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 1, 0] : List (Fin 2)) ^ (m + 1)) +> t) = _
      rw [ih, list_pow_succ_left ([0, 1, 1, 1] : List (Fin 2)) m, append_assoc_lb]
      rfl

-- Helper converting `evalListCounterCfg` to explicit `Cfg` shapes
private theorem eval_mSEP0 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨.mSEP0, L, R⟩ =
      ⟨some 0, ⟨0, (0 : Fin 2) >> encCounterHalf specL L, encCounterHalf specR R⟩⟩ := by
  simp [evalListCounterCfg, modePfxL, modePfxR, ListBlank.append,
    ListBlank.head_cons, ListBlank.tail_cons]

private theorem eval_mSEP1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨.mSEP1, L, R⟩ =
      ⟨some 0, ⟨0, (0 : Fin 2) >> encCounterHalf specL L,
        (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R⟩⟩ := by
  simp [evalListCounterCfg, modePfxL, modePfxR, ListBlank.append,
    ListBlank.head_cons, ListBlank.tail_cons]

private theorem eval_mC (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨.mC, L, R⟩ =
      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L) {{2}}>
        encCounterHalf specR R := rfl

private theorem eval_mE10 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨.mE10, L, R⟩ =
      ((1 : Fin 2) >> encCounterHalf specL L) <{{4}}
        ((0 : Fin 2) >> encCounterHalf specR R) := rfl

private theorem eval_mE11 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨.mE11, L, R⟩ =
      ((1 : Fin 2) >> encCounterHalf specL L) <{{4}}
        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R) := rfl

private theorem eval_mF10 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨.mF10, L, R⟩ =
      ((0 : Fin 2) >> encCounterHalf specL L) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R) := rfl

private theorem eval_mF11 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨.mF11, L, R⟩ =
      ((0 : Fin 2) >> encCounterHalf specL L) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R) := rfl

-- ============================================================================
-- Section 3: Validity, Encoding, Bit-Length & `CounterHalfUpdate` Helpers
-- ============================================================================

private theorem validL_tail {r : TokL × ℕ} {L : List (TokL × ℕ)} (h : validL (r :: L) = true) :
    validL L = true := by
  rcases r with ⟨t, d⟩
  cases L with
  | nil => rfl
  | cons r₂ rest =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t <;> simp [validL] at h <;> tauto

private theorem validL_ne_head {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  intro heq; subst heq; cases t₁ <;> simp [validL] at h

private theorem validL_L0_ne_L1_2 {d₁ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L0, d₁) :: (.L1, 2) :: rest) = true) : False := by
  simp [validL] at h

private theorem validL_L03_ne_L1 {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L03, d₁) :: (.L1, d₂) :: rest) = true) : False := by
  simp [validL] at h

private theorem validL_L0_ne_nil {d : ℕ} (h : validL [(.L0, d)] = true) : False := by
  simp [validL] at h

private theorem validRInner_tail {r : TokR × ℕ} {R : List (TokR × ℕ)}
    (h : validRInner (r :: R) = true) : validRInner R = true := by
  rcases r with ⟨t, d⟩
  cases R with
  | nil => rfl
  | cons r₂ rest => cases t <;> simp [validRInner] at h <;> tauto

private theorem validRInner_of_validR {R : List (TokR × ℕ)} (h : validR R = true) :
    validRInner R = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at h
      | _ => exact h

private theorem validR_of_validRInner {R : List (TokR × ℕ)} (h : validRInner R = true)
    (hne : ∀ d rest, R ≠ (.R1, d) :: rest) : validR R = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => exfalso; exact hne d rest rfl
      | _ => exact h

private theorem validRInner_R0_ne_nil {d : ℕ} (h : validRInner [(.R0, d)] = true) : False := by
  simp [validRInner] at h

private theorem validRInner_R1_d_zero {d : ℕ} {R : List (TokR × ℕ)}
    (h : validRInner ((.R1, d) :: R) = true) : d = 0 := by
  cases R with
  | nil => simpa [validRInner] using h
  | cons _ _ => simp [validRInner] at h; exact h.1.1

private theorem validL_decL0 {d : ℕ} {L : List (TokL × ℕ)}
    (h : validL ((.L0, d) :: L) = true) : validL (decL0 d L) = true := by
  cases d with
  | zero => exact validL_tail h
  | succ d' =>
      cases L with
      | nil => simp [validL] at h
      | cons _ _ => exact h

private theorem validL_decL1 {d : ℕ} {L : List (TokL × ℕ)}
    (h : validL ((.L1, d) :: L) = true) : validL (decL1 d L) = true := by
  cases d with
  | zero => exact validL_tail h
  | succ d' =>
      cases L with
      | nil => rfl
      | cons r₂ rest =>
          rcases r₂ with ⟨t₂, d₂⟩
          exact h

private theorem validL_decL1_any (e : ℕ) {L : List (TokL × ℕ)}
    (hv : validL L = true) (hne : ∀ d rest, L ≠ (.L1, d) :: rest) :
    validL (decL1 e L) = true := by
  cases e with
  | zero => exact hv
  | succ e' =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 => exfalso; exact hne d rest rfl
          | L0 => simp [decL1, validL, hv]
          | L03 => simp [decL1, validL, hv]

private theorem validL_decL03 {d : ℕ} {L : List (TokL × ℕ)}
    (h : validL ((.L03, d) :: L) = true) : validL (decL03 d L) = true := by
  cases d with
  | zero => exact validL_tail h
  | succ d' =>
      cases L with
      | nil => rfl
      | cons _ _ => exact h

private theorem validL_L1_decL03 (dL d : ℕ) {rest : List (TokL × ℕ)}
    (hv : validL ((.L03, d) :: rest) = true) :
    validL ((.L1, dL) :: decL03 d rest) = true := by
  cases d with
  | zero =>
      cases rest with
      | nil => rfl
      | cons r _ =>
          rcases r with ⟨t, _⟩
          cases t with
          | L1 => exact (validL_L03_ne_L1 hv).elim
          | L03 => exact (validL_ne_head hv rfl).elim
          | L0 => have ht := validL_tail hv; exact ht
  | succ _ => exact validL_decL03 hv

private theorem pushR2_one_head (R : List (TokR × ℕ)) :
    ∃ d rest, pushR2_one R = (.R2, d) :: rest := by
  cases R with
  | nil => exact ⟨0, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R2 => exact ⟨d + 1, rest, rfl⟩
      | R0 => exact ⟨0, (.R0, d) :: rest, rfl⟩
      | R1 => exact ⟨0, (.R1, d) :: rest, rfl⟩
      | R11 => exact ⟨0, (.R11, d) :: rest, rfl⟩

private theorem validL_pushL03 (m : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true)
    (hne : ∀ d rest, L ≠ (.L1, d) :: rest) : validL (pushL03 m L) = true := by
  cases m with
  | zero => exact hv
  | succ m' =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 => simp [pushL03, validL, hv]
          | L1 => exfalso; exact hne d rest rfl
          | L03 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ => exact hv

private theorem pushL03_ne_L1 (m : ℕ) {L : List (TokL × ℕ)}
    (hne : ∀ d rest, L ≠ (.L1, d) :: rest) :
    ∀ d rest, pushL03 m L ≠ (.L1, d) :: rest := by
  intro d rest
  cases m with
  | zero => exact hne d rest
  | succ m' =>
      cases L with
      | nil => simp [pushL03]
      | cons r rs =>
          rcases r with ⟨t, _⟩
          cases t <;> simp [pushL03]

private theorem validL_pushL0_one {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL0_one L) = true := by
  cases L with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          cases rest with
          | nil => simp [validL] at hv
          | cons r₂ rest₂ => exact hv
      | L03 => simp [pushL0_one, validL, hv]
      | L1 =>
          by_cases hd : d = 2
          · subst hd
            have hne : ∀ d' rs, rest ≠ (.L1, d') :: rs := by
              intro d' rs heq; subst heq; exact validL_ne_head hv rfl
            exact validL_pushL03 1 (validL_tail hv) hne
          · match d, hd with
            | 0, _ => simp [pushL0_one, validL, hv]
            | 1, _ => simp [pushL0_one, validL, hv]
            | d' + 3, _ => simp [pushL0_one, validL, hv]

private theorem pushL0_one_ne_L1 (L : List (TokL × ℕ)) :
    ∀ d rest, pushL0_one L ≠ (.L1, d) :: rest := by
  intro d rest
  cases L with
  | nil => simp [pushL0_one]
  | cons r rs =>
      rcases r with ⟨t, d₀⟩
      cases t with
      | L0 => simp [pushL0_one]
      | L03 => simp [pushL0_one]
      | L1 =>
          match d₀ with
          | 0 => simp [pushL0_one]
          | 1 => simp [pushL0_one]
          | 2 =>
              cases rs with
              | nil => simp [pushL0_one, pushL03]
              | cons r₂ rs₂ => rcases r₂ with ⟨t₂, _⟩; cases t₂ <;> simp [pushL0_one, pushL03]
          | d' + 3 => simp [pushL0_one]

private theorem validL_pushL1 (n : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL1 n L) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 => simp [pushL1, validL, hv]
          | L03 => simp [pushL1, validL, hv]
          | L1 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ => exact hv

private theorem validL_pushL3Rep (m : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL3Rep m L) = true := by
  cases m with
  | zero => exact hv
  | succ m' =>
      have hv0 := validL_pushL0_one hv
      have hne0 := pushL0_one_ne_L1 L
      have hv1 := validL_pushL03 m' hv0 hne0
      have hne1 := pushL03_ne_L1 m' hne0
      cases hp : pushL03 m' (pushL0_one L) with
      | nil => rw [pushL3Rep, hp]; rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 => exfalso; exact hne1 d rest hp
          | L0 => rw [pushL3Rep, hp]; rw [hp] at hv1; simp [validL, hv1]
          | L03 => rw [pushL3Rep, hp]; rw [hp] at hv1; simp [validL, hv1]

private theorem validR_pushR0_two {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR0_two R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at hv
      | R0 =>
          cases rest with
          | nil => simp [validR, validRInner] at hv
          | cons r₂ rest₂ => exact hv
      | R11 => simp [pushR0_two, validR, validRInner]; exact hv
      | R2 => simp [pushR0_two, validR, validRInner]; exact hv

private theorem validR_pushR11 (k : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR11 k R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at hv
      | R11 =>
          cases rest with
          | nil => rfl
          | cons r₂ rest₂ => exact hv
      | R0 => simp [pushR11, validR, validRInner]; exact hv
      | R2 => simp [pushR11, validR, validRInner]; exact hv

private theorem validR_pushR2_one_inner {R : List (TokR × ℕ)} (hv : validRInner R = true) :
    validR (pushR2_one R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R2 =>
          cases rest with
          | nil => rfl
          | cons r₂ rest₂ => exact hv
      | R0 => simp [pushR2_one, validR, validRInner]; exact hv
      | R1 => simp [pushR2_one, validR, validRInner]; exact hv
      | R11 => simp [pushR2_one, validR, validRInner]; exact hv

private theorem validR_pushR010Rep (m : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR010Rep m R) = true := by
  induction m with
  | zero => exact hv
  | succ m ih =>
      rw [pushR010Rep]
      cases hm : pushR010Rep m R with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => rw [hm] at ih; simp [validR] at ih
          | R0 => rw [hm] at ih; simp [validR, validRInner]; exact ih
          | R11 => rw [hm] at ih; simp [validR, validRInner]; exact ih
          | R2 => rw [hm] at ih; simp [validR, validRInner]; exact ih

private theorem validR_R0_R1 {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR ((.R0, 0) :: (.R1, 0) :: R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at hv
      | R0 => simp [validR, validRInner]; exact hv
      | R11 => simp [validR, validRInner]; exact hv
      | R2 => simp [validR, validRInner]; exact hv

private theorem validR_R0_1_R1 {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR ((.R0, 1) :: (.R1, 0) :: R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at hv
      | R0 => simp [validR, validRInner]; exact hv
      | R11 => simp [validR, validRInner]; exact hv
      | R2 => simp [validR, validRInner]; exact hv

private theorem validR_mkSEP {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hvL : validL L = true) (hvR : validRInner R = true) :
    validState (mkSEP L R) = true := by
  cases R with
  | nil => simp [mkSEP, validState, hvL, validR, validRInner]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [mkSEP, validState, hvL, Bool.true_and]
          apply validR_of_validRInner (validRInner_tail hvR)
          intro d' rs heq; subst heq; simp [validRInner] at hvR
      | R0 => simp [mkSEP, validState, hvL, validR]; exact hvR
      | R11 => simp [mkSEP, validState, hvL, validR]; exact hvR
      | R2 => simp [mkSEP, validState, hvL, validR]; exact hvR

private theorem validR_mkE1 {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hvL : validL L = true) (hvR : validRInner R = true) :
    validState (mkE1 L R) = true := by
  cases R with
  | nil => simp [mkE1, validState, hvL, validR, validRInner]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [mkE1, validState, hvL, Bool.true_and]
          apply validR_of_validRInner (validRInner_tail hvR)
          intro d' rs heq; subst heq; simp [validRInner] at hvR
      | R0 => simp [mkE1, validState, hvL, validR]; exact hvR
      | R11 => simp [mkE1, validState, hvL, validR]; exact hvR
      | R2 => simp [mkE1, validState, hvL, validR]; exact hvR

-- Encoding lemmas for push primitives
private theorem enc_pushL03 (m : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL03 m L) =
      (([0, 1, 1, 1] : List (Fin 2)) ^ m) +> encCounterHalf specL L := by
  cases m with
  | zero => rfl
  | succ m' =>
      cases L with
      | nil => simp [pushL03, encL_L03, encL_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L03 =>
              simp only [pushL03, encL_L03]
              rw [show d + m' + 1 + 1 = (m' + 1) + (d + 1) by omega,
                list_pow_add, append_assoc_lb]
          | L0 => simp [pushL03, encL_L03]
          | L1 => simp [pushL03, encL_L03]

private theorem enc_pushL0_one (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL0_one L) = (0 : Fin 2) >> encCounterHalf specL L := by
  cases L with
  | nil => exact zero_cons_default_lb.symm
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 => simp only [pushL0_one, encL_L0_succ]
      | L03 => simp only [pushL0_one, encL_L0_zero]
      | L1 =>
          match d with
          | 0 => simp only [pushL0_one, encL_L0_zero]
          | 1 => simp only [pushL0_one, encL_L0_zero]
          | 2 =>
              simp only [pushL0_one, enc_pushL03, encL_L1]
              rfl
          | d' + 3 => simp only [pushL0_one, encL_L0_zero]

private theorem enc_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 n L) =
      (([1] : List (Fin 2)) ^ n) +> encCounterHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => simp [pushL1, encL_L1, encL_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushL1, encL_L1]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add, append_assoc_lb]
          | L0 => simp [pushL1, encL_L1]
          | L03 => simp [pushL1, encL_L1]

private theorem enc_pushL3Rep (m : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL3Rep m L) =
      (([1, 1, 1, 0] : List (Fin 2)) ^ m) +> encCounterHalf specL L := by
  cases m with
  | zero => rfl
  | succ m' =>
      simp only [pushL3Rep, encL_L1, enc_pushL03, enc_pushL0_one]
      rw [pow_1110_shift]
      rfl

private theorem enc_pushR0_two (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR0_two R) =
      (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR0_two, encR_nil, zero_cons_default_lb]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 => simp only [pushR0_two, encR_R0_succ]
      | R1 => simp only [pushR0_two, encR_R0]; rfl
      | R11 => simp only [pushR0_two, encR_R0]; rfl
      | R2 => simp only [pushR0_two, encR_R0]; rfl

private theorem enc_pushR11 (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR11 k R) =
      (([1, 0, 1, 0] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR11, encR_R11, encR_nil]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R11 =>
          simp only [pushR11, encR_R11]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega,
            list_pow_add, append_assoc_lb]
      | R0 => simp [pushR11, encR_R11]
      | R1 => simp [pushR11, encR_R11]
      | R2 => simp [pushR11, encR_R11]

private theorem enc_pushR2_one (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR2_one R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  cases R with
  | nil => simp [pushR2_one, encR_R2, encR_nil]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R2 => exact encR_R2_succ d rest
      | R0 => exact encR_R2_zero ((.R0, d) :: rest)
      | R1 => exact encR_R2_zero ((.R1, d) :: rest)
      | R11 => exact encR_R2_zero ((.R11, d) :: rest)

private theorem enc_pushR010Rep (m : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR010Rep m R) =
      (([0, 0, 1, 0] : List (Fin 2)) ^ m) +> encCounterHalf specR R := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [pushR010Rep, encR_R0, encR_R1, ih, list_pow_succ_left, append_assoc_lb]
      rfl

-- Bit-length lemmas for push/dec primitives
private theorem bitlen_decL0 (d : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL ((.L0, d) :: L) = 1 + stackRecordBitLen specL (decL0 d L) := by
  cases d <;> (simp [decL0, stackRecordBitLen, recLenL_L0]; try omega)

private theorem bitlen_decL1 (d : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (decL1 d L) = d + stackRecordBitLen specL L := by
  cases d <;> simp [decL1, stackRecordBitLen, recLenL_L1]

private theorem bitlen_decL03 (d : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL ((.L03, d) :: L) = 4 + stackRecordBitLen specL (decL03 d L) := by
  cases d <;> (simp [decL03, stackRecordBitLen, recLenL_L03]; try omega)

private theorem bitlen_pushL03 (m : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL03 m L) = 4 * m + stackRecordBitLen specL L := by
  cases m with
  | zero => simp [pushL03]
  | succ m' =>
      cases L with
      | nil => simp [pushL03, stackRecordBitLen, recLenL_L03]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t <;> (simp [pushL03, stackRecordBitLen, recLenL_L03]; try omega)

private theorem bitlen_pushL0_one (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL0_one L) =
      if L = [] then 0 else stackRecordBitLen specL L + 1 := by
  cases L with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 => simp [pushL0_one, stackRecordBitLen, recLenL_L0]; omega
      | L03 => simp [pushL0_one, stackRecordBitLen, recLenL_L0, recLenL_L03]; omega
      | L1 =>
          match d with
          | 0 => simp [pushL0_one, stackRecordBitLen, recLenL_L0, recLenL_L1]; omega
          | 1 => simp [pushL0_one, stackRecordBitLen, recLenL_L0, recLenL_L1]; omega
          | 2 =>
              simp only [pushL0_one, List.cons_ne_nil, ↓reduceIte, bitlen_pushL03,
                stackRecordBitLen, recLenL_L1]
              omega
          | d' + 3 => simp [pushL0_one, stackRecordBitLen, recLenL_L0, recLenL_L1]; omega

private theorem bitlen_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL1 n L) = n + stackRecordBitLen specL L := by
  cases n with
  | zero => simp [pushL1]
  | succ n' =>
      cases L with
      | nil => simp [pushL1, stackRecordBitLen, recLenL_L1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t <;> (simp [pushL1, stackRecordBitLen, recLenL_L1]; try omega)

private theorem bitlen_pushL3Rep (m : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushL3Rep (m + 1) L) =
      if L = [] then 4 * m + 3 else stackRecordBitLen specL L + 4 * (m + 1) := by
  cases L with
  | nil => simp [pushL3Rep, pushL0_one, stackRecordBitLen, recLenL_L1, bitlen_pushL03]; omega
  | cons r rest =>
      simp only [pushL3Rep, stackRecordBitLen, recLenL_L1, bitlen_pushL03, bitlen_pushL0_one,
        List.cons_ne_nil, ↓reduceIte]
      omega

private theorem pushL1_ne_nil (n : ℕ) (L : List (TokL × ℕ)) : pushL1 (n + 1) L ≠ [] := by
  cases L with
  | nil => simp [pushL1]
  | cons r rs => rcases r with ⟨t, _⟩; cases t <;> simp [pushL1]

private theorem pushL3Rep_ne_nil (m : ℕ) (L : List (TokL × ℕ)) : pushL3Rep (m + 1) L ≠ [] := by
  simp [pushL3Rep]

private theorem bitlen_pushR0_two (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushR0_two R) =
      if R = [] then 0 else stackRecordBitLen specR R + 2 := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t <;> (simp [pushR0_two, stackRecordBitLen, recLenR_R0]; try omega)

private theorem pushR0_two_eq_nil_iff (R : List (TokR × ℕ)) : pushR0_two R = [] ↔ R = [] := by
  cases R with
  | nil => simp [pushR0_two]
  | cons r rest => rcases r with ⟨t, _⟩; cases t <;> simp [pushR0_two]

private theorem bitlen_pushR11 (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushR11 k R) = 4 * (k + 1) + stackRecordBitLen specR R := by
  cases R with
  | nil => simp [pushR11, stackRecordBitLen, recLenR_R11]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t <;> (simp [pushR11, stackRecordBitLen, recLenR_R11]; try omega)

private theorem pushR11_ne_nil (k : ℕ) (R : List (TokR × ℕ)) : pushR11 k R ≠ [] := by
  cases R with
  | nil => simp [pushR11]
  | cons r rest => rcases r with ⟨t, _⟩; cases t <;> simp [pushR11]

private theorem bitlen_pushR2_one (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushR2_one R) = 3 + stackRecordBitLen specR R := by
  cases R with
  | nil => simp [pushR2_one, stackRecordBitLen, recLenR_R2]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t <;> (simp [pushR2_one, stackRecordBitLen, recLenR_R2]; try omega)

private theorem pushR2_one_ne_nil (R : List (TokR × ℕ)) : pushR2_one R ≠ [] := by
  cases R with
  | nil => simp [pushR2_one]
  | cons r rest => rcases r with ⟨t, _⟩; cases t <;> simp [pushR2_one]

private theorem bitlen_pushR010Rep (m : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushR010Rep m R) = 4 * m + stackRecordBitLen specR R := by
  induction m with
  | zero => simp [pushR010Rep]
  | succ m ih =>
      simp only [pushR010Rep, stackRecordBitLen, recLenR_R0, recLenR_R1, ih]
      omega

-- ============================================================================
-- Section 4: Injectivity (`evalListCounterCfg_inj`) & Nowhere-Density (`GLC-3`)
-- ============================================================================

private theorem pow0_eq_default {t : ListBlank (Fin 2)} :
    ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> t = default → t = default
  | 0, h => h
  | n + 1, h => by
      rw [lb_pow_0_succ] at h
      have ht := congrArg ListBlank.tail h
      simp only [ListBlank.tail_cons, default_tail] at ht
      exact pow0_eq_default n ht

private theorem encL_ne_default {L : List (TokL × ℕ)} (hv : validL L = true) (hne : L ≠ []) :
    encCounterHalf specL L ≠ default := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons r rest ih =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          intro h
          rw [encL_L1, lb_pow_1_succ] at h
          have hh := congrArg ListBlank.head h
          simp only [ListBlank.head_cons, default_head] at hh
          exact absurd hh (by decide)
      | L03 =>
          intro h
          rw [encL_L03, lb_pow_0111_succ] at h
          have hh := congrArg (fun x => x.tail.head) h
          simp only [ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at hh
          exact absurd hh (by decide)
      | L0 =>
          have hne_r : rest ≠ [] := by
            intro hr; subst hr; exact validL_L0_ne_nil hv
          have ih' := ih (validL_tail hv) hne_r
          intro h
          rw [encL_L0] at h
          exact ih' (pow0_eq_default (d + 1) h)

private theorem encL_head_L1 {d : ℕ} {L : List (TokL × ℕ)} :
    (encCounterHalf specL ((.L1, d) :: L)).head = 1 := by
  rw [encL_L1, lb_pow_1_succ, ListBlank.head_cons]

private theorem encL_head_L0 {d : ℕ} {L : List (TokL × ℕ)} :
    (encCounterHalf specL ((.L0, d) :: L)).head = 0 := by
  rw [encL_L0, lb_pow_0_succ, ListBlank.head_cons]

private theorem encL_head_L03 {d : ℕ} {L : List (TokL × ℕ)} :
    (encCounterHalf specL ((.L03, d) :: L)).head = 0 := by
  rw [encL_L03, lb_pow_0111_succ, ListBlank.head_cons]

private theorem encL_tail_L03_not_0 {d : ℕ} {L : List (TokL × ℕ)} :
    (encCounterHalf specL ((.L03, d) :: L)).tail.head = 1 := by
  rw [encL_L03, lb_pow_0111_succ, ListBlank.tail_cons, ListBlank.head_cons]

private theorem pow1_eq_pow1_of_not_head1 :
    ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
      t₁.head = 0 → t₂.head = 0 →
      (([1] : List (Fin 2)) ^ a) +> t₁ = (([1] : List (Fin 2)) ^ b) +> t₂ →
      a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, b + 1, t₁, t₂, h1, _, heq => by
      have hh := congrArg ListBlank.head heq
      simp only [list_pow_zero, ListBlank.append, lb_pow_1_succ, ListBlank.head_cons, h1] at hh
      exact absurd hh (by decide)
  | a + 1, 0, t₁, t₂, _, h2, heq => by
      have hh := congrArg ListBlank.head heq
      simp only [list_pow_zero, ListBlank.append, lb_pow_1_succ, ListBlank.head_cons, h2] at hh
      exact absurd hh (by decide)
  | a + 1, b + 1, t₁, t₂, h1, h2, heq => by
      rw [lb_pow_1_succ, lb_pow_1_succ] at heq
      have ⟨_, ht⟩ := cons_inj_lb heq
      have ⟨hab, htt⟩ := pow1_eq_pow1_of_not_head1 a b h1 h2 ht
      exact ⟨congrArg Nat.succ hab, htt⟩

private theorem pow0_eq_pow0_of_head1 :
    ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
      t₁.head = 1 → t₂.head = 1 →
      (([0] : List (Fin 2)) ^ a) +> t₁ = (([0] : List (Fin 2)) ^ b) +> t₂ →
      a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, b + 1, t₁, t₂, h1, _, heq => by
      have hh := congrArg ListBlank.head heq
      simp only [list_pow_zero, ListBlank.append, lb_pow_0_succ, ListBlank.head_cons, h1] at hh
      exact absurd hh (by decide)
  | a + 1, 0, t₁, t₂, _, h2, heq => by
      have hh := congrArg ListBlank.head heq
      simp only [list_pow_zero, ListBlank.append, lb_pow_0_succ, ListBlank.head_cons, h2] at hh
      exact absurd hh (by decide)
  | a + 1, b + 1, t₁, t₂, h1, h2, heq => by
      rw [lb_pow_0_succ, lb_pow_0_succ] at heq
      have ⟨_, ht⟩ := cons_inj_lb heq
      have ⟨hab, htt⟩ := pow0_eq_pow0_of_head1 a b h1 h2 ht
      exact ⟨congrArg Nat.succ hab, htt⟩

private theorem encL_nonL1_head0 {L : List (TokL × ℕ)} (hne : ∀ d rest, L ≠ (.L1, d) :: rest) :
    (encCounterHalf specL L).head = 0 := by
  cases L with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact (hne d rest rfl).elim
      | L0 => exact encL_head_L0
      | L03 => exact encL_head_L03

/-- Check whether the leading run of `0`s followed by `1`s in a `validL` list uniquely determines
    its top record (`L0`, `L1`, or `L03`). -/
private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
      intro L₂ _ hv₂ h
      by_cases hne : L₂ = []
      · exact hne.symm
      · exact (encL_ne_default hv₂ hne h.symm).elim
  | cons r₁ rest₁ ih =>
      intro L₂ hv₁ hv₂ h
      cases L₂ with
      | nil => exact (encL_ne_default hv₁ (List.cons_ne_nil _ _) h).elim
      | cons r₂ rest₂ =>
          rcases r₁ with ⟨t₁, d₁⟩
          rcases r₂ with ⟨t₂, d₂⟩
          cases t₁ with
          | L1 =>
              have hne1 : ∀ d rs, rest₁ ≠ (.L1, d) :: rs := by
                intro d rs heq; subst heq; exact validL_ne_head hv₁ rfl
              cases t₂ with
              | L0 =>
                  have hh := congrArg ListBlank.head h
                  rw [encL_head_L1, encL_head_L0] at hh; exact absurd hh (by decide)
              | L03 =>
                  have hh := congrArg ListBlank.head h
                  rw [encL_head_L1, encL_head_L03] at hh; exact absurd hh (by decide)
              | L1 =>
                  have hne2 : ∀ d rs, rest₂ ≠ (.L1, d) :: rs := by
                    intro d rs heq; subst heq; exact validL_ne_head hv₂ rfl
                  rw [encL_L1, encL_L1] at h
                  have ⟨hd, ht⟩ := pow1_eq_pow1_of_not_head1 (d₁ + 1) (d₂ + 1)
                    (encL_nonL1_head0 hne1) (encL_nonL1_head0 hne2) h
                  have hd' : d₁ = d₂ := by omega
                  subst hd'
                  exact congrArg ((.L1, d₁) :: ·) (ih (validL_tail hv₁) (validL_tail hv₂) ht)
          | L0 =>
              -- L0 :: rest₁ starts with 0; cannot be L1
              cases t₂ with
              | L1 =>
                  have hh := congrArg ListBlank.head h
                  rw [encL_head_L0, encL_head_L1] at hh; exact absurd hh (by decide)
              | L03 =>
                  -- L0(d₁)::rest₁ has `0^(d₁+1)` followed by either L1(≠2) or L03(starts with 0)!
                  -- Wait: if d₁ ≥ 1, second bit is 0 ≠ 1 (second bit of L03 is 1!).
                  -- If d₁ = 0 and rest₁ starts with L03, second bit is 0 ≠ 1!
                  -- If d₁ = 0 and rest₁ starts with L1(e), validL forbids e = 2, while L03 starts with 0,1,1,1,0!
                  cases d₁ with
                  | succ d₁' =>
                      rw [encL_L0_succ, encL_L03, lb_pow_0111_succ] at h
                      have ⟨_, ht⟩ := cons_inj_lb h
                      have hh := congrArg ListBlank.head ht
                      rw [encL_head_L0, ListBlank.head_cons] at hh
                      exact absurd hh (by decide)
                  | zero =>
                      rw [encL_L0_zero, encL_L03, lb_pow_0111_succ] at h
                      have ⟨_, ht⟩ := cons_inj_lb h
                      cases rest₁ with
                      | nil => exact (validL_L0_ne_nil hv₁).elim
                      | cons u us =>
                          rcases u with ⟨tu, du⟩
                          cases tu with
                          | L0 => exact (validL_ne_head hv₁ rfl).elim
                          | L03 =>
                              have hh := congrArg ListBlank.head ht
                              rw [encL_head_L03, ListBlank.head_cons] at hh
                              exact absurd hh (by decide)
                          | L1 =>
                              have hne_u : ∀ d rs, us ≠ (.L1, d) :: rs := by
                                intro d rs heq; subst heq
                                exact validL_ne_head (validL_tail hv₁) rfl
                              rw [encL_L1] at ht
                              have hhead0 : ((([0, 1, 1, 1] : List (Fin 2)) ^ d₂) +>
                                  encCounterHalf specL rest₂).head = 0 := by
                                cases d₂ with
                                | zero =>
                                    simp only [list_pow_zero, ListBlank.append]
                                    apply encL_nonL1_head0
                                    intro d rs heq; subst heq; exact validL_L03_ne_L1 hv₂
                                | succ d₂' => rw [lb_pow_0111_succ, ListBlank.head_cons]
                              have ht' : (([1] : List (Fin 2)) ^ (du + 1)) +> encCounterHalf specL us =
                                  (([1] : List (Fin 2)) ^ 3) +>
                                    ((([0, 1, 1, 1] : List (Fin 2)) ^ d₂) +> encCounterHalf specL rest₂) := ht
                              have ⟨hdu, _⟩ := pow1_eq_pow1_of_not_head1 (du + 1) 3
                                (encL_nonL1_head0 hne_u) hhead0 ht'
                              have : du = 2 := by omega
                              subst this
                              exact (validL_L0_ne_L1_2 hv₁).elim
              | L0 =>
                  -- Both start with L0! Peel common zeros by recursion on d₁, d₂!
                  -- Direct lemma via induction on d₁ generalizing d₂:
                  have h_eq : d₁ = d₂ ∧ encCounterHalf specL rest₁ = encCounterHalf specL rest₂ := by
                    have step : ∀ a b,
                        validL ((.L0, a) :: rest₁) = true →
                        validL ((.L0, b) :: rest₂) = true →
                        encCounterHalf specL ((.L0, a) :: rest₁) =
                          encCounterHalf specL ((.L0, b) :: rest₂) →
                        a = b ∧ encCounterHalf specL rest₁ = encCounterHalf specL rest₂ := by
                      intro a
                      induction a with
                      | zero =>
                          intro b ha hb heq
                          cases b with
                          | zero =>
                              rw [encL_L0_zero, encL_L0_zero] at heq
                              exact ⟨rfl, (cons_inj_lb heq).2⟩
                          | succ b' =>
                              rw [encL_L0_zero, encL_L0_succ] at heq
                              have ht := (cons_inj_lb heq).2
                              -- rest₁ starts with L1 or L03 (since validL forbids L0::[] and L0::L0)
                              cases rest₁ with
                              | nil => exact (validL_L0_ne_nil ha).elim
                              | cons u₁ us₁ =>
                                  rcases u₁ with ⟨tu₁, du₁⟩
                                  cases tu₁ with
                                  | L0 => exact (validL_ne_head ha rfl).elim
                                  | L1 =>
                                      have hh := congrArg ListBlank.head ht
                                      rw [encL_head_L1, encL_head_L0] at hh
                                      exact absurd hh (by decide)
                                  | L03 =>
                                      -- ht : encL (L03(du₁)::us₁) = encL (L0(b')::rest₂)
                                      -- Second bit of LHS is 1; RHS is 0^(b'+1) ++ encL rest₂
                                      cases b' with
                                      | succ b'' =>
                                          rw [encL_L03, lb_pow_0111_succ, encL_L0_succ] at ht
                                          have ht2 := (cons_inj_lb ht).2
                                          have hh := congrArg ListBlank.head ht2
                                          rw [ListBlank.head_cons, encL_head_L0] at hh
                                          exact absurd hh (by decide)
                                      | zero =>
                                          rw [encL_L03, lb_pow_0111_succ, encL_L0_zero] at ht
                                          have ht2 := (cons_inj_lb ht).2
                                          cases rest₂ with
                                          | nil => exact (validL_L0_ne_nil hb).elim
                                          | cons u₂ us₂ =>
                                              rcases u₂ with ⟨tu₂, du₂⟩
                                              cases tu₂ with
                                              | L0 => exact (validL_ne_head hb rfl).elim
                                              | L03 =>
                                                  have hh := congrArg ListBlank.head ht2
                                                  rw [ListBlank.head_cons, encL_head_L03] at hh
                                                  exact absurd hh (by decide)
                                              | L1 =>
                                                  have hne_u2 : ∀ d rs, us₂ ≠ (.L1, d) :: rs := by
                                                    intro d rs he; subst he
                                                    exact validL_ne_head (validL_tail hb) rfl
                                                  have hhead0 : ((([0, 1, 1, 1] : List (Fin 2)) ^ du₁) +>
                                                      encCounterHalf specL us₁).head = 0 := by
                                                    cases du₁ with
                                                    | zero =>
                                                        simp only [list_pow_zero, ListBlank.append]
                                                        apply encL_nonL1_head0
                                                        intro d rs he; subst he
                                                        exact validL_L03_ne_L1 (validL_tail ha)
                                                    | succ _ => rw [lb_pow_0111_succ, ListBlank.head_cons]
                                                  rw [encL_L1] at ht2
                                                  have ht2' : (([1] : List (Fin 2)) ^ 3) +>
                                                      ((([0, 1, 1, 1] : List (Fin 2)) ^ du₁) +> encCounterHalf specL us₁) =
                                                      (([1] : List (Fin 2)) ^ (du₂ + 1)) +> encCounterHalf specL us₂ := ht2
                                                  have ⟨hdu, _⟩ := pow1_eq_pow1_of_not_head1 3 (du₂ + 1)
                                                    hhead0 (encL_nonL1_head0 hne_u2) ht2'
                                                  have : du₂ = 2 := by omega
                                                  subst this
                                                  exact (validL_L0_ne_L1_2 hb).elim
                      | succ a' iha =>
                          intro b ha hb heq
                          cases b with
                          | zero =>
                              rw [encL_L0_succ, encL_L0_zero] at heq
                              have ht := (cons_inj_lb heq).2.symm
                              cases rest₂ with
                              | nil => exact (validL_L0_ne_nil hb).elim
                              | cons u₂ us₂ =>
                                  rcases u₂ with ⟨tu₂, du₂⟩
                                  cases tu₂ with
                                  | L0 => exact (validL_ne_head hb rfl).elim
                                  | L1 =>
                                      have hh := congrArg ListBlank.head ht
                                      rw [encL_head_L1, encL_head_L0] at hh
                                      exact absurd hh (by decide)
                                  | L03 =>
                                      cases a' with
                                      | succ a'' =>
                                          rw [encL_L03, lb_pow_0111_succ, encL_L0_succ] at ht
                                          have ht2 := (cons_inj_lb ht).2
                                          have hh := congrArg ListBlank.head ht2
                                          rw [ListBlank.head_cons, encL_head_L0] at hh
                                          exact absurd hh (by decide)
                                      | zero =>
                                          rw [encL_L03, lb_pow_0111_succ, encL_L0_zero] at ht
                                          have ht2 := (cons_inj_lb ht).2
                                          cases rest₁ with
                                          | nil => exact (validL_L0_ne_nil ha).elim
                                          | cons u₁ us₁ =>
                                              rcases u₁ with ⟨tu₁, du₁⟩
                                              cases tu₁ with
                                              | L0 => exact (validL_ne_head ha rfl).elim
                                              | L03 =>
                                                  have hh := congrArg ListBlank.head ht2
                                                  rw [ListBlank.head_cons, encL_head_L03] at hh
                                                  exact absurd hh (by decide)
                                              | L1 =>
                                                  have hne_u1 : ∀ d rs, us₁ ≠ (.L1, d) :: rs := by
                                                    intro d rs he; subst he
                                                    exact validL_ne_head (validL_tail ha) rfl
                                                  have hhead0 : ((([0, 1, 1, 1] : List (Fin 2)) ^ du₂) +>
                                                      encCounterHalf specL us₂).head = 0 := by
                                                    cases du₂ with
                                                    | zero =>
                                                        simp only [list_pow_zero, ListBlank.append]
                                                        apply encL_nonL1_head0
                                                        intro d rs he; subst he
                                                        exact validL_L03_ne_L1 (validL_tail hb)
                                                    | succ _ => rw [lb_pow_0111_succ, ListBlank.head_cons]
                                                  rw [encL_L1] at ht2
                                                  have ht2' : (([1] : List (Fin 2)) ^ 3) +>
                                                      ((([0, 1, 1, 1] : List (Fin 2)) ^ du₂) +> encCounterHalf specL us₂) =
                                                      (([1] : List (Fin 2)) ^ (du₁ + 1)) +> encCounterHalf specL us₁ := ht2
                                                  have ⟨hdu, _⟩ := pow1_eq_pow1_of_not_head1 3 (du₁ + 1)
                                                    hhead0 (encL_nonL1_head0 hne_u1) ht2'
                                                  have : du₁ = 2 := by omega
                                                  subst this
                                                  exact (validL_L0_ne_L1_2 ha).elim
                          | succ b' =>
                              rw [encL_L0_succ, encL_L0_succ] at heq
                              have ha' : validL ((.L0, a') :: rest₁) = true := by
                                cases rest₁ with
                                | nil => exact (validL_L0_ne_nil ha).elim
                                | cons _ _ => exact ha
                              have hb' : validL ((.L0, b') :: rest₂) = true := by
                                cases rest₂ with
                                | nil => exact (validL_L0_ne_nil hb).elim
                                | cons _ _ => exact hb
                              have ⟨hab, hrt⟩ := iha b' ha' hb' (cons_inj_lb heq).2
                              exact ⟨congrArg Nat.succ hab, hrt⟩
                    exact step d₁ d₂ hv₁ hv₂ h
                  have ⟨hd, hrt⟩ := h_eq
                  subst hd
                  exact congrArg ((.L0, d₁) :: ·) (ih (validL_tail hv₁) (validL_tail hv₂) hrt)
          | L03 =>
              cases t₂ with
              | L1 =>
                  have hh := congrArg ListBlank.head h
                  rw [encL_head_L03, encL_head_L1] at hh; exact absurd hh (by decide)
              | L0 =>
                  -- Symmetric to L0 vs L03
                  cases d₂ with
                  | succ d₂' =>
                      rw [encL_L03, lb_pow_0111_succ, encL_L0_succ] at h
                      have ht := (cons_inj_lb h).2
                      have hh := congrArg ListBlank.head ht
                      rw [ListBlank.head_cons, encL_head_L0] at hh
                      exact absurd hh (by decide)
                  | zero =>
                      rw [encL_L03, lb_pow_0111_succ, encL_L0_zero] at h
                      have ht := (cons_inj_lb h).2
                      cases rest₂ with
                      | nil => exact (validL_L0_ne_nil hv₂).elim
                      | cons u us =>
                          rcases u with ⟨tu, du⟩
                          cases tu with
                          | L0 => exact (validL_ne_head hv₂ rfl).elim
                          | L03 =>
                              have hh := congrArg ListBlank.head ht
                              rw [ListBlank.head_cons, encL_head_L03] at hh
                              exact absurd hh (by decide)
                          | L1 =>
                              have hne_u : ∀ d rs, us ≠ (.L1, d) :: rs := by
                                intro d rs he; subst he
                                exact validL_ne_head (validL_tail hv₂) rfl
                              have hhead0 : ((([0, 1, 1, 1] : List (Fin 2)) ^ d₁) +>
                                  encCounterHalf specL rest₁).head = 0 := by
                                cases d₁ with
                                | zero =>
                                    simp only [list_pow_zero, ListBlank.append]
                                    apply encL_nonL1_head0
                                    intro d rs he; subst he; exact validL_L03_ne_L1 hv₁
                                | succ _ => rw [lb_pow_0111_succ, ListBlank.head_cons]
                              rw [encL_L1] at ht
                              have ht' : (([1] : List (Fin 2)) ^ 3) +>
                                  ((([0, 1, 1, 1] : List (Fin 2)) ^ d₁) +> encCounterHalf specL rest₁) =
                                  (([1] : List (Fin 2)) ^ (du + 1)) +> encCounterHalf specL us := ht
                              have ⟨hdu, _⟩ := pow1_eq_pow1_of_not_head1 3 (du + 1)
                                hhead0 (encL_nonL1_head0 hne_u) ht'
                              have : du = 2 := by omega
                              subst this
                              exact (validL_L0_ne_L1_2 hv₂).elim
              | L03 =>
                  -- Both L03: peel [0,1,1,1] blocks!
                  have step : ∀ a b : ℕ,
                      (([0, 1, 1, 1] : List (Fin 2)) ^ a) +> encCounterHalf specL rest₁ =
                        (([0, 1, 1, 1] : List (Fin 2)) ^ b) +> encCounterHalf specL rest₂ →
                      a = b ∧ encCounterHalf specL rest₁ = encCounterHalf specL rest₂ := by
                    intro a
                    induction a with
                    | zero =>
                        intro b heq
                        cases b with
                        | zero => exact ⟨rfl, heq⟩
                        | succ b' =>
                            rw [list_pow_zero, lb_pow_0111_succ] at heq
                            change encCounterHalf specL rest₁ = _ at heq
                            cases rest₁ with
                            | nil =>
                                have ht := (cons_inj_lb (heq.symm.trans zero_cons_default_lb.symm)).2
                                have hh := congrArg ListBlank.head ht
                                rw [ListBlank.head_cons, default_head] at hh
                                exact absurd hh (by decide)
                            | cons u us =>
                                rcases u with ⟨tu, du⟩
                                cases tu with
                                | L1 => exact (validL_L03_ne_L1 hv₁).elim
                                | L03 => exact (validL_ne_head hv₁ rfl).elim
                                | L0 =>
                                    -- L0(du)::us vs 0,1,1,1,... (exact same contradiction as above!)
                                    cases du with
                                    | succ du' =>
                                        rw [encL_L0_succ] at heq
                                        have ht := (cons_inj_lb heq).2
                                        have hh := congrArg ListBlank.head ht
                                        rw [encL_head_L0, ListBlank.head_cons] at hh
                                        exact absurd hh (by decide)
                                    | zero =>
                                        rw [encL_L0_zero] at heq
                                        have ht := (cons_inj_lb heq).2
                                        cases us with
                                        | nil => exact (validL_L0_ne_nil (validL_tail hv₁)).elim
                                        | cons w ws =>
                                            rcases w with ⟨tw, dw⟩
                                            cases tw with
                                            | L0 => exact (validL_ne_head (validL_tail hv₁) rfl).elim
                                            | L03 =>
                                                have hh := congrArg ListBlank.head ht
                                                rw [encL_head_L03, ListBlank.head_cons] at hh
                                                exact absurd hh (by decide)
                                            | L1 =>
                                                have hne_w : ∀ d rs, ws ≠ (.L1, d) :: rs := by
                                                  intro d rs he; subst he
                                                  exact validL_ne_head (validL_tail (validL_tail hv₁)) rfl
                                                have hhead0 : ((([0, 1, 1, 1] : List (Fin 2)) ^ b') +>
                                                    encCounterHalf specL rest₂).head = 0 := by
                                                  cases b' with
                                                  | zero =>
                                                      simp only [list_pow_zero, ListBlank.append]
                                                      apply encL_nonL1_head0
                                                      intro d rs he; subst he
                                                      exact validL_L03_ne_L1 hv₂
                                                  | succ _ => rw [lb_pow_0111_succ, ListBlank.head_cons]
                                                rw [encL_L1] at ht
                                                have ht' : (([1] : List (Fin 2)) ^ (dw + 1)) +> encCounterHalf specL ws =
                                                    (([1] : List (Fin 2)) ^ 3) +>
                                                      ((([0, 1, 1, 1] : List (Fin 2)) ^ b') +> encCounterHalf specL rest₂) := ht
                                                have ⟨hdw, _⟩ := pow1_eq_pow1_of_not_head1 (dw + 1) 3
                                                  (encL_nonL1_head0 hne_w) hhead0 ht'
                                                have : dw = 2 := by omega
                                                subst this
                                                exact (validL_L0_ne_L1_2 (validL_tail hv₁)).elim
                    | succ a' iha =>
                        intro b heq
                        cases b with
                        | zero =>
                            rw [list_pow_zero, lb_pow_0111_succ] at heq
                            change _ = encCounterHalf specL rest₂ at heq
                            cases rest₂ with
                            | nil =>
                                have ht := (cons_inj_lb (heq.trans zero_cons_default_lb.symm)).2
                                have hh := congrArg ListBlank.head ht
                                rw [ListBlank.head_cons, default_head] at hh
                                exact absurd hh (by decide)
                            | cons u us =>
                                rcases u with ⟨tu, du⟩
                                cases tu with
                                | L1 => exact (validL_L03_ne_L1 hv₂).elim
                                | L03 => exact (validL_ne_head hv₂ rfl).elim
                                | L0 =>
                                    cases du with
                                    | succ du' =>
                                        rw [encL_L0_succ] at heq
                                        have ht := (cons_inj_lb heq).2
                                        have hh := congrArg ListBlank.head ht
                                        rw [ListBlank.head_cons, encL_head_L0] at hh
                                        exact absurd hh (by decide)
                                    | zero =>
                                        rw [encL_L0_zero] at heq
                                        have ht := (cons_inj_lb heq).2
                                        cases us with
                                        | nil => exact (validL_L0_ne_nil (validL_tail hv₂)).elim
                                        | cons w ws =>
                                            rcases w with ⟨tw, dw⟩
                                            cases tw with
                                            | L0 => exact (validL_ne_head (validL_tail hv₂) rfl).elim
                                            | L03 =>
                                                have hh := congrArg ListBlank.head ht
                                                rw [ListBlank.head_cons, encL_head_L03] at hh
                                                exact absurd hh (by decide)
                                            | L1 =>
                                                have hne_w : ∀ d rs, ws ≠ (.L1, d) :: rs := by
                                                  intro d rs he; subst he
                                                  exact validL_ne_head (validL_tail (validL_tail hv₂)) rfl
                                                have hhead0 : ((([0, 1, 1, 1] : List (Fin 2)) ^ a') +>
                                                    encCounterHalf specL rest₁).head = 0 := by
                                                  cases a' with
                                                  | zero =>
                                                      simp only [list_pow_zero, ListBlank.append]
                                                      apply encL_nonL1_head0
                                                      intro d rs he; subst he
                                                      exact validL_L03_ne_L1 hv₁
                                                  | succ _ => rw [lb_pow_0111_succ, ListBlank.head_cons]
                                                rw [encL_L1] at ht
                                                have ht' : (([1] : List (Fin 2)) ^ 3) +>
                                                    ((([0, 1, 1, 1] : List (Fin 2)) ^ a') +> encCounterHalf specL rest₁) =
                                                    (([1] : List (Fin 2)) ^ (dw + 1)) +> encCounterHalf specL ws := ht
                                                have ⟨hdw, _⟩ := pow1_eq_pow1_of_not_head1 3 (dw + 1)
                                                  hhead0 (encL_nonL1_head0 hne_w) ht'
                                                have : dw = 2 := by omega
                                                subst this
                                                exact (validL_L0_ne_L1_2 (validL_tail hv₂)).elim
                        | succ b' =>
                            rw [lb_pow_0111_succ, lb_pow_0111_succ] at heq
                            have h1 := (cons_inj_lb heq).2
                            have h2 := (cons_inj_lb h1).2
                            have h3 := (cons_inj_lb h2).2
                            have h4 := (cons_inj_lb h3).2
                            have ⟨hab, hrt⟩ := iha b' h4
                            exact ⟨congrArg Nat.succ hab, hrt⟩
                  rw [encL_L03, encL_L03] at h
                  have ⟨hd, hrt⟩ := step (d₁ + 1) (d₂ + 1) h
                  have hd' : d₁ = d₂ := by omega
                  subst hd'
                  exact congrArg ((.L03, d₁) :: ·) (ih (validL_tail hv₁) (validL_tail hv₂) hrt)

-- Right-side injectivity + parity separation (`encR_ne_10_encR`)
private theorem encR_ne_default {R : List (TokR × ℕ)} (hv : validRInner R = true) (hne : R ≠ []) :
    encCounterHalf specR R ≠ default := by
  induction R with
  | nil => exact (hne rfl).elim
  | cons r rest ih =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          intro h; rw [encR_R1] at h
          have hh := congrArg ListBlank.head h
          simp only [ListBlank.head_cons, default_head] at hh; exact absurd hh (by decide)
      | R11 =>
          intro h; rw [encR_R11, lb_pow_1010_succ] at h
          have hh := congrArg ListBlank.head h
          simp only [ListBlank.head_cons, default_head] at hh; exact absurd hh (by decide)
      | R2 =>
          intro h; rw [encR_R2, lb_pow_110_succ] at h
          have hh := congrArg ListBlank.head h
          simp only [ListBlank.head_cons, default_head] at hh; exact absurd hh (by decide)
      | R0 =>
          have hne_r : rest ≠ [] := by
            intro hr; subst hr; exact validRInner_R0_ne_nil hv
          have ih' := ih (validRInner_tail hv) hne_r
          intro h; rw [encR_R0] at h
          exact ih' (pow0_eq_default (d + 1) h)

private theorem encR_head_1_of_ne_R0 {R : List (TokR × ℕ)} (hv : R ≠ [])
    (hne : ∀ d rest, R ≠ (.R0, d) :: rest) : (encCounterHalf specR R).head = 1 := by
  cases R with
  | nil => exact (hv rfl).elim
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 => exact (hne d rest rfl).elim
      | R1 => rw [encR_R1, ListBlank.head_cons]
      | R11 => rw [encR_R11, lb_pow_1010_succ, ListBlank.head_cons]
      | R2 => rw [encR_R2, lb_pow_110_succ, ListBlank.head_cons]

private theorem encR_not_start_10_of_ne_R1_R11 {R : List (TokR × ℕ)}
    (h1 : ∀ d rest, R ≠ (.R1, d) :: rest) (h11 : ∀ d rest, R ≠ (.R11, d) :: rest) :
    ∀ t : ListBlank (Fin 2), encCounterHalf specR R ≠ (1 : Fin 2) >> (0 : Fin 2) >> t := by
  intro t heq
  cases R with
  | nil =>
      have hh := congrArg ListBlank.head heq
      simp only [encR_nil, default_head, ListBlank.head_cons] at hh; exact absurd hh (by decide)
  | cons r rest =>
      rcases r with ⟨tr, dr⟩
      cases tr with
      | R1 => exact h1 dr rest rfl
      | R11 => exact h11 dr rest rfl
      | R0 =>
          rw [encR_R0, lb_pow_0_succ] at heq
          have hh := congrArg ListBlank.head heq
          simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
      | R2 =>
          rw [encR_R2, lb_pow_110_succ] at heq
          have h2 := (cons_inj_lb heq).2
          have hh := congrArg ListBlank.head h2
          simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)

private theorem pow1010_ne_10_pow1010 :
    ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
      (∀ u, t₁ ≠ (1 : Fin 2) >> (0 : Fin 2) >> u) →
      (∀ u, t₂ ≠ (1 : Fin 2) >> (0 : Fin 2) >> u) →
      (([1, 0, 1, 0] : List (Fin 2)) ^ a) +> t₁ ≠
        (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ b) +> t₂)
  | 0, _, t₁, _, h1, _ => fun heq => h1 _ heq
  | a + 1, 0, t₁, t₂, _, h2 => by
      intro heq
      rw [lb_pow_1010_succ, list_pow_zero] at heq
      have h' := (cons_inj_lb (cons_inj_lb heq).2).2
      exact h2 _ h'.symm
  | a + 1, b + 1, t₁, t₂, h1, h2 => by
      intro heq
      rw [lb_pow_1010_succ, lb_pow_1010_succ] at heq
      have h' := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb heq).2).2).2).2
      exact pow1010_ne_10_pow1010 a b h1 h2 h'

private theorem pow1010_eq_pow1010 :
    ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
      (∀ u, t₁ ≠ (1 : Fin 2) >> (0 : Fin 2) >> u) →
      (∀ u, t₂ ≠ (1 : Fin 2) >> (0 : Fin 2) >> u) →
      (([1, 0, 1, 0] : List (Fin 2)) ^ a) +> t₁ =
        (([1, 0, 1, 0] : List (Fin 2)) ^ b) +> t₂ →
      a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, b + 1, _, _, h1, _, heq => by
      rw [list_pow_zero, lb_pow_1010_succ] at heq
      exact (h1 _ heq).elim
  | a + 1, 0, _, _, _, h2, heq => by
      rw [list_pow_zero, lb_pow_1010_succ] at heq
      exact (h2 _ heq.symm).elim
  | a + 1, b + 1, _, _, h1, h2, heq => by
      rw [lb_pow_1010_succ, lb_pow_1010_succ] at heq
      have h' := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb heq).2).2).2).2
      have ⟨hab, htt⟩ := pow1010_eq_pow1010 a b h1 h2 h'
      exact ⟨congrArg Nat.succ hab, htt⟩

private theorem encR_not_start_110_of_ne_R2 {R : List (TokR × ℕ)}
    (h2 : ∀ d rest, R ≠ (.R2, d) :: rest) :
    ∀ t : ListBlank (Fin 2), encCounterHalf specR R ≠ (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t := by
  intro t heq
  cases R with
  | nil =>
      have hh := congrArg ListBlank.head heq
      simp only [encR_nil, default_head, ListBlank.head_cons] at hh; exact absurd hh (by decide)
  | cons r rest =>
      rcases r with ⟨tr, dr⟩
      cases tr with
      | R2 => exact h2 dr rest rfl
      | R0 =>
          rw [encR_R0, lb_pow_0_succ] at heq
          have hh := congrArg ListBlank.head heq
          simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
      | R1 =>
          rw [encR_R1] at heq
          have h' := (cons_inj_lb heq).2
          have hh := congrArg ListBlank.head h'
          simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
      | R11 =>
          rw [encR_R11, lb_pow_1010_succ] at heq
          have h' := (cons_inj_lb heq).2
          have hh := congrArg ListBlank.head h'
          simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)

private theorem pow110_eq_pow110 :
    ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
      (∀ u, t₁ ≠ (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> u) →
      (∀ u, t₂ ≠ (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> u) →
      (([1, 1, 0] : List (Fin 2)) ^ a) +> t₁ = (([1, 1, 0] : List (Fin 2)) ^ b) +> t₂ →
      a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, b + 1, _, _, h1, _, heq => by
      rw [list_pow_zero, lb_pow_110_succ] at heq; exact (h1 _ heq).elim
  | a + 1, 0, _, _, _, h2, heq => by
      rw [list_pow_zero, lb_pow_110_succ] at heq; exact (h2 _ heq.symm).elim
  | a + 1, b + 1, _, _, h1, h2, heq => by
      rw [lb_pow_110_succ, lb_pow_110_succ] at heq
      have h' := (cons_inj_lb (cons_inj_lb (cons_inj_lb heq).2).2).2
      have ⟨hab, htt⟩ := pow110_eq_pow110 a b h1 h2 h'
      exact ⟨congrArg Nat.succ hab, htt⟩

private theorem encR_ne_10_encR {R₁ R₂ : List (TokR × ℕ)}
    (hv₁ : validR R₁ = true) (hv₂ : validR R₂ = true) :
    encCounterHalf specR R₁ ≠ (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R₂ := by
  intro h
  have h1_not10 : ∀ d rs, R₁ ≠ (.R1, d) :: rs := by
    intro d rs he; subst he; simp [validR] at hv₁
  have h2_not10 : ∀ d rs, R₂ ≠ (.R1, d) :: rs := by
    intro d rs he; subst he; simp [validR] at hv₂
  cases R₁ with
  | nil =>
      have hh := congrArg ListBlank.head h
      simp only [encR_nil, default_head, ListBlank.head_cons] at hh; exact absurd hh (by decide)
  | cons r₁ rest₁ =>
      rcases r₁ with ⟨t₁, d₁⟩
      cases t₁ with
      | R1 => exact h1_not10 d₁ rest₁ rfl
      | R0 =>
          rw [encR_R0, lb_pow_0_succ] at h
          have hh := congrArg ListBlank.head h
          simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
      | R2 =>
          rw [encR_R2, lb_pow_110_succ] at h
          have hh := congrArg ListBlank.head (cons_inj_lb h).2
          simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
      | R11 =>
          have hne_r1 : ∀ d rs, rest₁ ≠ (.R1, d) :: rs := by
            intro d rs he; subst he; simp [validR, validRInner] at hv₁
          have hne_r11 : ∀ d rs, rest₁ ≠ (.R11, d) :: rs := by
            intro d rs he; subst he; simp [validR, validRInner] at hv₁
          have ht1 := encR_not_start_10_of_ne_R1_R11 hne_r1 hne_r11
          cases R₂ with
          | nil =>
              rw [encR_R11] at h
              exact pow1010_ne_10_pow1010 (d₁ + 1) 0 ht1
                (encR_not_start_10_of_ne_R1_R11 (R := []) (by simp) (by simp))
                (by simpa only [list_pow_zero, ListBlank.append] using h)
          | cons r₂ rest₂ =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R1 => exact h2_not10 d₂ rest₂ rfl
              | R11 =>
                  have hne_r21 : ∀ d rs, rest₂ ≠ (.R1, d) :: rs := by
                    intro d rs he; subst he; simp [validR, validRInner] at hv₂
                  have hne_r211 : ∀ d rs, rest₂ ≠ (.R11, d) :: rs := by
                    intro d rs he; subst he; simp [validR, validRInner] at hv₂
                  rw [encR_R11, encR_R11] at h
                  exact pow1010_ne_10_pow1010 (d₁ + 1) (d₂ + 1) ht1
                    (encR_not_start_10_of_ne_R1_R11 hne_r21 hne_r211) h
              | R0 =>
                  rw [encR_R11] at h
                  have h2' := encR_not_start_10_of_ne_R1_R11
                    (R := (.R0, d₂) :: rest₂) (by simp) (by simp)
                  exact pow1010_ne_10_pow1010 (d₁ + 1) 0 ht1 h2' h
              | R2 =>
                  rw [encR_R11] at h
                  have h2' := encR_not_start_10_of_ne_R1_R11
                    (R := (.R2, d₂) :: rest₂) (by simp) (by simp)
                  exact pow1010_ne_10_pow1010 (d₁ + 1) 0 ht1 h2' h

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    validRInner R₁ = true → validRInner R₂ = true →
    encCounterHalf specR R₁ = encCounterHalf specR R₂ → R₁ = R₂ := by
  intro R₁
  induction R₁ with
  | nil =>
      intro R₂ _ hv₂ h
      by_cases hne : R₂ = []
      · exact hne.symm
      · exact (encR_ne_default hv₂ hne h.symm).elim
  | cons r₁ rest₁ ih =>
      intro R₂ hv₁ hv₂ h
      cases R₂ with
      | nil => exact (encR_ne_default hv₁ (List.cons_ne_nil _ _) h).elim
      | cons r₂ rest₂ =>
          rcases r₁ with ⟨t₁, d₁⟩
          rcases r₂ with ⟨t₂, d₂⟩
          cases t₁ with
          | R0 =>
              have hne1 : rest₁ ≠ [] := by intro he; subst he; exact validRInner_R0_ne_nil hv₁
              have hno1 : ∀ d rs, rest₁ ≠ (.R0, d) :: rs := by
                intro d rs he; subst he; simp [validRInner] at hv₁
              cases t₂ with
              | R0 =>
                  have hne2 : rest₂ ≠ [] := by intro he; subst he; exact validRInner_R0_ne_nil hv₂
                  have hno2 : ∀ d rs, rest₂ ≠ (.R0, d) :: rs := by
                    intro d rs he; subst he; simp [validRInner] at hv₂
                  rw [encR_R0, encR_R0] at h
                  have ⟨hd, ht⟩ := pow0_eq_pow0_of_head1 (d₁ + 1) (d₂ + 1)
                    (encR_head_1_of_ne_R0 hne1 hno1) (encR_head_1_of_ne_R0 hne2 hno2) h
                  have hd' : d₁ = d₂ := by omega
                  subst hd'
                  exact congrArg ((.R0, d₁) :: ·) (ih (validRInner_tail hv₁) (validRInner_tail hv₂) ht)
              | R1 =>
                  rw [encR_R0, lb_pow_0_succ, encR_R1] at h
                  have hh := congrArg ListBlank.head h
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R11 =>
                  rw [encR_R0, lb_pow_0_succ, encR_R11, lb_pow_1010_succ] at h
                  have hh := congrArg ListBlank.head h
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R2 =>
                  rw [encR_R0, lb_pow_0_succ, encR_R2, lb_pow_110_succ] at h
                  have hh := congrArg ListBlank.head h
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
          | R1 =>
              have hd1 := validRInner_R1_d_zero hv₁; subst hd1
              have hvr1 : validR rest₁ = true :=
                validR_of_validRInner (validRInner_tail hv₁) (fun d rs he => by
                  subst he; simp [validRInner] at hv₁)
              cases t₂ with
              | R0 =>
                  rw [encR_R1, encR_R0, lb_pow_0_succ] at h
                  have hh := congrArg ListBlank.head h
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R2 =>
                  rw [encR_R1, encR_R2, lb_pow_110_succ] at h
                  have hh := congrArg ListBlank.head (cons_inj_lb h).2
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R1 =>
                  have hd2 := validRInner_R1_d_zero hv₂; subst hd2
                  rw [encR_R1, encR_R1] at h
                  have ht := (cons_inj_lb (cons_inj_lb h).2).2
                  exact congrArg ((.R1, 0) :: ·) (ih (validRInner_tail hv₁) (validRInner_tail hv₂) ht)
              | R11 =>
                  rw [encR_R1] at h
                  have hvr2 : validR ((.R11, d₂) :: rest₂) = true := hv₂
                  exact (encR_ne_10_encR hvr2 hvr1 h.symm).elim
          | R11 =>
              cases t₂ with
              | R0 =>
                  rw [encR_R11, lb_pow_1010_succ, encR_R0, lb_pow_0_succ] at h
                  have hh := congrArg ListBlank.head h
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R2 =>
                  rw [encR_R11, lb_pow_1010_succ, encR_R2, lb_pow_110_succ] at h
                  have hh := congrArg ListBlank.head (cons_inj_lb h).2
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R1 =>
                  have hd2 := validRInner_R1_d_zero hv₂; subst hd2
                  rw [encR_R1] at h
                  have hvr1 : validR ((.R11, d₁) :: rest₁) = true := hv₁
                  have hvr2 : validR rest₂ = true :=
                    validR_of_validRInner (validRInner_tail hv₂) (fun d rs he => by
                      subst he; simp [validRInner] at hv₂)
                  exact (encR_ne_10_encR hvr1 hvr2 h).elim
              | R11 =>
                  have hno1a : ∀ d rs, rest₁ ≠ (.R1, d) :: rs := by
                    intro d rs he; subst he; simp [validRInner] at hv₁
                  have hno1b : ∀ d rs, rest₁ ≠ (.R11, d) :: rs := by
                    intro d rs he; subst he; simp [validRInner] at hv₁
                  have hno2a : ∀ d rs, rest₂ ≠ (.R1, d) :: rs := by
                    intro d rs he; subst he; simp [validRInner] at hv₂
                  have hno2b : ∀ d rs, rest₂ ≠ (.R11, d) :: rs := by
                    intro d rs he; subst he; simp [validRInner] at hv₂
                  rw [encR_R11, encR_R11] at h
                  have ⟨hd, ht⟩ := pow1010_eq_pow1010 (d₁ + 1) (d₂ + 1)
                    (encR_not_start_10_of_ne_R1_R11 hno1a hno1b)
                    (encR_not_start_10_of_ne_R1_R11 hno2a hno2b) h
                  have hd' : d₁ = d₂ := by omega
                  subst hd'
                  exact congrArg ((.R11, d₁) :: ·) (ih (validRInner_tail hv₁) (validRInner_tail hv₂) ht)
          | R2 =>
              cases t₂ with
              | R0 =>
                  rw [encR_R2, lb_pow_110_succ, encR_R0, lb_pow_0_succ] at h
                  have hh := congrArg ListBlank.head h
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R1 =>
                  rw [encR_R2, lb_pow_110_succ, encR_R1] at h
                  have hh := congrArg ListBlank.head (cons_inj_lb h).2
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R11 =>
                  rw [encR_R2, lb_pow_110_succ, encR_R11, lb_pow_1010_succ] at h
                  have hh := congrArg ListBlank.head (cons_inj_lb h).2
                  simp only [ListBlank.head_cons] at hh; exact absurd hh (by decide)
              | R2 =>
                  have hno1 : ∀ d rs, rest₁ ≠ (.R2, d) :: rs := by
                    intro d rs he; subst he; simp [validRInner] at hv₁
                  have hno2 : ∀ d rs, rest₂ ≠ (.R2, d) :: rs := by
                    intro d rs he; subst he; simp [validRInner] at hv₂
                  rw [encR_R2, encR_R2] at h
                  have ⟨hd, ht⟩ := pow110_eq_pow110 (d₁ + 1) (d₂ + 1)
                    (encR_not_start_110_of_ne_R2 hno1) (encR_not_start_110_of_ne_R2 hno2) h
                  have hd' : d₁ = d₂ := by omega
                  subst hd'
                  exact congrArg ((.R2, d₁) :: ·) (ih (validRInner_tail hv₁) (validRInner_tail hv₂) ht)

theorem evalListCounterCfg_inj :
    ∀ s₁ s₂, sys.validState s₁ = true → sys.validState s₂ = true →
      evalListCounterCfg s₁ = evalListCounterCfg s₂ → s₁ = s₂ := by
  intro s₁ s₂ hv₁ hv₂ heq
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [sys, validState, Bool.and_eq_true] at hv₁ hv₂
  cases m₁ <;> cases m₂ <;>
    simp only [evalListCounterCfg, modePfxL, modePfxR, ListBlank.append,
      ListBlank.head_cons, ListBlank.tail_cons, Cfg.mk.injEq, Option.some.injEq,
      Tape.mk.injEq] at heq
  -- Note: Lean splits the 49 mode pairs; 42 mismatched-q pairs close automatically below.
  all_goals try (rcases heq with ⟨hq, _⟩; exact absurd hq (by decide))
  · -- mSEP0 vs mSEP0
    rcases heq with ⟨_, _, hL, hR⟩
    have hL' := (cons_inj_lb hL).2
    rw [encL_inj hv₁.1 hv₂.1 hL', encR_inj (validRInner_of_validR hv₁.2) (validRInner_of_validR hv₂.2) hR]
  · -- mSEP0 vs mSEP1
    rcases heq with ⟨_, _, _, hR⟩
    exact (encR_ne_10_encR hv₁.2 hv₂.2 hR).elim
  · -- mSEP1 vs mSEP0
    rcases heq with ⟨_, _, _, hR⟩
    exact (encR_ne_10_encR hv₂.2 hv₁.2 hR.symm).elim
  · -- mSEP1 vs mSEP1
    rcases heq with ⟨_, _, hL, hR⟩
    have hL' := (cons_inj_lb hL).2
    have hR' := (cons_inj_lb (cons_inj_lb hR).2).2
    rw [encL_inj hv₁.1 hv₂.1 hL', encR_inj (validRInner_of_validR hv₁.2) (validRInner_of_validR hv₂.2) hR']
  · -- mC vs mC
    rcases heq with ⟨_, hhd, hL, htl⟩
    have hL' := (cons_inj_lb (cons_inj_lb (cons_inj_lb hL).2).2).2
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← ListBlank.cons_head_tail (encCounterHalf specR R₁),
        ← ListBlank.cons_head_tail (encCounterHalf specR R₂), hhd, htl]
    rw [encL_inj hv₁.1 hv₂.1 hL', encR_inj (validRInner_of_validR hv₁.2) (validRInner_of_validR hv₂.2) hR]
  · -- mE10 vs mE10
    rcases heq with ⟨_, _, hL, hR⟩
    have hR' := (cons_inj_lb hR).2
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj (validRInner_of_validR hv₁.2) (validRInner_of_validR hv₂.2) hR']
  · -- mE10 vs mE11
    rcases heq with ⟨_, _, _, hR⟩
    exact (encR_ne_10_encR hv₁.2 hv₂.2 (cons_inj_lb hR).2).elim
  · -- mE11 vs mE10
    rcases heq with ⟨_, _, _, hR⟩
    exact (encR_ne_10_encR hv₂.2 hv₁.2 (cons_inj_lb hR).2.symm).elim
  · -- mE11 vs mE11
    rcases heq with ⟨_, _, hL, hR⟩
    have hR' := (cons_inj_lb (cons_inj_lb (cons_inj_lb hR).2).2).2
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj (validRInner_of_validR hv₁.2) (validRInner_of_validR hv₂.2) hR']
  · -- mF10 vs mF10
    rcases heq with ⟨_, _, hL, hR⟩
    have hR' := (cons_inj_lb (cons_inj_lb hR).2).2
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj (validRInner_of_validR hv₁.2) (validRInner_of_validR hv₂.2) hR']
  · -- mF10 vs mF11
    rcases heq with ⟨_, _, _, hR⟩
    have hR' := (cons_inj_lb (cons_inj_lb hR).2).2
    exact (encR_ne_10_encR hv₁.2 hv₂.2 hR').elim
  · -- mF11 vs mF10
    rcases heq with ⟨_, _, _, hR⟩
    have hR' := (cons_inj_lb (cons_inj_lb hR).2).2
    exact (encR_ne_10_encR hv₂.2 hv₁.2 hR'.symm).elim
  · -- mF11 vs mF11
    rcases heq with ⟨_, _, hL, hR⟩
    have hR' := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb hR).2).2).2).2
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj (validRInner_of_validR hv₁.2) (validRInner_of_validR hv₂.2) hR']

-- True Cantor cylinder-exclusion nowhere density (`GLC-3`) on R via `NoFactor [1, 1, 1]`!
private theorem no111_cons0 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((0 : Fin 2) >> t).nth pos = 1 ∧ ((0 : Fin 2) >> t).nth (pos + 1) = 1 ∧
      ((0 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => simp [ListBlank.nth_zero, ListBlank.head_cons] at h0
  | p + 1 =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 1 + 1 = (p + 1) + 1 by rfl, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 1 + 2 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no111_pow0 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([0] : List (Fin 2)) ^ n) +> t).nth pos = 1 ∧
      ((([0] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 1 ∧
      ((([0] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ n ih => exact no111_cons0 ih

private theorem no111_cons10 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((1 : Fin 2) >> (0 : Fin 2) >> t).nth pos = 1 ∧
      ((1 : Fin 2) >> (0 : Fin 2) >> t).nth (pos + 1) = 1 ∧
      ((1 : Fin 2) >> (0 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h1
  | 1 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h0
  | p + 2 =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 2 + 1 = (p + 1) + 2 by omega, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 2 + 2 = (p + 2) + 2 by omega, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no111_cons110 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t).nth pos = 1 ∧
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t).nth (pos + 1) = 1 ∧
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 =>
      simp [show (0 : ℕ) + 2 = 2 by rfl, ListBlank.nth_succ, ListBlank.nth_zero,
        ListBlank.tail_cons, ListBlank.head_cons] at h2
  | 1 =>
      simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h1
  | 2 =>
      simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h0
  | p + 3 =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 3 + 1 = (p + 1) + 3 by omega, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 3 + 2 = (p + 2) + 3 by omega, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no111_pow1010 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([1, 0, 1, 0] : List (Fin 2)) ^ n) +> t).nth pos = 1 ∧
      ((([1, 0, 1, 0] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 1 ∧
      ((([1, 0, 1, 0] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ n ih => exact no111_cons10 (no111_cons10 ih)

private theorem no111_pow110 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([1, 1, 0] : List (Fin 2)) ^ n) +> t).nth pos = 1 ∧
      ((([1, 1, 0] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 1 ∧
      ((([1, 1, 0] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ n ih => exact no111_cons110 ih

private theorem no111_encR : ∀ (R : List (TokR × ℕ)),
    ∀ pos : ℕ, ¬((encCounterHalf specR R).nth pos = 1 ∧
      (encCounterHalf specR R).nth (pos + 1) = 1 ∧
      (encCounterHalf specR R).nth (pos + 2) = 1)
  | [], pos => by
      intro ⟨h0, _, _⟩
      have : (default : ListBlank (Fin 2)).nth pos = 0 := rfl
      rw [encR_nil, this] at h0; cases h0
  | (.R0, d) :: Rs, pos => by
      rw [encR_R0]; exact no111_pow0 (d + 1) (no111_encR Rs) pos
  | (.R1, _) :: Rs, pos => by
      rw [encR_R1]; exact no111_cons10 (no111_encR Rs) pos
  | (.R11, d) :: Rs, pos => by
      rw [encR_R11]; exact no111_pow1010 (d + 1) (no111_encR Rs) pos
  | (.R2, d) :: Rs, pos => by
      rw [encR_R2]; exact no111_pow110 (d + 1) (no111_encR Rs) pos

theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specR s.R) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(1 : Fin 2), 1, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no111_encR s.R pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 5: Inductive Sweeps, Raw Micro-Step Lemmas & `GLCFinalStepDir`
-- ============================================================================

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm cfg 0 = some cfg := rfl

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h1 h2

private theorem glcDir_add {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d : Dir}
    (hn : 1 ≤ n) (h1 : multiStep target_tm c₁ m = some c₂)
    (h2 : GLCFinalStepDir target_tm c₂ n d) :
    GLCFinalStepDir target_tm c₁ (m + n) d := by
  rcases h2 with ⟨c_prev, hprev, hdir⟩
  refine ⟨c_prev, ?_, hdir⟩
  rw [show m + n - 1 = m + (n - 1) by omega]
  exact ms_add h1 hprev

/-- Single 4-step `SEP` sweep across `[1, 0, 1, 0]` pushing `[1, 1, 1, 0]` onto `L`. -/
private theorem step_SEP_one_1010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 4 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

/-- Inductive rightward `mSEP0`/`mSEP1` sweep across `m` copies of `[1, 0, 1, 0]` (`4 * m` raw steps). -/
theorem step_SEP_pow1010 (m : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (([1, 0, 1, 0] : List (Fin 2)) ^ m) +> r⟩⟩ (4 * m) =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> ((([1, 1, 1, 0] : List (Fin 2)) ^ m) +> l), r⟩⟩ := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ_left ([1, 0, 1, 0] : List (Fin 2)) m, append_assoc_lb]
      have h1 := step_SEP_one_1010 l ((([1, 0, 1, 0] : List (Fin 2)) ^ m) +> r)
      have h2 := ih ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)
      have hpow : (([1, 1, 1, 0] : List (Fin 2)) ^ m) +>
          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) =
          (([1, 1, 1, 0] : List (Fin 2)) ^ (m + 1)) +> l := by
        change (([1, 1, 1, 0] : List (Fin 2)) ^ m) +> (([1, 1, 1, 0] : List (Fin 2)) +> l) = _
        rw [← append_assoc_lb, show ([1, 1, 1, 0] : List (Fin 2)) ^ (m + 1) =
          (([1, 1, 1, 0] : List (Fin 2)) ^ m) ++ [1, 1, 1, 0] by
            have := list_pow_add ([1, 1, 1, 0] : List (Fin 2)) m 1
            simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 4 * (m + 1) = 4 + 4 * m by omega]
      exact ms_add h1 h2

/-- Single 6-step `E1` sweep across `[1, 1, 1, 0]` pushing `[1, 0, 1, 0]` onto `R`. -/
private theorem step_E1_one_1110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> r)) 6 =
      some (((1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

/-- Inductive leftward `mE10`/`mE11` sweep across `m` copies of `[1, 1, 1, 0]` (`6 * m` raw steps). -/
theorem step_E1_pow1110 (m : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> ((([1, 1, 1, 0] : List (Fin 2)) ^ m) +> l)) <{{4}} ((0 : Fin 2) >> r)) (6 * m) =
      some (((1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ m) +> r))) := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ_left ([1, 1, 1, 0] : List (Fin 2)) m, append_assoc_lb]
      have h1 := step_E1_one_1110 ((([1, 1, 1, 0] : List (Fin 2)) ^ m) +> l) r
      have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)
      have hpow : (([1, 0, 1, 0] : List (Fin 2)) ^ m) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) =
          (([1, 0, 1, 0] : List (Fin 2)) ^ (m + 1)) +> r := by
        change (([1, 0, 1, 0] : List (Fin 2)) ^ m) +> (([1, 0, 1, 0] : List (Fin 2)) +> r) = _
        rw [← append_assoc_lb, show ([1, 0, 1, 0] : List (Fin 2)) ^ (m + 1) =
          (([1, 0, 1, 0] : List (Fin 2)) ^ m) ++ [1, 0, 1, 0] by
            have := list_pow_add ([1, 0, 1, 0] : List (Fin 2)) m 1
            simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 6 * (m + 1) = 6 + 6 * m by omega]
      exact ms_add h1 h2

/-- Single 14-step `F1` cycle across `[1, 1, 1, 1]` producing `mF11` with `[0, 0]` prepended on `R`. -/
private theorem raw_F10_1111_14 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 14 =
      some (((0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

/-- Inductive `mF11` leftward sweep across `q` copies of `[1, 1, 1, 1]` (`14 * q` raw steps). -/
theorem step_F1_pow1111 (q : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> ((([1, 1, 1, 1] : List (Fin 2)) ^ q) +> l)) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) (14 * q) =
      some (((0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
          ((([0, 0, 1, 0] : List (Fin 2)) ^ q) +> r))) := by
  induction q generalizing r with
  | zero => rfl
  | succ q ih =>
      rw [list_pow_succ_left ([1, 1, 1, 1] : List (Fin 2)) q, append_assoc_lb]
      have h1 : multiStep target_tm
          (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
            ((([1, 1, 1, 1] : List (Fin 2)) ^ q) +> l)) <{{5}}
            ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 14 =
          some (((0 : Fin 2) >> ((([1, 1, 1, 1] : List (Fin 2)) ^ q) +> l)) <{{5}}
            ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) :=
        raw_F10_1111_14 _ ((1 : Fin 2) >> (0 : Fin 2) >> r)
      have h2 := ih ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)
      have hpow : (([0, 0, 1, 0] : List (Fin 2)) ^ q) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r) =
          (([0, 0, 1, 0] : List (Fin 2)) ^ (q + 1)) +> r := by
        change (([0, 0, 1, 0] : List (Fin 2)) ^ q) +> (([0, 0, 1, 0] : List (Fin 2)) +> r) = _
        rw [← append_assoc_lb, show ([0, 0, 1, 0] : List (Fin 2)) ^ (q + 1) =
          (([0, 0, 1, 0] : List (Fin 2)) ^ q) ++ [0, 0, 1, 0] by
            have := list_pow_add ([0, 0, 1, 0] : List (Fin 2)) q 1
            simpa [list_pow_one] using this]
      rw [hpow] at h2
      rw [show 14 * (q + 1) = 14 + 14 * q by omega]
      exact ms_add h1 h2

-- Raw micro-step lemmas for `mC` (with `GLCFinalStepDir` on every `true → false` flip!)
private theorem raw_C_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> default) 2 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> default)) ∧
    GLCFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> default) 2 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      default_head, default_tail, zero_cons_default_lb]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, default⟩⟩, ?_, ?_⟩
    · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
        step, target_tm, Tape.write, Tape.move, default_head, default_tail]
    · rfl

private theorem raw_C_1010_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}>
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 1 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l,
        (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_C_00 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> r)) 2 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> r)) ∧
    GLCFinalStepDir target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> r)) 2 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_C_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) 4 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, (1 : Fin 2) >> r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_C_110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) ∧
    GLCFinalStepDir target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 3 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l,
      (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Raw micro-step lemmas for `mSEP0` (with `GLCFinalStepDir` on `true → false`)
private theorem raw_SEP0_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, default⟩⟩ 4 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> default)) ∧
    GLCFinalStepDir target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, default⟩⟩ 4 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      default_head, default_tail, zero_cons_default_lb]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, default⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, default_head, default_tail]

private theorem raw_SEP0_000 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 4 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> r)) ∧
    GLCFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 4 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP0_001 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r⟩⟩ 6 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, (1 : Fin 2) >> r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP0_010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 3 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP0_0110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) ∧
    GLCFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 5 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP0_110_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default⟩⟩ 6 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> default)) ∧
    GLCFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default⟩⟩ 6 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      default_head, default_tail, zero_cons_default_lb]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, default⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      default_head, default_tail]

private theorem raw_SEP0_11000 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 6 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> r)) ∧
    GLCFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 6 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP0_11001 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r⟩⟩ 8 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, (1 : Fin 2) >> r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP0_11010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 5 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP0_110110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 7 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) ∧
    GLCFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 7 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l,
      (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Raw micro-step lemmas for `mSEP1` (with `GLCFinalStepDir` on `true → false`)
private theorem raw_SEP1_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> default⟩⟩ 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> default)) ∧
    GLCFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> default⟩⟩ 5 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      default_head, default_tail, zero_cons_default_lb]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, default⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      default_head, default_tail]

private theorem raw_SEP1_00 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> r)) ∧
    GLCFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 5 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP1_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r⟩⟩ 7 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, (1 : Fin 2) >> r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP1_110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 6 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) ∧
    GLCFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 6 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l,
      (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Raw micro-step lemmas for `mE1` (`has1 = false` and `has1 = true`)
private theorem raw_E1_0_to_C (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 4 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> r) ∧
    GLCFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 4 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 1, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_0_10 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 5 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩ ∧
    GLCFinalStepDir target_tm
      (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 5 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 2, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_100_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 3 =
      some cfg_h ∧ (step target_tm cfg_h).isNone := by
  refine ⟨⟨some 4, ⟨0, l, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_,
    by simp [step, target_tm]⟩
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_101 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 3 =
      some (((1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 3 =
      some (((0 : Fin 2) >> l) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_1111 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 9 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩ ∧
    GLCFinalStepDir target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 9 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 2, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Raw micro-step lemmas for `mF1`
private theorem raw_F1_0_to_C (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> r) ∧
    GLCFinalStepDir target_tm
      (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) 5 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 1, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_0_10 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 6 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩ ∧
    GLCFinalStepDir target_tm
      (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) 6 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 2, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_100_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
      some cfg_h ∧ (step target_tm cfg_h).isNone := by
  refine ⟨⟨some 4, ⟨0, l, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩,
    ?_, by simp [step, target_tm]⟩
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_101 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
      some (((1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
      some (((0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_1110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 6 =
      some (((1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- ============================================================================
-- Section 6: `CounterHalfUpdate`, `IsPurePushR` Monoid & `StrictCounterProgress` Helpers
-- ============================================================================

private theorem hu_refl {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (X : List (Tok × ℕ)) : CounterHalfUpdate spec X X 0 0 false :=
  Or.inl ⟨[], [], X, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseA {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest)
      (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_caseB {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (hst : 1 ≤ spec.stride t) :
    CounterHalfUpdate spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest)
      (stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length)
      (stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length)
      (decide (d' < d ∧ 2 ≤ d)) :=
  Or.inr ⟨u, v, t, d, d', rest, rfl, rfl, hst, rfl, rfl, rfl⟩

private theorem hu_prepend_L {Tok : Type*} {spec : CounterRecordSpec (Fin 2) Tok}
    (u₀ : List (Tok × ℕ)) {X X' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : CounterHalfUpdate spec X X' rd wr p) :
    CounterHalfUpdate spec (u₀ ++ X) X' (stackRecordBitLen spec u₀ + rd) wr p := by
  rcases h with ⟨u, v, rest, hX, hX', hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hX, hX', hst, hrd, hwr, hp⟩
  · subst hX; subst hX'; subst hrd; subst hwr; subst hp
    exact Or.inl ⟨u₀ ++ u, v, rest, (List.append_assoc u₀ u rest).symm, rfl,
      (stackLen_append spec u₀ u).symm, rfl, rfl⟩
  · subst hX; subst hX'; subst hrd; subst hwr; subst hp
    refine Or.inr ⟨u₀ ++ u, v, t, d, d', rest, (List.append_assoc u₀ u _).symm, rfl, hst, ?_, rfl, rfl⟩
    rw [stackLen_append, Nat.add_assoc]

private theorem hu_prepend_R {Tok : Type*} {spec : CounterRecordSpec (Fin 2) Tok}
    (v₀ : List (Tok × ℕ)) {X X' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : CounterHalfUpdate spec X X' rd wr p) :
    CounterHalfUpdate spec X (v₀ ++ X') rd (stackRecordBitLen spec v₀ + wr) p := by
  rcases h with ⟨u, v, rest, hX, hX', hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hX, hX', hst, hrd, hwr, hp⟩
  · subst hX; subst hX'; subst hrd; subst hwr; subst hp
    exact Or.inl ⟨u, v₀ ++ v, rest, rfl, (List.append_assoc v₀ v rest).symm, rfl,
      (stackLen_append spec v₀ v).symm, rfl⟩
  · subst hX; subst hX'; subst hrd; subst hwr; subst hp
    refine Or.inr ⟨u, v₀ ++ v, t, d, d', rest, rfl, (List.append_assoc v₀ v _).symm, hst, rfl, ?_, rfl⟩
    rw [stackLen_append, Nat.add_assoc]

private theorem recLenR_diff {t : TokR} {d d' : ℕ} (hle : d ≤ d') (hst : 1 ≤ specR.stride t) :
    recordBitLen specR (t, d') =
      recordBitLen specR (t, d) + (d' - d) * specR.stride t * (specR.body t).length := by
  cases t with
  | R1 => simp [specR] at hst
  | R0 => rw [recLenR_R0, recLenR_R0]; simp only [specR, List.length_cons, List.length_nil]; omega
  | R11 => rw [recLenR_R11, recLenR_R11]; simp only [specR, List.length_cons, List.length_nil]; omega
  | R2 => rw [recLenR_R2, recLenR_R2]; simp only [specR, List.length_cons, List.length_nil]; omega

/-- Transitive pure head-push monoid on `R`: covers all `cons`, `pushR11`, `pushR2_one`,
    `pushR0_two`, and `pushR010Rep` operations with exact bitlen delta and `rd = 0`, `peel = false`. -/
private def IsPurePushR (R R' : List (TokR × ℕ)) (wr : ℕ) : Prop :=
  (∃ v, R' = v ++ R ∧ stackRecordBitLen specR v = wr) ∨
  (∃ v t d d' rest, R = (t, d) :: rest ∧ R' = v ++ (t, d') :: rest ∧
    1 ≤ specR.stride t ∧ d ≤ d' ∧
    stackRecordBitLen specR v + (d' - d) * specR.stride t * (specR.body t).length = wr)

private theorem isPurePushR_refl (R : List (TokR × ℕ)) : IsPurePushR R R 0 :=
  Or.inl ⟨[], rfl, rfl⟩

private theorem isPurePushR_to_hu {R R' : List (TokR × ℕ)} {wr : ℕ}
    (h : IsPurePushR R R' wr) : CounterHalfUpdate specR R R' 0 wr false := by
  rcases h with ⟨v, hR', hwr⟩ | ⟨v, t, d, d', rest, hR, hR', hst, hle, hwr⟩
  · exact Or.inl ⟨[], v, R, rfl, hR', rfl, hwr.symm, rfl⟩
  · refine Or.inr ⟨[], v, t, d, d', rest, hR, hR', hst, ?_, hwr.symm, ?_⟩
    · simp only [stackRecordBitLen, Nat.zero_add]
      rw [Nat.sub_eq_zero_of_le hle]; simp
    · symm; exact decide_eq_false (by omega)

private theorem isPurePushR_bitlen {R R' : List (TokR × ℕ)} {wr : ℕ}
    (h : IsPurePushR R R' wr) :
    stackRecordBitLen specR R' = stackRecordBitLen specR R + wr := by
  rcases h with ⟨v, hR', hwr⟩ | ⟨v, t, d, d', rest, hR, hR', hst, hle, hwr⟩
  · rw [hR', stackLen_append, hwr]; omega
  · rw [hR, hR', stackLen_append]
    simp only [stackRecordBitLen]
    have hd := recLenR_diff hle hst
    omega

private theorem isPurePushR_ne_nil {R R' : List (TokR × ℕ)} {wr : ℕ}
    (h : IsPurePushR R R' wr) (hpos : 1 ≤ wr) : R' ≠ [] := by
  intro heq
  have hb := isPurePushR_bitlen h
  rw [heq] at hb
  simp only [stackRecordBitLen] at hb
  omega

private theorem isPurePushR_trans {R₀ R₁ R₂ : List (TokR × ℕ)} {w₁ w₂ : ℕ}
    (h₁ : IsPurePushR R₀ R₁ w₁) (h₂ : IsPurePushR R₁ R₂ w₂) :
    IsPurePushR R₀ R₂ (w₁ + w₂) := by
  rcases h₁ with ⟨v₁, hR1, hw1⟩ | ⟨v₁, t₀, d₀, d₀', rest₀, hR0, hR1, hst0, hle0, hw1⟩
  · rcases h₂ with ⟨v₂, hR2, hw2⟩ | ⟨v₂, t₁, d₁, d₁', rest₁, hR1', hR2, hst1, hle1, hw2⟩
    · refine Or.inl ⟨v₂ ++ v₁, ?_, ?_⟩
      · rw [hR2, hR1, List.append_assoc]
      · rw [stackLen_append, hw1, hw2]; omega
    · cases v₁ with
      | nil =>
          simp only [List.nil_append] at hR1
          rw [hR1] at hR1'
          have hw1' : w₁ = 0 := hw1.symm
          subst hw1'
          refine Or.inr ⟨v₂, t₁, d₁, d₁', rest₁, hR1', hR2, hst1, hle1, ?_⟩
          omega
      | cons a vs₁ =>
          rw [hR1] at hR1'
          simp only [List.cons_append, List.cons.injEq] at hR1'
          rcases hR1' with ⟨rfl, hrest⟩
          refine Or.inl ⟨v₂ ++ (t₁, d₁') :: vs₁, ?_, ?_⟩
          · rw [hR2, ← hrest]; simp [List.append_assoc]
          · rw [stackLen_append]
            simp only [stackRecordBitLen] at hw1 ⊢
            have hd := recLenR_diff hle1 hst1
            omega
  · rcases h₂ with ⟨v₂, hR2, hw2⟩ | ⟨v₂, t₁, d₁, d₁', rest₁, hR1', hR2, hst1, hle1, hw2⟩
    · refine Or.inr ⟨v₂ ++ v₁, t₀, d₀, d₀', rest₀, hR0, ?_, hst0, hle0, ?_⟩
      · rw [hR2, hR1, List.append_assoc]
      · rw [stackLen_append]; omega
    · cases v₁ with
      | nil =>
          simp only [List.nil_append] at hR1
          rw [hR1] at hR1'
          simp only [List.cons.injEq, Prod.mk.injEq] at hR1'
          rcases hR1' with ⟨⟨rfl, rfl⟩, rfl⟩
          refine Or.inr ⟨v₂, t₀, d₀, d₁', rest₀, hR0, hR2, hst0, le_trans hle0 hle1, ?_⟩
          simp only [stackRecordBitLen, Nat.zero_add] at hw1
          have hsub : d₁' - d₀ = (d₁' - d₀') + (d₀' - d₀) := by omega
          rw [hsub, Nat.add_mul, Nat.add_mul]
          omega
      | cons a vs₁ =>
          rw [hR1] at hR1'
          simp only [List.cons_append, List.cons.injEq] at hR1'
          rcases hR1' with ⟨rfl, hrest⟩
          refine Or.inr ⟨v₂ ++ (t₁, d₁') :: vs₁, t₀, d₀, d₀', rest₀, hR0, ?_, hst0, hle0, ?_⟩
          · rw [hR2, ← hrest]; simp [List.append_assoc]
          · rw [stackLen_append]
            simp only [stackRecordBitLen] at hw1 ⊢
            have hd := recLenR_diff hle1 hst1
            omega

private theorem isPurePushR_cons (x : TokR × ℕ) (R : List (TokR × ℕ)) :
    IsPurePushR R (x :: R) (recordBitLen specR x) :=
  Or.inl ⟨[x], rfl, by simp [stackRecordBitLen]⟩

private theorem isPurePushR_pushR11 (k : ℕ) (R : List (TokR × ℕ)) :
    IsPurePushR R (pushR11 k R) (4 * (k + 1)) := by
  cases R with
  | nil => exact Or.inl ⟨[(.R11, k)], rfl, by simp [stackRecordBitLen, recLenR_R11]⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R11 =>
          refine Or.inr ⟨[], .R11, d, d + k + 1, rest, rfl, rfl, by decide, by omega, ?_⟩
          simp only [stackRecordBitLen, Nat.zero_add, specR, List.length_cons, List.length_nil]
          omega
      | R0 => exact Or.inl ⟨[(.R11, k)], rfl, by simp [stackRecordBitLen, recLenR_R11]⟩
      | R1 => exact Or.inl ⟨[(.R11, k)], rfl, by simp [stackRecordBitLen, recLenR_R11]⟩
      | R2 => exact Or.inl ⟨[(.R11, k)], rfl, by simp [stackRecordBitLen, recLenR_R11]⟩

private theorem isPurePushR_pushR2_one (R : List (TokR × ℕ)) :
    IsPurePushR R (pushR2_one R) 3 := by
  cases R with
  | nil => exact Or.inl ⟨[(.R2, 0)], rfl, by simp [stackRecordBitLen, recLenR_R2]⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R2 =>
          refine Or.inr ⟨[], .R2, d, d + 1, rest, rfl, rfl, by decide, by omega, ?_⟩
          simp only [stackRecordBitLen, Nat.zero_add, specR, List.length_cons, List.length_nil]
          omega
      | R0 => exact Or.inl ⟨[(.R2, 0)], rfl, by simp [stackRecordBitLen, recLenR_R2]⟩
      | R1 => exact Or.inl ⟨[(.R2, 0)], rfl, by simp [stackRecordBitLen, recLenR_R2]⟩
      | R11 => exact Or.inl ⟨[(.R2, 0)], rfl, by simp [stackRecordBitLen, recLenR_R2]⟩

private theorem isPurePushR_pushR0_two (R : List (TokR × ℕ)) :
    IsPurePushR R (pushR0_two R) (if R = [] then 0 else 2) := by
  cases R with
  | nil => exact isPurePushR_refl []
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 =>
          refine Or.inr ⟨[], .R0, d, d + 2, rest, rfl, rfl, by decide, by omega, ?_⟩
          simp only [stackRecordBitLen, Nat.zero_add, specR, List.length_cons, List.length_nil,
            List.cons_ne_nil, ↓reduceIte]
          omega
      | R1 =>
          exact Or.inl ⟨[(.R0, 1)], rfl, by simp [stackRecordBitLen, recLenR_R0]⟩
      | R11 =>
          exact Or.inl ⟨[(.R0, 1)], rfl, by simp [stackRecordBitLen, recLenR_R0]⟩
      | R2 =>
          exact Or.inl ⟨[(.R0, 1)], rfl, by simp [stackRecordBitLen, recLenR_R0]⟩

private theorem isPurePushR_pushR010Rep (m : ℕ) (R : List (TokR × ℕ)) :
    IsPurePushR R (pushR010Rep m R) (4 * m) := by
  induction m with
  | zero => exact isPurePushR_refl R
  | succ m ih =>
      have h1 := isPurePushR_cons (.R1, 0) (pushR010Rep m R)
      have h2 := isPurePushR_cons (.R0, 1) ((.R1, 0) :: pushR010Rep m R)
      have h3 := isPurePushR_trans (isPurePushR_trans ih h1) h2
      rw [recLenR_R1, recLenR_R0] at h3; rw [show 4 * (m + 1) = 4 * m + 2 + (1 + 1) by omega]; exact h3

-- L-side `CounterHalfUpdate` helpers (ALL `peel = false` for rightward modes!)
private theorem huL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (pushL1 n L) 0 n false := by
  cases n with
  | zero => exact hu_refl specL L
  | succ n' =>
      cases L with
      | nil => exact Or.inl ⟨[], [(.L1, n')], [], rfl, rfl, rfl, by simp [stackRecordBitLen, recLenL_L1], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              refine Or.inr ⟨[], [], .L1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [stackRecordBitLen, specL]; omega
              · simp [stackRecordBitLen, specL]; omega
              · symm; exact decide_eq_false (by omega)
          | L0 => exact Or.inl ⟨[], [(.L1, n')], (.L0, d) :: rest, rfl, rfl, rfl, by simp [stackRecordBitLen, recLenL_L1], rfl⟩
          | L03 => exact Or.inl ⟨[], [(.L1, n')], (.L03, d) :: rest, rfl, rfl, rfl, by simp [stackRecordBitLen, recLenL_L1], rfl⟩

private theorem huL_pushL0_one (L : List (TokL × ℕ)) :
    ∃ rd wr, CounterHalfUpdate specL L (pushL0_one L) rd wr false ∧ rd ≤ 3 ∧ wr ≤ 4 := by
  cases L with
  | nil => exact ⟨0, 0, hu_refl specL [], by omega, by omega⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨0, 1, Or.inr ⟨[], [], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega⟩
          · simp [stackRecordBitLen]
          · simp [stackRecordBitLen, specL]
          · symm; exact decide_eq_false (by omega)
      | L03 =>
          exact ⟨0, 1, Or.inl ⟨[], [(.L0, 0)], (.L03, d) :: rest, rfl, rfl, rfl,
            by simp [stackRecordBitLen, recLenL_L0], rfl⟩, by omega, by omega⟩
      | L1 =>
          match d with
          | 0 =>
              exact ⟨0, 1, Or.inl ⟨[], [(.L0, 0)], (.L1, 0) :: rest, rfl, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L0], rfl⟩, by omega, by omega⟩
          | 1 =>
              exact ⟨0, 1, Or.inl ⟨[], [(.L0, 0)], (.L1, 1) :: rest, rfl, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L0], rfl⟩, by omega, by omega⟩
          | d' + 3 =>
              exact ⟨0, 1, Or.inl ⟨[], [(.L0, 0)], (.L1, d' + 3) :: rest, rfl, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L0], rfl⟩, by omega, by omega⟩
          | 2 =>
              cases rest with
              | nil =>
                  exact ⟨3, 4, Or.inl ⟨[(.L1, 2)], [(.L03, 0)], [], rfl, rfl,
                    by simp [stackRecordBitLen, recLenL_L1],
                    by simp [stackRecordBitLen, recLenL_L03], rfl⟩, by omega, by omega⟩
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | L03 =>
                      refine ⟨3, 4, Or.inr ⟨[(.L1, 2)], [], .L03, d₂, d₂ + 1, rest₂, rfl, rfl,
                        by decide, ?_, ?_, ?_⟩, by omega, by omega⟩
                      · simp [stackRecordBitLen, recLenL_L1]
                      · simp [stackRecordBitLen, specL]
                      · symm; exact decide_eq_false (by omega)
                  | L0 =>
                      exact ⟨3, 4, Or.inl ⟨[(.L1, 2)], [(.L03, 0)], (.L0, d₂) :: rest₂, rfl, rfl,
                        by simp [stackRecordBitLen, recLenL_L1],
                        by simp [stackRecordBitLen, recLenL_L03], rfl⟩, by omega, by omega⟩
                  | L1 =>
                      exact ⟨3, 4, Or.inl ⟨[(.L1, 2)], [(.L03, 0)], (.L1, d₂) :: rest₂, rfl, rfl,
                        by simp [stackRecordBitLen, recLenL_L1],
                        by simp [stackRecordBitLen, recLenL_L03], rfl⟩, by omega, by omega⟩

private theorem pushL1_pushL0_one_eq (n : ℕ) (L : List (TokL × ℕ)) :
    pushL1 (n + 1) (pushL0_one L) = (.L1, n) :: pushL0_one L := by
  have hne := pushL0_one_ne_L1 L
  cases hp : pushL0_one L with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact (hne d rest hp).elim
      | L0 => rfl
      | L03 => rfl

private theorem huL_pushL1_pushL0_one (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr, CounterHalfUpdate specL L (pushL1 (n + 1) (pushL0_one L)) rd wr false ∧
      rd ≤ 3 ∧ wr ≤ n + 5 := by
  rw [pushL1_pushL0_one_eq]
  rcases huL_pushL0_one L with ⟨rd, wr, hu, hrd, hwr⟩
  refine ⟨rd, (n + 1) + wr, ?_, hrd, by omega⟩
  have h := hu_prepend_R [(.L1, n)] hu; have hl : stackRecordBitLen specL [(.L1, n)] = n + 1 := by simp [stackRecordBitLen, recLenL_L1]
  rwa [hl] at h

private theorem pushL03_add (a b : ℕ) (L : List (TokL × ℕ)) :
    pushL03 a (pushL03 b L) = pushL03 (a + b) L := by
  cases a with
  | zero => simp [pushL03]
  | succ a' =>
      cases b with
      | zero => simp [pushL03]
      | succ b' =>
          cases L with
          | nil => simp [pushL03]; omega
          | cons r rest =>
              rcases r with ⟨t, d⟩
              cases t <;> simp [pushL03] <;> omega

private theorem huL_pushL03_pushL0_one (m : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr, CounterHalfUpdate specL L (pushL03 m (pushL0_one L)) rd wr false ∧
      rd ≤ 3 ∧ wr ≤ 4 * m + 4 := by
  cases m with
  | zero => simpa [pushL03] using huL_pushL0_one L
  | succ m' =>
      cases L with
      | nil =>
          exact ⟨0, 4 * (m' + 1), Or.inl ⟨[], [(.L03, m')], [], rfl, rfl, rfl,
            by simp [stackRecordBitLen, recLenL_L03], rfl⟩, by omega, by omega⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              have hu : CounterHalfUpdate specL ((.L0, d) :: rest) ((.L0, d + 1) :: rest) 0 1 false := by
                refine Or.inr ⟨[], [], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen]
                · simp [stackRecordBitLen, specL]
                · symm; exact decide_eq_false (by omega)
              refine ⟨0, 4 * (m' + 1) + 1, ?_, by omega, by omega⟩
              have h := hu_prepend_R [(.L03, m')] hu
              have hl : stackRecordBitLen specL [(.L03, m')] = 4 * (m' + 1) := by
                simp [stackRecordBitLen, recLenL_L03]
              rwa [hl] at h
          | L03 =>
              exact ⟨0, 4 * (m' + 1) + 1, Or.inl ⟨[], [(.L03, m'), (.L0, 0)], (.L03, d) :: rest, rfl, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L03, recLenL_L0], rfl⟩, by omega, by omega⟩
          | L1 =>
              match d with
              | 0 =>
                  exact ⟨0, 4 * (m' + 1) + 1, Or.inl ⟨[], [(.L03, m'), (.L0, 0)], (.L1, 0) :: rest, rfl, rfl, rfl,
                    by simp [stackRecordBitLen, recLenL_L03, recLenL_L0], rfl⟩, by omega, by omega⟩
              | 1 =>
                  exact ⟨0, 4 * (m' + 1) + 1, Or.inl ⟨[], [(.L03, m'), (.L0, 0)], (.L1, 1) :: rest, rfl, rfl, rfl,
                    by simp [stackRecordBitLen, recLenL_L03, recLenL_L0], rfl⟩, by omega, by omega⟩
              | d' + 3 =>
                  exact ⟨0, 4 * (m' + 1) + 1, Or.inl ⟨[], [(.L03, m'), (.L0, 0)], (.L1, d' + 3) :: rest, rfl, rfl, rfl,
                    by simp [stackRecordBitLen, recLenL_L03, recLenL_L0], rfl⟩, by omega, by omega⟩
              | 2 =>
                  simp only [pushL0_one, pushL03_add]
                  cases rest with
                  | nil =>
                      exact ⟨3, 4 * (m' + 2), Or.inl ⟨[(.L1, 2)], [(.L03, m' + 1)], [], rfl, rfl,
                        by simp [stackRecordBitLen, recLenL_L1],
                        by simp [stackRecordBitLen, recLenL_L03], rfl⟩, by omega, by omega⟩
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | L03 =>
                          refine ⟨3, 4 * (m' + 2), Or.inr ⟨[(.L1, 2)], [], .L03, d₂, d₂ + (m' + 1) + 1, rest₂, rfl,
                            by simp [pushL03], by decide, ?_, ?_, ?_⟩, by omega, by omega⟩
                          · have hl : stackRecordBitLen specL [(.L1, 2)] = 3 := by simp [stackRecordBitLen, recLenL_L1]
                            rw [hl]; simp [specL]; omega
                          · simp [stackRecordBitLen, specL]; omega
                          · symm; exact decide_eq_false (by omega)
                      | L0 =>
                          exact ⟨3, 4 * (m' + 2), Or.inl ⟨[(.L1, 2)], [(.L03, m' + 1)], (.L0, d₂) :: rest₂, rfl, rfl,
                            by simp [stackRecordBitLen, recLenL_L1],
                            by simp [stackRecordBitLen, recLenL_L03], rfl⟩, by omega, by omega⟩
                      | L1 =>
                          exact ⟨3, 4 * (m' + 2), Or.inl ⟨[(.L1, 2)], [(.L03, m' + 1)], (.L1, d₂) :: rest₂, rfl, rfl,
                            by simp [stackRecordBitLen, recLenL_L1],
                            by simp [stackRecordBitLen, recLenL_L03], rfl⟩, by omega, by omega⟩

private theorem huL_pushL3Rep (m : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr, CounterHalfUpdate specL L (pushL3Rep m L) rd wr false ∧
      rd ≤ 3 ∧ wr ≤ 4 * m + 3 := by
  cases m with
  | zero => exact ⟨0, 0, hu_refl specL L, by omega, by omega⟩
  | succ m' =>
      rcases huL_pushL03_pushL0_one m' L with ⟨rd, wr, hu, hrd, hwr⟩
      refine ⟨rd, 3 + wr, ?_, hrd, by omega⟩
      have h := hu_prepend_R [(.L1, 2)] hu
      have hl : stackRecordBitLen specL [(.L1, 2)] = 3 := by simp [stackRecordBitLen, recLenL_L1]
      rwa [hl] at h

private theorem huL_pushL3Rep_pushL_1n0 (d2 n : ℕ) (hn : n ≠ 2) (L : List (TokL × ℕ)) :
    ∃ rd wr, CounterHalfUpdate specL L (pushL3Rep d2 (pushL1 (n + 1) (pushL0_one L))) rd wr false ∧
      rd ≤ 3 ∧ wr ≤ 4 * d2 + n + 5 := by
  cases d2 with
  | zero =>
      rcases huL_pushL1_pushL0_one n L with ⟨rd, wr, hu, hrd, hwr⟩
      exact ⟨rd, wr, hu, hrd, by omega⟩
  | succ d' =>
      rw [pushL1_pushL0_one_eq]
      have h0 : pushL0_one ((.L1, n) :: pushL0_one L) = (.L0, 0) :: (.L1, n) :: pushL0_one L := by
        match n, hn with
        | 0, _ => rfl
        | 1, _ => rfl
        | e + 3, _ => rfl
      rw [pushL3Rep, h0]
      rcases huL_pushL0_one L with ⟨rd, wr, hu, hrd, hwr⟩
      cases d' with
      | zero =>
          refine ⟨rd, 3 + 1 + (n + 1) + wr, ?_, hrd, by omega⟩
          have h := hu_prepend_R [(.L1, 2), (.L0, 0), (.L1, n)] hu
          have hl : stackRecordBitLen specL [(.L1, 2), (.L0, 0), (.L1, n)] = 3 + 1 + (n + 1) := by
            simp [stackRecordBitLen, recLenL_L1, recLenL_L0]; omega
          rwa [hl] at h
      | succ e =>
          refine ⟨rd, 3 + 4 * (e + 1) + 1 + (n + 1) + wr, ?_, hrd, by omega⟩
          have heq : (.L1, 2) :: pushL03 (e + 1) ((.L0, 0) :: (.L1, n) :: pushL0_one L) =
              [(.L1, 2), (.L03, e), (.L0, 0), (.L1, n)] ++ pushL0_one L := rfl
          rw [heq]
          have h := hu_prepend_R [(.L1, 2), (.L03, e), (.L0, 0), (.L1, n)] hu
          have hlen : stackRecordBitLen specL [(.L1, 2), (.L03, e), (.L0, 0), (.L1, n)] =
              3 + 4 * (e + 1) + 1 + (n + 1) := by
            simp [stackRecordBitLen, recLenL_L1, recLenL_L03, recLenL_L0]; omega
          rwa [hlen] at h

private theorem huL_pushL3Rep_pushL_111 (d : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr, CounterHalfUpdate specL L (pushL3Rep d (pushL_111 L)) rd wr false ∧
      rd = 0 ∧ wr = 4 * d + 3 := by
  cases d with
  | zero => exact ⟨0, 3, huL_pushL1 3 L, rfl, rfl⟩
  | succ e =>
      cases L with
      | nil =>
          refine ⟨0, 4 * (e + 1) + 3, ?_, rfl, rfl⟩
          simp only [pushL_111, pushL1, pushL3Rep, pushL0_one, pushL03_add]
          have h := hu_caseA specL [] [(.L1, 2), (.L03, e)] []
          have hlen : stackRecordBitLen specL [(.L1, 2), (.L03, e)] = 4 * (e + 1) + 3 := by
            simp [stackRecordBitLen, recLenL_L1, recLenL_L03]; omega
          rw [hlen] at h; exact h
      | cons r rest =>
          rcases r with ⟨t, dL⟩
          cases t with
          | L1 =>
              have hne : pushL0_one ((.L1, dL + 3) :: rest) = (.L0, 0) :: (.L1, dL + 3) :: rest := rfl
              have hbase : CounterHalfUpdate specL ((.L1, dL) :: rest) ((.L1, dL + 3) :: rest) 0 3 false := by
                refine Or.inr ⟨[], [], .L1, dL, dL + 3, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen]
                · simp [stackRecordBitLen, specL]
                · symm; exact decide_eq_false (by omega)
              simp only [pushL_111, pushL1, pushL3Rep]
              rw [show dL + 2 + 1 = dL + 3 by omega, hne]
              cases e with
              | zero =>
                  refine ⟨0, 7, ?_, rfl, rfl⟩
                  have h := hu_prepend_R [(.L1, 2), (.L0, 0)] hbase
                  have hlen : stackRecordBitLen specL [(.L1, 2), (.L0, 0)] = 4 := by
                    simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
                  rw [hlen] at h; exact h
              | succ e' =>
                  refine ⟨0, 4 * (e' + 2) + 3, ?_, rfl, rfl⟩
                  have h := hu_prepend_R [(.L1, 2), (.L03, e'), (.L0, 0)] hbase
                  have hlen : stackRecordBitLen specL [(.L1, 2), (.L03, e'), (.L0, 0)] =
                      4 * (e' + 2) := by
                    simp [stackRecordBitLen, recLenL_L1, recLenL_L03, recLenL_L0]; omega
                  simpa only [pushL03, hlen, List.cons_append, List.nil_append,
                    show 4 * (e' + 2) + 3 = 4 * (e' + 1 + 1) + 3 by omega] using h
          | L03 =>
              simp only [pushL_111, pushL1, pushL3Rep, pushL0_one, pushL03_add]
              refine ⟨0, 4 * (e + 1) + 3,
                Or.inr ⟨[], [(.L1, 2)], .L03, dL, dL + (e + 1), rest, rfl, ?_, by decide, ?_, ?_, ?_⟩,
                rfl, rfl⟩
              · simp [pushL03]; omega
              · simp [stackRecordBitLen]
              · have hl : stackRecordBitLen specL [(.L1, 2)] = 3 := by simp [stackRecordBitLen, recLenL_L1]
                rw [hl]; simp [specL]; omega
              · symm; exact decide_eq_false (by omega)
          | L0 =>
              simp only [pushL_111, pushL1, pushL3Rep, pushL0_one, pushL03_add]
              have h := hu_caseA specL [] [(.L1, 2), (.L03, e)] ((.L0, dL) :: rest)
              have hlen : stackRecordBitLen specL [(.L1, 2), (.L03, e)] = 4 * (e + 1) + 3 := by
                simp [stackRecordBitLen, recLenL_L1, recLenL_L03]; omega
              rw [hlen] at h
              exact ⟨0, 4 * (e + 1) + 3, h, rfl, rfl⟩

-- L-side pop `CounterHalfUpdate` helpers (for `false → true` flips!)
private theorem huL_pop_L0 (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ p, CounterHalfUpdate specL ((.L0, d) :: rest) (decL0 d rest) 1 0 p := by
  cases d with
  | zero =>
      exact ⟨false, Or.inl ⟨[(.L0, 0)], [], rest, rfl, rfl, by simp [stackRecordBitLen, recLenL_L0], rfl, rfl⟩⟩
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [], .L0, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specL]
      · simp [stackRecordBitLen]

private theorem huL_pop_L0_pushL1 (n d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ p, CounterHalfUpdate specL ((.L0, d) :: rest) (pushL1 (n + 1) (decL0 d rest)) 1 (n + 1) p := by
  cases d with
  | zero =>
      exact ⟨false, by
        have h := hu_prepend_L [(.L0, 0)] (huL_pushL1 (n + 1) rest)
        have hl : stackRecordBitLen specL [(.L0, 0)] = 1 := by simp [stackRecordBitLen, recLenL_L0]
        rw [hl] at h; exact h⟩
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [(.L1, n)], .L0, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specL]
      · simp [stackRecordBitLen, recLenL_L1]

private theorem huL_pop_L03_pushL1 (n d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ p, CounterHalfUpdate specL ((.L03, d) :: rest) (pushL1 n ((.L1, 2) :: decL03 d rest)) 4 (n + 3) p := by
  have heq : pushL1 n ((.L1, 2) :: decL03 d rest) = (.L1, 2 + n) :: decL03 d rest := by
    cases n <;> (simp [pushL1]; try omega)
  rw [heq]
  cases d with
  | zero =>
      refine ⟨false, Or.inl ⟨[(.L03, 0)], [(.L1, 2 + n)], rest, rfl, rfl,
        by simp [stackRecordBitLen, recLenL_L03],
        by simp [stackRecordBitLen, recLenL_L1]; omega, rfl⟩⟩
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [(.L1, 2 + n)], .L03, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specL]
      · simp [stackRecordBitLen, recLenL_L1]; omega

private theorem huL_pop_L1_4_push1110 (e : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, CounterHalfUpdate specL ((.L1, e + 3) :: rest) (pushL_1110 (decL1 e rest)) rd wr p ∧
      rd ≤ 7 ∧ wr ≤ 7 ∧ (p = true → 4 ≤ e) := by
  match e with
  | 0 =>
      rcases huL_pushL1_pushL0_one 2 rest with ⟨rd, wr, hu, hrd, hwr⟩
      refine ⟨4 + rd, wr, false, ?_, by omega, by omega, fun h => by cases h⟩
      have h := hu_prepend_L [(.L1, 3)] hu
      have hl : stackRecordBitLen specL [(.L1, 3)] = 4 := by simp [stackRecordBitLen, recLenL_L1]
      rw [hl] at h; exact h
  | 1 =>
      refine ⟨5, 5, false, Or.inl ⟨[(.L1, 4)], [(.L1, 2), (.L0, 0), (.L1, 0)], rest, rfl, rfl,
        by simp [stackRecordBitLen, recLenL_L1],
        by simp [stackRecordBitLen, recLenL_L1, recLenL_L0], rfl⟩, by omega, by omega, fun h => by cases h⟩
  | 2 =>
      refine ⟨6, 6, false, Or.inl ⟨[(.L1, 5)], [(.L1, 2), (.L0, 0), (.L1, 1)], rest, rfl, rfl,
        by simp [stackRecordBitLen, recLenL_L1],
        by simp [stackRecordBitLen, recLenL_L1, recLenL_L0], rfl⟩, by omega, by omega, fun h => by cases h⟩
  | 3 =>
      cases rest with
      | nil =>
          refine ⟨7, 7, false, Or.inl ⟨[(.L1, 6)], [(.L1, 2), (.L03, 0)], [], rfl, rfl,
            by simp [stackRecordBitLen, recLenL_L1],
            by simp [stackRecordBitLen, recLenL_L1, recLenL_L03], rfl⟩, by omega, by omega, fun h => by cases h⟩
      | cons r rest2 =>
          rcases r with ⟨t, dr⟩
          cases t with
          | L03 =>
              refine ⟨7, 7, false, Or.inr ⟨[(.L1, 6)], [(.L1, 2)], .L03, dr, dr + 1, rest2, rfl, rfl,
                by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by cases h⟩
              · have hl : stackRecordBitLen specL [(.L1, 6)] = 7 := by simp [stackRecordBitLen, recLenL_L1]
                rw [hl]; simp [specL]
              · have hl : stackRecordBitLen specL [(.L1, 2)] = 3 := by simp [stackRecordBitLen, recLenL_L1]
                rw [hl]; simp [specL]
              · symm; exact decide_eq_false (by omega)
          | L0 =>
              refine ⟨7, 7, false, Or.inl ⟨[(.L1, 6)], [(.L1, 2), (.L03, 0)], (.L0, dr) :: rest2, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L1],
                by simp [stackRecordBitLen, recLenL_L1, recLenL_L03], rfl⟩, by omega, by omega, fun h => by cases h⟩
          | L1 =>
              refine ⟨7, 7, false, Or.inl ⟨[(.L1, 6)], [(.L1, 2), (.L03, 0)], (.L1, dr) :: rest2, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L1],
                by simp [stackRecordBitLen, recLenL_L1, recLenL_L03], rfl⟩, by omega, by omega, fun h => by cases h⟩
  | e' + 4 =>
      refine ⟨4, 4, decide (e' + 3 < e' + 7 ∧ 2 ≤ e' + 7),
        Or.inr ⟨[], [(.L1, 2), (.L0, 0)], .L1, e' + 7, e' + 3, rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega, fun _ => by omega⟩
      · simp [stackRecordBitLen, specL]
      · have hl : stackRecordBitLen specL [(.L1, 2), (.L0, 0)] = 4 := by
          simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
        rw [hl]; simp [specL]

-- StrictCounterProgress convenience constructors
private theorem scp_same_R {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = true)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpas : s'.L = [] ∨
      glcEffCushionLen (modePfxL s.mode) s.L + stackRecordBitLen specL s.L ≤
      glcEffCushionLen (modePfxL s'.mode) s'.L + stackRecordBitLen specL s'.L) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; cases h.1.1
  · intro _; rw [hm]; exact ⟨hpas, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro _ h2; rw [hm'] at h2; cases h2
  · intro h1 _; rw [hm] at h1; cases h1

private theorem scp_same_L {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpas : s'.R = [] ∨
      glcEffCushionLen (modePfxR s.mode) s.R + stackRecordBitLen specR s.R ≤
      glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; cases h.1.1
  · intro _; rw [hm]; exact ⟨hpas, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro h1 _; rw [hm] at h1; cases h1
  · intro _ h2; rw [hm'] at h2; cases h2

private theorem scp_flip_RL {s s' : GLCState ListCounterMode TokL TokR}
    {k rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hcons : pR = true →
      glcEffCushionLen (modePfxL s.mode) s.L + glcEffCushionLen (modePfxR s.mode) s.R +
        stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
      glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
        stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.left) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; cases h.1.1
  · intro heq; rw [hm, hm'] at heq; cases heq
  · intro h; cases h
  · intro hp; exact Or.inr ⟨hm, hm', hcons hp⟩
  · intro _ _; exact hdir
  · intro h1 _; rw [hm] at h1; cases h1

private theorem scp_flip_LR {s s' : GLCState ListCounterMode TokL TokR}
    {k rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = true)
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL pL)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hcons : pL = true →
      glcEffCushionLen (modePfxL s.mode) s.L + stackRecordBitLen specL s.L <
        glcEffCushionLen (modePfxL s'.mode) s'.L + stackRecordBitLen specL s'.L ∨
      glcEffCushionLen (modePfxL s.mode) s.L + glcEffCushionLen (modePfxR s.mode) s.R +
        stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
      glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
        stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.right) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; cases h.2.1
  · intro heq; rw [hm, hm'] at heq; cases heq
  · intro hp
    rcases hcons hp with hlt | hle
    · exact Or.inl hlt
    · exact Or.inr ⟨hm, hm', hle⟩
  · intro h; cases h
  · intro h1 _; rw [hm] at h1; cases h1
  · intro _ _; exact hdir



private theorem enc_pushL1_1 (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 1 L) = (1 : Fin 2) >> encCounterHalf specL L := by
  rw [enc_pushL1]; rfl
private theorem enc_pushL1_2 (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 2 L) = (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  rw [enc_pushL1]; rfl
private theorem enc_pushL1_3 (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 3 L) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  rw [enc_pushL1]; rfl
private theorem enc_pushL1_4 (L : List (TokL × ℕ)) :
    encCounterHalf specL (pushL1 4 L) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  rw [enc_pushL1]; rfl
private theorem encL_L1_1 (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, 1) :: L) = (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  rw [encL_L1]; rfl
private theorem encL_L1_2 (L : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, 2) :: L) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L := by
  rw [encL_L1]; rfl
private theorem enc_pushR11_0 (R : List (TokR × ℕ)) :
    encCounterHalf specR (pushR11 0 R) =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  rw [enc_pushR11]; rfl

private theorem validR_pushR0_two_inner {R : List (TokR × ℕ)} (hv : validRInner R = true) :
    validR (pushR0_two R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 =>
          cases rest with
          | nil => exact (validRInner_R0_ne_nil hv).elim
          | cons _ _ => exact hv
      | R1 => simp [pushR0_two, validR, validRInner]; exact hv
      | R11 => simp [pushR0_two, validR, validRInner]; exact hv
      | R2 => simp [pushR0_two, validR, validRInner]; exact hv


private theorem huR_pop_R2_1 (d' : ℕ) (rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR ((.R2, d' + 1) :: rest) ((.R0, 1) :: (.R2, d') :: rest)
      3 2 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
  refine Or.inr ⟨[], [(.R0, 1)], .R2, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩
  · simp [stackRecordBitLen, specR]
  · have hl : stackRecordBitLen specR [(.R0, 1)] = 2 := by simp [stackRecordBitLen, recLenR_R0]
    rw [hl]; simp [specR]

private theorem huR_pop_R0_R2_1 (d' : ℕ) (rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR ((.R0, 0) :: (.R2, d' + 1) :: rest) ((.R0, 1) :: (.R2, d') :: rest)
      4 2 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
  refine Or.inr ⟨[(.R0, 0)], [(.R0, 1)], .R2, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩
  · have hl : stackRecordBitLen specR [(.R0, 0)] = 1 := by simp [stackRecordBitLen, recLenR_R0]
    rw [hl]; simp [specR]
  · have hl : stackRecordBitLen specR [(.R0, 1)] = 2 := by simp [stackRecordBitLen, recLenR_R0]
    rw [hl]; simp [specR]

private theorem huR_pop_R2_2 (d' : ℕ) (rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR ((.R2, d' + 2) :: rest) ((.R0, 1) :: (.R2, d') :: rest)
      6 2 (decide (d' < d' + 2 ∧ 2 ≤ d' + 2)) := by
  refine Or.inr ⟨[], [(.R0, 1)], .R2, d' + 2, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩
  · simp [stackRecordBitLen, specR]
  · have hl : stackRecordBitLen specR [(.R0, 1)] = 2 := by simp [stackRecordBitLen, recLenR_R0]
    rw [hl]; simp [specR]

private theorem huR_pop_R2_R0_2 (d' : ℕ) (rest : List (TokR × ℕ)) :
    CounterHalfUpdate specR ((.R2, 0) :: (.R0, d' + 2) :: rest) ((.R0, d') :: rest)
      5 0 (decide (d' < d' + 2 ∧ 2 ≤ d' + 2)) := by
  refine Or.inr ⟨[(.R2, 0)], [], .R0, d' + 2, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩
  · have hl : stackRecordBitLen specR [(.R2, 0)] = 3 := by simp [stackRecordBitLen, recLenR_R2]
    rw [hl]; simp [specR]
  · simp [stackRecordBitLen, specR]

private theorem huL_pop_101_5_push1110 (e' : ℕ) (rest3 : List (TokL × ℕ)) :
    ∃ rd wr pL, CounterHalfUpdate specL
      ((.L1, 0) :: (.L0, 0) :: (.L1, e' + 4) :: rest3) (pushL_1110 (decL1 e' rest3)) rd wr pL ∧
      rd ≤ 10 ∧ wr ≤ 7 ∧ (pL = true → 4 ≤ e') := by
  match e' with
  | 0 =>
      rcases huL_pushL1_pushL0_one 2 rest3 with ⟨rd, wr, hu, hrd, hwr⟩
      refine ⟨7 + rd, wr, false, ?_, by omega, by omega, fun h => by cases h⟩
      have h := hu_prepend_L [(.L1, 0), (.L0, 0), (.L1, 4)] hu
      have hl : stackRecordBitLen specL [(.L1, 0), (.L0, 0), (.L1, 4)] = 7 := by
        simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
      rw [hl] at h; exact h
  | 1 =>
      refine ⟨8, 5, false, Or.inl ⟨[(.L1, 0), (.L0, 0), (.L1, 5)],
        [(.L1, 2), (.L0, 0), (.L1, 0)], rest3, rfl, rfl,
        by simp [stackRecordBitLen, recLenL_L1, recLenL_L0],
        by simp [stackRecordBitLen, recLenL_L1, recLenL_L0], rfl⟩, by omega, by omega, fun h => by cases h⟩
  | 2 =>
      refine ⟨9, 6, false, Or.inl ⟨[(.L1, 0), (.L0, 0), (.L1, 6)],
        [(.L1, 2), (.L0, 0), (.L1, 1)], rest3, rfl, rfl,
        by simp [stackRecordBitLen, recLenL_L1, recLenL_L0],
        by simp [stackRecordBitLen, recLenL_L1, recLenL_L0], rfl⟩, by omega, by omega, fun h => by cases h⟩
  | 3 =>
      cases rest3 with
      | nil =>
          refine ⟨10, 7, false, Or.inl ⟨[(.L1, 0), (.L0, 0), (.L1, 7)],
            [(.L1, 2), (.L03, 0)], [], rfl, rfl,
            by simp [stackRecordBitLen, recLenL_L1, recLenL_L0],
            by simp [stackRecordBitLen, recLenL_L1, recLenL_L03], rfl⟩, by omega, by omega, fun h => by cases h⟩
      | cons r4 rest4 =>
          rcases r4 with ⟨t4, d4⟩
          cases t4 with
          | L03 =>
              refine ⟨10, 7, false, Or.inr ⟨[(.L1, 0), (.L0, 0), (.L1, 7)], [(.L1, 2)],
                .L03, d4, d4 + 1, rest4, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun h => by cases h⟩
              · have hl : stackRecordBitLen specL [(.L1, 0), (.L0, 0), (.L1, 7)] = 10 := by
                  simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
                rw [hl]; simp [specL]
              · have hl : stackRecordBitLen specL [(.L1, 2)] = 3 := by
                  simp [stackRecordBitLen, recLenL_L1]
                rw [hl]; simp [specL]
              · symm; exact decide_eq_false (by omega)
          | L0 =>
              refine ⟨10, 7, false, Or.inl ⟨[(.L1, 0), (.L0, 0), (.L1, 7)],
                [(.L1, 2), (.L03, 0)], (.L0, d4) :: rest4, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L1, recLenL_L0],
                by simp [stackRecordBitLen, recLenL_L1, recLenL_L03], rfl⟩, by omega, by omega, fun h => by cases h⟩
          | L1 =>
              refine ⟨10, 7, false, Or.inl ⟨[(.L1, 0), (.L0, 0), (.L1, 7)],
                [(.L1, 2), (.L03, 0)], (.L1, d4) :: rest4, rfl, rfl,
                by simp [stackRecordBitLen, recLenL_L1, recLenL_L0],
                by simp [stackRecordBitLen, recLenL_L1, recLenL_L03], rfl⟩, by omega, by omega, fun h => by cases h⟩
  | e'' + 4 =>
      refine ⟨7, 4, true, Or.inr ⟨[(.L1, 0), (.L0, 0)], [(.L1, 2), (.L0, 0)],
        .L1, e'' + 8, e'' + 3, rest3, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega, by omega, fun _ => by omega⟩
      · have hl : stackRecordBitLen specL [(.L1, 0), (.L0, 0)] = 2 := by
          simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
        rw [hl]; simp [specL]
      · have hl : stackRecordBitLen specL [(.L1, 2), (.L0, 0)] = 4 := by
          simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
        rw [hl]; simp [specL]
      · symm; exact decide_eq_true (by omega)

private theorem popLZeroE1_R (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (popLZeroE1 has1 L1 R).R = R := by
  cases has1 <;> rfl

private theorem popLZeroF1_R (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (popLZeroF1 has1 L1 R).R = R := by
  cases has1 <;> rfl

-- ============================================================================
-- Section 7: `guarded_list_counter_step_sound` (Modular per-mode proofs)
-- ============================================================================

private theorem pow1010_comm_10 (m : ℕ) (r : ListBlank (Fin 2)) :
    (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ m) +> r) =
      (([1, 0, 1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (0 : Fin 2) >> r) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [lb_pow_1010_succ, lb_pow_1010_succ, ← ih]

private theorem encR_eq_1_tail_of_R0 {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validRInner ((.R0, d) :: rest) = true) :
    ∃ rtail : ListBlank (Fin 2), encCounterHalf specR rest = (1 : Fin 2) >> rtail := by
  have hne : rest ≠ [] := by intro h; subst h; exact validRInner_R0_ne_nil hv
  have hno : ∀ d' rs, rest ≠ (.R0, d') :: rs := by
    intro d' rs h; subst h; simp [validRInner] at hv
  have hh := encR_head_1_of_ne_R0 hne hno
  refine ⟨(encCounterHalf specR rest).tail, ?_⟩
  rw [← hh, ListBlank.cons_head_tail]

private theorem eval_mkSEP (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg (mkSEP L R) =
      ⟨some 0, ⟨0, (0 : Fin 2) >> encCounterHalf specL L, encCounterHalf specR R⟩⟩ := by
  cases R with
  | nil => exact eval_mSEP0 L []
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp only [mkSEP, eval_mSEP1, encR_R1]
      | R0 => exact eval_mSEP0 L ((.R0, d) :: rest)
      | R11 => exact eval_mSEP0 L ((.R11, d) :: rest)
      | R2 => exact eval_mSEP0 L ((.R2, d) :: rest)

private theorem eval_mkE1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg (mkE1 L R) =
      ((1 : Fin 2) >> encCounterHalf specL L) <{{4}} ((0 : Fin 2) >> encCounterHalf specR R) := by
  cases R with
  | nil => exact eval_mE10 L []
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp only [mkE1, eval_mE11, encR_R1]
      | R0 => exact eval_mE10 L ((.R0, d) :: rest)
      | R11 => exact eval_mE10 L ((.R11, d) :: rest)
      | R2 => exact eval_mE10 L ((.R2, d) :: rest)

private theorem modeIsRight_mkSEP (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    modeIsRight (mkSEP L R).mode = true := by
  cases R with
  | nil => rfl
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> rfl

private theorem modeIsRight_mkE1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    modeIsRight (mkE1 L R).mode = false := by
  cases R with
  | nil => rfl
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> rfl

private theorem mkSEP_L (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : (mkSEP L R).L = L := by
  cases R with
  | nil => rfl
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> rfl

private theorem mkE1_L (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : (mkE1 L R).L = L := by
  cases R with
  | nil => rfl
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> rfl

private theorem modePfxL_mkSEP (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    modePfxL (mkSEP L R).mode = [0] := by
  cases R with
  | nil => rfl
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> rfl

private theorem huR_mkSEP (u R : List (TokR × ℕ)) (L : List (TokL × ℕ)) :
    ∃ rdR, CounterHalfUpdate specR (u ++ R) (mkSEP L R).R rdR 0 false ∧
      rdR ≤ stackRecordBitLen specR u + 2 := by
  cases R with
  | nil =>
      exact ⟨stackRecordBitLen specR u, Or.inl ⟨u, [], [], rfl, rfl, rfl, rfl, rfl⟩, by omega⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          refine ⟨stackRecordBitLen specR u + 2, ?_, by omega⟩
          have h := hu_caseA specR (u ++ [(.R1, d)]) [] rest
          have heq : (u ++ [(.R1, d)]) ++ rest = u ++ ((.R1, d) :: rest) := by simp [List.append_assoc]
          have hlen : stackRecordBitLen specR (u ++ [(.R1, d)]) = stackRecordBitLen specR u + 2 := by
            rw [stackLen_append]; simp [stackRecordBitLen, recLenR_R1]
          simpa only [mkSEP, heq, hlen, List.nil_append, stackRecordBitLen] using h
      | R0 => exact ⟨stackRecordBitLen specR u, hu_caseA specR u [] ((.R0, d) :: rest), by omega⟩
      | R11 => exact ⟨stackRecordBitLen specR u, hu_caseA specR u [] ((.R11, d) :: rest), by omega⟩
      | R2 => exact ⟨stackRecordBitLen specR u, hu_caseA specR u [] ((.R2, d) :: rest), by omega⟩

private theorem huR_mkE1 (u R : List (TokR × ℕ)) (L : List (TokL × ℕ)) :
    ∃ rdR, CounterHalfUpdate specR (u ++ R) (mkE1 L R).R rdR 0 false ∧
      rdR ≤ stackRecordBitLen specR u + 2 := by
  cases R with
  | nil =>
      exact ⟨stackRecordBitLen specR u, Or.inl ⟨u, [], [], rfl, rfl, rfl, rfl, rfl⟩, by omega⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          refine ⟨stackRecordBitLen specR u + 2, ?_, by omega⟩
          have h := hu_caseA specR (u ++ [(.R1, d)]) [] rest
          have heq : (u ++ [(.R1, d)]) ++ rest = u ++ ((.R1, d) :: rest) := by simp [List.append_assoc]
          have hlen : stackRecordBitLen specR (u ++ [(.R1, d)]) = stackRecordBitLen specR u + 2 := by
            rw [stackLen_append]; simp [stackRecordBitLen, recLenR_R1]
          simpa only [mkE1, heq, hlen, List.nil_append, stackRecordBitLen] using h
      | R0 => exact ⟨stackRecordBitLen specR u, hu_caseA specR u [] ((.R0, d) :: rest), by omega⟩
      | R11 => exact ⟨stackRecordBitLen specR u, hu_caseA specR u [] ((.R11, d) :: rest), by omega⟩
      | R2 => exact ⟨stackRecordBitLen specR u, hu_caseA specR u [] ((.R2, d) :: rest), by omega⟩

-- Note on passive L-growth for pushL1/pushL0_one/pushL3Rep:
private theorem effL_le_pushL1_pushL0 (n : ℕ) (L : List (TokL × ℕ)) :
    glcEffCushionLen ([0] : List (Fin 2)) L + stackRecordBitLen specL L ≤
      glcEffCushionLen ([0] : List (Fin 2)) (pushL1 (n + 1) (pushL0_one L)) +
      stackRecordBitLen specL (pushL1 (n + 1) (pushL0_one L)) := by
  rw [glcEffL_0_eq, glcEffL_0_eq, bitlen_pushL1, bitlen_pushL0_one]
  have hne : pushL1 (n + 1) (pushL0_one L) ≠ [] := pushL1_ne_nil n _
  simp only [hne, ↓reduceIte]
  cases L with
  | nil => simp [stackRecordBitLen]
  | cons _ _ => simp [stackRecordBitLen]; omega

private theorem effL_le_pushL3Rep (m : ℕ) (L : List (TokL × ℕ)) :
    glcEffCushionLen ([0] : List (Fin 2)) L + stackRecordBitLen specL L ≤
      glcEffCushionLen ([0] : List (Fin 2)) (pushL3Rep m L) +
      stackRecordBitLen specL (pushL3Rep m L) := by
  cases m with
  | zero => exact Nat.le_refl _
  | succ m' =>
      rw [glcEffL_0_eq, glcEffL_0_eq, bitlen_pushL3Rep]
      have hne : pushL3Rep (m' + 1) L ≠ [] := pushL3Rep_ne_nil m' L
      simp only [hne, ↓reduceIte]
      cases L with
      | nil => simp [stackRecordBitLen]
      | cons _ _ => simp [stackRecordBitLen]

private theorem effL_le_pushL3Rep_pushL_1n0 (d2 n : ℕ) (L : List (TokL × ℕ)) :
    glcEffCushionLen ([0] : List (Fin 2)) L + stackRecordBitLen specL L ≤
      glcEffCushionLen ([0] : List (Fin 2)) (pushL3Rep d2 (pushL1 (n + 1) (pushL0_one L))) +
      stackRecordBitLen specL (pushL3Rep d2 (pushL1 (n + 1) (pushL0_one L))) := by
  exact le_trans (effL_le_pushL1_pushL0 n L) (effL_le_pushL3Rep d2 _)

private theorem effL_mC_le_pushL1_2 (L : List (TokL × ℕ)) :
    glcEffCushionLen ([1, 1, 1] : List (Fin 2)) L + stackRecordBitLen specL L ≤
      glcEffCushionLen ([0] : List (Fin 2)) (pushL_11 L) +
      stackRecordBitLen specL (pushL_11 L) := by
  rw [glcEffL_111, glcEffL_0_eq, pushL_11, bitlen_pushL1]
  have hne : pushL1 2 L ≠ [] := pushL1_ne_nil 1 L
  simp only [hne, ↓reduceIte]
  omega

private theorem effL_mC_le_pushL3Rep_111 (d : ℕ) (L : List (TokL × ℕ)) :
    glcEffCushionLen ([1, 1, 1] : List (Fin 2)) L + stackRecordBitLen specL L ≤
      glcEffCushionLen ([0] : List (Fin 2)) (pushL3Rep d (pushL_111 L)) +
      stackRecordBitLen specL (pushL3Rep d (pushL_111 L)) := by
  have h1 : glcEffCushionLen ([1, 1, 1] : List (Fin 2)) L + stackRecordBitLen specL L ≤
      glcEffCushionLen ([0] : List (Fin 2)) (pushL_111 L) + stackRecordBitLen specL (pushL_111 L) := by
    rw [glcEffL_111, glcEffL_0_eq, pushL_111, bitlen_pushL1]
    have hne : pushL1 3 L ≠ [] := pushL1_ne_nil 2 L
    simp only [hne, ↓reduceIte]; omega
  exact le_trans h1 (effL_le_pushL3Rep d (pushL_111 L))

-- Exact soundness for `mC`
private theorem step_mC_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMC L R = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR
        ⟨.mC, L, R⟩ s' k ∧
      multiStep target_tm (evalListCounterCfg ⟨.mC, L, R⟩) k = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMC, Option.some.injEq] at hs; subst hs
      refine ⟨by simp [validState, validL_pushL1, pushL_111, hvL, validR, validRInner], 2, ?_, ?_⟩
      · refine scp_flip_RL rfl rfl (by omega) (huL_pushL1 3 L) (hu_refl specR [])
          (by omega) (by omega) (fun h => by cases h) ?_
        simpa only [eval_mC, encR_nil] using (raw_C_nil (encCounterHalf specL L)).2
      · simpa only [eval_mC, eval_mE10, encR_nil, pushL_111, enc_pushL1_3] using
          (raw_C_nil (encCounterHalf specL L)).1
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at hvR
      | R11 =>
          simp only [stepMC, Option.some.injEq] at hs; subst hs
          have hvR' : validR rest = true :=
            validR_of_validRInner (validRInner_tail (validRInner_of_validR hvR))
              (fun d' rs he => by subst he; simp [validR, validRInner] at hvR)
          refine ⟨by simp [validState, validL_pushL3Rep, validL_pushL1, pushL_111, hvL, hvR'],
            1 + 4 * d, ?_, ?_⟩
          · rcases huL_pushL3Rep_pushL_111 d L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
            refine scp_same_R rfl rfl (by omega) huL
              (hu_caseA specR [(.R11, d)] [] rest)
              (by simp [stackRecordBitLen, recLenR_R11]; omega)
              (by simp [stackRecordBitLen]; omega)
              (Or.inr (effL_mC_le_pushL3Rep_111 d L))
          · simp only [eval_mC, eval_mSEP1, encR_R11, lb_pow_1010_succ, enc_pushL3Rep,
              pushL_111, enc_pushL1_3]
            have h1 := raw_C_1010_1 (encCounterHalf specL L)
              ((([1, 0, 1, 0] : List (Fin 2)) ^ d) +> encCounterHalf specR rest)
            have h2 := step_SEP_pow1010 d
              ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL L)
              ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest)
            rw [← pow1010_comm_10] at h2
            exact ms_add h1 h2
      | R0 =>
          have hvR_in := validRInner_of_validR hvR
          match d with
          | 0 =>
              simp only [stepMC, Option.some.injEq] at hs; subst hs
              have hval := validR_mkSEP (validL_pushL1 2 hvL) (validRInner_tail hvR_in)
              refine ⟨hval, 4, ?_, ?_⟩
              · rcases huR_mkSEP [(.R0, 0)] rest (pushL_11 L) with ⟨rdR, huR, hrdR⟩
                refine scp_same_R rfl (modeIsRight_mkSEP _ _) (by omega)
                  (by rw [mkSEP_L]; exact huL_pushL1 2 L) huR
                  (by simp [stackRecordBitLen, recLenR_R0] at hrdR; omega) (by omega) ?_
                rw [mkSEP_L, modePfxL_mkSEP]; exact Or.inr (effL_mC_le_pushL1_2 L)
              · rcases encR_eq_1_tail_of_R0 hvR_in with ⟨rtail, hrt⟩
                simp only [eval_mC, eval_mkSEP, encR_R0_zero, hrt, pushL_11, enc_pushL1_2]
                exact raw_C_01 (encCounterHalf specL L) rtail
          | 1 =>
              simp only [stepMC, Option.some.injEq] at hs; subst hs
              have hval := validR_mkE1 (validL_pushL1 3 hvL) (validRInner_tail hvR_in)
              refine ⟨hval, 2, ?_, ?_⟩
              · rcases huR_mkE1 [(.R0, 1)] rest (pushL_111 L) with ⟨rdR, huR, hrdR⟩
                refine scp_flip_RL rfl (modeIsRight_mkE1 _ _) (by omega)
                  (by rw [mkE1_L]; exact huL_pushL1 3 L) huR
                  (by simp [stackRecordBitLen, recLenR_R0] at hrdR; omega) (by omega)
                  (fun h => by cases h) ?_
                simpa only [eval_mC, encR_R0_succ, encR_R0_zero] using
                  (raw_C_00 (encCounterHalf specL L) (encCounterHalf specR rest)).2
              · simpa only [eval_mC, eval_mkE1, encR_R0_succ, encR_R0_zero, pushL_111, enc_pushL1_3] using
                  (raw_C_00 (encCounterHalf specL L) (encCounterHalf specR rest)).1
          | d' + 2 =>
              simp only [stepMC, Option.some.injEq] at hs; subst hs
              have hvR' : validR ((.R0, d') :: rest) = true := by
                cases rest with
                | nil => simp [validR, validRInner] at hvR
                | cons _ _ => exact hvR
              refine ⟨by simp [validState, validL_pushL1, pushL_111, hvL, hvR'], 2, ?_, ?_⟩
              · have huR : CounterHalfUpdate specR ((.R0, d' + 2) :: rest) ((.R0, d') :: rest) 2 0
                    (decide (d' < d' + 2 ∧ 2 ≤ d' + 2)) := by
                  have h := hu_caseB specR [] [] rest .R0 (d' + 2) d' (by decide)
                  simpa only [List.nil_append, stackRecordBitLen, Nat.zero_add, specR,
                    List.length_cons, List.length_nil, show d' + 2 - d' = 2 by omega,
                    show d' - (d' + 2) = 0 by omega, Nat.mul_one, Nat.zero_mul] using h
                refine scp_flip_RL rfl rfl (by omega) (huL_pushL1 3 L) huR
                  (by omega) (by omega) ?_ ?_
                · intro _
                  simp only [modePfxL, modePfxR, glcEffL_111, glcEffL_1, glcEffR_nil,
                    glcEffR_0_cons, pushL_111, bitlen_pushL1, stackRecordBitLen, recLenR_R0]
                  omega
                · simpa only [eval_mC, encR_R0_succ] using
                    (raw_C_00 (encCounterHalf specL L) (encCounterHalf specR ((.R0, d') :: rest))).2
              · simpa only [eval_mC, eval_mE10, encR_R0_succ, pushL_111, enc_pushL1_3] using
                  (raw_C_00 (encCounterHalf specL L) (encCounterHalf specR ((.R0, d') :: rest))).1
      | R2 =>
          have hvR_in := validRInner_of_validR hvR
          match d with
          | 0 =>
              simp only [stepMC, Option.some.injEq] at hs; subst hs
              have hvR' : validR (pushR0_two rest) = true := validR_pushR0_two_inner (validRInner_tail hvR_in)
              refine ⟨by simp [validState, validL_pushL1, pushL_11, hvL, hvR'], 3, ?_, ?_⟩
              · have huR_base := isPurePushR_to_hu (isPurePushR_pushR0_two rest)
                have huR := hu_prepend_L [(.R2, 0)] huR_base
                refine scp_flip_RL rfl rfl (by omega) (huL_pushL1 2 L) huR
                  (by simp [stackRecordBitLen, recLenR_R2])
                  (by split_ifs <;> omega) (fun h => by cases h) ?_
                simpa only [eval_mC, encR_R2_zero] using
                  (raw_C_110 (encCounterHalf specL L) (encCounterHalf specR rest)).2
              · simpa only [eval_mC, eval_mE10, encR_R2_zero, pushL_11, enc_pushL1_2, enc_pushR0_two] using
                  (raw_C_110 (encCounterHalf specL L) (encCounterHalf specR rest)).1
          | d' + 1 =>
              simp only [stepMC, Option.some.injEq] at hs; subst hs
              have hvR' : validR ((.R0, 1) :: (.R2, d') :: rest) = true := by
                have htail : validRInner ((.R2, d') :: rest) = true := by
                  cases rest with
                  | nil => rfl
                  | cons _ _ => exact hvR_in
                simp [validR, validRInner]; exact htail
              refine ⟨by simp [validState, validL_pushL1, pushL_11, hvL, hvR'], 3, ?_, ?_⟩
              · have huR := huR_pop_R2_1 d' rest
                refine scp_flip_RL rfl rfl (by omega) (huL_pushL1 2 L) huR
                  (by omega) (by omega) ?_ ?_
                · intro _
                  simp only [modePfxL, modePfxR, glcEffL_111, glcEffL_1, glcEffR_nil,
                    glcEffR_0_cons, pushL_11, bitlen_pushL1, stackRecordBitLen, recLenR_R0, recLenR_R2]
                  omega
                · simpa only [eval_mC, encR_R2_succ] using
                    (raw_C_110 (encCounterHalf specL L) (encCounterHalf specR ((.R2, d') :: rest))).2
              · simpa only [eval_mC, eval_mE10, encR_R2_succ, encR_R0_succ, encR_R0_zero,
                  pushL_11, enc_pushL1_2] using
                  (raw_C_110 (encCounterHalf specL L) (encCounterHalf specR ((.R2, d') :: rest))).1

-- Exact soundness for `mSEP1`
private theorem step_mSEP1_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMSEP1 L R = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR
        ⟨.mSEP1, L, R⟩ s' k ∧
      multiStep target_tm (evalListCounterCfg ⟨.mSEP1, L, R⟩) k = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMSEP1, Option.some.injEq] at hs; subst hs
      refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_1110, hvL, validR, validRInner],
        5, ?_, ?_⟩
      · rcases huL_pushL1_pushL0_one 2 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
        refine scp_flip_RL rfl rfl (by omega) huL (hu_refl specR [])
          (by omega) (by omega) (fun h => by cases h) ?_
        simpa only [eval_mSEP1, encR_nil] using (raw_SEP1_nil (encCounterHalf specL L)).2
      · simpa only [eval_mSEP1, eval_mE10, encR_nil, pushL_1110, enc_pushL1_3, enc_pushL0_one] using
          (raw_SEP1_nil (encCounterHalf specL L)).1
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at hvR
      | R11 =>
          simp only [stepMSEP1, Option.some.injEq] at hs; subst hs
          have hvR' : validR rest = true :=
            validR_of_validRInner (validRInner_tail (validRInner_of_validR hvR))
              (fun d' rs he => by subst he; simp [validR, validRInner] at hvR)
          refine ⟨by simp [validState, validL_pushL3Rep, hvL, hvR'], 4 * (d + 1), ?_, ?_⟩
          · rcases huL_pushL3Rep (d + 1) L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
            refine scp_same_R rfl rfl (by omega) huL (hu_caseA specR [(.R11, d)] [] rest)
              (by simp [stackRecordBitLen, recLenR_R11]; omega)
              (by simp [stackRecordBitLen]; omega)
              (Or.inr (effL_le_pushL3Rep (d + 1) L))
          · simp only [eval_mSEP1, encR_R11, enc_pushL3Rep]
            rw [pow1010_comm_10]
            exact step_SEP_pow1010 (d + 1) (encCounterHalf specL L)
              ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest)
      | R0 =>
          have hvR_in := validRInner_of_validR hvR
          match d with
          | 0 =>
              simp only [stepMSEP1, Option.some.injEq] at hs; subst hs
              have hval := validR_mkSEP (validL_pushL1 2 (validL_pushL0_one hvL)) (validRInner_tail hvR_in)
              refine ⟨hval, 7, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 1 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                rcases huR_mkSEP [(.R0, 0)] rest (pushL_110 L) with ⟨rdR, huR, hrdR⟩
                refine scp_same_R rfl (modeIsRight_mkSEP _ _) (by omega)
                  (by rw [mkSEP_L]; exact huL) huR
                  (by simp [stackRecordBitLen, recLenR_R0] at hrdR; omega) (by omega) ?_
                rw [mkSEP_L, modePfxL_mkSEP]; exact Or.inr (effL_le_pushL1_pushL0 1 L)
              · rcases encR_eq_1_tail_of_R0 hvR_in with ⟨rtail, hrt⟩
                simp only [eval_mSEP1, eval_mkSEP, encR_R0_zero, hrt, pushL_110, enc_pushL1_2, enc_pushL0_one]
                exact raw_SEP1_01 (encCounterHalf specL L) rtail
          | 1 =>
              simp only [stepMSEP1, Option.some.injEq] at hs; subst hs
              have hval := validR_mkE1 (validL_pushL1 3 (validL_pushL0_one hvL)) (validRInner_tail hvR_in)
              refine ⟨hval, 5, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 2 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                rcases huR_mkE1 [(.R0, 1)] rest (pushL_1110 L) with ⟨rdR, huR, hrdR⟩
                refine scp_flip_RL rfl (modeIsRight_mkE1 _ _) (by omega)
                  (by rw [mkE1_L]; exact huL) huR
                  (by simp [stackRecordBitLen, recLenR_R0] at hrdR; omega) (by omega)
                  (fun h => by cases h) ?_
                simpa only [eval_mSEP1, encR_R0_succ, encR_R0_zero] using
                  (raw_SEP1_00 (encCounterHalf specL L) (encCounterHalf specR rest)).2
              · simpa only [eval_mSEP1, eval_mkE1, encR_R0_succ, encR_R0_zero, pushL_1110,
                  enc_pushL1_3, enc_pushL0_one] using
                  (raw_SEP1_00 (encCounterHalf specL L) (encCounterHalf specR rest)).1
          | d' + 2 =>
              simp only [stepMSEP1, Option.some.injEq] at hs; subst hs
              have hvR' : validR ((.R0, d') :: rest) = true := by
                cases rest with
                | nil => simp [validR, validRInner] at hvR
                | cons _ _ => exact hvR
              refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_1110, hvL, hvR'],
                5, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 2 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                have huR : CounterHalfUpdate specR ((.R0, d' + 2) :: rest) ((.R0, d') :: rest) 2 0
                    (decide (d' < d' + 2 ∧ 2 ≤ d' + 2)) := by
                  have h := hu_caseB specR [] [] rest .R0 (d' + 2) d' (by decide)
                  simpa only [List.nil_append, stackRecordBitLen, Nat.zero_add, specR,
                    List.length_cons, List.length_nil, show d' + 2 - d' = 2 by omega,
                    show d' - (d' + 2) = 0 by omega, Nat.mul_one, Nat.zero_mul] using h
                refine scp_flip_RL rfl rfl (by omega) huL huR (by omega) (by omega) ?_ ?_
                · intro _
                  simp only [modePfxL, modePfxR, glcEffL_0_eq, glcEffL_1, glcEffR_010_cons,
                    glcEffR_0_cons, pushL_1110, bitlen_pushL1, bitlen_pushL0_one,
                    stackRecordBitLen, recLenR_R0]
                  cases L with
                  | nil => simp [stackRecordBitLen]; omega
                  | cons _ _ => simp [stackRecordBitLen]; omega
                · simpa only [eval_mSEP1, encR_R0_succ] using
                    (raw_SEP1_00 (encCounterHalf specL L) (encCounterHalf specR ((.R0, d') :: rest))).2
              · simpa only [eval_mSEP1, eval_mE10, encR_R0_succ, pushL_1110, enc_pushL1_3, enc_pushL0_one] using
                  (raw_SEP1_00 (encCounterHalf specL L) (encCounterHalf specR ((.R0, d') :: rest))).1
      | R2 =>
          have hvR_in := validRInner_of_validR hvR
          match d with
          | 0 =>
              simp only [stepMSEP1, Option.some.injEq] at hs; subst hs
              have hvR' : validR (pushR0_two rest) = true := validR_pushR0_two_inner (validRInner_tail hvR_in)
              refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_110, hvL, hvR'],
                6, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 1 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                have huR := hu_prepend_L [(.R2, 0)] (isPurePushR_to_hu (isPurePushR_pushR0_two rest))
                refine scp_flip_RL rfl rfl (by omega) huL huR
                  (by simp [stackRecordBitLen, recLenR_R2]; omega)
                  (by split_ifs <;> omega) (fun h => by cases h) ?_
                simpa only [eval_mSEP1, encR_R2_zero] using
                  (raw_SEP1_110 (encCounterHalf specL L) (encCounterHalf specR rest)).2
              · simpa only [eval_mSEP1, eval_mE10, encR_R2_zero, pushL_110, enc_pushL1_2,
                  enc_pushL0_one, enc_pushR0_two] using
                  (raw_SEP1_110 (encCounterHalf specL L) (encCounterHalf specR rest)).1
          | d' + 1 =>
              simp only [stepMSEP1, Option.some.injEq] at hs; subst hs
              have hvR' : validR ((.R0, 1) :: (.R2, d') :: rest) = true := by
                have htail : validRInner ((.R2, d') :: rest) = true := by
                  cases rest with | nil => rfl | cons _ _ => exact hvR_in
                simp [validR, validRInner]; exact htail
              refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_110, hvL, hvR'],
                6, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 1 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                have huR := huR_pop_R2_1 d' rest
                refine scp_flip_RL rfl rfl (by omega) huL huR (by omega) (by omega) ?_ ?_
                · intro _
                  simp only [modePfxL, modePfxR, glcEffL_0_eq, glcEffL_1, glcEffR_010_cons,
                    glcEffR_0_cons, pushL_110, bitlen_pushL1, bitlen_pushL0_one,
                    stackRecordBitLen, recLenR_R0, recLenR_R2]
                  cases L with
                  | nil => simp [stackRecordBitLen]; omega
                  | cons _ _ => simp [stackRecordBitLen]; omega
                · simpa only [eval_mSEP1, encR_R2_succ] using
                    (raw_SEP1_110 (encCounterHalf specL L) (encCounterHalf specR ((.R2, d') :: rest))).2
              · simpa only [eval_mSEP1, eval_mE10, encR_R2_succ, encR_R0_succ, encR_R0_zero,
                  pushL_110, enc_pushL1_2, enc_pushL0_one] using
                  (raw_SEP1_110 (encCounterHalf specL L) (encCounterHalf specR ((.R2, d') :: rest))).1

-- Exact soundness for `mSEP0`
private theorem step_mSEP0_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMSEP0 L R = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR
        ⟨.mSEP0, L, R⟩ s' k ∧
      multiStep target_tm (evalListCounterCfg ⟨.mSEP0, L, R⟩) k = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
      refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_110, hvL, validR, validRInner],
        4, ?_, ?_⟩
      · rcases huL_pushL1_pushL0_one 1 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
        refine scp_flip_RL rfl rfl (by omega) huL (hu_refl specR [])
          (by omega) (by omega) (fun h => by cases h) ?_
        simpa only [eval_mSEP0, encR_nil] using (raw_SEP0_nil (encCounterHalf specL L)).2
      · simpa only [eval_mSEP0, eval_mE10, encR_nil, pushL_110, enc_pushL1_2, enc_pushL0_one] using
          (raw_SEP0_nil (encCounterHalf specL L)).1
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => simp [validR] at hvR
      | R11 =>
          simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
          have hvR' : validR rest = true :=
            validR_of_validRInner (validRInner_tail (validRInner_of_validR hvR))
              (fun d' rs he => by subst he; simp [validR, validRInner] at hvR)
          refine ⟨by simp [validState, validL_pushL3Rep, hvL, hvR'], 4 * (d + 1), ?_, ?_⟩
          · rcases huL_pushL3Rep (d + 1) L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
            refine scp_same_R rfl rfl (by omega) huL (hu_caseA specR [(.R11, d)] [] rest)
              (by simp [stackRecordBitLen, recLenR_R11]; omega)
              (by simp [stackRecordBitLen]; omega)
              (Or.inr (effL_le_pushL3Rep (d + 1) L))
          · simp only [eval_mSEP0, encR_R11, enc_pushL3Rep]
            exact step_SEP_pow1010 (d + 1) (encCounterHalf specL L) (encCounterHalf specR rest)
      | R0 =>
          have hvR_in := validRInner_of_validR hvR
          match d with
          | 0 =>
              cases rest with
              | nil => exact (validRInner_R0_ne_nil hvR_in).elim
              | cons r₂ rest2 =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R0 => simp [validR, validRInner] at hvR
                  | R1 =>
                      simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                      have hval := validR_mkSEP (validL_pushL1 2 (validL_pushL0_one hvL))
                        (validRInner_tail (validRInner_tail hvR_in))
                      refine ⟨hval, 3, ?_, ?_⟩
                      · rcases huL_pushL1_pushL0_one 1 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                        rcases huR_mkSEP [(.R0, 0), (.R1, d₂)] rest2 (pushL_110 L) with ⟨rdR, huR, hrdR⟩
                        refine scp_same_R rfl (modeIsRight_mkSEP _ _) (by omega)
                          (by rw [mkSEP_L]; exact huL) huR
                          (by simp [stackRecordBitLen, recLenR_R0, recLenR_R1] at hrdR; omega)
                          (by omega) ?_
                        rw [mkSEP_L, modePfxL_mkSEP]; exact Or.inr (effL_le_pushL1_pushL0 1 L)
                      · simp only [eval_mSEP0, eval_mkSEP, encR_R0_zero, encR_R1, pushL_110,
                          enc_pushL1_2, enc_pushL0_one]
                        exact raw_SEP0_010 (encCounterHalf specL L) (encCounterHalf specR rest2)
                  | R11 =>
                      simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                      have hvR' : validR rest2 = true :=
                        validR_of_validRInner (validRInner_tail (validRInner_tail hvR_in))
                          (fun d' rs he => by
                            subst he
                            have ht := validRInner_tail hvR_in
                            simp [validRInner] at ht)
                      refine ⟨by simp [validState, hvR',
                        validL_pushL3Rep d₂ (validL_pushL1 2 (validL_pushL0_one hvL)), pushL_110],
                        3 + 4 * d₂, ?_, ?_⟩
                      · rcases huL_pushL3Rep_pushL_1n0 d₂ 1 (by decide) L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                        refine scp_same_R rfl rfl (by omega) huL
                          (hu_caseA specR [(.R0, 0), (.R11, d₂)] [] rest2)
                          (by simp [stackRecordBitLen, recLenR_R0, recLenR_R11]; omega)
                          (by simp [stackRecordBitLen]; omega)
                          (Or.inr (effL_le_pushL3Rep_pushL_1n0 d₂ 1 L))
                      · simp only [eval_mSEP0, eval_mSEP1, encR_R0_zero, encR_R11, lb_pow_1010_succ,
                          enc_pushL3Rep, pushL_110, enc_pushL1_2, enc_pushL0_one]
                        have h1 := raw_SEP0_010 (encCounterHalf specL L)
                          ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ d₂) +>
                            encCounterHalf specR rest2))
                        have h2 := step_SEP_pow1010 d₂
                          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L)
                          ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest2)
                        rw [← pow1010_comm_10] at h2
                        exact ms_add h1 h2
                  | R2 =>
                      have htail_in := validRInner_tail hvR_in
                      match d₂ with
                      | 0 =>
                          simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                          have hvR' : validR (pushR0_two rest2) = true := validR_pushR0_two_inner (validRInner_tail htail_in)
                          refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_10, hvL, hvR'],
                            5, ?_, ?_⟩
                          · rcases huL_pushL1_pushL0_one 0 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                            have huR := hu_prepend_L [(.R0, 0), (.R2, 0)]
                              (isPurePushR_to_hu (isPurePushR_pushR0_two rest2))
                            refine scp_flip_RL rfl rfl (by omega) huL huR
                              (by simp [stackRecordBitLen, recLenR_R0, recLenR_R2]; omega)
                              (by split_ifs <;> omega) (fun h => by cases h) ?_
                            simpa only [eval_mSEP0, encR_R0_zero, encR_R2_zero] using
                              (raw_SEP0_0110 (encCounterHalf specL L) (encCounterHalf specR rest2)).2
                          · simpa only [eval_mSEP0, eval_mE10, encR_R0_zero, encR_R2_zero, pushL_10,
                              enc_pushL1_1, enc_pushL0_one, enc_pushR0_two] using
                              (raw_SEP0_0110 (encCounterHalf specL L) (encCounterHalf specR rest2)).1
                      | d₂' + 1 =>
                          simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                          have hvR' : validR ((.R0, 1) :: (.R2, d₂') :: rest2) = true := by
                            have ht2 : validRInner ((.R2, d₂') :: rest2) = true := by
                              cases rest2 with | nil => rfl | cons _ _ => exact htail_in
                            simp [validR, validRInner]; exact ht2
                          refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_10, hvL, hvR'],
                            5, ?_, ?_⟩
                          · rcases huL_pushL1_pushL0_one 0 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                            have huR := huR_pop_R0_R2_1 d₂' rest2
                            refine scp_flip_RL rfl rfl (by omega) huL huR (by omega) (by omega) ?_ ?_
                            · intro _
                              simp only [modePfxL, modePfxR, glcEffL_0_eq, glcEffL_1, glcEffR_0_cons,
                                pushL_10, bitlen_pushL1, bitlen_pushL0_one,
                                stackRecordBitLen, recLenR_R0, recLenR_R2]
                              cases L with
                              | nil => simp [stackRecordBitLen]; omega
                              | cons _ _ => simp [stackRecordBitLen]; omega
                            · simpa only [eval_mSEP0, encR_R0_zero, encR_R2_succ] using
                                (raw_SEP0_0110 (encCounterHalf specL L)
                                  (encCounterHalf specR ((.R2, d₂') :: rest2))).2
                          · simpa only [eval_mSEP0, eval_mE10, encR_R0_zero, encR_R2_succ, encR_R0_succ,
                              pushL_10, enc_pushL1_1, enc_pushL0_one] using
                              (raw_SEP0_0110 (encCounterHalf specL L)
                                (encCounterHalf specR ((.R2, d₂') :: rest2))).1
          | 1 =>
              simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
              have hval := validR_mkSEP (validL_pushL1 1 (validL_pushL0_one hvL)) (validRInner_tail hvR_in)
              refine ⟨hval, 6, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 0 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                rcases huR_mkSEP [(.R0, 1)] rest (pushL_10 L) with ⟨rdR, huR, hrdR⟩
                refine scp_same_R rfl (modeIsRight_mkSEP _ _) (by omega)
                  (by rw [mkSEP_L]; exact huL) huR
                  (by simp [stackRecordBitLen, recLenR_R0] at hrdR; omega) (by omega) ?_
                rw [mkSEP_L, modePfxL_mkSEP]; exact Or.inr (effL_le_pushL1_pushL0 0 L)
              · rcases encR_eq_1_tail_of_R0 hvR_in with ⟨rtail, hrt⟩
                simp only [eval_mSEP0, eval_mkSEP, encR_R0_succ, encR_R0_zero, hrt, pushL_10,
                  enc_pushL1_1, enc_pushL0_one]
                exact raw_SEP0_001 (encCounterHalf specL L) rtail
          | 2 =>
              simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
              have hval := validR_mkE1 (validL_pushL1 2 (validL_pushL0_one hvL)) (validRInner_tail hvR_in)
              refine ⟨hval, 4, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 1 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                rcases huR_mkE1 [(.R0, 2)] rest (pushL_110 L) with ⟨rdR, huR, hrdR⟩
                refine scp_flip_RL rfl (modeIsRight_mkE1 _ _) (by omega)
                  (by rw [mkE1_L]; exact huL) huR
                  (by simp [stackRecordBitLen, recLenR_R0] at hrdR; omega) (by omega)
                  (fun h => by cases h) ?_
                simpa only [eval_mSEP0, encR_R0_succ, encR_R0_zero] using
                  (raw_SEP0_000 (encCounterHalf specL L) (encCounterHalf specR rest)).2
              · simpa only [eval_mSEP0, eval_mkE1, encR_R0_succ, encR_R0_zero, pushL_110,
                  enc_pushL1_2, enc_pushL0_one] using
                  (raw_SEP0_000 (encCounterHalf specL L) (encCounterHalf specR rest)).1
          | d' + 3 =>
              simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
              have hvR' : validR ((.R0, d') :: rest) = true := by
                cases rest with
                | nil => simp [validR, validRInner] at hvR
                | cons _ _ => exact hvR
              refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_110, hvL, hvR'],
                4, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 1 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                have huR : CounterHalfUpdate specR ((.R0, d' + 3) :: rest) ((.R0, d') :: rest) 3 0
                    (decide (d' < d' + 3 ∧ 2 ≤ d' + 3)) := by
                  have h := hu_caseB specR [] [] rest .R0 (d' + 3) d' (by decide)
                  simpa only [List.nil_append, stackRecordBitLen, Nat.zero_add, specR,
                    List.length_cons, List.length_nil, show d' + 3 - d' = 3 by omega,
                    show d' - (d' + 3) = 0 by omega, Nat.mul_one, Nat.zero_mul] using h
                refine scp_flip_RL rfl rfl (by omega) huL huR (by omega) (by omega) ?_ ?_
                · intro _
                  simp only [modePfxL, modePfxR, glcEffL_0_eq, glcEffL_1, glcEffR_0_cons,
                    pushL_110, bitlen_pushL1, bitlen_pushL0_one, stackRecordBitLen, recLenR_R0]
                  cases L with
                  | nil => simp [stackRecordBitLen]; omega
                  | cons _ _ => simp [stackRecordBitLen]; omega
                · simpa only [eval_mSEP0, encR_R0_succ] using
                    (raw_SEP0_000 (encCounterHalf specL L) (encCounterHalf specR ((.R0, d') :: rest))).2
              · simpa only [eval_mSEP0, eval_mE10, encR_R0_succ, pushL_110, enc_pushL1_2, enc_pushL0_one] using
                  (raw_SEP0_000 (encCounterHalf specL L) (encCounterHalf specR ((.R0, d') :: rest))).1
      | R2 =>
          have hvR_in := validRInner_of_validR hvR
          match d with
          | 0 =>
              cases rest with
              | nil =>
                  simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                  refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_11110, hvL,
                    validR, validRInner], 6, ?_, ?_⟩
                  · rcases huL_pushL1_pushL0_one 3 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                    refine scp_flip_RL rfl rfl (by omega) huL
                      (hu_caseA specR [(.R2, 0)] [] [])
                      (by simp [stackRecordBitLen, recLenR_R2]; omega)
                      (by simp [stackRecordBitLen]; omega) (fun h => by cases h) ?_
                    simpa only [eval_mSEP0, encR_R2_zero, encR_nil] using
                      (raw_SEP0_110_nil (encCounterHalf specL L)).2
                  · simpa only [eval_mSEP0, eval_mE10, encR_R2_zero, encR_nil, pushL_11110,
                      enc_pushL1_4, enc_pushL0_one] using
                      (raw_SEP0_110_nil (encCounterHalf specL L)).1
              | cons r₂ rest2 =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R2 => simp [validR, validRInner] at hvR
                  | R1 =>
                      simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                      have hval := validR_mkSEP (validL_pushL1 4 (validL_pushL0_one hvL))
                        (validRInner_tail (validRInner_tail hvR_in))
                      refine ⟨hval, 5, ?_, ?_⟩
                      · rcases huL_pushL1_pushL0_one 3 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                        rcases huR_mkSEP [(.R2, 0), (.R1, d₂)] rest2 (pushL_11110 L) with ⟨rdR, huR, hrdR⟩
                        refine scp_same_R rfl (modeIsRight_mkSEP _ _) (by omega)
                          (by rw [mkSEP_L]; exact huL) huR
                          (by simp [stackRecordBitLen, recLenR_R2, recLenR_R1] at hrdR; omega)
                          (by omega) ?_
                        rw [mkSEP_L, modePfxL_mkSEP]; exact Or.inr (effL_le_pushL1_pushL0 3 L)
                      · simp only [eval_mSEP0, eval_mkSEP, encR_R2_zero, encR_R1, pushL_11110,
                          enc_pushL1_4, enc_pushL0_one]
                        exact raw_SEP0_11010 (encCounterHalf specL L) (encCounterHalf specR rest2)
                  | R11 =>
                      simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                      have hvR' : validR rest2 = true :=
                        validR_of_validRInner (validRInner_tail (validRInner_tail hvR_in))
                          (fun d' rs he => by
                            subst he
                            have ht := validRInner_tail hvR_in
                            simp [validRInner] at ht)
                      refine ⟨by simp [validState, hvR',
                        validL_pushL3Rep d₂ (validL_pushL1 4 (validL_pushL0_one hvL)), pushL_11110],
                        5 + 4 * d₂, ?_, ?_⟩
                      · rcases huL_pushL3Rep_pushL_1n0 d₂ 3 (by decide) L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                        refine scp_same_R rfl rfl (by omega) huL
                          (hu_caseA specR [(.R2, 0), (.R11, d₂)] [] rest2)
                          (by simp [stackRecordBitLen, recLenR_R2, recLenR_R11]; omega)
                          (by simp [stackRecordBitLen]; omega)
                          (Or.inr (effL_le_pushL3Rep_pushL_1n0 d₂ 3 L))
                      · simp only [eval_mSEP0, eval_mSEP1, encR_R2_zero, encR_R11, lb_pow_1010_succ,
                          enc_pushL3Rep, pushL_11110, enc_pushL1_4, enc_pushL0_one]
                        have h1 := raw_SEP0_11010 (encCounterHalf specL L)
                          ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ d₂) +>
                            encCounterHalf specR rest2))
                        have h2 := step_SEP_pow1010 d₂
                          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                            encCounterHalf specL L)
                          ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR rest2)
                        rw [← pow1010_comm_10] at h2
                        exact ms_add h1 h2
                  | R0 =>
                      have htail_in := validRInner_tail hvR_in
                      match d₂ with
                      | 0 =>
                          simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                          have hval := validR_mkSEP (validL_pushL1 3 (validL_pushL0_one hvL))
                            (validRInner_tail htail_in)
                          refine ⟨hval, 8, ?_, ?_⟩
                          · rcases huL_pushL1_pushL0_one 2 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                            rcases huR_mkSEP [(.R2, 0), (.R0, 0)] rest2 (pushL_1110 L) with ⟨rdR, huR, hrdR⟩
                            refine scp_same_R rfl (modeIsRight_mkSEP _ _) (by omega)
                              (by rw [mkSEP_L]; exact huL) huR
                              (by simp [stackRecordBitLen, recLenR_R2, recLenR_R0] at hrdR; omega)
                              (by omega) ?_
                            rw [mkSEP_L, modePfxL_mkSEP]; exact Or.inr (effL_le_pushL1_pushL0 2 L)
                          · rcases encR_eq_1_tail_of_R0 htail_in with ⟨rtail, hrt⟩
                            simp only [eval_mSEP0, eval_mkSEP, encR_R2_zero, encR_R0_zero, hrt,
                              pushL_1110, enc_pushL1_3, enc_pushL0_one]
                            exact raw_SEP0_11001 (encCounterHalf specL L) rtail
                      | 1 =>
                          simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                          have hval := validR_mkE1 (validL_pushL1 4 (validL_pushL0_one hvL))
                            (validRInner_tail htail_in)
                          refine ⟨hval, 6, ?_, ?_⟩
                          · rcases huL_pushL1_pushL0_one 3 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                            rcases huR_mkE1 [(.R2, 0), (.R0, 1)] rest2 (pushL_11110 L) with ⟨rdR, huR, hrdR⟩
                            refine scp_flip_RL rfl (modeIsRight_mkE1 _ _) (by omega)
                              (by rw [mkE1_L]; exact huL) huR
                              (by simp [stackRecordBitLen, recLenR_R2, recLenR_R0] at hrdR; omega)
                              (by omega) (fun h => by cases h) ?_
                            simpa only [eval_mSEP0, encR_R2_zero, encR_R0_succ, encR_R0_zero] using
                              (raw_SEP0_11000 (encCounterHalf specL L) (encCounterHalf specR rest2)).2
                          · simpa only [eval_mSEP0, eval_mkE1, encR_R2_zero, encR_R0_succ, encR_R0_zero,
                              pushL_11110, enc_pushL1_4, enc_pushL0_one] using
                              (raw_SEP0_11000 (encCounterHalf specL L) (encCounterHalf specR rest2)).1
                      | d₂' + 2 =>
                          simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
                          have hvR' : validR ((.R0, d₂') :: rest2) = true := by
                            cases rest2 with
                            | nil => exact (validRInner_R0_ne_nil htail_in).elim
                            | cons _ _ => exact htail_in
                          refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_11110,
                            hvL, hvR'], 6, ?_, ?_⟩
                          · rcases huL_pushL1_pushL0_one 3 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                            have huR := huR_pop_R2_R0_2 d₂' rest2
                            refine scp_flip_RL rfl rfl (by omega) huL huR (by omega) (by omega) ?_ ?_
                            · intro _
                              simp only [modePfxL, modePfxR, glcEffL_0_eq, glcEffL_1, glcEffR_0_cons,
                                pushL_11110, bitlen_pushL1, bitlen_pushL0_one,
                                stackRecordBitLen, recLenR_R2, recLenR_R0]
                              cases L with
                              | nil => simp [stackRecordBitLen]; omega
                              | cons _ _ => simp [stackRecordBitLen]; omega
                            · simpa only [eval_mSEP0, encR_R2_zero, encR_R0_succ] using
                                (raw_SEP0_11000 (encCounterHalf specL L)
                                  (encCounterHalf specR ((.R0, d₂') :: rest2))).2
                          · simpa only [eval_mSEP0, eval_mE10, encR_R2_zero, encR_R0_succ, pushL_11110,
                              enc_pushL1_4, enc_pushL0_one] using
                              (raw_SEP0_11000 (encCounterHalf specL L)
                                (encCounterHalf specR ((.R0, d₂') :: rest2))).1
          | 1 =>
              simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
              have hvR' : validR (pushR0_two rest) = true := validR_pushR0_two_inner (validRInner_tail hvR_in)
              refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_1110, hvL, hvR'],
                7, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 2 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                have huR := hu_prepend_L [(.R2, 1)] (isPurePushR_to_hu (isPurePushR_pushR0_two rest))
                refine scp_flip_RL rfl rfl (by omega) huL huR
                  (by simp [stackRecordBitLen, recLenR_R2]; omega)
                  (by split_ifs <;> omega) (fun h => by cases h) ?_
                simpa only [eval_mSEP0, encR_R2_succ, encR_R2_zero] using
                  (raw_SEP0_110110 (encCounterHalf specL L) (encCounterHalf specR rest)).2
              · simpa only [eval_mSEP0, eval_mE10, encR_R2_succ, encR_R2_zero, pushL_1110,
                  enc_pushL1_3, enc_pushL0_one, enc_pushR0_two] using
                  (raw_SEP0_110110 (encCounterHalf specL L) (encCounterHalf specR rest)).1
          | d' + 2 =>
              simp only [stepMSEP0, Option.some.injEq] at hs; subst hs
              have hvR' : validR ((.R0, 1) :: (.R2, d') :: rest) = true := by
                have ht2 : validRInner ((.R2, d') :: rest) = true := by
                  cases rest with | nil => rfl | cons _ _ => exact hvR_in
                simp [validR, validRInner]; exact ht2
              refine ⟨by simp [validState, validL_pushL1, validL_pushL0_one, pushL_1110, hvL, hvR'],
                7, ?_, ?_⟩
              · rcases huL_pushL1_pushL0_one 2 L with ⟨rdL, wrL, huL, hrdL, hwrL⟩
                have huR := huR_pop_R2_2 d' rest
                refine scp_flip_RL rfl rfl (by omega) huL huR (by omega) (by omega) ?_ ?_
                · intro _
                  simp only [modePfxL, modePfxR, glcEffL_0_eq, glcEffL_1, glcEffR_0_cons,
                    pushL_1110, bitlen_pushL1, bitlen_pushL0_one,
                    stackRecordBitLen, recLenR_R0, recLenR_R2]
                  cases L with
                  | nil => simp [stackRecordBitLen]; omega
                  | cons _ _ => simp [stackRecordBitLen]; omega
                · simpa only [eval_mSEP0, encR_R2_succ] using
                    (raw_SEP0_110110 (encCounterHalf specL L)
                      (encCounterHalf specR ((.R2, d') :: rest))).2
              · simpa only [eval_mSEP0, eval_mE10, encR_R2_succ, encR_R0_succ, encR_R0_zero,
                  pushL_1110, enc_pushL1_3, enc_pushL0_one] using
                  (raw_SEP0_110110 (encCounterHalf specL L)
                    (encCounterHalf specR ((.R2, d') :: rest))).1


-- ============================================================================
-- Section 7B: Leftward Modes (`mE10`, `mE11`, `mF10`, `mF11`) via Composable Helpers
-- ============================================================================

private def mE1Mode (has1 : Bool) : ListCounterMode :=
  if has1 then .mE11 else .mE10

private def mF1Mode (has1 : Bool) : ListCounterMode :=
  if has1 then .mF11 else .mF10

private theorem eval_mE1Mode (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨mE1Mode has1, L, R⟩ =
      ((1 : Fin 2) >> encCounterHalf specL L) <{{4}}
        ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
          else encCounterHalf specR R)) := by
  cases has1 <;> rfl

private theorem eval_mF1Mode (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨mF1Mode has1, L, R⟩ =
      ((0 : Fin 2) >> encCounterHalf specL L) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >>
          (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
          else encCounterHalf specR R)) := by
  cases has1 <;> rfl

private theorem modeIsRight_popLZeroE1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    modeIsRight (popLZeroE1 has1 L1 R).mode = true := by
  cases has1 <;> rfl

private theorem modeIsRight_popLZeroF1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    modeIsRight (popLZeroF1 has1 L1 R).mode = true := by
  cases has1 <;> rfl

private theorem valid_popLZeroE1 (has1 : Bool) {L1 : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hvL : validL L1 = true) (hvR : validR R = true) :
    validState (popLZeroE1 has1 L1 R) = true := by
  cases has1 <;> simp [popLZeroE1, validState, validL_pushL1, pushL_111, hvL, hvR]

private theorem valid_popLZeroF1 (has1 : Bool) {L1 : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hvL : validL L1 = true) (hvR : validR R = true) :
    validState (popLZeroF1 has1 L1 R) = true := by
  cases has1 <;> simp [popLZeroF1, validState, validL_pushL1, pushL_1111, hvL, hvR]

private theorem raw_popLZeroE1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    multiStep target_tm
      (((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L1) <{{4}}
        ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
          else encCounterHalf specR R))) (if has1 then 5 else 4) =
      some (evalListCounterCfg (popLZeroE1 has1 L1 R)) ∧
    GLCFinalStepDir target_tm
      (((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L1) <{{4}}
        ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
          else encCounterHalf specR R))) (if has1 then 5 else 4) Dir.right := by
  cases has1 with
  | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, popLZeroE1, eval_mC] using
        raw_E1_0_to_C (encCounterHalf specL L1) (encCounterHalf specR R)
  | true =>
      simpa only [↓reduceIte, popLZeroE1, eval_mSEP0, pushL_111, enc_pushL1_3] using
        raw_E1_0_10 (encCounterHalf specL L1) (encCounterHalf specR R)

private theorem raw_popLZeroF1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    multiStep target_tm
      (((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L1) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >>
          (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
          else encCounterHalf specR R))) (if has1 then 6 else 5) =
      some (evalListCounterCfg (popLZeroF1 has1 L1 R)) ∧
    GLCFinalStepDir target_tm
      (((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL L1) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >>
          (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
          else encCounterHalf specR R))) (if has1 then 6 else 5) Dir.right := by
  cases has1 with
  | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, popLZeroF1, eval_mC, enc_pushL1_1] using
        raw_F1_0_to_C (encCounterHalf specL L1) (encCounterHalf specR R)
  | true =>
      simpa only [↓reduceIte, popLZeroF1, eval_mSEP0, pushL_1111, enc_pushL1_4] using
        raw_F1_0_10 (encCounterHalf specL L1) (encCounterHalf specR R)

private theorem eff_popLZeroE1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxL (popLZeroE1 has1 L1 R).mode) (popLZeroE1 has1 L1 R).L +
    glcEffCushionLen (modePfxR (popLZeroE1 has1 L1 R).mode) (popLZeroE1 has1 L1 R).R +
    stackRecordBitLen specL (popLZeroE1 has1 L1 R).L +
    stackRecordBitLen specR (popLZeroE1 has1 L1 R).R =
      (if has1 then 4 + (if R = [] then 0 else 1) else 3) +
        stackRecordBitLen specL L1 + stackRecordBitLen specR R := by
  cases has1 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, popLZeroE1, modePfxL, modePfxR,
        glcEffL_111, glcEffR_nil, Nat.add_zero]
  | true =>
      simp only [↓reduceIte, popLZeroE1, modePfxL, modePfxR, glcEffL_0_eq, glcEffR_0_eq,
        pushL_111, pushL1_ne_nil 2 L1, bitlen_pushL1]
      omega

private theorem eff_popLZeroF1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxL (popLZeroF1 has1 L1 R).mode) (popLZeroF1 has1 L1 R).L +
    glcEffCushionLen (modePfxR (popLZeroF1 has1 L1 R).mode) (popLZeroF1 has1 L1 R).R +
    stackRecordBitLen specL (popLZeroF1 has1 L1 R).L +
    stackRecordBitLen specR (popLZeroF1 has1 L1 R).R =
      (if has1 then 5 + (if R = [] then 0 else 1) else 4) +
        stackRecordBitLen specL L1 + stackRecordBitLen specR R := by
  cases has1 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, popLZeroF1, modePfxL, modePfxR,
        glcEffL_111, glcEffR_nil, bitlen_pushL1]
      omega
  | true =>
      simp only [↓reduceIte, popLZeroF1, modePfxL, modePfxR, glcEffL_0_eq, glcEffR_0_eq,
        pushL_1111, pushL1_ne_nil 3 L1, bitlen_pushL1]
      omega

private theorem effR_mE1 (has1 : Bool) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxR (mE1Mode has1)) R =
      if has1 then (if R = [] then 2 else 3) else (if R = [] then 0 else 1) := by
  cases has1 <;> simp [mE1Mode, modePfxR, glcEffR_0_eq, glcEffR_010_eq]

private theorem effR_mF1 (has1 : Bool) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxR (mF1Mode has1)) R =
      if has1 then (if R = [] then 3 else 4) else (if R = [] then 1 else 2) := by
  cases has1 <;> simp [mF1Mode, modePfxR, glcEffR_10_eq, glcEffR_1010_eq]

private theorem validRInner_ext (has1 : Bool) {R : List (TokR × ℕ)} (hvR : validR R = true) :
    validRInner (if has1 then (.R1, 0) :: R else R) = true := by
  cases has1 with
  | false => exact validRInner_of_validR hvR
  | true =>
      cases R with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, _⟩
          cases t with
          | R1 => simp [validR] at hvR
          | R0 => simp [validRInner]; exact validRInner_of_validR hvR
          | R11 => simp [validRInner]; exact validRInner_of_validR hvR
          | R2 => simp [validRInner]; exact validRInner_of_validR hvR

private theorem step_E1_pow1110_has1 (has1 : Bool) (m : ℕ) (l : ListBlank (Fin 2)) (R : List (TokR × ℕ)) :
    multiStep target_tm
      (((1 : Fin 2) >> ((([1, 1, 1, 0] : List (Fin 2)) ^ m) +> l)) <{{4}}
        ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
          else encCounterHalf specR R))) (6 * m) =
      some (((1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >>
          ((([1, 0, 1, 0] : List (Fin 2)) ^ m) +> encCounterHalf specR R)
          else ((([1, 0, 1, 0] : List (Fin 2)) ^ m) +> encCounterHalf specR R)))) := by
  cases has1 with
  | false => exact step_E1_pow1110 m l (encCounterHalf specR R)
  | true =>
      have h := step_E1_pow1110 m l ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)
      simpa only [↓reduceIte, pow1010_comm_10] using h

private theorem enc_L1_2_L03_zero (d_l03 : ℕ) (l : ListBlank (Fin 2)) :
    (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      ((([0, 1, 1, 1] : List (Fin 2)) ^ (d_l03 + 1)) +> ((0 : Fin 2) >> l)) =
    (([1, 1, 1, 0] : List (Fin 2)) ^ (d_l03 + 2)) +> l :=
  (pow_1110_shift (d_l03 + 1) l).symm

/-- Tail soundness for `sweepE1_1110`: returns `CounterHalfUpdate` directly on `rest`! -/
private theorem sweepE1_1110_sound (has1 : Bool) (d_l03 : ℕ)
    (rest : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL ((.L03, d_l03) :: rest) = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : sweepE1_1110 has1 d_l03 rest R = some s') :
    validState s' = true ∧
    ∃ (k rdL wrL : ℕ) (pL : Bool),
      6 * (d_l03 + 2) ≤ k ∧
      multiStep target_tm
        (evalListCounterCfg ⟨mE1Mode has1, (.L1, 2) :: (.L03, d_l03) :: rest, R⟩) k =
        some (evalListCounterCfg s') ∧
      CounterHalfUpdate specL rest s'.L rdL wrL pL ∧
      IsPurePushR R s'.R (4 * (d_l03 + 2)) ∧
      rdL ≤ 2 ∧ wrL ≤ 3 ∧
      (modeIsRight s'.mode = false → pL = false ∧
        glcEffCushionLen (modePfxR (mE1Mode has1)) R + stackRecordBitLen specR R ≤
          glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R) ∧
      (modeIsRight s'.mode = true →
        GLCFinalStepDir target_tm
          (evalListCounterCfg ⟨mE1Mode has1, (.L1, 2) :: (.L03, d_l03) :: rest, R⟩) k Dir.right ∧
        4 * (d_l03 + 2) + glcEffCushionLen (modePfxR (mE1Mode has1)) R +
          stackRecordBitLen specL rest + stackRecordBitLen specR R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
          stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R) := by
  have hvR_out : validR (pushR11 (d_l03 + 1) R) = true := validR_pushR11 (d_l03 + 1) hvR
  have hpush : IsPurePushR R (pushR11 (d_l03 + 1) R) (4 * (d_l03 + 2)) :=
    isPurePushR_pushR11 (d_l03 + 1) R
  have hne_out : pushR11 (d_l03 + 1) R ≠ [] := pushR11_ne_nil (d_l03 + 1) R
  have hm_same : glcEffCushionLen (modePfxR (mE1Mode has1)) R + stackRecordBitLen specR R ≤
      glcEffCushionLen (modePfxR (mE1Mode has1)) (pushR11 (d_l03 + 1) R) +
        stackRecordBitLen specR (pushR11 (d_l03 + 1) R) := by
    rw [effR_mE1, effR_mE1, bitlen_pushR11]
    cases has1 <;> simp [hne_out] <;> split_ifs <;> omega
  cases rest with
  | nil =>
      simp only [sweepE1_1110, Option.some.injEq] at hs; subst hs
      refine ⟨by cases has1 <;> simp [validState, validL, hvR_out], 6 * (d_l03 + 2), 0, 0, false,
        le_rfl, ?_, hu_refl specL [], hpush, by omega, by omega, ?_, ?_⟩
      · have hstep := step_E1_pow1110_has1 has1 (d_l03 + 2) default R
        rw [show (if has1 then ListCounterMode.mE11 else ListCounterMode.mE10) = mE1Mode has1 from rfl]
        rw [eval_mE1Mode, eval_mE1Mode, encL_L1_2, encL_L03, encL_nil, enc_pushR11]
        rw [show (([1, 1, 1, 0] : List (Fin 2)) ^ (d_l03 + 2)) +> (default : ListBlank (Fin 2)) =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              ((([0, 1, 1, 1] : List (Fin 2)) ^ (d_l03 + 1)) +> (default : ListBlank (Fin 2))) by
          rw [pow_1110_shift, zero_cons_default_lb]] at hstep
        exact hstep
      · intro _; exact ⟨rfl, hm_same⟩
      · intro hm; cases has1 <;> simp [modeIsRight] at hm
  | cons r₂ rest2 =>
      rcases r₂ with ⟨t₂, r0⟩
      cases t₂ with
      | L1 => exact (validL_L03_ne_L1 hvL).elim
      | L03 => exact (validL_ne_head hvL rfl).elim
      | L0 =>
          have hvL_tail := validL_tail hvL
          match r0 with
          | 0 =>
              simp only [sweepE1_1110, Option.some.injEq] at hs; subst hs
              refine ⟨by cases has1 <;> simp [validState, validL_tail hvL_tail, hvR_out],
                6 * (d_l03 + 2), 1, 0, false, le_rfl, ?_,
                Or.inl ⟨[(.L0, 0)], [], rest2, rfl, rfl,
                  by simp [stackRecordBitLen, recLenL_L0], rfl, rfl⟩,
                hpush, by omega, by omega, ?_, ?_⟩
              · rw [show (if has1 then ListCounterMode.mE11 else ListCounterMode.mE10) = mE1Mode has1 from rfl]
                rw [eval_mE1Mode, eval_mE1Mode, encL_L1_2, encL_L03, encL_L0_zero, enc_pushR11]
                rw [enc_L1_2_L03_zero]
                exact step_E1_pow1110_has1 has1 (d_l03 + 2) (encCounterHalf specL rest2) R
              · intro _; exact ⟨rfl, hm_same⟩
              · intro hm; cases has1 <;> simp [modeIsRight] at hm
          | 1 =>
              simp only [sweepE1_1110, Option.some.injEq] at hs; subst hs
              have hvL' : validL ((.L0, 0) :: rest2) = true := validL_decL0 hvL_tail
              refine ⟨by cases has1 <;> simp [validState, hvL', hvR_out],
                6 * (d_l03 + 2), 1, 0, false, le_rfl, ?_, ?_, hpush, by omega, by omega, ?_, ?_⟩
              · rw [show (if has1 then ListCounterMode.mE11 else ListCounterMode.mE10) = mE1Mode has1 from rfl]
                rw [eval_mE1Mode, eval_mE1Mode, encL_L1_2, encL_L03, encL_L0_succ, enc_pushR11]
                rw [enc_L1_2_L03_zero]
                exact step_E1_pow1110_has1 has1 (d_l03 + 2)
                  (encCounterHalf specL ((.L0, 0) :: rest2)) R
              · refine Or.inr ⟨[], [], .L0, 1, 0, rest2, rfl, rfl, by decide, ?_, ?_, by decide⟩
                · simp [stackRecordBitLen, specL]
                · simp [stackRecordBitLen]
              · intro _; exact ⟨rfl, hm_same⟩
              · intro hm; cases has1 <;> simp [modeIsRight] at hm
          | r0' + 2 =>
              simp only [sweepE1_1110, Option.some.injEq] at hs; subst hs
              have hvL' : validL ((.L0, r0') :: rest2) = true := by
                cases rest2 with
                | nil => exact (validL_L0_ne_nil hvL_tail).elim
                | cons _ _ => exact hvL_tail
              have hval := valid_popLZeroE1 has1 hvL' hvR_out
              have h_step1 : multiStep target_tm
                  (evalListCounterCfg ⟨mE1Mode has1, (.L1, 2) :: (.L03, d_l03) :: (.L0, r0' + 2) :: rest2, R⟩)
                  (6 * (d_l03 + 2)) =
                  some (((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.L0, r0') :: rest2)) <{{4}}
                    ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >>
                      encCounterHalf specR (pushR11 (d_l03 + 1) R)
                      else encCounterHalf specR (pushR11 (d_l03 + 1) R)))) := by
                rw [eval_mE1Mode, encL_L1_2, encL_L03, encL_L0_succ, encL_L0_succ, enc_pushR11]
                rw [enc_L1_2_L03_zero]
                exact step_E1_pow1110_has1 has1 (d_l03 + 2)
                  ((0 : Fin 2) >> encCounterHalf specL ((.L0, r0') :: rest2)) R
              have ⟨h_step2, h_dir2⟩ := raw_popLZeroE1 has1 ((.L0, r0') :: rest2) (pushR11 (d_l03 + 1) R)
              have huL : CounterHalfUpdate specL ((.L0, r0' + 2) :: rest2)
                  (popLZeroE1 has1 ((.L0, r0') :: rest2) (pushR11 (d_l03 + 1) R)).L
                  2 (if has1 then 3 else 0) true := by
                cases has1 with
                | false =>
                    refine Or.inr ⟨[], [], .L0, r0' + 2, r0', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen, specL]
                    · simp [stackRecordBitLen]
                    · symm; exact decide_eq_true (by omega)
                | true =>
                    refine Or.inr ⟨[], [(.L1, 2)], .L0, r0' + 2, r0', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen, specL]
                    · simp [stackRecordBitLen, recLenL_L1]
                    · symm; exact decide_eq_true (by omega)
              refine ⟨hval, 6 * (d_l03 + 2) + (if has1 then 5 else 4), 2, if has1 then 3 else 0, true,
                by omega, ms_add h_step1 h_step2, huL, ?_, by omega, by split_ifs <;> omega, ?_, ?_⟩
              · cases has1 <;> exact hpush
              · intro hm; rw [modeIsRight_popLZeroE1] at hm; cases hm
              · intro _
                refine ⟨glcDir_add (by split_ifs <;> omega) h_step1 h_dir2, ?_⟩
                rw [eff_popLZeroE1, effR_mE1, bitlen_pushR11]
                simp only [hne_out, ↓reduceIte, stackRecordBitLen, recLenL_L0]
                cases has1 <;> simp <;> split_ifs <;> omega

/-- Composable tail soundness for `stepE1_L1_2_tail`. -/
private theorem stepE1_L1_2_tail_sound (has1 : Bool)
    (tail : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL ((.L1, 2) :: tail) = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepE1_L1_2_tail has1 tail R = some s') :
    validState s' = true ∧
    ∃ (k rdL wrL wrR : ℕ) (pL : Bool),
      6 ≤ k ∧
      multiStep target_tm (evalListCounterCfg ⟨mE1Mode has1, (.L1, 2) :: tail, R⟩) k =
        some (evalListCounterCfg s') ∧
      CounterHalfUpdate specL tail s'.L rdL wrL pL ∧
      IsPurePushR R s'.R wrR ∧
      rdL + 3 ≤ k ∧ wrL + wrR ≤ k ∧ 4 ≤ wrR ∧
      (modeIsRight s'.mode = false → pL = false ∧
        glcEffCushionLen (modePfxR (mE1Mode has1)) R + stackRecordBitLen specR R ≤
          glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R) ∧
      (modeIsRight s'.mode = true →
        GLCFinalStepDir target_tm
          (evalListCounterCfg ⟨mE1Mode has1, (.L1, 2) :: tail, R⟩) k Dir.right ∧
        4 + glcEffCushionLen (modePfxR (mE1Mode has1)) R +
          stackRecordBitLen specL tail + stackRecordBitLen specR R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
          stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R) := by
  have hvR0 : validR (pushR11 0 R) = true := validR_pushR11 0 hvR
  have hpush0 : IsPurePushR R (pushR11 0 R) 4 := isPurePushR_pushR11 0 R
  have hne0 : pushR11 0 R ≠ [] := pushR11_ne_nil 0 R
  have hm_same : glcEffCushionLen (modePfxR (mE1Mode has1)) R + stackRecordBitLen specR R ≤
      glcEffCushionLen (modePfxR (mE1Mode has1)) (pushR11 0 R) +
        stackRecordBitLen specR (pushR11 0 R) := by
    rw [effR_mE1, effR_mE1, bitlen_pushR11]
    cases has1 <;> simp [hne0] <;> split_ifs <;> omega
  cases tail with
  | nil =>
      simp only [stepE1_L1_2_tail, Option.some.injEq] at hs; subst hs
      refine ⟨by cases has1 <;> simp [validState, validL, hvR0], 6, 0, 0, 4, false, le_rfl, ?_,
        hu_refl specL [], hpush0, by omega, by omega, by omega, ?_, ?_⟩
      · have h := step_E1_pow1110_has1 has1 1 default R
        rw [show (if has1 then ListCounterMode.mE11 else ListCounterMode.mE10) = mE1Mode has1 from rfl]
        rw [eval_mE1Mode, eval_mE1Mode, encL_L1_2, encL_nil, enc_pushR11]
        simpa only [Nat.zero_add, Nat.mul_one, list_pow_one, ListBlank.append, zero_cons_default_lb] using h
      · intro _; exact ⟨rfl, hm_same⟩
      · intro hm; cases has1 <;> simp [modeIsRight] at hm
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact (validL_ne_head hvL rfl).elim
      | L03 =>
          have ⟨hval, k, rd, wr, pL, hk, hms, hu, hpush, hrd, hwr, hfalse, htrue⟩ :=
            sweepE1_1110_sound has1 d rest R (validL_tail hvL) hvR hs
          refine ⟨hval, k, 4 * (d + 1) + rd, wr, 4 * (d + 2), pL, by omega, hms, ?_, hpush,
            by omega, by omega, by omega, hfalse, ?_⟩
          · have h := hu_prepend_L [(.L03, d)] hu
            have hl : stackRecordBitLen specL [(.L03, d)] = 4 * (d + 1) := by
              simp [stackRecordBitLen, recLenL_L03]
            rwa [hl] at h
          · intro hm
            have ⟨hdir, hcons⟩ := htrue hm
            refine ⟨hdir, ?_⟩
            simp only [stackRecordBitLen, recLenL_L03]
            omega
      | L0 =>
          have hvL_tail := validL_tail hvL
          match d with
          | 0 =>
              simp only [stepE1_L1_2_tail, Option.some.injEq] at hs; subst hs
              refine ⟨by cases has1 <;> simp [validState, validL_tail hvL_tail, hvR0],
                6, 1, 0, 4, false, le_rfl, ?_,
                Or.inl ⟨[(.L0, 0)], [], rest, rfl, rfl, by simp [stackRecordBitLen, recLenL_L0], rfl, rfl⟩,
                hpush0, by omega, by omega, by omega, ?_, ?_⟩
              · rw [show (if has1 then ListCounterMode.mE11 else ListCounterMode.mE10) = mE1Mode has1 from rfl]
                rw [eval_mE1Mode, eval_mE1Mode, encL_L1_2, encL_L0_zero, enc_pushR11]
                exact step_E1_pow1110_has1 has1 1 (encCounterHalf specL rest) R
              · intro _; exact ⟨rfl, hm_same⟩
              · intro hm; cases has1 <;> simp [modeIsRight] at hm
          | 1 =>
              simp only [stepE1_L1_2_tail, Option.some.injEq] at hs; subst hs
              have hvL' : validL ((.L0, 0) :: rest) = true := validL_decL0 hvL_tail
              refine ⟨by cases has1 <;> simp [validState, hvL', hvR0], 6, 1, 0, 4, false, le_rfl, ?_, ?_,
                hpush0, by omega, by omega, by omega, ?_, ?_⟩
              · rw [show (if has1 then ListCounterMode.mE11 else ListCounterMode.mE10) = mE1Mode has1 from rfl]
                rw [eval_mE1Mode, eval_mE1Mode, encL_L1_2, encL_L0_succ, enc_pushR11]
                exact step_E1_pow1110_has1 has1 1 (encCounterHalf specL ((.L0, 0) :: rest)) R
              · refine Or.inr ⟨[], [], .L0, 1, 0, rest, rfl, rfl, by decide, ?_, ?_, by decide⟩
                · simp [stackRecordBitLen, specL]
                · simp [stackRecordBitLen]
              · intro _; exact ⟨rfl, hm_same⟩
              · intro hm; cases has1 <;> simp [modeIsRight] at hm
          | d' + 2 =>
              simp only [stepE1_L1_2_tail, Option.some.injEq] at hs; subst hs
              have hvL' : validL ((.L0, d') :: rest) = true := by
                cases rest with
                | nil => exact (validL_L0_ne_nil hvL_tail).elim
                | cons _ _ => exact hvL_tail
              have hval := valid_popLZeroE1 has1 hvL' hvR0
              have h_step1 : multiStep target_tm
                  (evalListCounterCfg ⟨mE1Mode has1, (.L1, 2) :: (.L0, d' + 2) :: rest, R⟩) 6 =
                  some (((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.L0, d') :: rest)) <{{4}}
                    ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR (pushR11 0 R)
                      else encCounterHalf specR (pushR11 0 R)))) := by
                rw [eval_mE1Mode, encL_L1_2, encL_L0_succ, encL_L0_succ, enc_pushR11]
                exact step_E1_pow1110_has1 has1 1
                  ((0 : Fin 2) >> encCounterHalf specL ((.L0, d') :: rest)) R
              have ⟨h_step2, h_dir2⟩ := raw_popLZeroE1 has1 ((.L0, d') :: rest) (pushR11 0 R)
              have huL : CounterHalfUpdate specL ((.L0, d' + 2) :: rest)
                  (popLZeroE1 has1 ((.L0, d') :: rest) (pushR11 0 R)).L
                  2 (if has1 then 3 else 0) true := by
                cases has1 with
                | false =>
                    refine Or.inr ⟨[], [], .L0, d' + 2, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen, specL]
                    · simp [stackRecordBitLen]
                    · symm; exact decide_eq_true (by omega)
                | true =>
                    refine Or.inr ⟨[], [(.L1, 2)], .L0, d' + 2, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen, specL]
                    · simp [stackRecordBitLen, recLenL_L1]
                    · symm; exact decide_eq_true (by omega)
              refine ⟨hval, 6 + (if has1 then 5 else 4), 2, if has1 then 3 else 0, 4, true,
                by omega, ms_add h_step1 h_step2, huL, ?_, by omega, by split_ifs <;> omega, by omega, ?_, ?_⟩
              · cases has1 <;> exact hpush0
              · intro hm; rw [modeIsRight_popLZeroE1] at hm; cases hm
              · intro _
                refine ⟨glcDir_add (by split_ifs <;> omega) h_step1 h_dir2, ?_⟩
                rw [eff_popLZeroE1, effR_mE1, bitlen_pushR11]
                simp only [hne0, ↓reduceIte, stackRecordBitLen, recLenL_L0]
                cases has1 <;> simp <;> split_ifs <;> omega

/-- Composable tail soundness for `stepF1_L1_2_tail` (on arbitrary `tail`). -/
private theorem stepF1_L1_2_tail_sound (has1 : Bool)
    (tail : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL ((.L1, 2) :: tail) = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepF1_L1_2_tail has1 tail R = some s') :
    validState s' = true ∧
    ∃ (k rdL wrL wrR : ℕ) (pL : Bool),
      6 ≤ k ∧
      multiStep target_tm (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: tail, R⟩) k =
        some (evalListCounterCfg s') ∧
      CounterHalfUpdate specL tail s'.L rdL wrL pL ∧
      IsPurePushR R s'.R wrR ∧
      rdL + 3 ≤ k ∧ wrL + wrR ≤ k ∧
      (modeIsRight s'.mode = false → pL = false ∧
        glcEffCushionLen (modePfxR (mF1Mode has1)) R + stackRecordBitLen specR R ≤
          glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R) ∧
      (modeIsRight s'.mode = true →
        GLCFinalStepDir target_tm
          (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: tail, R⟩) k Dir.right ∧
        4 + glcEffCushionLen (modePfxR (mF1Mode has1)) R +
          stackRecordBitLen specL tail + stackRecordBitLen specR R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
          stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R) := by
  let R_ext := if has1 then (.R1, 0) :: R else R
  let R1 := pushR2_one R_ext
  have hvR1 : validR R1 = true := validR_pushR2_one_inner (validRInner_ext has1 hvR)
  have hpush1 : IsPurePushR R R1 (if has1 then 5 else 3) := by
    cases has1 with
    | false => exact isPurePushR_pushR2_one R
    | true =>
        have h1 := isPurePushR_cons (.R1, 0) R
        have h2 := isPurePushR_pushR2_one ((.R1, 0) :: R)
        have h3 := isPurePushR_trans h1 h2
        rw [recLenR_R1] at h3
        exact h3
  have hne1 : R1 ≠ [] := pushR2_one_ne_nil R_ext
  have henc_R1 : encCounterHalf specR R1 =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R else encCounterHalf specR R) := by
    simp only [R1, enc_pushR2_one, R_ext]
    cases has1 <;> simp [encR_R1]
  have heffR_le : glcEffCushionLen (modePfxR (mF1Mode has1)) R + stackRecordBitLen specR R ≤
      glcEffCushionLen (modePfxR .mE11) R1 + stackRecordBitLen specR R1 := by
    rw [effR_mF1]
    have hb := isPurePushR_bitlen hpush1
    simp only [modePfxR, glcEffR_010_eq, hne1, ↓reduceIte]
    cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
  have heffR_gain : glcEffCushionLen (modePfxR (mF1Mode has1)) R + stackRecordBitLen specR R + 4 ≤
      glcEffCushionLen (modePfxR .mE11) R1 + stackRecordBitLen specR R1 := by
    rw [effR_mF1]
    have hb := isPurePushR_bitlen hpush1
    simp only [modePfxR, glcEffR_010_eq, hne1, ↓reduceIte]
    cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
  cases tail with
  | nil =>
      simp only [stepF1_L1_2_tail, Option.some.injEq] at hs; subst hs
      refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨rfl, hvR1⟩, 6, 0, 0, if has1 then 5 else 3, false, le_rfl, ?_,
        hu_refl specL [], hpush1, by omega, by split_ifs <;> omega, ?_, ?_⟩
      · rw [eval_mF1Mode, eval_mE11, encL_L1_2, encL_nil, henc_R1]
        simpa only [zero_cons_default_lb] using
          raw_F1_1110 default (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
            else encCounterHalf specR R)
      · intro _; exact ⟨rfl, heffR_le⟩
      · intro hm; simp [modeIsRight] at hm
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact (validL_ne_head hvL rfl).elim
      | L0 =>
          have hvL_tail := validL_tail hvL
          match d with
          | 0 =>
              simp only [stepF1_L1_2_tail, Option.some.injEq] at hs; subst hs
              refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨validL_tail hvL_tail, hvR1⟩, 6, 1, 0, if has1 then 5 else 3, false, le_rfl, ?_,
                Or.inl ⟨[(.L0, 0)], [], rest, rfl, rfl, by simp [stackRecordBitLen, recLenL_L0], rfl, rfl⟩,
                hpush1, by omega, by split_ifs <;> omega, ?_, ?_⟩
              · rw [eval_mF1Mode, eval_mE11, encL_L1_2, encL_L0_zero, henc_R1]
                exact raw_F1_1110 (encCounterHalf specL rest) _
              · intro _; exact ⟨rfl, heffR_le⟩
              · intro hm; simp [modeIsRight] at hm
          | 1 =>
              simp only [stepF1_L1_2_tail, Option.some.injEq] at hs; subst hs
              have hvL' := validL_decL0 hvL_tail
              refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨hvL', hvR1⟩, 6, 1, 0, if has1 then 5 else 3, false, le_rfl, ?_,
                ?_, hpush1, by omega, by split_ifs <;> omega, ?_, ?_⟩
              · rw [eval_mF1Mode, eval_mE11, encL_L1_2, encL_L0_succ, henc_R1]
                exact raw_F1_1110 (encCounterHalf specL ((.L0, 0) :: rest)) _
              · refine Or.inr ⟨[], [], .L0, 1, 0, rest, rfl, rfl, by decide, ?_, ?_, by decide⟩
                · simp [stackRecordBitLen, specL]
                · simp [stackRecordBitLen]
              · intro _; exact ⟨rfl, heffR_le⟩
              · intro hm; simp [modeIsRight] at hm
          | d' + 2 =>
              simp only [stepF1_L1_2_tail, Option.some.injEq] at hs; subst hs
              have hvL' : validL ((.L0, d') :: rest) = true := by
                cases rest with
                | nil => exact (validL_L0_ne_nil hvL_tail).elim
                | cons _ _ => exact hvL_tail
              have hval := valid_popLZeroE1 true hvL' hvR1
              have h_step1 : multiStep target_tm
                  (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: (.L0, d' + 2) :: rest, R⟩) 6 =
                  some (((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.L0, d') :: rest)) <{{4}}
                    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R1)) := by
                rw [eval_mF1Mode, encL_L1_2, encL_L0_succ, encL_L0_succ, henc_R1]
                exact raw_F1_1110 ((0 : Fin 2) >> encCounterHalf specL ((.L0, d') :: rest)) _
              have ⟨h_step2, h_dir2⟩ := raw_popLZeroE1 true ((.L0, d') :: rest) R1
              have huL : CounterHalfUpdate specL ((.L0, d' + 2) :: rest)
                  (pushL_111 ((.L0, d') :: rest)) 2 3 true := by
                refine Or.inr ⟨[], [(.L1, 2)], .L0, d' + 2, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp [stackRecordBitLen, specL]
                · simp [stackRecordBitLen, recLenL_L1]
                · symm; exact decide_eq_true (by omega)
              refine ⟨hval, 11, 2, 3, if has1 then 5 else 3, true, by omega,
                ms_add h_step1 h_step2, huL, hpush1, by omega, by split_ifs <;> omega, ?_, ?_⟩
              · intro hm; simp [popLZeroE1, modeIsRight] at hm
              · intro _
                refine ⟨glcDir_add (by decide) h_step1 h_dir2, ?_⟩
                have he := eff_popLZeroE1 true ((.L0, d') :: rest) R1
                simp only [↓reduceIte, hne1] at he
                rw [he, effR_mF1]
                have hb := isPurePushR_bitlen hpush1
                simp only [stackRecordBitLen, recLenL_L0]
                cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
      | L03 =>
          have hvL_tail := validL_tail hvL
          match d with
          | 0 =>
              have h_step1 : multiStep target_tm
                  (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: (.L03, 0) :: rest, R⟩) 6 =
                  some (evalListCounterCfg ⟨.mE11, (.L1, 2) :: rest, R1⟩) := by
                rw [eval_mF1Mode, eval_mE11, encL_L1_2, encL_L03_zero, henc_R1, encL_L1_2]
                exact raw_F1_1110 (encCounterHalf specL ((.L1, 2) :: rest)) _
              have hv_mid : validL ((.L1, 2) :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons r₂ rest₂ =>
                    rcases r₂ with ⟨t₂, _⟩
                    cases t₂ with
                    | L1 => exact (validL_L03_ne_L1 hvL_tail).elim
                    | L03 => exact (validL_ne_head hvL_tail rfl).elim
                    | L0 => simp [validL, validL_tail hvL_tail]
              have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, _, hfalse, htrue⟩ :=
                stepE1_L1_2_tail_sound true rest R1 hv_mid hvR1 hs
              refine ⟨hval, 6 + k2, 4 + rd2, wr2, (if has1 then 5 else 3) + wrR2, pL, by omega,
                ms_add h_step1 hms2, ?_, isPurePushR_trans hpush1 hpush2,
                by omega, by split_ifs <;> omega, ?_, ?_⟩
              · have h := hu_prepend_L [(.L03, 0)] hu2
                have hl : stackRecordBitLen specL [(.L03, 0)] = 4 := by
                  simp [stackRecordBitLen, recLenL_L03]
                rwa [hl] at h
              · intro hm
                have ⟨hp, hle⟩ := hfalse hm
                exact ⟨hp, le_trans heffR_le hle⟩
              · intro hm
                have ⟨hdir2, hcons2⟩ := htrue hm
                refine ⟨glcDir_add (by omega) h_step1 hdir2, ?_⟩
                simp only [stackRecordBitLen, recLenL_L03]
                have h4 := heffR_gain
                simp only [mE1Mode, ↓reduceIte] at hcons2
                omega
          | d' + 1 =>
              have h_step1 : multiStep target_tm
                  (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: (.L03, d' + 1) :: rest, R⟩) 6 =
                  some (evalListCounterCfg ⟨.mE11, (.L1, 2) :: (.L03, d') :: rest, R1⟩) := by
                rw [eval_mF1Mode, eval_mE11, encL_L1_2, encL_L03_succ, henc_R1, encL_L1_2]
                exact raw_F1_1110 (encCounterHalf specL ((.L1, 2) :: (.L03, d') :: rest)) _
              have hv_mid : validL ((.L03, d') :: rest) = true := validL_decL03 hvL_tail
              have ⟨hval, k2, rd2, wr2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, hfalse, htrue⟩ :=
                sweepE1_1110_sound true d' rest R1 hv_mid hvR1 hs
              refine ⟨hval, 6 + k2, 4 * (d' + 2) + rd2, wr2, (if has1 then 5 else 3) + 4 * (d' + 2), pL,
                by omega, ms_add h_step1 hms2, ?_, isPurePushR_trans hpush1 hpush2,
                by omega, by split_ifs <;> omega, ?_, ?_⟩
              · have h := hu_prepend_L [(.L03, d' + 1)] hu2
                have hl : stackRecordBitLen specL [(.L03, d' + 1)] = 4 * (d' + 2) := by
                  simp [stackRecordBitLen, recLenL_L03]
                rwa [hl] at h
              · intro hm
                have ⟨hp, hle⟩ := hfalse hm
                exact ⟨hp, le_trans heffR_le hle⟩
              · intro hm
                have ⟨hdir2, hcons2⟩ := htrue hm
                refine ⟨glcDir_add (by omega) h_step1 hdir2, ?_⟩
                simp only [stackRecordBitLen, recLenL_L03]
                have h4 := heffR_gain
                simp only [mE1Mode, ↓reduceIte] at hcons2
                omega

/-- Rest-indexed soundness for `stepF1_L1_2_tail has1 (decL03 d rest) R`:
    returns `CounterHalfUpdate` DIRECTLY on `rest` (so ANY caller with `(.L03, d') :: rest`
    lifts in ONE line via `hu_prepend_L`!). -/
private theorem stepF1_L1_2_decL03_rest_sound (has1 : Bool) (d : ℕ)
    (rest : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL ((.L03, d) :: rest) = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepF1_L1_2_tail has1 (decL03 d rest) R = some s') :
    validState s' = true ∧
    ∃ (k rdL wrL wrR : ℕ) (pL : Bool),
      6 ≤ k ∧
      multiStep target_tm
        (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: decL03 d rest, R⟩) k =
        some (evalListCounterCfg s') ∧
      CounterHalfUpdate specL rest s'.L rdL wrL pL ∧
      IsPurePushR R s'.R wrR ∧
      rdL + 4 * d + 3 ≤ k ∧ wrL + wrR ≤ k ∧
      (modeIsRight s'.mode = false → pL = false ∧
        glcEffCushionLen (modePfxR (mF1Mode has1)) R + stackRecordBitLen specR R ≤
          glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R) ∧
      (modeIsRight s'.mode = true →
        GLCFinalStepDir target_tm
          (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: decL03 d rest, R⟩) k Dir.right ∧
        4 + 4 * d + glcEffCushionLen (modePfxR (mF1Mode has1)) R +
          stackRecordBitLen specL rest + stackRecordBitLen specR R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
          stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R) := by
  let R_ext := if has1 then (.R1, 0) :: R else R
  let R1 := pushR2_one R_ext
  have hvR1 : validR R1 = true := validR_pushR2_one_inner (validRInner_ext has1 hvR)
  have hpush1 : IsPurePushR R R1 (if has1 then 5 else 3) := by
    cases has1 with
    | false => exact isPurePushR_pushR2_one R
    | true =>
        have h1 := isPurePushR_cons (.R1, 0) R
        have h2 := isPurePushR_pushR2_one ((.R1, 0) :: R)
        have h3 := isPurePushR_trans h1 h2
        rw [recLenR_R1] at h3
        exact h3
  have hne1 : R1 ≠ [] := pushR2_one_ne_nil R_ext
  have henc_R1 : encCounterHalf specR R1 =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R else encCounterHalf specR R) := by
    simp only [R1, enc_pushR2_one, R_ext]; cases has1 <;> simp [encR_R1]
  have heffR_le : glcEffCushionLen (modePfxR (mF1Mode has1)) R + stackRecordBitLen specR R ≤
      glcEffCushionLen (modePfxR .mE11) R1 + stackRecordBitLen specR R1 := by
    rw [effR_mF1]
    have hb := isPurePushR_bitlen hpush1
    simp only [modePfxR, glcEffR_010_eq, hne1, ↓reduceIte]
    cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
  have heffR_gain : glcEffCushionLen (modePfxR (mF1Mode has1)) R + stackRecordBitLen specR R + 4 ≤
      glcEffCushionLen (modePfxR .mE11) R1 + stackRecordBitLen specR R1 := by
    rw [effR_mF1]
    have hb := isPurePushR_bitlen hpush1
    simp only [modePfxR, glcEffR_010_eq, hne1, ↓reduceIte]
    cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
  match d with
  | 0 =>
      have hv_mid : validL ((.L1, 2) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons r₂ _ =>
            rcases r₂ with ⟨t₂, _⟩
            cases t₂ with
            | L1 => exact (validL_L03_ne_L1 hvL).elim
            | L03 => exact (validL_ne_head hvL rfl).elim
            | L0 => simp [validL, validL_tail hvL]
      have ⟨hval, k, rd, wr, wrR, pL, hk, hms, hu, hpush, hrd, hwr, hfalse, htrue⟩ :=
        stepF1_L1_2_tail_sound has1 rest R hv_mid hvR hs
      exact ⟨hval, k, rd, wr, wrR, pL, hk, hms, hu, hpush, by omega, hwr, hfalse, htrue⟩
  | 1 =>
      have h_step1 : multiStep target_tm
          (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: (.L03, 0) :: rest, R⟩) 6 =
          some (evalListCounterCfg ⟨.mE11, (.L1, 2) :: rest, R1⟩) := by
        rw [eval_mF1Mode, eval_mE11, encL_L1_2, encL_L03_zero, henc_R1, encL_L1_2]
        exact raw_F1_1110 (encCounterHalf specL ((.L1, 2) :: rest)) _
      have hv_mid : validL ((.L1, 2) :: rest) = true := by
        cases rest with
        | nil => rfl
        | cons r₂ _ =>
            rcases r₂ with ⟨t₂, _⟩
            cases t₂ with
            | L1 => exact (validL_L03_ne_L1 hvL).elim
            | L03 => exact (validL_ne_head hvL rfl).elim
            | L0 => simp [validL, validL_tail hvL]
      have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, _, hfalse, htrue⟩ :=
        stepE1_L1_2_tail_sound true rest R1 hv_mid hvR1 hs
      refine ⟨hval, 6 + k2, rd2, wr2, (if has1 then 5 else 3) + wrR2, pL, by omega,
        ms_add h_step1 hms2, hu2, isPurePushR_trans hpush1 hpush2,
        by omega, by split_ifs <;> omega, ?_, ?_⟩
      · intro hm; have ⟨hp, hle⟩ := hfalse hm; exact ⟨hp, le_trans heffR_le hle⟩
      · intro hm
        have ⟨hdir2, hcons2⟩ := htrue hm
        refine ⟨glcDir_add (by omega) h_step1 hdir2, ?_⟩
        have h4 := heffR_gain; simp only [mE1Mode, ↓reduceIte] at hcons2; omega
  | e + 2 =>
      have h_step1 : multiStep target_tm
          (evalListCounterCfg ⟨mF1Mode has1, (.L1, 2) :: (.L03, e + 1) :: rest, R⟩) 6 =
          some (evalListCounterCfg ⟨.mE11, (.L1, 2) :: (.L03, e) :: rest, R1⟩) := by
        rw [eval_mF1Mode, eval_mE11, encL_L1_2, encL_L03_succ, henc_R1, encL_L1_2]
        exact raw_F1_1110 (encCounterHalf specL ((.L1, 2) :: (.L03, e) :: rest)) _
      have hv_mid : validL ((.L03, e) :: rest) = true := validL_decL03 (validL_decL03 hvL)
      have ⟨hval, k2, rd2, wr2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, hfalse, htrue⟩ :=
        sweepE1_1110_sound true e rest R1 hv_mid hvR1 hs
      refine ⟨hval, 6 + k2, rd2, wr2, (if has1 then 5 else 3) + 4 * (e + 2), pL, by omega,
        ms_add h_step1 hms2, hu2, isPurePushR_trans hpush1 hpush2,
        by omega, by split_ifs <;> omega, ?_, ?_⟩
      · intro hm; have ⟨hp, hle⟩ := hfalse hm; exact ⟨hp, le_trans heffR_le hle⟩
      · intro hm
        have ⟨hdir2, hcons2⟩ := htrue hm
        refine ⟨glcDir_add (by omega) h_step1 hdir2, ?_⟩
        have h4 := heffR_gain; simp only [mE1Mode, ↓reduceIte] at hcons2; omega

/-- Composable tail soundness for `stepE1_L1_one` (`L = (.L1, 1) :: rest`). -/
private theorem stepE1_L1_one_sound (has1 : Bool)
    (rest : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL ((.L1, 1) :: rest) = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepE1_L1_one has1 rest R = some s') :
    validState s' = true ∧
    ∃ (k rdL wrL wrR : ℕ) (pL : Bool),
      3 ≤ k ∧
      multiStep target_tm (evalListCounterCfg ⟨mE1Mode has1, (.L1, 1) :: rest, R⟩) k =
        some (evalListCounterCfg s') ∧
      CounterHalfUpdate specL rest s'.L rdL wrL pL ∧
      IsPurePushR R s'.R wrR ∧
      rdL + 2 ≤ k + 4 ∧ wrL + wrR ≤ k + 4 ∧
      (modeIsRight s'.mode = false → pL = false ∧
        glcEffCushionLen (modePfxR (mE1Mode has1)) R + stackRecordBitLen specR R ≤
          glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R) ∧
      (modeIsRight s'.mode = true →
        GLCFinalStepDir target_tm
          (evalListCounterCfg ⟨mE1Mode has1, (.L1, 1) :: rest, R⟩) k Dir.right ∧
        3 + glcEffCushionLen (modePfxR (mE1Mode has1)) R +
          stackRecordBitLen specL rest + stackRecordBitLen specR R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
          stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R) := by
  let R1 := if has1 then pushR11 0 R else R
  have hvR1 : validR R1 = true := by cases has1 <;> simp [R1, hvR, validR_pushR11]
  have hpush1 : IsPurePushR R R1 (if has1 then 4 else 0) := by
    cases has1 with
    | false => exact isPurePushR_refl R
    | true => exact isPurePushR_pushR11 0 R
  have hraw3 : ∀ l : ListBlank (Fin 2),
      multiStep target_tm
        (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
          ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
            else encCounterHalf specR R))) 3 =
        some (((0 : Fin 2) >> l) <{{5}}
          ((1 : Fin 2) >> (0 : Fin 2) >>
            (if has1 then encCounterHalf specR (pushR11 0 R)
            else (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R))) := by
    intro l
    cases has1 with
    | false => exact raw_E1_110 l (encCounterHalf specR R)
    | true =>
        simp only [↓reduceIte, enc_pushR11_0]
        exact raw_E1_110 l ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)
  have heffR_gain : glcEffCushionLen (modePfxR (mE1Mode has1)) R + stackRecordBitLen specR R + 3 ≤
      glcEffCushionLen (modePfxR (mF1Mode (!has1))) R1 + stackRecordBitLen specR R1 := by
    rw [effR_mE1, effR_mF1]
    cases has1 with
    | false => simp [R1]; split_ifs <;> omega
    | true =>
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, R1, pushR11_ne_nil 0 R, bitlen_pushR11]
        split_ifs <;> omega
  cases rest with
  | nil =>
      simp only [stepE1_L1_one, Option.some.injEq] at hs; subst hs
      refine ⟨by cases has1 <;> simp [validState, validL, hvR, validR_pushR11],
        3, 0, 0, if has1 then 4 else 0, false, le_rfl, ?_, by cases has1 <;> exact hu_refl specL [],
        by cases has1 <;> exact hpush1, by omega, by split_ifs <;> omega, ?_, ?_⟩
      · rw [eval_mE1Mode, encL_L1_1, encL_nil]
        have hz : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := zero_cons_default_lb.symm
        change multiStep target_tm
          (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) <{{4}} _) 3 = _
        rw [hz]
        cases has1 <;> simpa only [eval_mF10, eval_mF11, encL_nil, Bool.false_eq_true, ↓reduceIte] using
          hraw3 default
      · intro _
        refine ⟨rfl, ?_⟩
        cases has1 with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, mE1Mode, modePfxR, glcEffR_0_eq, glcEffR_1010_eq]
            split_ifs <;> omega
        | true =>
            simp only [↓reduceIte, mE1Mode, modePfxR, glcEffR_010_eq, glcEffR_10_eq,
              pushR11_ne_nil 0 R, bitlen_pushR11]
            split_ifs <;> omega
      · intro hm; cases has1 <;> simp [modeIsRight] at hm
  | cons r2 rest2 =>
      rcases r2 with ⟨t2, d2⟩
      cases t2 with
      | L1 => exact (validL_ne_head hvL rfl).elim
      | L0 =>
          have hvL_tail := validL_tail hvL
          match d2 with
          | 0 =>
              simp only [stepE1_L1_one, Option.some.injEq] at hs; subst hs
              refine ⟨by cases has1 <;> simp [validState, validL_tail hvL_tail, hvR, validR_pushR11],
                3, 1, 0, if has1 then 4 else 0, false, le_rfl, ?_,
                by cases has1 <;> exact Or.inl ⟨[(.L0, 0)], [], rest2, rfl, rfl,
                  by simp [stackRecordBitLen, recLenL_L0], rfl, rfl⟩,
                by cases has1 <;> exact hpush1, by omega, by split_ifs <;> omega, ?_, ?_⟩
              · rw [eval_mE1Mode, encL_L1_1, encL_L0_zero]
                cases has1 <;> simpa only [eval_mF10, eval_mF11, Bool.false_eq_true, ↓reduceIte] using
                  hraw3 (encCounterHalf specL rest2)
              · intro _
                refine ⟨rfl, ?_⟩
                cases has1 with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, mE1Mode, modePfxR, glcEffR_0_eq, glcEffR_1010_eq]
                    split_ifs <;> omega
                | true =>
                    simp only [↓reduceIte, mE1Mode, modePfxR, glcEffR_010_eq, glcEffR_10_eq,
                      pushR11_ne_nil 0 R, bitlen_pushR11]
                    split_ifs <;> omega
              · intro hm; cases has1 <;> simp [modeIsRight] at hm
          | 1 =>
              simp only [stepE1_L1_one, Option.some.injEq] at hs; subst hs
              have hvL' : validL ((.L0, 0) :: rest2) = true := validL_decL0 hvL_tail
              refine ⟨by cases has1 <;> simp [validState, hvL', hvR, validR_pushR11],
                3, 1, 0, if has1 then 4 else 0, false, le_rfl, ?_, ?_,
                by cases has1 <;> exact hpush1, by omega, by split_ifs <;> omega, ?_, ?_⟩
              · rw [eval_mE1Mode, encL_L1_1, encL_L0_succ]
                cases has1 <;> simpa only [eval_mF10, eval_mF11, Bool.false_eq_true, ↓reduceIte] using
                  hraw3 (encCounterHalf specL ((.L0, 0) :: rest2))
              · cases has1 <;>
                  refine Or.inr ⟨[], [], .L0, 1, 0, rest2, rfl, rfl, by decide,
                    by simp [stackRecordBitLen, specL], by simp [stackRecordBitLen], by decide⟩
              · intro _
                refine ⟨rfl, ?_⟩
                cases has1 with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, mE1Mode, modePfxR, glcEffR_0_eq, glcEffR_1010_eq]
                    split_ifs <;> omega
                | true =>
                    simp only [↓reduceIte, mE1Mode, modePfxR, glcEffR_010_eq, glcEffR_10_eq,
                      pushR11_ne_nil 0 R, bitlen_pushR11]
                    split_ifs <;> omega
              · intro hm; cases has1 <;> simp [modeIsRight] at hm
          | d2' + 2 =>
              simp only [stepE1_L1_one, Option.some.injEq] at hs; subst hs
              have hvL' : validL ((.L0, d2') :: rest2) = true := by
                cases rest2 with
                | nil => exact (validL_L0_ne_nil hvL_tail).elim
                | cons _ _ => exact hvL_tail
              have hval : validState (if has1 then popLZeroF1 false ((.L0, d2') :: rest2) (pushR11 0 R)
                  else popLZeroF1 true ((.L0, d2') :: rest2) R) = true := by
                cases has1 with
                | false => exact valid_popLZeroF1 true hvL' hvR
                | true => exact valid_popLZeroF1 false hvL' (validR_pushR11 0 hvR)
              have h_step1 : multiStep target_tm
                  (evalListCounterCfg ⟨mE1Mode has1, (.L1, 1) :: (.L0, d2' + 2) :: rest2, R⟩) 3 =
                  some (((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL ((.L0, d2') :: rest2)) <{{5}}
                    ((1 : Fin 2) >> (0 : Fin 2) >>
                      (if !has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R1
                       else encCounterHalf specR R1))) := by
                rw [eval_mE1Mode, encL_L1_1, encL_L0_succ, encL_L0_succ]
                have h := hraw3 ((0 : Fin 2) >> encCounterHalf specL ((.L0, d2') :: rest2))
                cases has1 <;> simpa only [R1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h
              have ⟨h_step2, h_dir2⟩ := raw_popLZeroF1 (!has1) ((.L0, d2') :: rest2) R1
              have h_out : evalListCounterCfg (popLZeroF1 (!has1) ((.L0, d2') :: rest2) R1) =
                  evalListCounterCfg (if has1 then popLZeroF1 false ((.L0, d2') :: rest2) (pushR11 0 R)
                    else popLZeroF1 true ((.L0, d2') :: rest2) R) := by
                cases has1 <;> rfl
              rw [h_out] at h_step2
              have huL : CounterHalfUpdate specL ((.L0, d2' + 2) :: rest2)
                  (if has1 then popLZeroF1 false ((.L0, d2') :: rest2) (pushR11 0 R)
                   else popLZeroF1 true ((.L0, d2') :: rest2) R).L
                  2 (if has1 then 1 else 4) true := by
                cases has1 with
                | false =>
                    refine Or.inr ⟨[], [(.L1, 3)], .L0, d2' + 2, d2', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen, specL]
                    · simp [stackRecordBitLen, recLenL_L1]
                    · symm; exact decide_eq_true (by omega)
                | true =>
                    refine Or.inr ⟨[], [(.L1, 0)], .L0, d2' + 2, d2', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen, specL]
                    · simp [stackRecordBitLen, recLenL_L1]
                    · symm; exact decide_eq_true (by omega)
              refine ⟨hval, 3 + (if !has1 then 6 else 5), 2, if has1 then 1 else 4,
                if has1 then 4 else 0, true, by omega, ms_add h_step1 h_step2, huL,
                by cases has1 <;> exact hpush1, by omega, by cases has1 <;> simp, ?_, ?_⟩
              · intro hm; cases has1 <;> simp [popLZeroF1, modeIsRight] at hm
              · intro _
                refine ⟨glcDir_add (by cases has1 <;> simp) h_step1 h_dir2, ?_⟩
                cases has1 with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [eff_popLZeroF1 true, effR_mE1]
                    simp only [Bool.false_eq_true, ↓reduceIte, stackRecordBitLen, recLenL_L0]
                    split_ifs <;> omega
                | true =>
                    simp only [↓reduceIte]
                    rw [eff_popLZeroF1 false, effR_mE1, bitlen_pushR11]
                    simp only [↓reduceIte, Bool.false_eq_true, stackRecordBitLen, recLenL_L0]
                    split_ifs <;> omega
      | L03 =>
          have hvL_tail := validL_tail hvL
          have h_step1 : multiStep target_tm
              (evalListCounterCfg ⟨mE1Mode has1, (.L1, 1) :: (.L03, d2) :: rest2, R⟩) 3 =
              some (evalListCounterCfg ⟨mF1Mode (!has1), (.L1, 2) :: decL03 d2 rest2, R1⟩) := by
            rw [eval_mE1Mode, eval_mF1Mode, encL_L1_1, encL_decL03]
            have h := hraw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              encCounterHalf specL (decL03 d2 rest2))
            cases has1 <;> simpa only [R1, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, encL_L1_2] using h
          have hs' : stepF1_L1_2_tail (!has1) (decL03 d2 rest2) R1 = some s' := by
            cases has1 <;> exact hs
          have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, hfalse, htrue⟩ :=
            stepF1_L1_2_decL03_rest_sound (!has1) d2 rest2 R1 hvL_tail hvR1 hs'
          refine ⟨hval, 3 + k2, 4 * (d2 + 1) + rd2, wr2, (if has1 then 4 else 0) + wrR2, pL,
            by omega, ms_add h_step1 hms2, ?_, isPurePushR_trans hpush1 hpush2,
            by omega, by split_ifs <;> omega, ?_, ?_⟩
          · have h := hu_prepend_L [(.L03, d2)] hu2
            have hl : stackRecordBitLen specL [(.L03, d2)] = 4 * (d2 + 1) := by
              simp [stackRecordBitLen, recLenL_L03]
            rwa [hl] at h
          · intro hm
            have ⟨hp, hle⟩ := hfalse hm
            exact ⟨hp, by omega⟩
          · intro hm
            have ⟨hdir2, hcons2⟩ := htrue hm
            refine ⟨glcDir_add (by omega) h_step1 hdir2, ?_⟩
            simp only [stackRecordBitLen, recLenL_L03]
            omega

-- Composable soundness for `stepE1_L1_ge1 false e rest3 nR` lifted from `(.L1, 0) :: (.L0, 0) :: (.L1, e + 2) :: rest3`!
private theorem lift_101_to_E1_ge1 {m₀ : ListCounterMode} (hm₀ : modeIsRight m₀ = false)
    (e : ℕ) (rest3 : List (TokL × ℕ)) (R nR : List (TokR × ℕ)) (wr₀ : ℕ)
    (hwr₀_le : wr₀ ≤ 6)
    (hvL : validL ((.L1, 0) :: (.L0, 0) :: (.L1, e + 2) :: rest3) = true)
    (hvnR : validR nR = true)
    (hpush₀ : IsPurePushR R nR wr₀)
    (heffR_gain : glcEffCushionLen (modePfxR m₀) R + stackRecordBitLen specR R + 3 ≤
      glcEffCushionLen (modePfxR .mE10) nR + stackRecordBitLen specR nR)
    (hstep₀ : multiStep target_tm
      (evalListCounterCfg ⟨m₀, (.L1, 0) :: (.L0, 0) :: (.L1, e + 2) :: rest3, R⟩) 3 =
      some (evalListCounterCfg ⟨.mE10, (.L1, e + 1) :: rest3, nR⟩))
    (hcL₀ : glcEffCushionLen (modePfxL m₀) ((.L1, 0) :: (.L0, 0) :: (.L1, e + 2) :: rest3) = 1)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepE1_L1_ge1 false e rest3 nR = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR
        ⟨m₀, (.L1, 0) :: (.L0, 0) :: (.L1, e + 2) :: rest3, R⟩ s' k ∧
      multiStep target_tm
        (evalListCounterCfg ⟨m₀, (.L1, 0) :: (.L0, 0) :: (.L1, e + 2) :: rest3, R⟩) k =
        some (evalListCounterCfg s') := by
  have hv_l1 : validL ((.L1, e + 2) :: rest3) = true := validL_tail (validL_tail hvL)
  have hv_mid : validL ((.L1, e + 1) :: rest3) = true := by
    cases rest3 with | nil => rfl | cons _ _ => exact hv_l1
  match e with
  | 0 =>
      have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, hfalse, htrue⟩ :=
        stepE1_L1_one_sound false rest3 nR hv_mid hvnR hs
      have huL : CounterHalfUpdate specL ((.L1, 0) :: (.L0, 0) :: (.L1, 2) :: rest3) s'.L
          (5 + rd2) wr2 pL := by
        have h := hu_prepend_L [(.L1, 0), (.L0, 0), (.L1, 2)] hu2
        have hl : stackRecordBitLen specL [(.L1, 0), (.L0, 0), (.L1, 2)] = 5 := by
          simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
        rwa [hl] at h
      have hpush_tot := isPurePushR_trans hpush₀ hpush2
      refine ⟨hval, 3 + k2, ?_, ms_add hstep₀ hms2⟩
      cases hm' : modeIsRight s'.mode with
      | false =>
          have ⟨hp, hle⟩ := hfalse hm'; subst hp
          simp only [mE1Mode, Bool.false_eq_true, ↓reduceIte] at hle
          exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
            (by omega) (by omega) (Or.inr (by dsimp only; omega))
      | true =>
          have ⟨hdir2, hcons2⟩ := htrue hm'
          refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
            (by omega) (by omega) (fun _ => Or.inr ?_) (glcDir_add (by omega) hstep₀ hdir2)
          simp only [hcL₀, stackRecordBitLen, recLenL_L1, recLenL_L0]
          exact le_trans (by omega : _ ≤ 3 + glcEffCushionLen (modePfxR .mE10) nR +
            stackRecordBitLen specL rest3 + stackRecordBitLen specR nR) hcons2
  | 1 =>
      have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, _, hfalse, htrue⟩ :=
        stepE1_L1_2_tail_sound false rest3 nR hv_mid hvnR hs
      have huL : CounterHalfUpdate specL ((.L1, 0) :: (.L0, 0) :: (.L1, 3) :: rest3) s'.L
          (6 + rd2) wr2 pL := by
        have h := hu_prepend_L [(.L1, 0), (.L0, 0), (.L1, 3)] hu2
        have hl : stackRecordBitLen specL [(.L1, 0), (.L0, 0), (.L1, 3)] = 6 := by
          simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
        rwa [hl] at h
      have hpush_tot := isPurePushR_trans hpush₀ hpush2
      refine ⟨hval, 3 + k2, ?_, ms_add hstep₀ hms2⟩
      cases hm' : modeIsRight s'.mode with
      | false =>
          have ⟨hp, hle⟩ := hfalse hm'; subst hp
          simp only [mE1Mode, Bool.false_eq_true, ↓reduceIte] at hle
          exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
            (by omega) (by omega) (Or.inr (by dsimp only; omega))
      | true =>
          have ⟨hdir2, hcons2⟩ := htrue hm'
          refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
            (by omega) (by omega) (fun _ => Or.inr ?_) (glcDir_add (by omega) hstep₀ hdir2)
          simp only [hcL₀, stackRecordBitLen, recLenL_L1, recLenL_L0]
          exact le_trans (by omega : _ ≤ 4 + glcEffCushionLen (modePfxR .mE10) nR +
            stackRecordBitLen specL rest3 + stackRecordBitLen specR nR) hcons2
  | e' + 2 =>
      simp only [stepE1_L1_ge1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
      have hv_dec : validL (decL1 e' rest3) = true := by
        apply validL_decL1_any e' (validL_tail hv_l1)
        intro d rs he; subst he; exact validL_ne_head hv_l1 rfl
      have hval : validState ⟨.mSEP0, pushL_1110 (decL1 e' rest3), nR⟩ = true := by
        simp [validState, pushL_1110, validL_pushL1, validL_pushL0_one, hv_dec, hvnR]
      have ⟨h2, hdir2⟩ : multiStep target_tm
          (evalListCounterCfg ⟨.mE10, (.L1, e' + 3) :: rest3, nR⟩) 9 =
          some (evalListCounterCfg ⟨.mSEP0, pushL_1110 (decL1 e' rest3), nR⟩) ∧
          GLCFinalStepDir target_tm
            (evalListCounterCfg ⟨.mE10, (.L1, e' + 3) :: rest3, nR⟩) 9 Dir.right := by
        have hraw := raw_E1_1111 (encCounterHalf specL (decL1 e' rest3)) (encCounterHalf specR nR)
        have henc : encCounterHalf specL ((.L1, e' + 3) :: rest3) =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              encCounterHalf specL (decL1 e' rest3) := by
          rw [encL_L1, show e' + 3 + 1 = 4 + e' by omega, list_pow_add, append_assoc_lb, ← encL_decL1]
          rfl
        simpa only [eval_mE10, eval_mSEP0, henc, pushL_1110, enc_pushL1_3, enc_pushL0_one] using hraw
      have hhuL := huL_pop_101_5_push1110 e' rest3
      rcases hhuL with ⟨rdL, wrL, pL, huL, hrdL, hwrL, hp_ge⟩
      refine ⟨hval, 12, ?_, ms_add hstep₀ h2⟩
      refine scp_flip_LR hm₀ rfl (by omega) huL (isPurePushR_to_hu hpush₀)
        (by omega) (by omega) (fun hp => Or.inr ?_) (glcDir_add (by omega) hstep₀ hdir2)
      have hpe4 : 4 ≤ e' := hp_ge hp
      have hne_d : decL1 e' rest3 ≠ [] := by
        cases e' with
        | zero => omega
        | succ _ => simp [decL1]
      dsimp only
      have heffL_out : glcEffCushionLen (modePfxL .mSEP0) (pushL_1110 (decL1 e' rest3)) = 1 := by
        simp [modePfxL, glcEffL_0_eq, pushL_1110, pushL1_ne_nil 2 _]
      have heffR_out : glcEffCushionLen (modePfxR .mSEP0) nR = glcEffCushionLen (modePfxR .mE10) nR := rfl
      rw [hcL₀, heffL_out, heffR_out]
      simp only [pushL_1110, bitlen_pushL1, bitlen_pushL0_one, hne_d, ↓reduceIte,
        bitlen_decL1, stackRecordBitLen, recLenL_L1, recLenL_L0]
      omega

/-- Exact soundness for `mE10` (`has1 = false`) and `mE11` (`has1 = true`). -/
private theorem step_mE1_sound (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepME1 has1 L R = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR
        ⟨mE1Mode has1, L, R⟩ s' k ∧
      multiStep target_tm (evalListCounterCfg ⟨mE1Mode has1, L, R⟩) k = some (evalListCounterCfg s') := by
  have hm₀ : modeIsRight (mE1Mode has1) = false := by cases has1 <;> rfl
  cases L with
  | nil =>
      simp only [stepME1, Option.some.injEq] at hs; subst hs
      have ⟨hraw, hdir⟩ := raw_popLZeroE1 has1 [] R
      refine ⟨valid_popLZeroE1 has1 rfl hvR, if has1 then 5 else 4, ?_, ?_⟩
      · have huL : CounterHalfUpdate specL [] (popLZeroE1 has1 [] R).L 0 (if has1 then 3 else 0) false := by
          cases has1 <;> simp [popLZeroE1, pushL_111, hu_refl]
          exact Or.inl ⟨[], [(.L1, 2)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, recLenL_L1], rfl⟩
        refine scp_flip_LR hm₀ (modeIsRight_popLZeroE1 has1 [] R) (by split_ifs <;> omega)
          huL (by rw [popLZeroE1_R]; exact hu_refl specR R) (by omega) (by split_ifs <;> omega) (fun h => by cases h) ?_
        rw [eval_mE1Mode, encL_nil]
        simpa only [encL_nil, zero_cons_default_lb] using hdir
      · rw [eval_mE1Mode, encL_nil]
        simpa only [encL_nil, zero_cons_default_lb] using hraw
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [stepME1, Option.some.injEq] at hs; subst hs
          have hvL' := validL_decL0 hvL
          have ⟨hraw, hdir⟩ := raw_popLZeroE1 has1 (decL0 d rest) R
          have hhu : ∃ pL, CounterHalfUpdate specL ((.L0, d) :: rest)
              (popLZeroE1 has1 (decL0 d rest) R).L 1 (if has1 then 3 else 0) pL := by
            cases has1 with
            | false => exact huL_pop_L0 d rest
            | true => exact huL_pop_L0_pushL1 2 d rest
          rcases hhu with ⟨pL, huL⟩
          refine ⟨valid_popLZeroE1 has1 hvL' hvR, if has1 then 5 else 4, ?_, ?_⟩
          · refine scp_flip_LR hm₀ (modeIsRight_popLZeroE1 has1 _ R) (by split_ifs <;> omega)
              huL (by rw [popLZeroE1_R]; exact hu_refl specR R) (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_) ?_
            · rw [eff_popLZeroE1, effR_mE1, bitlen_decL0]
              have hcL : glcEffCushionLen (modePfxL (mE1Mode has1)) ((.L0, d) :: rest) = 1 := by
                cases has1 <;> rfl
              rw [hcL]; cases has1 <;> simp <;> split_ifs <;> omega
            · simpa only [eval_mE1Mode, encL_decL0] using hdir
          · simpa only [eval_mE1Mode, encL_decL0] using hraw
      | L03 =>
          simp only [stepME1, Option.some.injEq] at hs; subst hs
          have hv_12 : validL ((.L1, 2) :: decL03 d rest) = true := validL_L1_decL03 2 d hvL
          have ⟨hraw, hdir⟩ := raw_popLZeroE1 has1 ((.L1, 2) :: decL03 d rest) R
          have hhu : ∃ pL, CounterHalfUpdate specL ((.L03, d) :: rest)
              (popLZeroE1 has1 ((.L1, 2) :: decL03 d rest) R).L 4 (if has1 then 6 else 3) pL := by
            cases has1 with
            | false => exact huL_pop_L03_pushL1 0 d rest
            | true => exact huL_pop_L03_pushL1 3 d rest
          rcases hhu with ⟨pL, huL⟩
          refine ⟨valid_popLZeroE1 has1 hv_12 hvR, if has1 then 5 else 4, ?_, ?_⟩
          · refine scp_flip_LR hm₀ (modeIsRight_popLZeroE1 has1 _ R) (by split_ifs <;> omega)
              huL (by rw [popLZeroE1_R]; exact hu_refl specR R) (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_) ?_
            · rw [eff_popLZeroE1, effR_mE1, bitlen_decL03]
              have hcL : glcEffCushionLen (modePfxL (mE1Mode has1)) ((.L03, d) :: rest) = 1 := by
                cases has1 <;> rfl
              rw [hcL]; simp only [stackRecordBitLen, recLenL_L1]
              cases has1 <;> simp <;> split_ifs <;> omega
            · simpa only [eval_mE1Mode, encL_decL03, encL_L1_2] using hdir
          · simpa only [eval_mE1Mode, encL_decL03, encL_L1_2] using hraw
      | L1 =>
          match d with
          | d' + 1 =>
              match d' with
              | 0 =>
                  have ⟨hval, k, rd, wr, wrR, pL, hk, hms, hu, hpush, hrd, hwr, hfalse, htrue⟩ :=
                    stepE1_L1_one_sound has1 rest R hvL hvR hs
                  have huL : CounterHalfUpdate specL ((.L1, 1) :: rest) s'.L (2 + rd) wr pL := by
                    have h := hu_prepend_L [(.L1, 1)] hu
                    have hl : stackRecordBitLen specL [(.L1, 1)] = 2 := by
                      simp [stackRecordBitLen, recLenL_L1]
                    rwa [hl] at h
                  refine ⟨hval, k, ?_, hms⟩
                  cases hm' : modeIsRight s'.mode with
                  | false =>
                      have ⟨hp, hle⟩ := hfalse hm'; subst hp
                      exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush)
                        (by omega) (by omega) (Or.inr hle)
                  | true =>
                      have ⟨hdir, hcons⟩ := htrue hm'
                      refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush)
                        (by omega) (by omega) (fun _ => Or.inr ?_) hdir
                      have hcL : glcEffCushionLen (modePfxL (mE1Mode has1)) ((.L1, 1) :: rest) = 1 := by
                        cases has1 <;> rfl
                      rw [hcL]; simp only [stackRecordBitLen, recLenL_L1]; omega
              | 1 =>
                  have ⟨hval, k, rd, wr, wrR, pL, hk, hms, hu, hpush, hrd, hwr, _, hfalse, htrue⟩ :=
                    stepE1_L1_2_tail_sound has1 rest R hvL hvR hs
                  have huL : CounterHalfUpdate specL ((.L1, 2) :: rest) s'.L (3 + rd) wr pL := by
                    have h := hu_prepend_L [(.L1, 2)] hu
                    have hl : stackRecordBitLen specL [(.L1, 2)] = 3 := by
                      simp [stackRecordBitLen, recLenL_L1]
                    rwa [hl] at h
                  refine ⟨hval, k, ?_, hms⟩
                  cases hm' : modeIsRight s'.mode with
                  | false =>
                      have ⟨hp, hle⟩ := hfalse hm'; subst hp
                      exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush)
                        (by omega) (by omega) (Or.inr hle)
                  | true =>
                      have ⟨hdir, hcons⟩ := htrue hm'
                      refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush)
                        (by omega) (by omega) (fun _ => Or.inr ?_) hdir
                      have hcL : glcEffCushionLen (modePfxL (mE1Mode has1)) ((.L1, 2) :: rest) = 1 := by
                        cases has1 <;> rfl
                      rw [hcL]; simp only [stackRecordBitLen, recLenL_L1]; omega
              | e + 2 =>
                  simp only [stepME1, stepE1_L1_ge1, Option.some.injEq] at hs; subst hs
                  have hv_dec : validL (decL1 e rest) = true := by
                    apply validL_decL1_any e (validL_tail hvL)
                    intro dr rs he; subst he; exact validL_ne_head hvL rfl
                  have hval : validState ⟨if has1 then .mSEP1 else .mSEP0, pushL_1110 (decL1 e rest), R⟩ = true := by
                    cases has1 <;> simp [validState, pushL_1110, validL_pushL1, validL_pushL0_one, hv_dec, hvR]
                  have henc : encCounterHalf specL ((.L1, e + 3) :: rest) =
                      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                        encCounterHalf specL (decL1 e rest) := by
                    rw [encL_L1, show e + 3 + 1 = 4 + e by omega, list_pow_add, append_assoc_lb, ← encL_decL1]
                    rfl
                  have ⟨hraw, hdir⟩ := raw_E1_1111 (encCounterHalf specL (decL1 e rest))
                    (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R else encCounterHalf specR R)
                  rcases huL_pop_L1_4_push1110 e rest with ⟨rdL, wrL, pL, huL, hrdL, hwrL, hp_ge⟩
                  refine ⟨hval, 9, ?_, ?_⟩
                  · have hm' : modeIsRight (if has1 then ListCounterMode.mSEP1 else .mSEP0) = true := by
                      cases has1 <;> rfl
                    refine scp_flip_LR hm₀ hm' (by omega) huL (hu_refl specR R)
                      (by omega) (by omega) (fun hp => Or.inr ?_) ?_
                    · have hpe4 : 4 ≤ e := hp_ge hp
                      have hne_d : decL1 e rest ≠ [] := by
                        cases e with
                        | zero => omega
                        | succ _ => simp [decL1]
                      dsimp only
                      have hne_p : pushL_1110 (decL1 e rest) ≠ [] := pushL1_ne_nil 2 _
                      have heffL_in : glcEffCushionLen (modePfxL (mE1Mode has1)) ((.L1, e + 3) :: rest) = 1 := by
                        cases has1 <;> rfl
                      have heffL_out : glcEffCushionLen (modePfxL (if has1 then .mSEP1 else .mSEP0))
                          (pushL_1110 (decL1 e rest)) = 1 := by
                        cases has1 <;> simp [modePfxL, glcEffL_0_eq, hne_p]
                      have heffR_eq : glcEffCushionLen (modePfxR (mE1Mode has1)) R =
                          glcEffCushionLen (modePfxR (if has1 then .mSEP1 else .mSEP0)) R := by
                        cases has1 <;> rfl
                      rw [heffL_in, heffL_out, ← heffR_eq]
                      simp only [pushL_1110, bitlen_pushL1, bitlen_pushL0_one, hne_d, ↓reduceIte,
                        bitlen_decL1, stackRecordBitLen, recLenL_L1]
                      omega
                    · rw [eval_mE1Mode, henc]; exact hdir
                  · rw [eval_mE1Mode, henc]
                    cases has1 <;>
                      simpa only [Bool.false_eq_true, ↓reduceIte, eval_mSEP0, eval_mSEP1,
                        pushL_1110, enc_pushL1_3, enc_pushL0_one] using hraw
          | 0 =>
              let nR := if has1 then (.R0, 0) :: pushR11 0 R else (.R0, 0) :: (.R1, 0) :: R
              have hvnR : validR nR = true := by
                cases has1 with
                | false => exact validR_R0_R1 hvR
                | true =>
                    have h1 := validR_pushR11 0 hvR
                    cases hp : pushR11 0 R with
                    | nil => exact (pushR11_ne_nil 0 R hp).elim
                    | cons r0 rs0 =>
                        rcases r0 with ⟨t0, _⟩
                        cases t0 with
                        | R11 => rw [show nR = (.R0, 0) :: pushR11 0 R from rfl, hp]; rw [hp] at h1; simp [validR, validRInner]; exact h1
                        | R0 => rw [show nR = (.R0, 0) :: pushR11 0 R from rfl, hp]; simp [pushR11] at hp; split at hp <;> cases hp
                        | R1 => rw [show nR = (.R0, 0) :: pushR11 0 R from rfl, hp]; simp [pushR11] at hp; split at hp <;> cases hp
                        | R2 => rw [show nR = (.R0, 0) :: pushR11 0 R from rfl, hp]; simp [pushR11] at hp; split at hp <;> cases hp
              have hpush_nR : IsPurePushR R nR (if has1 then 5 else 3) := by
                cases has1 with
                | false =>
                    have h1 := isPurePushR_cons (.R1, 0) R
                    have h2 := isPurePushR_cons (.R0, 0) ((.R1, 0) :: R)
                    simpa only [nR, Bool.false_eq_true, ↓reduceIte, recLenR_R1, recLenR_R0] using
                      isPurePushR_trans h1 h2
                | true =>
                    have h1 := isPurePushR_pushR11 0 R
                    have h2 := isPurePushR_cons (.R0, 0) (pushR11 0 R)
                    simpa only [nR, ↓reduceIte, recLenR_R0] using isPurePushR_trans h1 h2
              have hne_nR : nR ≠ [] := by cases has1 <;> simp [nR]
              have heffR_nR : glcEffCushionLen (modePfxR (mE1Mode has1)) R + stackRecordBitLen specR R + 3 ≤
                  glcEffCushionLen (modePfxR .mE10) nR + stackRecordBitLen specR nR := by
                rw [effR_mE1]
                have hb := isPurePushR_bitlen hpush_nR
                simp only [modePfxR, glcEffR_0_eq, hne_nR, ↓reduceIte]
                cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
              have henc_nR : encCounterHalf specR nR =
                  (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                    (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
                     else encCounterHalf specR R) := by
                cases has1 with
                | false => simp [nR, encR_R0_zero, encR_R1]
                | true =>
                    simp only [nR, ↓reduceIte, encR_R0_zero, enc_pushR11_0]
              cases rest with
              | nil => simp [stepME1] at hs
              | cons r2 rest2 =>
                  rcases r2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => exact (validL_ne_head hvL rfl).elim
                  | L0 =>
                      cases d2 with
                      | succ _ => simp [stepME1] at hs
                      | zero =>
                          cases rest2 with
                          | nil => exact (validL_L0_ne_nil (validL_tail hvL)).elim
                          | cons r3 rest3 =>
                              rcases r3 with ⟨t3, d3⟩
                              cases t3 with
                              | L0 => exact (validL_ne_head (validL_tail hvL) rfl).elim
                              | L03 => simp [stepME1] at hs
                              | L1 =>
                                  have hraw101 : ∀ l : ListBlank (Fin 2),
                                      multiStep target_tm
                                        (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{4}}
                                          ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
                                            else encCounterHalf specR R))) 3 =
                                        some (((1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> encCounterHalf specR nR)) := by
                                    intro l
                                    rw [henc_nR]
                                    exact raw_E1_101 l _
                                  match d3 with
                                  | 0 =>
                                      simp only [stepME1, Option.some.injEq] at hs; subst hs
                                      refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨validL_tail (validL_tail (validL_tail hvL)), hvnR⟩,
                                        3, ?_, ?_⟩
                                      · refine scp_same_L hm₀ rfl (by omega)
                                          (hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 0)] [] rest3)
                                          (isPurePushR_to_hu hpush_nR)
                                          (by simp [stackRecordBitLen, recLenL_L1, recLenL_L0])
                                          (by simp [stackRecordBitLen]; split_ifs <;> omega)
                                          (Or.inr (le_trans (Nat.le_add_right _ 3) heffR_nR))
                                      · rw [eval_mE1Mode, eval_mE10, encL_L1_zero, encL_L0_zero, encL_L1_zero]
                                        exact hraw101 (encCounterHalf specL rest3)
                                  | 1 =>
                                      simp only [stepME1, Option.some.injEq] at hs; subst hs
                                      have hvL' : validL ((.L1, 0) :: rest3) = true := validL_decL1 (validL_tail (validL_tail hvL))
                                      refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨hvL', hvnR⟩, 3, ?_, ?_⟩
                                      · refine scp_same_L hm₀ rfl (by omega)
                                          (hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 1)] [(.L1, 0)] rest3)
                                          (isPurePushR_to_hu hpush_nR)
                                          (by simp [stackRecordBitLen, recLenL_L1, recLenL_L0])
                                          (by simp [stackRecordBitLen, recLenL_L1]; split_ifs <;> omega)
                                          (Or.inr (le_trans (Nat.le_add_right _ 3) heffR_nR))
                                      · rw [eval_mE1Mode, eval_mE10, encL_L1_zero, encL_L0_zero, encL_L1_succ]
                                        exact hraw101 (encCounterHalf specL ((.L1, 0) :: rest3))
                                  | e + 2 =>
                                      have hst : multiStep target_tm
                                          (evalListCounterCfg ⟨mE1Mode has1,
                                            (.L1, 0) :: (.L0, 0) :: (.L1, e + 2) :: rest3, R⟩) 3 =
                                          some (evalListCounterCfg ⟨.mE10, (.L1, e + 1) :: rest3, nR⟩) := by
                                        rw [eval_mE1Mode, eval_mE10, encL_L1_zero, encL_L0_zero, encL_L1_succ]
                                        exact hraw101 (encCounterHalf specL ((.L1, e + 1) :: rest3))
                                      exact lift_101_to_E1_ge1 hm₀ e rest3 R nR (if has1 then 5 else 3)
                                        (by split_ifs <;> omega) hvL hvnR hpush_nR heffR_nR hst
                                        (by cases has1 <;> rfl) hs
                  | L03 =>
                      have hstep6 : ∀ l : ListBlank (Fin 2),
                          multiStep target_tm
                            (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
                              ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
                                else encCounterHalf specR R))) 6 =
                            some (((0 : Fin 2) >> l) <{{5}}
                              ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                                encCounterHalf specR nR)) := by
                        intro l
                        have h1 : multiStep target_tm
                            (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
                              ((0 : Fin 2) >> (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
                                else encCounterHalf specR R))) 3 =
                            some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
                              ((0 : Fin 2) >> encCounterHalf specR nR)) := by
                          rw [henc_nR]
                          exact raw_E1_101 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) _
                        exact ms_add h1 (raw_E1_110 l (encCounterHalf specR nR))
                      have heffR_mF11 : glcEffCushionLen (modePfxR (mE1Mode has1)) R +
                          stackRecordBitLen specR R + 6 ≤
                          glcEffCushionLen (modePfxR .mF11) nR + stackRecordBitLen specR nR := by
                        rw [effR_mE1]
                        have hb := isPurePushR_bitlen hpush_nR
                        simp only [modePfxR, glcEffR_1010_eq, hne_nR, ↓reduceIte]
                        cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
                      match d2 with
                      | 0 =>
                          have hvL2 := validL_tail hvL
                          cases rest2 with
                          | nil =>
                              simp only [stepME1, Option.some.injEq] at hs; subst hs
                              refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨rfl, hvnR⟩, 6, ?_, ?_⟩
                              · refine scp_same_L hm₀ rfl (by omega)
                                  (hu_caseA specL [(.L1, 0), (.L03, 0)] [] [])
                                  (isPurePushR_to_hu hpush_nR)
                                  (by simp [stackRecordBitLen, recLenL_L1, recLenL_L03])
                                  (by simp [stackRecordBitLen]; split_ifs <;> omega)
                                  (Or.inr (le_trans (Nat.le_add_right _ 6) heffR_mF11))
                              · rw [eval_mE1Mode, eval_mF11, encL_L1_zero, encL_L03_zero, encL_nil]
                                simpa only [zero_cons_default_lb] using hstep6 default
                          | cons r3 rest3 =>
                              rcases r3 with ⟨t3, r0⟩
                              cases t3 with
                              | L1 => exact (validL_L03_ne_L1 hvL2).elim
                              | L03 => exact (validL_ne_head hvL2 rfl).elim
                              | L0 =>
                                  have hvL3 := validL_tail hvL2
                                  match r0 with
                                  | 0 =>
                                      simp only [stepME1, Option.some.injEq] at hs; subst hs
                                      refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨validL_tail hvL3, hvnR⟩, 6, ?_, ?_⟩
                                      · refine scp_same_L hm₀ rfl (by omega)
                                          (hu_caseA specL [(.L1, 0), (.L03, 0), (.L0, 0)] [] rest3)
                                          (isPurePushR_to_hu hpush_nR)
                                          (by simp [stackRecordBitLen, recLenL_L1, recLenL_L03, recLenL_L0])
                                          (by simp [stackRecordBitLen]; split_ifs <;> omega)
                                          (Or.inr (le_trans (Nat.le_add_right _ 6) heffR_mF11))
                                      · rw [eval_mE1Mode, eval_mF11, encL_L1_zero, encL_L03_zero, encL_L0_zero]
                                        exact hstep6 (encCounterHalf specL rest3)
                                  | 1 =>
                                      simp only [stepME1, Option.some.injEq] at hs; subst hs
                                      have hvL' : validL ((.L0, 0) :: rest3) = true := validL_decL0 hvL3
                                      refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨hvL', hvnR⟩, 6, ?_, ?_⟩
                                      · refine scp_same_L hm₀ rfl (by omega)
                                          (hu_caseA specL [(.L1, 0), (.L03, 0), (.L0, 1)] [(.L0, 0)] rest3)
                                          (isPurePushR_to_hu hpush_nR)
                                          (by simp [stackRecordBitLen, recLenL_L1, recLenL_L03, recLenL_L0])
                                          (by simp [stackRecordBitLen, recLenL_L0]; split_ifs <;> omega)
                                          (Or.inr (le_trans (Nat.le_add_right _ 6) heffR_mF11))
                                      · rw [eval_mE1Mode, eval_mF11, encL_L1_zero, encL_L03_zero, encL_L0_succ]
                                        exact hstep6 (encCounterHalf specL ((.L0, 0) :: rest3))
                                  | r0' + 2 =>
                                      simp only [stepME1, Option.some.injEq] at hs; subst hs
                                      have hvL' : validL ((.L0, r0') :: rest3) = true := by
                                        cases rest3 with
                                        | nil => exact (validL_L0_ne_nil hvL3).elim
                                        | cons _ _ => exact hvL3
                                      have hval := valid_popLZeroF1 true hvL' hvnR
                                      have h1 : multiStep target_tm
                                          (evalListCounterCfg ⟨mE1Mode has1,
                                            (.L1, 0) :: (.L03, 0) :: (.L0, r0' + 2) :: rest3, R⟩) 6 =
                                          some (((0 : Fin 2) >> (0 : Fin 2) >>
                                            encCounterHalf specL ((.L0, r0') :: rest3)) <{{5}}
                                            ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                                              encCounterHalf specR nR)) := by
                                        rw [eval_mE1Mode, encL_L1_zero, encL_L03_zero, encL_L0_succ, encL_L0_succ]
                                        exact hstep6 ((0 : Fin 2) >> encCounterHalf specL ((.L0, r0') :: rest3))
                                      have ⟨h2, hdir2⟩ := raw_popLZeroF1 true ((.L0, r0') :: rest3) nR
                                      have huL : CounterHalfUpdate specL
                                          ((.L1, 0) :: (.L03, 0) :: (.L0, r0' + 2) :: rest3)
                                          (pushL_1111 ((.L0, r0') :: rest3)) 7 4 true := by
                                        refine Or.inr ⟨[(.L1, 0), (.L03, 0)], [(.L1, 3)],
                                          .L0, r0' + 2, r0', rest3, rfl, rfl, by decide, ?_, ?_, ?_⟩
                                        · have hl : stackRecordBitLen specL [(.L1, 0), (.L03, 0)] = 5 := by
                                            simp [stackRecordBitLen, recLenL_L1, recLenL_L03]
                                          rw [hl]; simp [specL]
                                        · simp [stackRecordBitLen, recLenL_L1]
                                        · symm; exact decide_eq_true (by omega)
                                      refine ⟨hval, 12, ?_, ms_add h1 h2⟩
                                      refine scp_flip_LR hm₀ rfl (by omega) huL (isPurePushR_to_hu hpush_nR)
                                        (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_)
                                        (glcDir_add (by decide) h1 hdir2)
                                      have he := eff_popLZeroF1 true ((.L0, r0') :: rest3) nR
                                      simp only [↓reduceIte, hne_nR] at he
                                      rw [he]
                                      have hcL : glcEffCushionLen (modePfxL (mE1Mode has1))
                                          ((.L1, 0) :: (.L03, 0) :: (.L0, r0' + 2) :: rest3) = 1 := by
                                        cases has1 <;> rfl
                                      rw [hcL, effR_mE1]
                                      have hb := isPurePushR_bitlen hpush_nR
                                      simp only [stackRecordBitLen, recLenL_L1, recLenL_L03, recLenL_L0]
                                      cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
                      | e + 1 =>
                          have h1 : multiStep target_tm
                              (evalListCounterCfg ⟨mE1Mode has1,
                                (.L1, 0) :: (.L03, e + 1) :: rest2, R⟩) 6 =
                              some (evalListCounterCfg ⟨.mF11, (.L1, 2) :: decL03 e rest2, nR⟩) := by
                            rw [eval_mE1Mode, eval_mF11, encL_L1_zero, encL_L03_succ, encL_decL03, encL_L1_2]
                            exact hstep6 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                              encCounterHalf specL (decL03 e rest2))
                          have hv_e : validL ((.L03, e) :: rest2) = true := validL_decL03 (validL_tail hvL)
                          have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, hfalse, htrue⟩ :=
                            stepF1_L1_2_decL03_rest_sound true e rest2 nR hv_e hvnR hs
                          have huL : CounterHalfUpdate specL
                              ((.L1, 0) :: (.L03, e + 1) :: rest2) s'.L (1 + 4 * (e + 2) + rd2) wr2 pL := by
                            have h := hu_prepend_L [(.L1, 0), (.L03, e + 1)] hu2
                            have hl : stackRecordBitLen specL [(.L1, 0), (.L03, e + 1)] = 1 + 4 * (e + 2) := by
                              simp [stackRecordBitLen, recLenL_L1, recLenL_L03]
                            rwa [hl] at h
                          have hpush_tot := isPurePushR_trans hpush_nR hpush2
                          refine ⟨hval, 6 + k2, ?_, ms_add h1 hms2⟩
                          cases hm' : modeIsRight s'.mode with
                          | false =>
                              have ⟨hp, hle⟩ := hfalse hm'; subst hp
                              simp only [mF1Mode, ↓reduceIte] at hle
                              exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
                                (by omega) (by split_ifs <;> omega)
                                (Or.inr (by dsimp only; omega))
                          | true =>
                              have ⟨hdir2, hcons2⟩ := htrue hm'
                              refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
                                (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_)
                                (glcDir_add (by omega) h1 hdir2)
                              have hcL : glcEffCushionLen (modePfxL (mE1Mode has1))
                                  ((.L1, 0) :: (.L03, e + 1) :: rest2) = 1 := by cases has1 <;> rfl
                              rw [hcL]; simp only [stackRecordBitLen, recLenL_L1, recLenL_L03]
                              exact le_trans (by omega : _ ≤ 4 + 4 * e +
                                glcEffCushionLen (modePfxR .mF11) nR +
                                stackRecordBitLen specL rest2 + stackRecordBitLen specR nR) hcons2

/-- Exact soundness for `mF10` (`has1 = false`) and `mF11` (`has1 = true`). -/
private theorem step_mF1_sound (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GLCState ListCounterMode TokL TokR}
    (hs : stepMF1 has1 L R = some s') :
    validState s' = true ∧ ∃ k,
      StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR
        ⟨mF1Mode has1, L, R⟩ s' k ∧
      multiStep target_tm (evalListCounterCfg ⟨mF1Mode has1, L, R⟩) k = some (evalListCounterCfg s') := by
  have hm₀ : modeIsRight (mF1Mode has1) = false := by cases has1 <;> rfl
  let R_ext := if has1 then (.R1, 0) :: R else R
  let R1 := pushR2_one R_ext
  have hvR1 : validR R1 = true := validR_pushR2_one_inner (validRInner_ext has1 hvR)
  have hpush1 : IsPurePushR R R1 (if has1 then 5 else 3) := by
    cases has1 with
    | false => exact isPurePushR_pushR2_one R
    | true =>
        have h1 := isPurePushR_cons (.R1, 0) R
        have h2 := isPurePushR_pushR2_one ((.R1, 0) :: R)
        have h3 := isPurePushR_trans h1 h2
        rw [recLenR_R1] at h3
        exact h3
  have hne1 : R1 ≠ [] := pushR2_one_ne_nil R_ext
  have henc_R1 : encCounterHalf specR R1 =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
         else encCounterHalf specR R) := by
    simp only [R1, enc_pushR2_one, R_ext]; cases has1 <;> simp [encR_R1]
  cases L with
  | nil =>
      simp only [stepMF1, Option.some.injEq] at hs; subst hs
      have ⟨hraw, hdir⟩ := raw_popLZeroF1 has1 [] R
      refine ⟨valid_popLZeroF1 has1 rfl hvR, if has1 then 6 else 5, ?_, ?_⟩
      · have huL : CounterHalfUpdate specL [] (popLZeroF1 has1 [] R).L 0 (if has1 then 4 else 1) false := by
          cases has1 with
          | false => exact Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, recLenL_L1], rfl⟩
          | true => exact Or.inl ⟨[], [(.L1, 3)], [], rfl, rfl, rfl, by simp [stackRecordBitLen, recLenL_L1], rfl⟩
        refine scp_flip_LR hm₀ (modeIsRight_popLZeroF1 has1 [] R) (by split_ifs <;> omega)
          huL (by rw [popLZeroF1_R]; exact hu_refl specR R) (by omega) (by split_ifs <;> omega) (fun h => by cases h) ?_
        rw [eval_mF1Mode, encL_nil]
        simpa only [encL_nil, zero_cons_default_lb] using hdir
      · rw [eval_mF1Mode, encL_nil]
        simpa only [encL_nil, zero_cons_default_lb] using hraw
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [stepMF1, Option.some.injEq] at hs; subst hs
          have hvL' := validL_decL0 hvL
          have ⟨hraw, hdir⟩ := raw_popLZeroF1 has1 (decL0 d rest) R
          have hhu : ∃ pL, CounterHalfUpdate specL ((.L0, d) :: rest)
              (popLZeroF1 has1 (decL0 d rest) R).L 1 (if has1 then 4 else 1) pL := by
            cases has1 with
            | false => exact huL_pop_L0_pushL1 0 d rest
            | true => exact huL_pop_L0_pushL1 3 d rest
          rcases hhu with ⟨pL, huL⟩
          refine ⟨valid_popLZeroF1 has1 hvL' hvR, if has1 then 6 else 5, ?_, ?_⟩
          · refine scp_flip_LR hm₀ (modeIsRight_popLZeroF1 has1 _ R) (by split_ifs <;> omega)
              huL (by rw [popLZeroF1_R]; exact hu_refl specR R) (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_) ?_
            · rw [eff_popLZeroF1, effR_mF1, bitlen_decL0]
              have hcL : glcEffCushionLen (modePfxL (mF1Mode has1)) ((.L0, d) :: rest) = 1 := by
                cases has1 <;> rfl
              rw [hcL]; cases has1 <;> simp <;> split_ifs <;> omega
            · simpa only [eval_mF1Mode, encL_decL0] using hdir
          · simpa only [eval_mF1Mode, encL_decL0] using hraw
      | L03 =>
          simp only [stepMF1, Option.some.injEq] at hs; subst hs
          have hv_12 : validL ((.L1, 2) :: decL03 d rest) = true := validL_L1_decL03 2 d hvL
          have ⟨hraw, hdir⟩ := raw_popLZeroF1 has1 ((.L1, 2) :: decL03 d rest) R
          have hhu : ∃ pL, CounterHalfUpdate specL ((.L03, d) :: rest)
              (popLZeroF1 has1 ((.L1, 2) :: decL03 d rest) R).L 4 (if has1 then 7 else 4) pL := by
            cases has1 with
            | false => exact huL_pop_L03_pushL1 1 d rest
            | true => exact huL_pop_L03_pushL1 4 d rest
          rcases hhu with ⟨pL, huL⟩
          refine ⟨valid_popLZeroF1 has1 hv_12 hvR, if has1 then 6 else 5, ?_, ?_⟩
          · refine scp_flip_LR hm₀ (modeIsRight_popLZeroF1 has1 _ R) (by split_ifs <;> omega)
              huL (by rw [popLZeroF1_R]; exact hu_refl specR R) (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_) ?_
            · rw [eff_popLZeroF1, effR_mF1, bitlen_decL03]
              have hcL : glcEffCushionLen (modePfxL (mF1Mode has1)) ((.L03, d) :: rest) = 1 := by
                cases has1 <;> rfl
              rw [hcL]; simp only [stackRecordBitLen, recLenL_L1]
              cases has1 <;> simp <;> split_ifs <;> omega
            · simpa only [eval_mF1Mode, encL_decL03, encL_L1_2] using hdir
          · simpa only [eval_mF1Mode, encL_decL03, encL_L1_2] using hraw
      | L1 =>
          match d with
          | 0 =>
              let nR := (.R0, 0) :: R1
              have hvnR : validR nR = true := by
                rcases pushR2_one_head R_ext with ⟨d0, rs0, hp⟩
                have hR1 : R1 = (.R2, d0) :: rs0 := hp
                change validR ((.R0, 0) :: R1) = true
                rw [hR1]; rw [hR1] at hvR1
                exact hvR1
              have hpush_nR : IsPurePushR R nR (if has1 then 6 else 4) := by
                have h2 := isPurePushR_cons (.R0, 0) R1
                have h3 := isPurePushR_trans hpush1 h2
                cases has1 <;> simpa only [nR, recLenR_R0, Bool.false_eq_true, ↓reduceIte] using h3
              have heffR_nR : glcEffCushionLen (modePfxR (mF1Mode has1)) R +
                  stackRecordBitLen specR R + 3 ≤
                  glcEffCushionLen (modePfxR .mE10) nR + stackRecordBitLen specR nR := by
                rw [effR_mF1, isPurePushR_bitlen hpush_nR]
                have hne_nR : nR ≠ [] := List.cons_ne_nil _ _
                simp only [modePfxR, glcEffR_0_eq, hne_nR, ↓reduceIte]
                cases has1 <;> simp <;> split_ifs <;> omega
              have hraw101 : ∀ l : ListBlank (Fin 2),
                  multiStep target_tm
                    (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{5}}
                      ((1 : Fin 2) >> (0 : Fin 2) >>
                        (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
                         else encCounterHalf specR R))) 3 =
                    some (((1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> encCounterHalf specR nR)) := by
                intro l
                simp only [nR, encR_R0_zero, henc_R1]
                exact raw_F1_101 l _
              cases rest with
              | nil => simp [stepMF1] at hs
              | cons r2 rest2 =>
                  rcases r2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => exact (validL_ne_head hvL rfl).elim
                  | L0 =>
                      cases d2 with
                      | succ _ => simp [stepMF1] at hs
                      | zero =>
                          cases rest2 with
                          | nil => exact (validL_L0_ne_nil (validL_tail hvL)).elim
                          | cons r3 rest3 =>
                              rcases r3 with ⟨t3, d3⟩
                              cases t3 with
                              | L0 => exact (validL_ne_head (validL_tail hvL) rfl).elim
                              | L03 => simp [stepMF1] at hs
                              | L1 =>
                                  match d3 with
                                  | 0 =>
                                      simp only [stepMF1, Option.some.injEq] at hs; subst hs
                                      refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨validL_tail (validL_tail (validL_tail hvL)), hvnR⟩,
                                        3, ?_, ?_⟩
                                      · refine scp_same_L hm₀ rfl (by omega)
                                          (hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 0)] [] rest3)
                                          (isPurePushR_to_hu hpush_nR)
                                          (by simp [stackRecordBitLen, recLenL_L1, recLenL_L0])
                                          (by simp [stackRecordBitLen]; split_ifs <;> omega)
                                          (Or.inr (le_trans (Nat.le_add_right _ 3) heffR_nR))
                                      · rw [eval_mF1Mode, eval_mE10, encL_L1_zero, encL_L0_zero, encL_L1_zero]
                                        exact hraw101 (encCounterHalf specL rest3)
                                  | 1 =>
                                      simp only [stepMF1, Option.some.injEq] at hs; subst hs
                                      have hvL' : validL ((.L1, 0) :: rest3) = true := validL_decL1 (validL_tail (validL_tail hvL))
                                      refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨hvL', hvnR⟩, 3, ?_, ?_⟩
                                      · refine scp_same_L hm₀ rfl (by omega)
                                          (hu_caseA specL [(.L1, 0), (.L0, 0), (.L1, 1)] [(.L1, 0)] rest3)
                                          (isPurePushR_to_hu hpush_nR)
                                          (by simp [stackRecordBitLen, recLenL_L1, recLenL_L0])
                                          (by simp [stackRecordBitLen, recLenL_L1]; split_ifs <;> omega)
                                          (Or.inr (le_trans (Nat.le_add_right _ 3) heffR_nR))
                                      · rw [eval_mF1Mode, eval_mE10, encL_L1_zero, encL_L0_zero, encL_L1_succ]
                                        exact hraw101 (encCounterHalf specL ((.L1, 0) :: rest3))
                                  | e + 2 =>
                                      have hst : multiStep target_tm
                                          (evalListCounterCfg ⟨mF1Mode has1,
                                            (.L1, 0) :: (.L0, 0) :: (.L1, e + 2) :: rest3, R⟩) 3 =
                                          some (evalListCounterCfg ⟨.mE10, (.L1, e + 1) :: rest3, nR⟩) := by
                                        rw [eval_mF1Mode, eval_mE10, encL_L1_zero, encL_L0_zero, encL_L1_succ]
                                        exact hraw101 (encCounterHalf specL ((.L1, e + 1) :: rest3))
                                      exact lift_101_to_E1_ge1 hm₀ e rest3 R nR (if has1 then 6 else 4)
                                        (by split_ifs <;> omega) hvL hvnR hpush_nR heffR_nR hst
                                        (by cases has1 <;> simp [mF1Mode, modePfxL, glcEffL_0_cons]) hs
                  | L03 =>
                      -- 3 steps -> `mE10`, `(.L1, 1) :: decL03 d2 rest2`, `nR`!
                      have hstep_1 : multiStep target_tm
                          (evalListCounterCfg ⟨mF1Mode has1, (.L1, 0) :: (.L03, d2) :: rest2, R⟩) 3 =
                          some (evalListCounterCfg ⟨.mE10, (.L1, 1) :: decL03 d2 rest2, nR⟩) := by
                        rw [eval_mF1Mode, eval_mE10, encL_L1_zero, encL_decL03, encL_L1_1]
                        exact hraw101 ((1 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (decL03 d2 rest2))
                      have hvL2 := validL_tail hvL
                      match d2 with
                      | 0 =>
                          have hv_mid : validL ((.L1, 1) :: rest2) = true := by
                            cases rest2 with
                            | nil => rfl
                            | cons r3 _ =>
                                rcases r3 with ⟨t3, _⟩
                                cases t3 with
                                | L1 => exact (validL_L03_ne_L1 hvL2).elim
                                | L03 => exact (validL_ne_head hvL2 rfl).elim
                                | L0 => simp [validL, validL_tail hvL2]
                          have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, hfalse, htrue⟩ :=
                            stepE1_L1_one_sound false rest2 nR hv_mid hvnR hs
                          have huL : CounterHalfUpdate specL ((.L1, 0) :: (.L03, 0) :: rest2) s'.L
                              (5 + rd2) wr2 pL := by
                            have h := hu_prepend_L [(.L1, 0), (.L03, 0)] hu2
                            have hl : stackRecordBitLen specL [(.L1, 0), (.L03, 0)] = 5 := by
                              simp [stackRecordBitLen, recLenL_L1, recLenL_L03]
                            rwa [hl] at h
                          have hpush_tot := isPurePushR_trans hpush_nR hpush2
                          refine ⟨hval, 3 + k2, ?_, ms_add hstep_1 hms2⟩
                          cases hm' : modeIsRight s'.mode with
                          | false =>
                              have ⟨hp, hle⟩ := hfalse hm'; subst hp
                              simp only [mE1Mode, Bool.false_eq_true, ↓reduceIte] at hle
                              exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
                                (by omega) (by split_ifs <;> omega) (Or.inr (by dsimp only; omega))
                          | true =>
                              have ⟨hdir2, hcons2⟩ := htrue hm'
                              refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
                                (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_)
                                (glcDir_add (by omega) hstep_1 hdir2)
                              have hcL : glcEffCushionLen (modePfxL (mF1Mode has1))
                                  ((.L1, 0) :: (.L03, 0) :: rest2) = 1 := by
                                cases has1 <;> rfl
                              rw [hcL]; simp only [stackRecordBitLen, recLenL_L1, recLenL_L03]
                              exact le_trans (by omega : _ ≤ 3 + glcEffCushionLen (modePfxR .mE10) nR +
                                stackRecordBitLen specL rest2 + stackRecordBitLen specR nR) hcons2
                      | e + 1 =>
                          -- `stepE1_L1_one false ((.L03, e) :: rest2) nR` = `stepF1_L1_2_tail true (decL03 e rest2) nR`!
                          have hstep_2 : multiStep target_tm
                              (evalListCounterCfg ⟨.mE10, (.L1, 1) :: (.L03, e) :: rest2, nR⟩) 3 =
                              some (evalListCounterCfg ⟨.mF11, (.L1, 2) :: decL03 e rest2, nR⟩) := by
                            rw [eval_mE10, eval_mF11, encL_L1_1, encL_decL03, encL_L1_2]
                            exact raw_E1_110 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                              encCounterHalf specL (decL03 e rest2)) (encCounterHalf specR nR)
                          have hstep6 := ms_add hstep_1 hstep_2
                          have hv_e := validL_decL03 hvL2
                          have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, hfalse, htrue⟩ :=
                            stepF1_L1_2_decL03_rest_sound true e rest2 nR hv_e hvnR hs
                          have huL : CounterHalfUpdate specL ((.L1, 0) :: (.L03, e + 1) :: rest2) s'.L
                              (1 + 4 * (e + 2) + rd2) wr2 pL := by
                            have h := hu_prepend_L [(.L1, 0), (.L03, e + 1)] hu2
                            have hl : stackRecordBitLen specL [(.L1, 0), (.L03, e + 1)] = 1 + 4 * (e + 2) := by
                              simp [stackRecordBitLen, recLenL_L1, recLenL_L03]
                            rwa [hl] at h
                          have hpush_tot := isPurePushR_trans hpush_nR hpush2
                          have heffR_6 : glcEffCushionLen (modePfxR (mF1Mode has1)) R +
                              stackRecordBitLen specR R + 6 ≤
                              glcEffCushionLen (modePfxR .mF11) nR + stackRecordBitLen specR nR := by
                            rw [effR_mF1, isPurePushR_bitlen hpush_nR]
                            have hne_nR : nR ≠ [] := List.cons_ne_nil _ _
                            simp only [modePfxR, glcEffR_1010_eq, hne_nR, ↓reduceIte]
                            cases has1 <;> simp <;> split_ifs <;> omega
                          refine ⟨hval, 6 + k2, ?_, ms_add hstep6 hms2⟩
                          cases hm' : modeIsRight s'.mode with
                          | false =>
                              have ⟨hp, hle⟩ := hfalse hm'; subst hp
                              simp only [mF1Mode, ↓reduceIte] at hle
                              exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
                                (by omega) (by split_ifs <;> omega) (Or.inr (by dsimp only; omega))
                          | true =>
                              have ⟨hdir2, hcons2⟩ := htrue hm'
                              refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
                                (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_)
                                (glcDir_add (by omega) hstep6 hdir2)
                              have hcL : glcEffCushionLen (modePfxL (mF1Mode has1))
                                  ((.L1, 0) :: (.L03, e + 1) :: rest2) = 1 := by cases has1 <;> rfl
                              rw [hcL]; simp only [stackRecordBitLen, recLenL_L1, recLenL_L03]
                              exact le_trans (by omega : _ ≤ 4 + 4 * e +
                                glcEffCushionLen (modePfxR .mF11) nR +
                                stackRecordBitLen specL rest2 + stackRecordBitLen specR nR) hcons2
          | 1 =>
              have heffR_F10 : glcEffCushionLen (modePfxR (mF1Mode has1)) R +
                  stackRecordBitLen specR R + 3 ≤
                  glcEffCushionLen (modePfxR .mF10) R1 + stackRecordBitLen specR R1 := by
                rw [effR_mF1]
                have hb := isPurePushR_bitlen hpush1
                simp only [modePfxR, glcEffR_10_eq, hne1, ↓reduceIte]
                cases has1 <;> simp at hb ⊢ <;> split_ifs <;> omega
              cases rest with
              | nil =>
                  simp only [stepMF1, Option.some.injEq] at hs; subst hs
                  refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨rfl, hvR1⟩, 3, ?_, ?_⟩
                  · refine scp_same_L hm₀ rfl (by omega)
                      (hu_caseA specL [(.L1, 1)] [] []) (isPurePushR_to_hu hpush1)
                      (by simp [stackRecordBitLen, recLenL_L1])
                      (by simp [stackRecordBitLen]; split_ifs <;> omega) (Or.inr (le_trans (Nat.le_add_right _ 3) heffR_F10))
                  · rw [eval_mF1Mode, eval_mF10, encL_L1_1, encL_nil, henc_R1]
                    simpa only [zero_cons_default_lb] using
                      raw_F1_110 default (if has1 then (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R
                        else encCounterHalf specR R)
              | cons r2 rest2 =>
                  rcases r2 with ⟨t2, d2⟩
                  cases t2 with
                  | L1 => exact (validL_ne_head hvL rfl).elim
                  | L0 =>
                      have hvL2 := validL_tail hvL
                      match d2 with
                      | 0 =>
                          simp only [stepMF1, Option.some.injEq] at hs; subst hs
                          refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨validL_tail hvL2, hvR1⟩, 3, ?_, ?_⟩
                          · refine scp_same_L hm₀ rfl (by omega)
                              (hu_caseA specL [(.L1, 1), (.L0, 0)] [] rest2)
                              (isPurePushR_to_hu hpush1)
                              (by simp [stackRecordBitLen, recLenL_L1, recLenL_L0])
                              (by simp [stackRecordBitLen]; split_ifs <;> omega) (Or.inr (le_trans (Nat.le_add_right _ 3) heffR_F10))
                          · rw [eval_mF1Mode, eval_mF10, encL_L1_1, encL_L0_zero, henc_R1]
                            exact raw_F1_110 (encCounterHalf specL rest2) _
                      | d2' + 1 =>
                          simp only [stepMF1, Option.some.injEq] at hs; subst hs
                          have hv_dec := validL_decL0 (validL_decL0 hvL2)
                          -- Note: `validL ((.L0, d2' + 1) :: rest2)` -> `decL0 d2' rest2`!
                          have hv_dec' : validL (decL0 d2' rest2) = true := by
                            cases d2' with
                            | zero => exact validL_tail hvL2
                            | succ e =>
                                cases rest2 with
                                | nil => exact (validL_L0_ne_nil hvL2).elim
                                | cons _ _ => exact hvL2
                          have hval : validState ⟨.mC, pushL1 1 (decL0 d2' rest2), R1⟩ = true := by
                            simp [validState, validL_pushL1, hv_dec', hvR1]
                          have h1 : multiStep target_tm
                              (evalListCounterCfg ⟨mF1Mode has1, (.L1, 1) :: (.L0, d2' + 1) :: rest2, R⟩) 3 =
                              some (((0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specL (decL0 d2' rest2)) <{{5}}
                                ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R1)) := by
                            rw [eval_mF1Mode, encL_L1_1, encL_L0_succ, encL_decL0, henc_R1]
                            exact raw_F1_110 ((0 : Fin 2) >> encCounterHalf specL (decL0 d2' rest2)) _
                          have ⟨h2, hdir2⟩ := raw_popLZeroF1 false (decL0 d2' rest2) R1
                          have huL : ∃ pL, CounterHalfUpdate specL
                              ((.L1, 1) :: (.L0, d2' + 1) :: rest2) (pushL1 1 (decL0 d2' rest2)) 4 1 pL := by
                            cases d2' with
                            | zero =>
                                have h := hu_prepend_L [(.L1, 1), (.L0, 1)] (huL_pushL1 1 rest2)
                                have hl : stackRecordBitLen specL [(.L1, 1), (.L0, 1)] = 4 := by
                                  simp [stackRecordBitLen, recLenL_L1, recLenL_L0]
                                refine ⟨false, ?_⟩
                                simpa only [decL0, hl, List.cons_append, List.nil_append, Nat.add_zero] using h
                            | succ e =>
                                refine ⟨true, Or.inr ⟨[(.L1, 1)], [(.L1, 0)], .L0, e + 2, e, rest2,
                                  rfl, rfl, by decide, ?_, ?_, ?_⟩⟩
                                · have hl : stackRecordBitLen specL [(.L1, 1)] = 2 := by
                                    simp [stackRecordBitLen, recLenL_L1]
                                  rw [hl]; simp [specL]
                                · simp [stackRecordBitLen, recLenL_L1]
                                · symm; exact decide_eq_true (by omega)
                          rcases huL with ⟨pL, hhuL⟩
                          refine ⟨hval, 8, ?_, ms_add h1 h2⟩
                          refine scp_flip_LR hm₀ rfl (by omega) hhuL (isPurePushR_to_hu hpush1)
                            (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_)
                            (glcDir_add (by decide) h1 hdir2)
                          have hcL : glcEffCushionLen (modePfxL (mF1Mode has1))
                              ((.L1, 1) :: (.L0, d2' + 1) :: rest2) = 1 := by cases has1 <;> rfl
                          dsimp only
                          rw [hcL, effR_mF1, isPurePushR_bitlen hpush1]
                          have hd0 := bitlen_decL0 d2' rest2
                          simp only [modePfxL, modePfxR, glcEffL_111, glcEffR_nil,
                            bitlen_pushL1, stackRecordBitLen, recLenL_L1, recLenL_L0] at hd0 ⊢
                          cases has1 <;> simp <;> split_ifs <;> omega
                  | L03 =>
                      have hstep_1 : multiStep target_tm
                          (evalListCounterCfg ⟨mF1Mode has1, (.L1, 1) :: (.L03, d2) :: rest2, R⟩) 3 =
                          some (evalListCounterCfg ⟨.mF10, (.L1, 2) :: decL03 d2 rest2, R1⟩) := by
                        rw [eval_mF1Mode, eval_mF10, encL_L1_1, encL_decL03, encL_L1_2, henc_R1]
                        exact raw_F1_110 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                          encCounterHalf specL (decL03 d2 rest2)) _
                      have ⟨hval, k2, rd2, wr2, wrR2, pL, hk2, hms2, hu2, hpush2, hrd2, hwr2, hfalse, htrue⟩ :=
                        stepF1_L1_2_decL03_rest_sound false d2 rest2 R1 (validL_tail hvL) hvR1 hs
                      have huL : CounterHalfUpdate specL ((.L1, 1) :: (.L03, d2) :: rest2) s'.L
                          (2 + 4 * (d2 + 1) + rd2) wr2 pL := by
                        have h := hu_prepend_L [(.L1, 1), (.L03, d2)] hu2
                        have hl : stackRecordBitLen specL [(.L1, 1), (.L03, d2)] = 2 + 4 * (d2 + 1) := by
                          simp [stackRecordBitLen, recLenL_L1, recLenL_L03]
                        rwa [hl] at h
                      have hpush_tot := isPurePushR_trans hpush1 hpush2
                      refine ⟨hval, 3 + k2, ?_, ms_add hstep_1 hms2⟩
                      cases hm' : modeIsRight s'.mode with
                      | false =>
                          have ⟨hp, hle⟩ := hfalse hm'; subst hp
                          simp only [mF1Mode, Bool.false_eq_true, ↓reduceIte] at hle
                          exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
                            (by omega) (by split_ifs <;> omega) (Or.inr (by dsimp only; omega))
                      | true =>
                          have ⟨hdir2, hcons2⟩ := htrue hm'
                          refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush_tot)
                            (by omega) (by split_ifs <;> omega) (fun _ => Or.inr ?_)
                            (glcDir_add (by omega) hstep_1 hdir2)
                          have hcL : glcEffCushionLen (modePfxL (mF1Mode has1))
                              ((.L1, 1) :: (.L03, d2) :: rest2) = 1 := by cases has1 <;> rfl
                          rw [hcL]; simp only [stackRecordBitLen, recLenL_L1, recLenL_L03]
                          exact le_trans (by omega : _ ≤ 4 + 4 * d2 +
                            glcEffCushionLen (modePfxR .mF10) R1 +
                            stackRecordBitLen specL rest2 + stackRecordBitLen specR R1) hcons2
          | 2 =>
              have ⟨hval, k, rd, wr, wrR, pL, hk, hms, hu, hpush, hrd, hwr, hfalse, htrue⟩ :=
                stepF1_L1_2_tail_sound has1 rest R hvL hvR hs
              have huL : CounterHalfUpdate specL ((.L1, 2) :: rest) s'.L (3 + rd) wr pL := by
                have h := hu_prepend_L [(.L1, 2)] hu
                have hl : stackRecordBitLen specL [(.L1, 2)] = 3 := by
                  simp [stackRecordBitLen, recLenL_L1]
                rwa [hl] at h
              refine ⟨hval, k, ?_, hms⟩
              cases hm' : modeIsRight s'.mode with
              | false =>
                  have ⟨hp, hle⟩ := hfalse hm'; subst hp
                  exact scp_same_L hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush)
                    (by omega) (by omega) (Or.inr hle)
              | true =>
                  have ⟨hdir, hcons⟩ := htrue hm'
                  refine scp_flip_LR hm₀ hm' (by omega) huL (isPurePushR_to_hu hpush)
                    (by omega) (by omega) (fun _ => Or.inr ?_) hdir
                  have hcL : glcEffCushionLen (modePfxL (mF1Mode has1)) ((.L1, 2) :: rest) = 1 := by
                    cases has1 <;> rfl
                  rw [hcL]; simp only [stackRecordBitLen, recLenL_L1]; omega
          | d' + 3 =>
              simp only [stepMF1, Option.some.injEq] at hs; subst hs
              let q := d' / 4
              let rem := d' % 4
              let nR0 := if has1 then (.R0, 1) :: (.R1, 0) :: R else pushR0_two R
              let nR := pushR010Rep q nR0
              have hv_dec : validL (decL1 rem rest) = true := by
                apply validL_decL1_any rem (validL_tail hvL)
                intro dr rs he; subst he; exact validL_ne_head hvL rfl
              have hvnR0 : validR nR0 = true := by
                cases has1 with
                | false => exact validR_pushR0_two hvR
                | true => exact validR_R0_1_R1 hvR
              have hvnR : validR nR = true := validR_pushR010Rep q hvnR0
              have hpush0 : IsPurePushR R nR0 (if has1 then 4 else if R = [] then 0 else 2) := by
                cases has1 with
                | false => exact isPurePushR_pushR0_two R
                | true =>
                    have h1 := isPurePushR_cons (.R1, 0) R
                    have h2 := isPurePushR_cons (.R0, 1) ((.R1, 0) :: R)
                    simpa only [nR0, ↓reduceIte, recLenR_R1, recLenR_R0] using
                      isPurePushR_trans h1 h2
              have hpush_tot := isPurePushR_trans hpush0 (isPurePushR_pushR010Rep q nR0)
              have hdiv : d' + 4 = 4 * (q + 1) + rem := by
                have := Nat.div_add_mod d' 4; omega
              have hrem_lt : rem < 4 := Nat.mod_lt d' (by omega)
              have huL : CounterHalfUpdate specL ((.L1, d' + 3) :: rest) (decL1 rem rest)
                  (d' + 4) rem false := by
                cases hrm : rem with
                | zero =>
                    exact Or.inl ⟨[(.L1, d' + 3)], [], rest, rfl, rfl,
                      by simp [stackRecordBitLen, recLenL_L1], rfl, rfl⟩
                | succ r' =>
                    exact Or.inl ⟨[(.L1, d' + 3)], [(.L1, r')], rest, rfl, rfl,
                      by simp [stackRecordBitLen, recLenL_L1],
                      by simp [stackRecordBitLen, recLenL_L1], rfl⟩
              refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨hv_dec, hvnR⟩, 14 * (q + 1), ?_, ?_⟩
              · refine scp_same_L hm₀ rfl (by omega) huL (isPurePushR_to_hu hpush_tot)
                  (by omega) (by split_ifs <;> omega) ?_
                by_cases hnil : nR = []
                · exact Or.inl hnil
                · refine Or.inr ?_
                  dsimp only
                  rw [effR_mF1, isPurePushR_bitlen hpush_tot]
                  have heff_out : glcEffCushionLen (modePfxR .mF11) nR = 4 := by
                    simp [modePfxR, glcEffR_1010_eq, hnil]
                  rw [heff_out]
                  cases has1 <;> simp <;> split_ifs <;> omega
              · have hencL : encCounterHalf specL ((.L1, d' + 3) :: rest) =
                    (([1, 1, 1, 1] : List (Fin 2)) ^ (q + 1)) +> encCounterHalf specL (decL1 rem rest) := by
                  rw [encL_L1, hdiv, list_pow_add, list_pow_mul_4_1, append_assoc_lb, ← encL_decL1]
                rw [eval_mF1Mode, eval_mF11, hencL]
                cases has1 with
                | false =>
                    rw [show 14 * (q + 1) = 14 + 14 * q by omega, list_pow_succ_left, append_assoc_lb]
                    have h1 : multiStep target_tm
                        (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                          ((([1, 1, 1, 1] : List (Fin 2)) ^ q) +> encCounterHalf specL (decL1 rem rest))) <{{5}}
                          ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)) 14 =
                        some (((0 : Fin 2) >> ((([1, 1, 1, 1] : List (Fin 2)) ^ q) +>
                          encCounterHalf specL (decL1 rem rest))) <{{5}}
                          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                            encCounterHalf specR (pushR0_two R))) := by
                      simpa only [enc_pushR0_two] using
                        raw_F10_1111_14 ((([1, 1, 1, 1] : List (Fin 2)) ^ q) +>
                          encCounterHalf specL (decL1 rem rest)) (encCounterHalf specR R)
                    have h2 := step_F1_pow1111 q (encCounterHalf specL (decL1 rem rest))
                      (encCounterHalf specR (pushR0_two R))
                    change multiStep target_tm
                      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                        ((([1, 1, 1, 1] : List (Fin 2)) ^ q) +> encCounterHalf specL (decL1 rem rest))) <{{5}}
                        ((1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)) (14 + 14 * q) =
                      some (((0 : Fin 2) >> encCounterHalf specL (decL1 rem rest)) <{{5}}
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                          encCounterHalf specR (pushR010Rep q (pushR0_two R))))
                    rw [enc_pushR010Rep]
                    exact ms_add h1 h2
                | true =>
                    have h := step_F1_pow1111 (q + 1) (encCounterHalf specL (decL1 rem rest))
                      (encCounterHalf specR R)
                    have hencR : encCounterHalf specR (pushR010Rep q ((.R0, 1) :: (.R1, 0) :: R)) =
                        (([0, 0, 1, 0] : List (Fin 2)) ^ (q + 1)) +> encCounterHalf specR R := by
                      rw [enc_pushR010Rep, encR_R0_succ, encR_R0_zero, encR_R1]
                      have hpow : (([0, 0, 1, 0] : List (Fin 2)) ^ (q + 1)) =
                          (([0, 0, 1, 0] : List (Fin 2)) ^ q) ++ [0, 0, 1, 0] := by
                        have := list_pow_add ([0, 0, 1, 0] : List (Fin 2)) q 1
                        simpa [list_pow_one] using this
                      rw [hpow, append_assoc_lb]; rfl
                    change multiStep target_tm
                      (((0 : Fin 2) >> ((([1, 1, 1, 1] : List (Fin 2)) ^ (q + 1)) +> encCounterHalf specL (decL1 rem rest))) <{{5}}
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R)) (14 * (q + 1)) =
                      some (((0 : Fin 2) >> encCounterHalf specL (decL1 rem rest)) <{{5}}
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                          encCounterHalf specR (pushR010Rep q ((.R0, 1) :: (.R1, 0) :: R))))
                    rw [hencR]
                    exact h

theorem guarded_list_counter_step_sound :
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' →
      sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
          modeIsRight modePfxL modePfxR s s' k_step ∧
        multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  intro s s' hv hs
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  cases m with
  | mSEP0 => exact step_mSEP0_sound L R hv.1 hv.2 hs
  | mSEP1 => exact step_mSEP1_sound L R hv.1 hv.2 hs
  | mC    => exact step_mC_sound L R hv.1 hv.2 hs
  | mE10  => exact step_mE1_sound false L R hv.1 hv.2 hs
  | mE11  => exact step_mE1_sound true L R hv.1 hv.2 hs
  | mF10  => exact step_mF1_sound false L R hv.1 hv.2 hs
  | mF11  => exact step_mF1_sound true L R hv.1 hv.2 hs

-- ============================================================================
-- Section 8: Exact Bounded Halting Branch Fidelity (`GLC-1`, `k_halt ≤ 64`)
-- ============================================================================

private theorem sweepE1_1110_ne_none (has1 : Bool) (d : ℕ) {rest : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hv : validL ((.L03, d) :: rest) = true) : sweepE1_1110 has1 d rest R ≠ none := by
  cases rest with
  | nil => simp [sweepE1_1110]
  | cons r rest2 =>
      rcases r with ⟨t, r0⟩
      cases t with
      | L1 => exact (validL_L03_ne_L1 hv).elim
      | L03 => exact (validL_ne_head hv rfl).elim
      | L0 => match r0 with
        | 0 => simp [sweepE1_1110]
        | 1 => simp [sweepE1_1110]
        | _ + 2 => simp [sweepE1_1110]

private theorem stepE1_L1_2_tail_ne_none (has1 : Bool) {tail : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hv : validL ((.L1, 2) :: tail) = true) : stepE1_L1_2_tail has1 tail R ≠ none := by
  cases tail with
  | nil => simp [stepE1_L1_2_tail]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact (validL_ne_head hv rfl).elim
      | L0 => match d with
        | 0 => simp [stepE1_L1_2_tail]
        | 1 => simp [stepE1_L1_2_tail]
        | _ + 2 => simp [stepE1_L1_2_tail]
      | L03 => exact sweepE1_1110_ne_none has1 d (validL_tail hv)

private theorem stepF1_L1_2_tail_ne_none (has1 : Bool) {tail : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hv : validL ((.L1, 2) :: tail) = true) : stepF1_L1_2_tail has1 tail R ≠ none := by
  cases tail with
  | nil => simp [stepF1_L1_2_tail]
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact (validL_ne_head hv rfl).elim
      | L0 => match d with
        | 0 => simp [stepF1_L1_2_tail]
        | 1 => simp [stepF1_L1_2_tail]
        | _ + 2 => simp [stepF1_L1_2_tail]
      | L03 =>
          have hv2 := validL_tail hv
          match d with
          | 0 =>
              apply stepE1_L1_2_tail_ne_none true
              cases rest with
              | nil => rfl
              | cons r₂ _ =>
                  rcases r₂ with ⟨t₂, _⟩
                  cases t₂ with
                  | L1 => exact (validL_L03_ne_L1 hv2).elim
                  | L03 => exact (validL_ne_head hv2 rfl).elim
                  | L0 => simp [validL, validL_tail hv2]
          | d' + 1 => exact sweepE1_1110_ne_none true d' (validL_decL03 hv2)

private theorem stepE1_L1_one_ne_none (has1 : Bool) {rest : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hv : validL ((.L1, 1) :: rest) = true) : stepE1_L1_one has1 rest R ≠ none := by
  cases rest with
  | nil => simp [stepE1_L1_one]
  | cons r rest2 =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact (validL_ne_head hv rfl).elim
      | L0 => match d with
        | 0 => simp [stepE1_L1_one]
        | 1 => simp [stepE1_L1_one]
        | _ + 2 => simp [stepE1_L1_one]
      | L03 =>
          have hv_mid : validL ((.L1, 2) :: decL03 d rest2) = true := validL_L1_decL03 2 d (validL_tail hv)
          cases has1 <;> exact stepF1_L1_2_tail_ne_none _ hv_mid

private theorem stepE1_L1_ge1_ne_none (has1 : Bool) (d : ℕ) {rest : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hv : validL ((.L1, d + 1) :: rest) = true) : stepE1_L1_ge1 has1 d rest R ≠ none := by
  match d with
  | 0 => exact stepE1_L1_one_ne_none has1 hv
  | 1 => exact stepE1_L1_2_tail_ne_none has1 hv
  | _ + 2 => simp [stepE1_L1_ge1]

theorem guarded_list_counter_halt_sound :
    ∀ s, sys.validState s = true → sys.stepMacro s = none →
      ∃ k_halt cfg_h,
        k_halt ≤ 64 ∧
        multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
        (step target_tm cfg_h).isNone := by
  intro s hv hs
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  rcases hv with ⟨hvL, hvR⟩
  cases m with
  | mC =>
      cases R with
      | nil => simp [sys, stepMacro, stepMC] at hs
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp [validR] at hvR
          | R11 => simp [sys, stepMacro, stepMC] at hs
          | R0 => match d with
            | 0 => simp [sys, stepMacro, stepMC] at hs
            | 1 => simp [sys, stepMacro, stepMC] at hs
            | _ + 2 => simp [sys, stepMacro, stepMC] at hs
          | R2 => match d with
            | 0 => simp [sys, stepMacro, stepMC] at hs
            | _ + 1 => simp [sys, stepMacro, stepMC] at hs
  | mSEP1 =>
      cases R with
      | nil => simp [sys, stepMacro, stepMSEP1] at hs
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp [validR] at hvR
          | R11 => simp [sys, stepMacro, stepMSEP1] at hs
          | R0 => match d with
            | 0 => simp [sys, stepMacro, stepMSEP1] at hs
            | 1 => simp [sys, stepMacro, stepMSEP1] at hs
            | _ + 2 => simp [sys, stepMacro, stepMSEP1] at hs
          | R2 => match d with
            | 0 => simp [sys, stepMacro, stepMSEP1] at hs
            | _ + 1 => simp [sys, stepMacro, stepMSEP1] at hs
  | mSEP0 =>
      cases R with
      | nil => simp [sys, stepMacro, stepMSEP0] at hs
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp [validR] at hvR
          | R11 => simp [sys, stepMacro, stepMSEP0] at hs
          | R0 => match d with
            | 1 => simp [sys, stepMacro, stepMSEP0] at hs
            | 2 => simp [sys, stepMacro, stepMSEP0] at hs
            | _ + 3 => simp [sys, stepMacro, stepMSEP0] at hs
            | 0 =>
                cases rest with
                | nil => exact (validRInner_R0_ne_nil (validRInner_of_validR hvR)).elim
                | cons r2 rest2 =>
                    rcases r2 with ⟨t2, d2⟩
                    cases t2 with
                    | R0 => simp [validR, validRInner] at hvR
                    | R1 => simp [sys, stepMacro, stepMSEP0] at hs
                    | R11 => simp [sys, stepMacro, stepMSEP0] at hs
                    | R2 => match d2 with
                      | 0 => simp [sys, stepMacro, stepMSEP0] at hs
                      | _ + 1 => simp [sys, stepMacro, stepMSEP0] at hs
          | R2 => match d with
            | 1 => simp [sys, stepMacro, stepMSEP0] at hs
            | _ + 2 => simp [sys, stepMacro, stepMSEP0] at hs
            | 0 =>
                cases rest with
                | nil => simp [sys, stepMacro, stepMSEP0] at hs
                | cons r2 rest2 =>
                    rcases r2 with ⟨t2, d2⟩
                    cases t2 with
                    | R2 => simp [validR, validRInner] at hvR
                    | R1 => simp [sys, stepMacro, stepMSEP0] at hs
                    | R11 => simp [sys, stepMacro, stepMSEP0] at hs
                    | R0 => match d2 with
                      | 0 => simp [sys, stepMacro, stepMSEP0] at hs
                      | 1 => simp [sys, stepMacro, stepMSEP0] at hs
                      | _ + 2 => simp [sys, stepMacro, stepMSEP0] at hs
  | mE10 | mE11 =>
      all_goals
        cases L with
        | nil => simp [sys, stepMacro, stepME1] at hs
        | cons r rest =>
            rcases r with ⟨t, d⟩
            cases t with
            | L0 => simp [sys, stepMacro, stepME1] at hs
            | L03 => simp [sys, stepMacro, stepME1] at hs
            | L1 =>
                match d with
                | d' + 1 => exact (stepE1_L1_ge1_ne_none _ d' hvL hs).elim
                | 0 =>
                    cases rest with
                    | nil =>
                        rcases raw_E1_100_halt default _ with ⟨cfg_h, hm, hnone⟩
                        refine ⟨3, cfg_h, by omega, ?_, hnone⟩
                        simpa only [eval_mE10, eval_mE11, encL_L1_zero, encL_nil, zero_cons_default_lb] using hm
                    | cons r2 rest2 =>
                        rcases r2 with ⟨t2, d2⟩
                        cases t2 with
                        | L1 => exact (validL_ne_head hvL rfl).elim
                        | L0 =>
                            match d2 with
                            | d2' + 1 =>
                                rcases raw_E1_100_halt (encCounterHalf specL (decL0 d2' rest2)) _ with ⟨cfg_h, hm, hnone⟩
                                refine ⟨3, cfg_h, by omega, ?_, hnone⟩
                                simpa only [eval_mE10, eval_mE11, encL_L1_zero, encL_L0_succ, encL_decL0] using hm
                            | 0 =>
                                cases rest2 with
                                | nil => exact (validL_L0_ne_nil (validL_tail hvL)).elim
                                | cons r3 rest3 =>
                                    rcases r3 with ⟨t3, d3⟩
                                    cases t3 with
                                    | L0 => exact (validL_ne_head (validL_tail hvL) rfl).elim
                                    | L1 =>
                                        match d3 with
                                        | 0 => simp [sys, stepMacro, stepME1] at hs
                                        | 1 => simp [sys, stepMacro, stepME1] at hs
                                        | e + 2 =>
                                            have hv_mid : validL ((.L1, e + 1) :: rest3) = true :=
                                              validL_decL1 (validL_tail (validL_tail hvL))
                                            exact (stepE1_L1_ge1_ne_none false e hv_mid hs).elim
                                    | L03 =>
                                        rcases raw_E1_100_halt
                                          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                            encCounterHalf specL (decL03 d3 rest3)) _ with ⟨cfg_h, hm, hnone⟩
                                        refine ⟨3, cfg_h, by omega, ?_, hnone⟩
                                        simpa only [eval_mE10, eval_mE11, encL_L1_zero, encL_L0_zero, encL_decL03] using hm
                        | L03 =>
                            have hv2 := validL_tail hvL
                            match d2 with
                            | 0 =>
                                cases rest2 with
                                | nil => simp [sys, stepMacro, stepME1] at hs
                                | cons r3 rest3 =>
                                    rcases r3 with ⟨t3, d3⟩
                                    cases t3 with
                                    | L1 => exact (validL_L03_ne_L1 hv2).elim
                                    | L03 => exact (validL_ne_head hv2 rfl).elim
                                    | L0 => match d3 with
                                      | 0 => simp [sys, stepMacro, stepME1] at hs
                                      | 1 => simp [sys, stepMacro, stepME1] at hs
                                      | _ + 2 => simp [sys, stepMacro, stepME1] at hs
                            | e + 1 =>
                                have hv_mid : validL ((.L1, 2) :: decL03 e rest2) = true :=
                                  validL_L1_decL03 2 e (validL_decL03 hv2)
                                exact (stepF1_L1_2_tail_ne_none true hv_mid hs).elim
  | mF10 | mF11 =>
      all_goals
        cases L with
        | nil => simp [sys, stepMacro, stepMF1] at hs
        | cons r rest =>
            rcases r with ⟨t, d⟩
            cases t with
            | L0 => simp [sys, stepMacro, stepMF1] at hs
            | L03 => simp [sys, stepMacro, stepMF1] at hs
            | L1 =>
                match d with
                | _ + 3 => simp [sys, stepMacro, stepMF1] at hs
                | 2 => exact (stepF1_L1_2_tail_ne_none _ hvL hs).elim
                | 1 =>
                    cases rest with
                    | nil => simp [sys, stepMacro, stepMF1] at hs
                    | cons r2 rest2 =>
                        rcases r2 with ⟨t2, d2⟩
                        cases t2 with
                        | L1 => exact (validL_ne_head hvL rfl).elim
                        | L0 => match d2 with
                          | 0 => simp [sys, stepMacro, stepMF1] at hs
                          | _ + 1 => simp [sys, stepMacro, stepMF1] at hs
                        | L03 =>
                            have hv2 := validL_tail hvL
                            have hv_mid : validL ((.L1, 2) :: decL03 d2 rest2) = true :=
                              validL_L1_decL03 2 d2 hv2
                            exact (stepF1_L1_2_tail_ne_none false hv_mid hs).elim
                | 0 =>
                    cases rest with
                    | nil =>
                        rcases raw_F1_100_halt default _ with ⟨cfg_h, hm, hnone⟩
                        refine ⟨3, cfg_h, by omega, ?_, hnone⟩
                        simpa only [eval_mF10, eval_mF11, encL_L1_zero, encL_nil, zero_cons_default_lb] using hm
                    | cons r2 rest2 =>
                        rcases r2 with ⟨t2, d2⟩
                        cases t2 with
                        | L1 => exact (validL_ne_head hvL rfl).elim
                        | L0 =>
                            match d2 with
                            | d2' + 1 =>
                                rcases raw_F1_100_halt (encCounterHalf specL (decL0 d2' rest2)) _ with ⟨cfg_h, hm, hnone⟩
                                refine ⟨3, cfg_h, by omega, ?_, hnone⟩
                                simpa only [eval_mF10, eval_mF11, encL_L1_zero, encL_L0_succ, encL_decL0] using hm
                            | 0 =>
                                cases rest2 with
                                | nil => exact (validL_L0_ne_nil (validL_tail hvL)).elim
                                | cons r3 rest3 =>
                                    rcases r3 with ⟨t3, d3⟩
                                    cases t3 with
                                    | L0 => exact (validL_ne_head (validL_tail hvL) rfl).elim
                                    | L1 =>
                                        match d3 with
                                        | 0 => simp [sys, stepMacro, stepMF1] at hs
                                        | 1 => simp [sys, stepMacro, stepMF1] at hs
                                        | e + 2 =>
                                            have hv_mid : validL ((.L1, e + 1) :: rest3) = true :=
                                              validL_decL1 (validL_tail (validL_tail hvL))
                                            exact (stepE1_L1_ge1_ne_none false e hv_mid hs).elim
                                    | L03 =>
                                        rcases raw_F1_100_halt
                                          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                            encCounterHalf specL (decL03 d3 rest3)) _ with ⟨cfg_h, hm, hnone⟩
                                        refine ⟨3, cfg_h, by omega, ?_, hnone⟩
                                        simpa only [eval_mF10, eval_mF11, encL_L1_zero, encL_L0_zero, encL_decL03] using hm
                        | L03 =>
                            have hv2 := validL_tail hvL
                            have hv_mid : validL ((.L1, 1) :: decL03 d2 rest2) = true :=
                              validL_L1_decL03 1 d2 hv2
                            exact (stepE1_L1_one_ne_none false hv_mid hs).elim

-- ============================================================================
-- Section 9: Orbit Witnesses, Unbounded Depth, Parametric Sweep & Audit Lemmas
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨4, by omega, ?_⟩
  have hinit : (init [] : Cfg (Fin 2) (Fin 6)) = ⟨some 0, ⟨0, default, default⟩⟩ := rfl
  rw [hinit]
  simp only [sys, startState, eval_mE10, encL_L1_succ, encL_L1_zero, encL_nil, encR_nil,
    ms_succ, ms_zero, Option.bind_some, Option.map, step, target_tm,
    Tape.write, Tape.move, default_head, default_tail,
    ListBlank.head_cons, ListBlank.tail_cons, zero_cons_default_lb]

theorem orbit_modes_visited :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mE10  => exact ⟨0, startState, by omega, rfl, rfl⟩
  | mF11  => exact ⟨1, ⟨.mF11, [], []⟩, by omega, rfl, rfl⟩
  | mSEP0 => exact ⟨2, ⟨.mSEP0, [(.L1, 3)], []⟩, by omega, rfl, rfl⟩
  | mSEP1 => exact ⟨7, ⟨.mSEP1, [(.L1, 0), (.L0, 0), (.L1, 3)], []⟩, by omega, by decide +kernel, rfl⟩
  | mC    => exact ⟨11, ⟨.mC, [], [(.R11, 0), (.R0, 0), (.R1, 0), (.R11, 0)]⟩, by omega, by decide +kernel, rfl⟩
  | mE11  => exact ⟨17, ⟨.mE11, [], [(.R2, 0), (.R1, 0), (.R11, 1)]⟩, by omega, by decide +kernel, rfl⟩
  | mF10  => exact ⟨41, ⟨.mF10, [], [(.R11, 2), (.R2, 0), (.R11, 0), (.R2, 0), (.R1, 0)]⟩,
                    by omega, by decide +kernel, rfl⟩

def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  decide (2 ≤ s.R.length) && s.R.any (fun r => decide (12 ≤ recordBitLen specR r))

private theorem orbit_nd_check :
    (iterGuardedMacro sys.stepMacro 41 sys.start).map pred_nd = some true := by
  decide +kernel

theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.R.length ∧ ∃ r ∈ s_nd.R, 12 ≤ recordBitLen sys.specR r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro sys.stepMacro 41 sys.start with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [Option.map_some, Option.some.injEq, pred_nd, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, r, hr, hbit⟩
      exact ⟨41, s, by omega, hiter, hlen, r, hr, hbit⟩

def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  decide (3 ≤ s.L.length + s.R.length) &&
    (s.L.any (fun r => decide (2 ≤ r.2 ∧ 12 ≤ r.2 * specL.stride r.1 * (specL.body r.1).length)) ||
     s.R.any (fun r => decide (2 ≤ r.2 ∧ 12 ≤ r.2 * specR.stride r.1 * (specR.body r.1).length)))

private theorem orbit_grow_check :
    (iterGuardedMacro sys.stepMacro 97 sys.start).map pred_grow = some true := by
  decide +kernel

theorem orbit_grow_witness :
    ∃ n_grow s_grow, n_grow ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) := by
  have h := orbit_grow_check
  cases hiter : iterGuardedMacro sys.stepMacro 97 sys.start with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [Option.map_some, Option.some.injEq, pred_grow, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, hL | hR⟩
      · rcases hL with ⟨r, hr, h2, hb⟩
        exact ⟨97, s, by omega, hiter, hlen, Or.inl ⟨r, hr, h2, hb⟩⟩
      · rcases hR with ⟨r, hr, h2, hb⟩
        exact ⟨97, s, by omega, hiter, hlen, Or.inr ⟨r, hr, h2, hb⟩⟩

def s_sw_101 : GLCState ListCounterMode TokL TokR :=
  ⟨.mSEP0, [(.L1, 1), (.L03, 1), (.L0, 0), (.L1, 1), (.L03, 0)], [(.R11, 3)]⟩

private theorem orbit_sw_iter :
    iterGuardedMacro sys.stepMacro 101 sys.start = some s_sw_101 := by
  decide +kernel

theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  refine ⟨101, s_sw_101,
    ⟨.mSEP0, pushL3Rep 4 [(.L1, 1), (.L03, 1), (.L0, 0), (.L1, 1), (.L03, 0)], []⟩,
    16, by omega, orbit_sw_iter, rfl, by omega, ?_, ?_⟩
  · simp only [s_sw_101, eval_mSEP0, encR_R11, encR_nil, enc_pushL3Rep]
    exact step_SEP_pow1010 4
      (encCounterHalf specL [(.L1, 1), (.L03, 1), (.L0, 0), (.L1, 1), (.L03, 0)]) default
  · refine Or.inr ⟨⟨(.R11, 3), [], rfl, Or.inl ⟨[], by decide, by decide, rfl⟩⟩, ?_⟩
    simp [s_sw_101, sys, topRecordBitLen, recLenR_R11]

def altRepR (D : ℕ) : List (TokR × ℕ) :=
  (List.replicate D [(.R11, 0), (.R2, 0)]).flatten

def s_depth (D : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mSEP0, [], altRepR D⟩

private theorem validR_alt_rep (D : ℕ) : validR (altRepR D) = true := by
  induction D with
  | zero => rfl
  | succ D ih =>
      cases D with
      | zero => rfl
      | succ D' =>
          have heq : altRepR (D' + 2) =
              (.R11, 0) :: (.R2, 0) :: (.R11, 0) :: (.R2, 0) :: altRepR D' := rfl
          have heq2 : altRepR (D' + 1) = (.R11, 0) :: (.R2, 0) :: altRepR D' := rfl
          rw [heq]; rw [heq2] at ih
          simpa [validR, validRInner] using ih

private theorem length_alt_rep (D : ℕ) : (altRepR D).length = 2 * D := by
  induction D with
  | zero => rfl
  | succ D ih =>
      have heq : altRepR (D + 1) = (.R11, 0) :: (.R2, 0) :: altRepR D := rfl
      rw [heq]; simp only [List.length_cons, ih]; omega

theorem unbounded_valid_depth :
    ∀ D : ℕ, ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  intro D
  refine ⟨s_depth D, ?_, ?_⟩
  · simp [sys, s_depth, validState, validL, validR_alt_rep]
  · simp [s_depth, length_alt_rep]; omega

def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mSEP0, [], [(.R11, n)]⟩

theorem parametric_sweep_family :
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (sf n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (sf n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨
           (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R)) := by
  refine ⟨s_fam, fun n => ⟨rfl, ⟨.mSEP0, pushL3Rep (n + 1) [], []⟩, 4 * (n + 1), rfl, by omega, ?_, ?_⟩⟩
  · simp only [s_fam, eval_mSEP0, encL_nil, encR_R11, encR_nil, enc_pushL3Rep]
    exact step_SEP_pow1010 (n + 1) default default
  · refine Or.inr ⟨⟨(.R11, n), [], rfl, Or.inl ⟨[], by decide, by decide, rfl⟩⟩, ?_⟩
    simp [s_fam, sys, topRecordBitLen, recLenR_R11]; omega

theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mSEP0, .mSEP1, .mC, .mE10, .mE11, .mF10, .mF11], by decide, by decide, by decide,
    fun m => by cases m <;> decide⟩

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L0, .L1, .L03], [.R0, .R1, .R11, .R2], by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> decide, fun t => by cases t <;> decide⟩

theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

theorem audit_modes_oriented :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mSEP0 => exact ⟨by decide, by decide, 0, fun _ _ => rfl⟩
  | mSEP1 => exact ⟨by decide, by decide, 0, fun _ _ => rfl⟩
  | mC    => exact ⟨by decide, by decide, 2, fun _ _ => rfl⟩
  | mE10  => exact ⟨by decide, by decide, 4, fun _ _ => rfl⟩
  | mE11  => exact ⟨by decide, by decide, 4, fun _ _ => rfl⟩
  | mF10  => exact ⟨by decide, by decide, 5, fun _ _ => rfl⟩
  | mF11  => exact ⟨by decide, by decide, 5, fun _ _ => rfl⟩

private theorem merged_of_validL : ∀ {L : List (TokL × ℕ)},
    validL L = true → MergedCounterSide specL L
  | [], _ => trivial
  | [(_, _)], _ => fun h => by simp [specL] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      have hne := validL_ne_head hv
      refine ⟨fun h => by simp [specL] at h, fun h => by simp [specL] at h, ?_, ?_,
        merged_of_validL (validL_tail hv)⟩
      · intro ⟨_, _, _, _, _, hbody⟩
        cases t₁ <;> cases t₂
        all_goals try exact hne rfl
        all_goals simp [specL] at hbody
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            intro ⟨_, _, _, _, _, _, hcomm, _⟩
            cases t₁ <;> cases t₂
            all_goals try exact hne rfl
            all_goals simp [specL] at hcomm

private theorem merged_of_validRInner : ∀ {R : List (TokR × ℕ)},
    validRInner R = true → MergedCounterSide specR R
  | [], _ => trivial
  | [(t, d)], hv => by
      intro h
      cases t with
      | R1 => exact validRInner_R1_d_zero hv
      | R0 => simp [specR] at h
      | R11 => simp [specR] at h
      | R2 => simp [specR] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, ?_, ?_, ?_, merged_of_validRInner (validRInner_tail hv)⟩
      · intro h
        cases t₁ with
        | R1 => exact validRInner_R1_d_zero hv
        | R0 => simp [specR] at h
        | R11 => simp [specR] at h
        | R2 => simp [specR] at h
      · intro h
        cases t₁ with
        | R0 => simp [specR] at h
        | R11 => simp [specR] at h
        | R2 => simp [specR] at h
        | R1 =>
            cases t₂ with
            | R1 => simp [validRInner] at hv
            | R0 => simp [specR]
            | R11 => simp [specR]
            | R2 => simp [specR]
      · intro ⟨hst, _, _, _, _, hbody⟩
        cases t₁ <;> cases t₂
        all_goals simp [specR, validRInner] at hst hbody hv
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            intro ⟨_, _, _, _, _, _, hcomm12, hcomm23⟩
            have hv2 := validRInner_tail hv
            cases t₁ <;> cases t₂ <;> cases t₃
            all_goals simp [specR] at hcomm12 hcomm23
            all_goals simp [validRInner] at hv hv2

private theorem anchored_of_validL : ∀ {L : List (TokL × ℕ)},
    validL L = true → AnchoredCounterSide specL L
  | [], _ => trivial
  | [(.L0, _)], hv => (validL_L0_ne_nil hv).elim
  | [(.L1, _)], _ => ⟨1, by simp [evalCounterRecord, specL, list_pow_succ_left], by decide⟩
  | [(.L03, _)], _ => ⟨1, by simp [evalCounterRecord, specL, list_pow_succ_left], by decide⟩
  | _ :: r₂ :: rest, hv => anchored_of_validL (L := r₂ :: rest) (validL_tail hv)

private theorem anchored_of_validRInner : ∀ {R : List (TokR × ℕ)},
    validRInner R = true → AnchoredCounterSide specR R
  | [], _ => trivial
  | [(.R0, _)], hv => (validRInner_R0_ne_nil hv).elim
  | [(.R1, _)], _ => ⟨1, by simp [evalCounterRecord, specR, list_pow_one], by decide⟩
  | [(.R11, _)], _ => ⟨1, by simp [evalCounterRecord, specR, list_pow_succ_left], by decide⟩
  | [(.R2, _)], _ => ⟨1, by simp [evalCounterRecord, specR, list_pow_succ_left], by decide⟩
  | _ :: r₂ :: rest, hv => anchored_of_validRInner (R := r₂ :: rest) (validRInner_tail hv)

theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨merged_of_validL hv.1, merged_of_validRInner (validRInner_of_validR hv.2),
    anchored_of_validL hv.1, anchored_of_validRInner (validRInner_of_validR hv.2)⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ h => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg] at h

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm := by
  refine ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes, audit_toks, audit_specL, audit_specR, audit_modes_oriented,
    audit_canonical, evalListCounterCfg_inj,
    Or.inr ⟨right_truly_nowhere_dense, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    guarded_list_counter_halt_sound,
    by decide,
    by decide,
    init_reaches_guarded_list_counter_system,
    orbit_modes_visited,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC.PriorGuarded
