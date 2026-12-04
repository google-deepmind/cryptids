/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Basic
public import BusyBeaver.Bridge
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Defs.WordRun
public import BusyBeaver.WordRunStack
public import BusyBeaver.BB6.Accelerations.WordRunReduction.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Shared Proof Module `Part0` for `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE

def tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 4, Stmt.write 0 Dir.right)

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction


inductive WordMode where
  | EL
  | BR
  | AL0
  deriving DecidableEq

inductive TokL where
  | W001
  | Z00
  | W01
  | D011
  | D0011
  deriving DecidableEq

inductive TokR where
  | O1
  | O01
  deriving DecidableEq

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .W001 => [0, 0, 1]
    | .Z00 => [0, 0]
    | .W01 => [0, 1]
    | .D011 => [0, 1, 1]
    | .D0011 => [0, 0, 1, 1]
  stride
    | .W001 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .O1 => [1]
    | .O01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .EL => (encHalf specL s.regsL s.L) <{{4}} (encHalf specR s.regsR s.R)
  | .BR => (encHalf specL s.regsL s.L) {{1}}> (encHalf specR s.regsR s.R)
  | .AL0 => (encHalf specL s.regsL s.L) <{{0}} (applyView (.id [0]) (encHalf specR s.regsR s.R))

-- ============================================================================
-- 1. Stack Manipulation Primitives & Macro Stepper
-- ============================================================================

abbrev pushW001 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .W001 n L
abbrev pushO1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .O1 n R
abbrev pushO01 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .O01 n R

def peelW001 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W001, d) :: rest

def peelO1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O1, d) :: rest

def peelO01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O01, d) :: rest

def prependZ00 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | q + 1, L => (.Z00, 0) :: prependZ00 q L

def bumpZeroL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.Z00, _) :: rest => (.Z00, 0) :: bumpZeroL rest
  | (.W01, _) :: rest => pushW001 0 rest
  | (.W001, d) :: rest => (.Z00, 0) :: (.W01, 0) :: peelW001 d rest
  | (.D011, _) :: rest => (.D0011, 0) :: rest
  | (.D0011, _) :: rest => (.Z00, 0) :: (.D011, 0) :: rest

def pushZerosL (cnt : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  prependZ00 (cnt / 2) (if cnt % 2 = 1 then bumpZeroL L else L)

def peelZeroL : List (TokL × ℕ) → ℕ × List (TokL × ℕ)
  | [] => (0, [])
  | (.Z00, _) :: rest => (0, bumpZeroL rest)
  | (.W001, d) :: rest => (0, (.W01, 0) :: peelW001 d rest)
  | (.D0011, _) :: rest => (0, (.D011, 0) :: rest)
  | (.W01, _) :: rest => (1, rest)
  | (.D011, _) :: rest => (2, rest)

def push10sR (q : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (_, d) :: rest => (.O1, 0) :: pushO01 (q - 1) (peelO1 d rest)

def finishE (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  if m_ones = 0 then mkSys .EL Lb R
  else
    let q := m_ones / 2
    let R1 := if 1 ≤ q then push10sR q R else R
    if m_ones % 2 = 0 then mkSys .EL Lb R1
    else mkSys .AL0 Lb R1

def stepFromD (m_ones : ℕ) (Lb : List (TokL × ℕ)) : List (TokR × ℕ) → Option Sys
  | (.O1, d) :: [] => some (finishE (m_ones + d) Lb [(.O1, 1)])
  | (.O1, d) :: (.O01, d2) :: r2 =>
      some (finishE (m_ones + d) Lb (pushO1 2 (peelO01 d2 r2)))
  | _ => none

def stepFromC (m_ones : ℕ) (Lb : List (TokL × ℕ)) : List (TokR × ℕ) → Option Sys
  | [] => some (finishE m_ones Lb [(.O1, 1)])
  | (.O01, d) :: rest => stepFromD (m_ones + 1) Lb (pushO1 0 (peelO01 d rest))
  | (.O1, d) :: [] => some (finishE (m_ones + d + 1) Lb [(.O1, 1)])
  | (.O1, d) :: (.O01, d2) :: r2 =>
      stepFromD (m_ones + d + 2) Lb (pushO1 0 (peelO01 d2 r2))
  | (.O1, _) :: (.O1, _) :: _ => none

def stepMacro1 (s : Sys) : Option Sys :=
  match s.mode with
  | .EL =>
      match s.R with
      | (.O1, dR) :: xs =>
          match s.L with
          | [] => some (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs)
          | (.W001, d) :: rest => some (mkSys .EL rest ((.O1, dR + 3 * d + 3) :: xs))
          | (.D011, _) :: _ => none
          | (.W01, _) :: rest =>
              let (ex, Ls) := peelZeroL rest
              some (finishE ex Ls ((.O1, dR + 3) :: xs))
          | (.Z00, _) :: rest =>
              let (ex, Ls) := peelZeroL rest
              if ex = 0 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: Ls)) xs)
              else if ex = 1 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: Ls)) xs)
              else none
          | (.D0011, _) :: rest => some (mkSys .AL0 rest ((.O1, dR + 3) :: xs))
      | _ => none
  | .BR =>
      match s.R with
      | (.O01, d) :: rest => stepFromC 1 s.L (pushO1 0 (peelO01 d rest))
      | _ => none
  | .AL0 =>
      match s.R with
      | (.O1, _) :: _ =>
          let (ex, Ls) := peelZeroL s.L
          stepFromC (ex + 2) Ls s.R
      | _ => none

def stepMacro (s : Sys) : Option Sys :=
  if decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3) then
    match iterWordMacro stepMacro1 8 s with
    | some s8 => some s8
    | none => stepMacro1 s
  else stepMacro1 s

-- ============================================================================
-- 2. Closed State Invariant (`ValidState`)
-- ============================================================================

def lMeasure : List (TokL × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => 2 + lMeasure r
  | (.W01, _) :: r => 2 + lMeasure r
  | (.D011, _) :: r => 3 + lMeasure r
  | (.D0011, _) :: r => 4 + lMeasure r
  | (.W001, d) :: r => 3 * d + 3 + lMeasure r

def onesL : List (TokL × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => onesL r
  | (.W01, _) :: r => 1 + onesL r
  | (.W001, d) :: r => d + 1 + onesL r
  | (.D011, _) :: r => 2 + onesL r
  | (.D0011, _) :: r => 2 + onesL r

private theorem lMeasure_pushW001_zero (r : List (TokL × ℕ)) :
    lMeasure (pushW001 0 r) = 3 + lMeasure r := by
  cases r with
  | nil => rfl
  | cons f sub =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushW001, pushRun, lMeasure]; try omega)

private theorem lMeasure_peelW001 (d : ℕ) (r : List (TokL × ℕ)) :
    lMeasure (peelW001 d r) = 3 * d + lMeasure r := by
  cases d <;> (simp [peelW001, lMeasure]; try omega)

private theorem lMeasure_bumpZeroL_le :
    ∀ L : List (TokL × ℕ), lMeasure (bumpZeroL L) ≤ lMeasure L + 1
  | [] => by simp [bumpZeroL, lMeasure]
  | (.Z00, _) :: r => by
      have ih := lMeasure_bumpZeroL_le r
      simp [bumpZeroL, lMeasure]; omega
  | (.W01, _) :: r => by
      simp [bumpZeroL, lMeasure, lMeasure_pushW001_zero]; omega
  | (.W001, d) :: r => by
      simp [bumpZeroL, lMeasure, lMeasure_peelW001]; omega
  | (.D011, _) :: r => by simp [bumpZeroL, lMeasure]; omega
  | (.D0011, _) :: r => by simp [bumpZeroL, lMeasure]; omega

private theorem lMeasure_prependZ00 :
    ∀ (q : ℕ) (L : List (TokL × ℕ)), lMeasure (prependZ00 q L) = 2 * q + lMeasure L
  | 0, L => by simp [prependZ00]
  | q + 1, L => by
      have ih := lMeasure_prependZ00 q L
      simp [prependZ00, lMeasure]; omega

private theorem lMeasure_pushZerosL_le (cnt : ℕ) (L : List (TokL × ℕ)) :
    lMeasure (pushZerosL cnt L) ≤ cnt + lMeasure L := by
  dsimp [pushZerosL]
  rw [lMeasure_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd]
    have hb := lMeasure_bumpZeroL_le L
    omega
  · rw [ite_eq_right hodd]; omega

private theorem lMeasure_peelZeroL_lt :
    ∀ {L : List (TokL × ℕ)}, L ≠ [] → lMeasure (peelZeroL L).2 < lMeasure L
  | [], h => absurd rfl h
  | (.Z00, _) :: r, _ => by
      have hb := lMeasure_bumpZeroL_le r
      simp [peelZeroL, lMeasure]; omega
  | (.W001, d) :: r, _ => by
      simp [peelZeroL, lMeasure, lMeasure_peelW001]; omega
  | (.D0011, _) :: r, _ => by simp [peelZeroL, lMeasure]
  | (.W01, _) :: r, _ => by simp [peelZeroL, lMeasure]
  | (.D011, _) :: r, _ => by simp [peelZeroL, lMeasure]

private theorem lMeasure_peelZeroL_eq1 :
    ∀ {L : List (TokL × ℕ)}, (peelZeroL L).1 = 1 → lMeasure (peelZeroL L).2 + 2 ≤ lMeasure L
  | [], h => nomatch h
  | (.Z00, _) :: _, h => nomatch h
  | (.W001, _) :: _, h => nomatch h
  | (.D0011, _) :: _, h => nomatch h
  | (.D011, _) :: _, h => nomatch h
  | (.W01, _) :: r, _ => by simp [peelZeroL, lMeasure]; omega

private theorem lMeasure_peelZeroL_le (L : List (TokL × ℕ)) :
    lMeasure (peelZeroL L).2 ≤ lMeasure L := by
  cases L with
  | nil => simp [peelZeroL, lMeasure]
  | cons f r => exact Nat.le_of_lt (lMeasure_peelZeroL_lt (fun h => nomatch h))

private theorem onesL_pushW001_zero (r : List (TokL × ℕ)) :
    onesL (pushW001 0 r) = 1 + onesL r := by
  cases r with
  | nil => rfl
  | cons f sub =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushW001, pushRun, onesL]; try omega)

private theorem onesL_peelW001 (d : ℕ) (r : List (TokL × ℕ)) :
    onesL (peelW001 d r) = d + onesL r := by
  cases d <;> (simp [peelW001, onesL]; try omega)

private theorem onesL_bumpZeroL :
    ∀ L : List (TokL × ℕ), onesL (bumpZeroL L) = onesL L
  | [] => rfl
  | (.Z00, _) :: r => by simp [bumpZeroL, onesL, onesL_bumpZeroL r]
  | (.W01, _) :: r => by simp [bumpZeroL, onesL, onesL_pushW001_zero]
  | (.W001, d) :: r => by simp [bumpZeroL, onesL, onesL_peelW001]; omega
  | (.D011, _) :: r => rfl
  | (.D0011, _) :: r => rfl

private theorem onesL_peelZeroL_eq0 :
    ∀ {L : List (TokL × ℕ)}, (peelZeroL L).1 = 0 → onesL (peelZeroL L).2 = onesL L
  | [], _ => rfl
  | (.Z00, _) :: r, _ => by simp [peelZeroL, onesL, onesL_bumpZeroL]
  | (.W001, d) :: r, _ => by simp [peelZeroL, onesL, onesL_peelW001]; omega
  | (.D0011, _) :: r, _ => rfl
  | (.W01, _) :: _, h => nomatch h
  | (.D011, _) :: _, h => nomatch h

def all2L : List (TokL × ℕ) → Bool
  | [] => true
  | (.W001, _) :: r1 => all2L r1
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => all2L r3
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, _) :: r4 => all2L r4
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 => all2L ((.Z00, d4) :: r4)
  | _ => false

def kAfterAll2 : ℕ → List (TokL × ℕ) → ℕ
  | k, [] => k
  | k, (.W001, d) :: r1 => kAfterAll2 (k + d + 1) r1
  | k, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => kAfterAll2 (k + 2) r3
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4 => kAfterAll2 (k + d3 + 3) r4
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 =>
      kAfterAll2 (k + 2) ((.Z00, d4) :: r4)
  | k, _ => k

def dropAll2 : ℕ → List (TokL × ℕ) → ℕ
  | _, [] => 0
  | k, (.W001, d) :: r1 => dropAll2 (k + d + 1) r1
  | k, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => 8 * (2 ^ k) + dropAll2 (k + 2) r3
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4 =>
      24 * (2 ^ k) + dropAll2 (k + d3 + 3) r4
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 =>
      24 * (2 ^ k) + dropAll2 (k + 2) ((.Z00, d4) :: r4)
  | _, _ => 0

def okAll2Core (k c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  decide (2 * kAfterAll2 k L + 3 ≤ b) &&
  decide (dropAll2 k L < c) &&
  decide (c + 8 * (2 ^ kAfterAll2 k L) ≤ dropAll2 k L + 4 * (2 ^ ((b - 1) / 2)))

private theorem okAll2Core_iff (k c b : ℕ) (L : List (TokL × ℕ)) :
    okAll2Core k c b L = true ↔
      (2 * kAfterAll2 k L + 3 ≤ b ∧ dropAll2 k L < c) ∧
      c + 8 * (2 ^ kAfterAll2 k L) ≤ dropAll2 k L + 4 * (2 ^ ((b - 1) / 2)) := by
  simp only [okAll2Core, Bool.and_eq_true, decide_eq_true_eq]

def okElOnes (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0 : ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | o_fuel + 1, k, c, b, L =>
      if c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1 then false
      else
        match L with
        | [] =>
            if okAll2Core k c b [] then true
            else if (c = 3 || c = 7) && decide (2 * k + 3 ≤ b) then
              fnBr c b (pushZerosL (3 * k + 2) [(.W01, 0)])
            else false
        | (.W001, d0) :: rest =>
            okElOnes fnBr fnAl0 fnZ o_fuel (k + d0 + 1) c b rest
        | (.D011, _) :: _ => true
        | (.W01, _) :: [] =>
            if !(decide (2 * k + 3 ≤ b)) then false
            else if okAll2Core (k + 1) c b [] then true
            else if (c = 3 || c = 7) && decide (2 * (k + 1) + 3 ≤ b) then
              fnBr c b (pushZerosL (3 * (k + 1) + 2) [(.W01, 0)])
            else false
        | (.W01, _) :: g :: gs =>
            if !(decide (2 * k + 3 ≤ b)) then false
            else
              let p := peelZeroL (g :: gs)
              if p.1 = 0 then okElOnes fnBr fnAl0 fnZ o_fuel (k + 1) c b p.2
              else if p.1 = 1 then fnAl0 (3 * k + 3) c b p.2
              else false
        | (.D0011, _) :: rest =>
            decide (2 * k + 3 ≤ b) && fnAl0 (3 * k + 3) c b rest
        | (.Z00, d0) :: rest =>
            match rest with
            | [] => false
            | g :: gs =>
                if all2L ((.Z00, d0) :: g :: gs) && decide (dropAll2 k ((.Z00, d0) :: g :: gs)
                  < c) then
                  okAll2Core k c b ((.Z00, d0) :: g :: gs)
                else if c = 3 || c = 7 then
                  if decide (2 * k + 3 ≤ b) then
                    let p := peelZeroL (g :: gs)
                    if p.1 = 0 then
                      fnBr c b (pushZerosL (3 * k + 2) ((.W01, 0) :: p.2))
                    else if p.1 = 1 then
                      fnBr c b (pushZerosL (3 * k + 2) ((.D011, 0) :: p.2))
                    else false
                  else false
                else if decide (11 ≤ c) && decide (2 * k + 3 ≤ b) then
                  let p := peelZeroL (g :: gs)
                  if p.1 = 0 then
                    fnZ (c - 8) b (pushZerosL (3 * k + 1) ((.W01, 0) :: p.2))
                  else if p.1 = 1 then
                    fnZ (c - 8) b (pushZerosL (3 * k + 1) ((.D011, 0) :: p.2))
                  else false
                else false

def okElC (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0 : ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | c_fuel + 1, k, c, b, L =>
      okElOnes fnBr fnAl0 (fun c' b' L' => okElC fnBr fnAl0 c_fuel 0 c' b' L')
        (onesL L + 1) k c b L

def okAl0Fuel (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | al_fuel + 1, dR, c, b, L =>
      if c = 0 || c % 2 = 0 || b < 5 || b % 2 ≠ 1 then false
      else
        let fnAl0Next := okAl0Fuel fnBr al_fuel
        let fnElNext := fun c' b' L' => okElC fnBr fnAl0Next (c' / 8 + 1) 0 c' b' L'
        let p := peelZeroL L
        if c = 1 then
          if dR ≠ 0 then false
          else
            let tot := p.1 + b + 2
            let q := tot / 2
            let c_o := (2 ^ q) - 1
            let b_o := 2 * q + 1
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && fnElNext c_o b_o p.2
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    fnElNext (2 * c_o - 3) (b_o + 2) []
              | f_hd :: r_tl => fnAl0Next 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2
        else if c % 4 = 1 then
          if dR ≠ 0 || b < 7 then false
          else
            let tot := p.1 + 2
            let q_s := tot / 2
            let c_o := (2 ^ q_s) * (c - 1) - 1
            let b_o := b + 2 * q_s
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && fnElNext c_o b_o p.2
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    fnElNext (2 * c_o - 3) (b_o + 2) []
              | f_hd :: r_tl => fnAl0Next 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2
        else
          if 0 < dR && b < 7 then false
          else
            let tot := dR + p.1 + 4
            let q := tot / 2
            let c_o := (2 ^ q) * ((c - 1) / 2) - 1
            let b_o := b + 2 * q - 2
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && fnElNext c_o b_o p.2
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    fnElNext (2 * c_o - 3) (b_o + 2) []
              | f_hd :: r_tl => fnAl0Next 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2

def okAl0Ar (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (dR c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okAl0Fuel fnBr (dR + lMeasure L + 1) dR c b L

def okElAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (k c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okElC fnBr (okAl0Ar fnBr) (c / 8 + 1) k c b L

def okBrAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  if c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1 then false
  else if c = 3 then
    let j := (b - 5) / 2
    okElAr fnBr 0 ((2 ^ (j + 2)) - 1) b L
  else
    okAl0Ar fnBr 0 ((c - 5) / 2) (b - 2) L

def fnBrOfAr : ℕ → (ℕ → ℕ → List (TokL × ℕ) → Bool)
  | 0 => fun _ _ _ => false
  | ar + 1 => okBrAr (fnBrOfAr ar)

def okBr (c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okBrAr (fnBrOfAr ar) c b L

def okAl0 (dR c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okAl0Ar (fnBrOfAr ar) dR c b L

def okEl (k c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okElAr (fnBrOfAr ar) k c b L

private theorem okElOnes_congr_indep
    (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0_1 fnAl0_2 : ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ_1 fnZ_2 : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ∀ (o1 o2 k c b : ℕ) (L : List (TokL × ℕ)),
      onesL L < o1 → onesL L < o2 →
      (∀ dR' c' b' L', dR' + lMeasure L' < 3 * k + lMeasure L →
        fnAl0_1 dR' c' b' L' = fnAl0_2 dR' c' b' L') →
      (∀ c' b' L', c' + 8 ≤ c → lMeasure L' ≤ 3 * k + lMeasure L →
        fnZ_1 c' b' L' = fnZ_2 c' b' L') →
      okElOnes fnBr fnAl0_1 fnZ_1 o1 k c b L = okElOnes fnBr fnAl0_2 fnZ_2 o2 k c b L
  | 0, _, _, _, _, _, ho1, _, _, _ => absurd ho1 (by omega)
  | _ + 1, 0, _, _, _, _, _, ho2, _, _ => absurd ho2 (by omega)
  | o1 + 1, o2 + 1, k, c, b, L, ho1, ho2, hAl0, hZ => by
      dsimp only [okElOnes]
      by_cases hbad : (c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1) = true
      · rw [ite_eq_left hbad, ite_eq_left hbad]
      · rw [ite_eq_right hbad, ite_eq_right hbad]
        cases L with
        | nil => rfl
        | cons f rest =>
            rcases f with ⟨t, d0⟩
            cases t with
            | D011 => rfl
            | W001 =>
                dsimp only
                have hl : 3 * (k + d0 + 1) + lMeasure rest =
                    3 * k + lMeasure ((.W001, d0) :: rest) := by simp [lMeasure]; omega
                exact okElOnes_congr_indep fnBr fnAl0_1 fnAl0_2 fnZ_1 fnZ_2
                  o1 o2 (k + d0 + 1) c b rest
                  (by simp [onesL] at ho1; omega)
                  (by simp [onesL] at ho2; omega)
                  (fun dR' c' b' L' hlt => hAl0 dR' c' b' L' (by omega))
                  (fun c' b' L' hc' hle => hZ c' b' L' hc' (by omega))
            | D0011 =>
                dsimp only
                by_cases hkb : decide (2 * k + 3 ≤ b) = true
                · simp only [hkb, Bool.true_and]
                  exact hAl0 (3 * k + 3) c b rest (by simp [lMeasure]; omega)
                · simp only [Bool.not_eq_true] at hkb
                  simp only [hkb, Bool.false_and]
            | W01 =>
                cases rest with
                | nil => rfl
                | cons g gs =>
                    dsimp only
                    by_cases hkb : (!(decide (2 * k + 3 ≤ b))) = true
                    · rw [ite_eq_left hkb, ite_eq_left hkb]
                    · rw [ite_eq_right hkb, ite_eq_right hkb]
                      by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
                      · rw [ite_eq_left hp0, ite_eq_left hp0]
                        have hones := onesL_peelZeroL_eq0 hp0
                        have hp_lt := lMeasure_peelZeroL_lt (L := g :: gs) (fun hc => nomatch hc)
                        have hl : 3 * (k + 1) + lMeasure (peelZeroL (g :: gs)).2 ≤
                            3 * k + lMeasure ((.W01, d0) :: g :: gs) := by
                          simp [lMeasure]; omega
                        exact okElOnes_congr_indep fnBr fnAl0_1 fnAl0_2 fnZ_1 fnZ_2
                          o1 o2 (k + 1) c b (peelZeroL (g :: gs)).2
                          (by simp [onesL] at ho1; omega)
                          (by simp [onesL] at ho2; omega)
                          (fun dR' c' b' L' hlt => hAl0 dR' c' b' L' (by omega))
                          (fun c' b' L' hc' hle => hZ c' b' L' hc' (by omega))
                      · rw [ite_eq_right hp0, ite_eq_right hp0]
                        by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
                        · rw [ite_eq_left hp1, ite_eq_left hp1]
                          have hp_eq1 := lMeasure_peelZeroL_eq1 hp1
                          exact hAl0 (3 * k + 3) c b (peelZeroL (g :: gs)).2
                            (by simp [lMeasure]; omega)
                        · rw [ite_eq_right hp1, ite_eq_right hp1]
            | Z00 =>
                cases rest with
                | nil => rfl
                | cons g gs =>
                    dsimp only
                    by_cases hall : (all2L ((.Z00, d0) :: g :: gs) &&
                        decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c)) = true
                    · rw [ite_eq_left hall, ite_eq_left hall]
                    · rw [ite_eq_right hall, ite_eq_right hall]
                      by_cases hc37 : (c = 3 || c = 7 : Bool) = true
                      · rw [ite_eq_left hc37, ite_eq_left hc37]
                      · rw [ite_eq_right hc37, ite_eq_right hc37]
                        by_cases h11 : (decide (11 ≤ c) && decide (2 * k + 3 ≤ b)) = true
                        · rw [ite_eq_left h11, ite_eq_left h11]
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at h11
                          by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
                          · rw [ite_eq_left hp0, ite_eq_left hp0]
                            have hp_lt := lMeasure_peelZeroL_lt (L := g :: gs) (fun hc =>
                              nomatch hc)
                            have hpush := lMeasure_pushZerosL_le (3 * k + 1)
                              ((.W01, 0) :: (peelZeroL (g :: gs)).2)
                            exact hZ (c - 8) b _ (by omega) (by simp [lMeasure] at hpush ⊢; omega)
                          · rw [ite_eq_right hp0, ite_eq_right hp0]
                            by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
                            · rw [ite_eq_left hp1, ite_eq_left hp1]
                              have hp_eq1 := lMeasure_peelZeroL_eq1 hp1
                              have hpush := lMeasure_pushZerosL_le (3 * k + 1)
                                ((.D011, 0) :: (peelZeroL (g :: gs)).2)
                              exact hZ (c - 8) b _ (by omega) (by simp [lMeasure] at hpush ⊢; omega)
                            · rw [ite_eq_right hp1, ite_eq_right hp1]
                        · rw [ite_eq_right h11, ite_eq_right h11]

private theorem okElC_congr_indep
    (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0_1 fnAl0_2 : ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ∀ (cf1 cf2 k c b : ℕ) (L : List (TokL × ℕ)),
      c / 8 < cf1 → c / 8 < cf2 →
      (∀ dR' c' b' L', dR' + lMeasure L' < 3 * k + lMeasure L →
        fnAl0_1 dR' c' b' L' = fnAl0_2 dR' c' b' L') →
      okElC fnBr fnAl0_1 cf1 k c b L = okElC fnBr fnAl0_2 cf2 k c b L
  | 0, _, _, _, _, _, hcf1, _, _ => absurd hcf1 (by omega)
  | _ + 1, 0, _, _, _, _, _, hcf2, _ => absurd hcf2 (by omega)
  | cf1 + 1, cf2 + 1, k, c, b, L, hcf1, hcf2, hAl0 => by
      dsimp only [okElC]
      exact okElOnes_congr_indep fnBr fnAl0_1 fnAl0_2 _ _
        (onesL L + 1) (onesL L + 1) k c b L (by omega) (by omega) hAl0
        (fun c' b' L' hc' hle =>
          okElC_congr_indep fnBr fnAl0_1 fnAl0_2 cf1 cf2 0 c' b' L'
            (by omega) (by omega)
            (fun dR'' c'' b'' L'' hlt => hAl0 dR'' c'' b'' L'' (by omega)))

private theorem okAl0Fuel_indep
    (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ∀ (af1 af2 dR c b : ℕ) (L : List (TokL × ℕ)),
      dR + lMeasure L < af1 → dR + lMeasure L < af2 →
      okAl0Fuel fnBr af1 dR c b L = okAl0Fuel fnBr af2 dR c b L
  | 0, _, _, _, _, _, haf1, _ => absurd haf1 (by omega)
  | _ + 1, 0, _, _, _, _, _, haf2 => absurd haf2 (by omega)
  | af1 + 1, af2 + 1, dR, c, b, L, haf1, haf2 => by
      dsimp only [okAl0Fuel]
      by_cases hbad : (c = 0 || c % 2 = 0 || b < 5 || b % 2 ≠ 1) = true
      · rw [ite_eq_left hbad, ite_eq_left hbad]
      · rw [ite_eq_right hbad, ite_eq_right hbad]
        have hp_le := lMeasure_peelZeroL_le L
        have hEl_p2 : ∀ c' b',
            okElC fnBr (okAl0Fuel fnBr af1) (c' / 8 + 1) 0 c' b' (peelZeroL L).2 =
            okElC fnBr (okAl0Fuel fnBr af2) (c' / 8 + 1) 0 c' b' (peelZeroL L).2 :=
          fun c' b' => okElC_congr_indep fnBr _ _ _ _ 0 c' b' (peelZeroL L).2
            (by omega) (by omega)
            (fun dR'' c'' b'' L'' hlt =>
              okAl0Fuel_indep fnBr af1 af2 dR'' c'' b'' L'' (by omega) (by omega))
        have hEl_nil : ∀ afA afB c' b',
            okElC fnBr (okAl0Fuel fnBr afA) (c' / 8 + 1) 0 c' b' [] =
            okElC fnBr (okAl0Fuel fnBr afB) (c' / 8 + 1) 0 c' b' [] :=
          fun _ _ c' b' => okElC_congr_indep fnBr _ _ _ _ 0 c' b' []
            (by omega) (by omega)
            (fun _ _ _ L'' hlt => by simp [lMeasure] at hlt)
        have hAl0_cons : ∀ c' b' f_hd r_tl, L = f_hd :: r_tl →
            okAl0Fuel fnBr af1 0 c' b' (peelZeroL (f_hd :: r_tl)).2 =
            okAl0Fuel fnBr af2 0 c' b' (peelZeroL (f_hd :: r_tl)).2 := by
          intro c' b' f_hd r_tl hL
          have hp_lt := lMeasure_peelZeroL_lt (L := f_hd :: r_tl) (fun hc => nomatch hc)
          subst hL
          exact okAl0Fuel_indep fnBr af1 af2 0 c' b' (peelZeroL (f_hd :: r_tl)).2
            (by omega) (by omega)
        by_cases hc1 : c = 1
        · rw [ite_eq_left hc1, ite_eq_left hc1]
          by_cases hdR : dR ≠ 0
          · rw [ite_eq_left hdR, ite_eq_left hdR]
          · rw [ite_eq_right hdR, ite_eq_right hdR]
            by_cases htot : ((peelZeroL L).1 + b + 2) % 2 = 0
            · rw [ite_eq_left htot, ite_eq_left htot, hEl_p2]
            · rw [ite_eq_right htot, ite_eq_right htot]
              cases hL : L with
              | nil => dsimp only; rw [hEl_nil af1 af2]
              | cons f_hd r_tl => dsimp only; exact hAl0_cons _ _ f_hd r_tl hL
        · rw [ite_eq_right hc1, ite_eq_right hc1]
          by_cases hcm4 : c % 4 = 1
          · rw [ite_eq_left hcm4, ite_eq_left hcm4]
            by_cases hdb : (dR ≠ 0 || b < 7) = true
            · rw [ite_eq_left hdb, ite_eq_left hdb]
            · rw [ite_eq_right hdb, ite_eq_right hdb]
              by_cases htot : ((peelZeroL L).1 + 2) % 2 = 0
              · rw [ite_eq_left htot, ite_eq_left htot, hEl_p2]
              · rw [ite_eq_right htot, ite_eq_right htot]
                cases hL : L with
                | nil => dsimp only; rw [hEl_nil af1 af2]
                | cons f_hd r_tl => dsimp only; exact hAl0_cons _ _ f_hd r_tl hL
          · rw [ite_eq_right hcm4, ite_eq_right hcm4]
            by_cases hdb : (0 < dR && b < 7) = true
            · rw [ite_eq_left hdb, ite_eq_left hdb]
            · rw [ite_eq_right hdb, ite_eq_right hdb]
              by_cases htot : (dR + (peelZeroL L).1 + 4) % 2 = 0
              · rw [ite_eq_left htot, ite_eq_left htot, hEl_p2]
              · rw [ite_eq_right htot, ite_eq_right htot]
                cases hL : L with
                | nil => dsimp only; rw [hEl_nil af1 af2]
                | cons f_hd r_tl => dsimp only; exact hAl0_cons _ _ f_hd r_tl hL

private theorem okBr_eq (c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) :
    okBr c b L ar =
      if c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1 then false
      else if c = 3 then
        let j := (b - 5) / 2
        okEl 0 ((2 ^ (j + 2)) - 1) b L ar
      else
        okAl0 0 ((c - 5) / 2) (b - 2) L ar := rfl

private theorem okAl0_eq (dR c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) :
    okAl0 dR c b L ar =
      if c = 0 || c % 2 = 0 || b < 5 || b % 2 ≠ 1 then false
      else
        let p := peelZeroL L
        if c = 1 then
          if dR ≠ 0 then false
          else
            let tot := p.1 + b + 2
            let q := tot / 2
            let c_o := (2 ^ q) - 1
            let b_o := 2 * q + 1
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && okEl 0 c_o b_o p.2 ar
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    okEl 0 (2 * c_o - 3) (b_o + 2) [] ar
              | f_hd :: r_tl => okAl0 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2 ar
        else if c % 4 = 1 then
          if dR ≠ 0 || b < 7 then false
          else
            let tot := p.1 + 2
            let q_s := tot / 2
            let c_o := (2 ^ q_s) * (c - 1) - 1
            let b_o := b + 2 * q_s
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && okEl 0 c_o b_o p.2 ar
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    okEl 0 (2 * c_o - 3) (b_o + 2) [] ar
              | f_hd :: r_tl => okAl0 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2 ar
        else
          if 0 < dR && b < 7 then false
          else
            let tot := dR + p.1 + 4
            let q := tot / 2
            let c_o := (2 ^ q) * ((c - 1) / 2) - 1
            let b_o := b + 2 * q - 2
            if tot % 2 = 0 then
              decide (7 ≤ b_o) && okEl 0 c_o b_o p.2 ar
            else
              match L with
              | [] =>
                  decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
                    okEl 0 (2 * c_o - 3) (b_o + 2) [] ar
              | f_hd :: r_tl => okAl0 0 c_o b_o (peelZeroL (f_hd :: r_tl)).2 ar := by
  conv_lhs => unfold okAl0 okAl0Ar okAl0Fuel; dsimp only
  by_cases hbad : (c = 0 || c % 2 = 0 || b < 5 || b % 2 ≠ 1) = true
  · rw [ite_eq_left hbad, ite_eq_left hbad]
  · rw [ite_eq_right hbad, ite_eq_right hbad]
    have hp_le := lMeasure_peelZeroL_le L
    have hEl_p2 : ∀ c' b',
        okElC (fnBrOfAr ar) (okAl0Fuel (fnBrOfAr ar) (dR + lMeasure L)) (c' / 8 + 1) 0 c' b'
          (peelZeroL L).2 =
        okEl 0 c' b' (peelZeroL L).2 ar :=
      fun c' b' => okElC_congr_indep (fnBrOfAr ar) _ _ _ _ 0 c' b' (peelZeroL L).2
        (by omega) (by omega)
        (fun dR'' c'' b'' L'' hlt =>
          okAl0Fuel_indep (fnBrOfAr ar) (dR + lMeasure L) (dR'' + lMeasure L'' + 1) dR'' c'' b'' L''
            (by omega) (by omega))
    have hEl_nil : ∀ afA c' b',
        okElC (fnBrOfAr ar) (okAl0Fuel (fnBrOfAr ar) afA) (c' / 8 + 1) 0 c' b' [] =
        okEl 0 c' b' [] ar :=
      fun _ c' b' => okElC_congr_indep (fnBrOfAr ar) _ _ _ _ 0 c' b' []
        (by omega) (by omega)
        (fun _ _ _ L'' hlt => by simp [lMeasure] at hlt)
    have hAl0_cons : ∀ c' b' f_hd r_tl,
        okAl0Fuel (fnBrOfAr ar) (dR + lMeasure (f_hd :: r_tl)) 0 c' b' (peelZeroL (f_hd :: r_tl)).2
          =
        okAl0 0 c' b' (peelZeroL (f_hd :: r_tl)).2 ar := by
      intro c' b' f_hd r_tl
      have hp_lt := lMeasure_peelZeroL_lt (L := f_hd :: r_tl) (fun hc => nomatch hc)
      exact okAl0Fuel_indep (fnBrOfAr ar) _ _ 0 c' b' (peelZeroL (f_hd :: r_tl)).2
        (by omega) (by omega)
    by_cases hc1 : c = 1
    · rw [ite_eq_left hc1, ite_eq_left hc1]
      by_cases hdR : dR ≠ 0
      · rw [ite_eq_left hdR, ite_eq_left hdR]
      · rw [ite_eq_right hdR, ite_eq_right hdR]
        by_cases htot : ((peelZeroL L).1 + b + 2) % 2 = 0
        · rw [ite_eq_left htot, ite_eq_left htot, hEl_p2]
        · rw [ite_eq_right htot, ite_eq_right htot]
          cases L with
          | nil => dsimp only; rw [hEl_nil]
          | cons f_hd r_tl => dsimp only; exact hAl0_cons _ _ f_hd r_tl
    · rw [ite_eq_right hc1, ite_eq_right hc1]
      by_cases hcm4 : c % 4 = 1
      · rw [ite_eq_left hcm4, ite_eq_left hcm4]
        by_cases hdb : (dR ≠ 0 || b < 7) = true
        · rw [ite_eq_left hdb, ite_eq_left hdb]
        · rw [ite_eq_right hdb, ite_eq_right hdb]
          by_cases htot : ((peelZeroL L).1 + 2) % 2 = 0
          · rw [ite_eq_left htot, ite_eq_left htot, hEl_p2]
          · rw [ite_eq_right htot, ite_eq_right htot]
            cases L with
            | nil => dsimp only; rw [hEl_nil]
            | cons f_hd r_tl => dsimp only; exact hAl0_cons _ _ f_hd r_tl
      · rw [ite_eq_right hcm4, ite_eq_right hcm4]
        by_cases hdb : (0 < dR && b < 7) = true
        · rw [ite_eq_left hdb, ite_eq_left hdb]
        · rw [ite_eq_right hdb, ite_eq_right hdb]
          by_cases htot : (dR + (peelZeroL L).1 + 4) % 2 = 0
          · rw [ite_eq_left htot, ite_eq_left htot, hEl_p2]
          · rw [ite_eq_right htot, ite_eq_right htot]
            cases L with
            | nil => dsimp only; rw [hEl_nil]
            | cons f_hd r_tl => dsimp only; exact hAl0_cons _ _ f_hd r_tl

private theorem okEl_eq (k c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) :
    okEl k c b L ar =
      if c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1 then false
      else
        match L with
        | [] =>
            if okAll2Core k c b [] then true
            else if 1 ≤ ar && (c = 3 || c = 7) && decide (2 * k + 3 ≤ b) then
              okBr c b (pushZerosL (3 * k + 2) [(.W01, 0)]) (ar - 1)
            else false
        | (.W001, d0) :: rest => okEl (k + d0 + 1) c b rest ar
        | (.D011, _) :: _ => true
        | (.W01, _) :: [] =>
            if !(decide (2 * k + 3 ≤ b)) then false
            else if okAll2Core (k + 1) c b [] then true
            else if 1 ≤ ar && (c = 3 || c = 7) && decide (2 * (k + 1) + 3 ≤ b) then
              okBr c b (pushZerosL (3 * (k + 1) + 2) [(.W01, 0)]) (ar - 1)
            else false
        | (.W01, _) :: g :: gs =>
            if !(decide (2 * k + 3 ≤ b)) then false
            else
              let p := peelZeroL (g :: gs)
              if p.1 = 0 then okEl (k + 1) c b p.2 ar
              else if p.1 = 1 then okAl0 (3 * k + 3) c b p.2 ar
              else false
        | (.D0011, _) :: rest =>
            decide (2 * k + 3 ≤ b) && okAl0 (3 * k + 3) c b rest ar
        | (.Z00, d0) :: rest =>
            match rest with
            | [] => false
            | g :: gs =>
                if all2L ((.Z00, d0) :: g :: gs) && decide (dropAll2 k ((.Z00, d0) :: g :: gs)
                  < c) then
                  okAll2Core k c b ((.Z00, d0) :: g :: gs)
                else if c = 3 || c = 7 then
                  if 1 ≤ ar && decide (2 * k + 3 ≤ b) then
                    let p := peelZeroL (g :: gs)
                    if p.1 = 0 then
                      okBr c b (pushZerosL (3 * k + 2) ((.W01, 0) :: p.2)) (ar - 1)
                    else if p.1 = 1 then
                      okBr c b (pushZerosL (3 * k + 2) ((.D011, 0) :: p.2)) (ar - 1)
                    else false
                  else false
                else if decide (11 ≤ c) && decide (2 * k + 3 ≤ b) then
                  let p := peelZeroL (g :: gs)
                  if p.1 = 0 then
                    okEl 0 (c - 8) b (pushZerosL (3 * k + 1) ((.W01, 0) :: p.2)) ar
                  else if p.1 = 1 then
                    okEl 0 (c - 8) b (pushZerosL (3 * k + 1) ((.D011, 0) :: p.2)) ar
                  else false
                else false := by
  conv_lhs => unfold okEl okElAr okElC okElOnes
  by_cases hbad : (c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1) = true
  · rw [ite_eq_left hbad, ite_eq_left hbad]
  · rw [ite_eq_right hbad, ite_eq_right hbad]
    cases L with
    | nil =>
        dsimp only
        by_cases hcore : okAll2Core k c b [] = true
        · rw [ite_eq_left hcore, ite_eq_left hcore]
        · rw [ite_eq_right hcore, ite_eq_right hcore]
          cases ar <;> simp [fnBrOfAr, okBr, Bool.and_assoc]
    | cons f rest =>
        rcases f with ⟨t, d0⟩
        cases t with
        | D011 => rfl
        | D0011 => rfl
        | W001 =>
            dsimp only
            exact okElOnes_congr_indep (fnBrOfAr ar) (okAl0Ar (fnBrOfAr ar)) (okAl0Ar (fnBrOfAr ar))
              _ _ (onesL ((.W001, d0) :: rest)) (onesL rest + 1) (k + d0 + 1) c b rest
              (by simp [onesL]) (by omega)
              (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        | W01 =>
            cases rest with
            | nil =>
                dsimp only
                by_cases hkb : (!(decide (2 * k + 3 ≤ b))) = true
                · rw [ite_eq_left hkb, ite_eq_left hkb]
                · rw [ite_eq_right hkb, ite_eq_right hkb]
                  by_cases hcore : okAll2Core (k + 1) c b [] = true
                  · rw [ite_eq_left hcore, ite_eq_left hcore]
                  · rw [ite_eq_right hcore, ite_eq_right hcore]
                    cases ar <;> simp [fnBrOfAr, okBr, Bool.and_assoc]
            | cons g gs =>
                dsimp only
                by_cases hkb : (!(decide (2 * k + 3 ≤ b))) = true
                · rw [ite_eq_left hkb, ite_eq_left hkb]
                · rw [ite_eq_right hkb, ite_eq_right hkb]
                  by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
                  · rw [ite_eq_left hp0, ite_eq_left hp0]
                    have hones := onesL_peelZeroL_eq0 hp0
                    exact okElOnes_congr_indep (fnBrOfAr ar) (okAl0Ar (fnBrOfAr ar))
                      (okAl0Ar (fnBrOfAr ar))
                      _ _ (onesL ((.W01, d0) :: g :: gs)) (onesL (peelZeroL (g :: gs)).2 + 1)
                      (k + 1) c b (peelZeroL (g :: gs)).2
                      (by simp [onesL]; omega) (by omega)
                      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
                  · rw [ite_eq_right hp0, ite_eq_right hp0]; rfl
        | Z00 =>
            cases rest with
            | nil => rfl
            | cons g gs =>
                dsimp only
                by_cases hall : (all2L ((.Z00, d0) :: g :: gs) &&
                    decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c)) = true
                · rw [ite_eq_left hall, ite_eq_left hall]
                · rw [ite_eq_right hall, ite_eq_right hall]
                  by_cases hc37 : (c = 3 || c = 7 : Bool) = true
                  · rw [ite_eq_left hc37, ite_eq_left hc37]
                    cases ar <;> simp [fnBrOfAr, okBr]
                  · rw [ite_eq_right hc37, ite_eq_right hc37]
                    by_cases h11 : (decide (11 ≤ c) && decide (2 * k + 3 ≤ b)) = true
                    · rw [ite_eq_left h11, ite_eq_left h11]
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at h11
                      by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
                      · rw [ite_eq_left hp0, ite_eq_left hp0]
                        exact okElC_congr_indep (fnBrOfAr ar) (okAl0Ar (fnBrOfAr ar))
                          (okAl0Ar (fnBrOfAr ar))
                          (c / 8) ((c - 8) / 8 + 1) 0 (c - 8) b _ (by omega) (by omega)
                          (fun _ _ _ _ _ => rfl)
                      · rw [ite_eq_right hp0, ite_eq_right hp0]
                        by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
                        · rw [ite_eq_left hp1, ite_eq_left hp1]
                          exact okElC_congr_indep (fnBrOfAr ar) (okAl0Ar (fnBrOfAr ar))
                            (okAl0Ar (fnBrOfAr ar))
                            (c / 8) ((c - 8) / 8 + 1) 0 (c - 8) b _ (by omega) (by omega)
                            (fun _ _ _ _ _ => rfl)
                        · rw [ite_eq_right hp1, ite_eq_right hp1]
                    · rw [ite_eq_right h11, ite_eq_right h11]

private theorem guard_el_false {c b : ℕ}
    (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3) (hb7 : 7 ≤ b) (hbodd : b % 2 = 1) :
    (c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

private theorem guard_al0_false {c b : ℕ}
    (_hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    (c = 0 || c % 2 = 0 || b < 5 || b % 2 ≠ 1) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

private theorem guard_not37 {c : ℕ} (hc11 : 11 ≤ c) :
    (c = 3 || c = 7) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

private theorem cond11_true {k c b : ℕ} (hc11 : 11 ≤ c) (hkb : 2 * k + 3 ≤ b) :
    (decide (11 ≤ c) && decide (2 * k + 3 ≤ b)) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc11, hkb⟩

private theorem okEl_z00_drain0_eq (k c b d0 : ℕ) {rest : List (TokL × ℕ)} (ar : ℕ)
    (hne : rest ≠ [])
    (hno_short : (all2L ((.Z00, d0) :: rest) && decide (dropAll2 k ((.Z00, d0) :: rest) < c))
      = false)
    (hc11 : 11 ≤ c) (hcm4 : c % 4 = 3) (hb7 : 7 ≤ b) (hbodd : b % 2 = 1)
    (hkb : 2 * k + 3 ≤ b) (hp0 : (peelZeroL rest).1 = 0) :
    okEl k c b ((.Z00, d0) :: rest) ar =
      okEl 0 (c - 8) b (pushZerosL (3 * k + 1) ((.W01, 0) :: (peelZeroL rest).2)) ar := by
  have hc3 : 3 ≤ c := Nat.le_trans (by decide) hc11
  cases rest with
  | nil => exact absurd rfl hne
  | cons g gs =>
      have hbad := guard_el_false hc3 hcm4 hb7 hbodd
      have h37 := guard_not37 hc11
      have hc11b := cond11_true hc11 hkb
      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
      dsimp only
      rw [hno_short, ite_eq_right Bool.false_ne_true, h37, ite_eq_right Bool.false_ne_true,
        hc11b, ite_eq_left rfl, ite_eq_left hp0]

private theorem okEl_z00_drain1_eq (k c b d0 : ℕ) {rest : List (TokL × ℕ)} (ar : ℕ)
    (hne : rest ≠ [])
    (hno_short : (all2L ((.Z00, d0) :: rest) && decide (dropAll2 k ((.Z00, d0) :: rest) < c))
      = false)
    (hc11 : 11 ≤ c) (hcm4 : c % 4 = 3) (hb7 : 7 ≤ b) (hbodd : b % 2 = 1)
    (hkb : 2 * k + 3 ≤ b) (hp1 : (peelZeroL rest).1 = 1) :
    okEl k c b ((.Z00, d0) :: rest) ar =
      okEl 0 (c - 8) b (pushZerosL (3 * k + 1) ((.D011, 0) :: (peelZeroL rest).2)) ar := by
  have hc3 : 3 ≤ c := Nat.le_trans (by decide) hc11
  cases rest with
  | nil => exact absurd rfl hne
  | cons g gs =>
      have hbad := guard_el_false hc3 hcm4 hb7 hbodd
      have h37 := guard_not37 hc11
      have hc11b := cond11_true hc11 hkb
      have hp0_ne : (peelZeroL (g :: gs)).1 ≠ 0 := by rw [hp1]; decide
      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
      dsimp only
      rw [hno_short, ite_eq_right Bool.false_ne_true, h37, ite_eq_right Bool.false_ne_true,
        hc11b, ite_eq_left rfl, ite_eq_right hp0_ne, ite_eq_left hp1]

def compSl : List (TokR × ℕ) → ℕ
  | [] => 0
  | [(.O1, _)] => 0
  | (.O01, d) :: rest => (2 ^ (d + 1)) * (compSl rest + 1) - 1
  | (.O1, d) :: rest => (2 ^ ((d + 1) / 2)) * compSl rest

def validSlTail : List (TokR × ℕ) → Bool
  | [(.O1, d)] => decide (d % 2 = 0)
  | (.O1, d) :: f2 :: rest => decide (d % 2 = 1) && validSlTail (f2 :: rest)
  | (.O01, _) :: f2 :: rest => validSlTail (f2 :: rest)
  | _ => false

def validSl0 : List (TokR × ℕ) → Bool
  | (.O01, d0) :: f1 :: rest =>
      validSlTail (f1 :: rest) && decide (5 ≤ stackBitLen specR ((.O01, d0) :: f1 :: rest))
  | _ => false

def validSl1 : List (TokR × ℕ) → Bool
  | (.O01, d0) :: f1 :: rest =>
      decide (1 ≤ d0) && validSlTail (f1 :: rest) &&
        decide (7 ≤ stackBitLen specR ((.O01, d0) :: f1 :: rest))
  | _ => false

def validStateBool (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  match m with
  | .EL =>
      match R with
      | (.O1, dR) :: xs =>
          decide (dR % 3 = 0) && validSl1 xs &&
            okEl (dR / 3) (compSl xs) (stackBitLen specR xs) L 2
      | _ => false
  | .BR => validSl1 R && okBr (compSl R) (stackBitLen specR R) L 2
  | .AL0 =>
      match R with
      | (.O1, 0) :: xs => validSl0 xs && okAl0 0 (compSl xs) (stackBitLen specR xs) L 2
      | (.O1, dR + 1) :: xs =>
          decide ((dR + 1) % 3 = 0) && validSl1 xs &&
            okAl0 (dR + 1) (compSl xs) (stackBitLen specR xs) L 2
      | _ => false

def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  AnchoredFrames specL s.L ∧ validStateBool s.mode s.L s.R = true


-- ============================================================================
-- 3. Encoding Lemmas & Raw TM Step Soundness
-- ============================================================================

theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

private theorem evalCfg_mk_el (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.EL, rL, rR, L, R⟩ = (eL L) <{{4}} (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_mk_br (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.BR, rL, rR, L, R⟩ = (eL L) {{1}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_mk_al0 (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.AL0, rL, rR, L, R⟩ = (eL L) <{{0}} ([0] +> eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem chkLR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> default))
    (hc : checkHeadRight true true tm n q ls rs q' ls' rs' = true) :
    c₁ [tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound n q ls rs q' ls' rs' default default (fun _ => rfl) (fun _ =>
    rfl) hc

private theorem chk {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight false false tm n q ls rs q' ls' rs' = true) :
    c₁ [tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound (bL := false) (bR := false) n q ls rs q' ls' rs' l r
    (fun h => nomatch h) (fun h => nomatch h) hc

private theorem step1_RL {q q' : Fin 6} {a w : Fin 2}
    (h : tm q a = some (some q', Stmt.write w Dir.left))
    (l r : ListBlank (Fin 2)) :
    (l {{q}}> ([a] +> r)) [tm]⊢^{1} (l <{{q'}} ([w] +> r)) :=
  step_headRight_left h l r

private theorem step1_RR {q q' : Fin 6} {a w : Fin 2}
    (h : tm q a = some (some q', Stmt.write w Dir.right))
    (l r : ListBlank (Fin 2)) :
    (l {{q}}> ([a] +> r)) [tm]⊢^{1} (([w] +> l) {{q'}}> r) :=
  step_headRight_right h l r

private theorem step1_LL {q q' : Fin 6} {a w : Fin 2}
    (h : tm q a = some (some q', Stmt.write w Dir.left))
    (l r : ListBlank (Fin 2)) :
    (([a] +> l) <{{q}} r) [tm]⊢^{1} (l <{{q'}} ([w] +> r)) :=
  step_headLeft_left h l r

private theorem pow_one_snoc (w : List (Fin 2)) (k : ℕ) (r : ListBlank (Fin 2)) :
    (w ^ k) +> (w +> r) = (w ^ (k + 1)) +> r := by
  rw [← append_assoc_blank, list_pow_append_one]

private theorem eR_O1 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.O1, d) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  simp [eR, specR]

private theorem eR_O01 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.O01, d) :: R) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  simp [eR, specR]

private theorem eR_pushO1 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushO1 n R) = (([1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eR_pushO01 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushO01 n R) = (([0, 1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eR_peelO1 :
    ∀ (d : ℕ) (r : List (TokR × ℕ)), [1] +> eR (peelO1 d r) = eR ((.O1, d) :: r)
  | 0, r => by simp [peelO1, eR, specR]
  | d + 1, r => by simp only [peelO1, eR_O1]; rfl

private theorem eR_peelO01 :
    ∀ (d : ℕ) (r : List (TokR × ℕ)), [0, 1] +> eR (peelO01 d r) = eR ((.O01, d) :: r)
  | 0, r => by simp [peelO01, eR, specR]
  | d + 1, r => by simp only [peelO01, eR_O01]; rfl

private theorem alt10_one_eq_one_alt01 :
    ∀ (q : ℕ) (r : ListBlank (Fin 2)),
      (([1, 0] : List (Fin 2)) ^ q) +> ([1] +> r) =
        [1] +> ((([0, 1] : List (Fin 2)) ^ q) +> r)
  | 0, r => rfl
  | q + 1, r => by
      change [1, 0] +> ((([1, 0] : List (Fin 2)) ^ q) +> ([1] +> r)) =
        [1] +> ([0, 1] +> ((([0, 1] : List (Fin 2)) ^ q) +> r))
      rw [alt10_one_eq_one_alt01 q r]
      rfl

private theorem eR_push10sR {q : ℕ} (hq : 1 ≤ q) (d0 : ℕ) (r0 : List (TokR × ℕ)) :
    eR (push10sR q ((.O1, d0) :: r0)) =
      (([1, 0] : List (Fin 2)) ^ q) +> eR ((.O1, d0) :: r0) := by
  rcases Nat.exists_eq_add_of_le hq with ⟨q', rfl⟩
  rw [Nat.one_add]
  dsimp only [push10sR]
  rw [show q' + 1 - 1 = q' by omega, eR_O1 0, eR_pushO01 q', ← eR_peelO1 d0 r0]
  exact (alt10_one_eq_one_alt01 (q' + 1) (eR (peelO1 d0 r0))).symm

private theorem pow_add_blank (w : List (Fin 2)) (a b : ℕ) (r : ListBlank (Fin 2)) :
    (w ^ a) +> ((w ^ b) +> r) = (w ^ (a + b)) +> r := by
  rw [← append_assoc_blank, ← list_pow_split]

private theorem eR_O1_add3 (dR : ℕ) (xs : List (TokR × ℕ)) :
    ([1, 1, 1] : List (Fin 2)) +> eR ((.O1, dR) :: xs) = eR ((.O1, dR + 3) :: xs) := by
  rw [eR_O1, eR_O1, show ([1, 1, 1] : List (Fin 2)) = ([1] : List (Fin 2)) ^ 3 from rfl,
    pow_add_blank [1] 3 (dR + 1) (eR xs), show 3 + (dR + 1) = dR + 3 + 1 by omega]

private theorem eL_W001 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.W001, d) :: L) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  simp [eL, specL]

private theorem eL_f {t : TokL} (d : ℕ) (L : List (TokL × ℕ)) (ht : specL.stride t = 0 := by
    decide) :
    eL ((t, d) :: L) = specL.word t +> eL L := by
  rw [eL, encHalf_cons, ht, Nat.zero_mul]
  cases t <;> first | contradiction | rfl

private theorem eL_pushW001 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushW001 n L) = (([0, 0, 1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eL_peelW001 :
    ∀ (d : ℕ) (r : List (TokL × ℕ)), [0, 0, 1] +> eL (peelW001 d r) = eL ((.W001, d) :: r)
  | 0, r => by simp [peelW001, eL, specL]
  | d + 1, r => by simp only [peelW001, eL_W001]; rfl

private theorem eL_bumpZeroL : ∀ L : List (TokL × ℕ), eL (bumpZeroL L) = [0] +> eL L
  | [] => by simp [bumpZeroL, eL, specL, ListBlank.cons_zero_default]
  | (.Z00, d) :: rest => by dsimp only [bumpZeroL]; rw [eL_f, eL_bumpZeroL rest, eL_f]; rfl
  | (.W01, d) :: rest => by dsimp only [bumpZeroL]; rw [eL_pushW001 0 rest, eL_f]; rfl
  | (.W001, d) :: rest => by dsimp only [bumpZeroL]; rw [eL_f, eL_f, ← eL_peelW001 d rest]; rfl
  | (.D011, d) :: rest => by dsimp only [bumpZeroL]; rw [eL_f, eL_f]; rfl
  | (.D0011, d) :: rest => by dsimp only [bumpZeroL]; rw [eL_f, eL_f, eL_f]; rfl

private theorem eL_prependZ00 :
    ∀ (q : ℕ) (L : List (TokL × ℕ)),
      eL (prependZ00 q L) = (([0] : List (Fin 2)) ^ (2 * q)) +> eL L
  | 0, L => rfl
  | q + 1, L => by
      rw [prependZ00, eL_f, eL_prependZ00 q L, show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      rfl

private theorem eL_pushZerosL (cnt : ℕ) (L : List (TokL × ℕ)) :
    eL (pushZerosL cnt L) = (([0] : List (Fin 2)) ^ cnt) +> eL L := by
  dsimp only [pushZerosL]
  rw [eL_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd, eL_bumpZeroL, ← append_assoc_blank, list_pow_append_one,
      show 2 * (cnt / 2) + 1 = cnt by omega]
  · rw [ite_eq_right hodd, show 2 * (cnt / 2) = cnt by omega]

private theorem eL_peelZeroL :
    ∀ L : List (TokL × ℕ),
      eL L = [0] +> ((([1] : List (Fin 2)) ^ (peelZeroL L).1) +> eL (peelZeroL L).2)
  | [] => by
      change eL [] = [0] +> eL []
      exact ListBlank.cons_zero_default.symm
  | (.Z00, d) :: rest => by
      change eL ((.Z00, d) :: rest) = [0] +> eL (bumpZeroL rest)
      rw [eL_f, eL_bumpZeroL rest]; rfl
  | (.W001, d) :: rest => by
      change eL ((.W001, d) :: rest) = [0] +> eL ((.W01, 0) :: peelW001 d rest)
      rw [eL_f (t := .W01),
        show ([0] : List (Fin 2)) +> (specL.word .W01 +> eL (peelW001 d rest)) =
          [0, 0, 1] +> eL (peelW001 d rest) from rfl,
        eL_peelW001]
  | (.D0011, d) :: rest => by dsimp only [peelZeroL]; rw [eL_f, eL_f]; rfl
  | (.W01, d) :: rest => by dsimp only [peelZeroL]; rw [eL_f]; rfl
  | (.D011, d) :: rest => by dsimp only [peelZeroL]; rw [eL_f]; rfl

theorem walkOnesB1 :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      (l {{1}}> (([1] : List (Fin 2)) ^ k +> r)) [tm]⊢^{k}
        ((([0] : List (Fin 2)) ^ k +> l) {{1}}> r)
  | 0, l, r => rfl
  | k + 1, l, r => by
      have h1 : (l {{1}}> ([1] +> (([1] : List (Fin 2)) ^ k +> r))) [tm]⊢^{1}
          (([0] +> l) {{1}}> (([1] : List (Fin 2)) ^ k +> r)) :=
        step_headRight_right rfl l _
      have h2 := walkOnesB1 k ([0] +> l) r
      rw [pow_one_snoc [0] k l] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 1 + k = k + 1 by omega] at h12

theorem walkOnesC :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      (([1] +> l) {{2}}> (([1] : List (Fin 2)) ^ k +> r)) [tm]⊢^{5 * k}
        ((([1] : List (Fin 2)) ^ (k + 1) +> l) {{2}}> r)
  | 0, l, r => rfl
  | k + 1, l, r => by
      set r' := ([1] : List (Fin 2)) ^ k +> r
      have h1 : (([1] +> l) {{2}}> ([1] +> r')) [tm]⊢^{5}
          (([1] +> ([1] +> l)) {{2}}> r') :=
        chk 5 2 2 [1] [1] [1, 1] [] l r' rfl rfl (by decide)
      have h2 := walkOnesC k ([1] +> l) r
      rw [pow_one_snoc [1] (k + 1) l] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 5 + 5 * k = 5 * (k + 1) by omega] at h12

theorem walkOnesD :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      (([1, 1] +> l) {{3}}> (([1] : List (Fin 2)) ^ k +> r)) [tm]⊢^{7 * k}
        ((([1] : List (Fin 2)) ^ (k + 2) +> l) {{3}}> r)
  | 0, l, r => rfl
  | k + 1, l, r => by
      set r' := ([1] : List (Fin 2)) ^ k +> r
      have h1 : (([1, 1] +> l) {{3}}> ([1] +> r')) [tm]⊢^{7}
          (([1, 1] +> ([1] +> l)) {{3}}> r') :=
        chk 7 3 3 [1, 1] [1] [1, 1, 1] [] l r' rfl rfl (by decide)
      have h2 := walkOnesD k ([1] +> l) r
      rw [pow_one_snoc [1] (k + 2) l] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 7 + 7 * k = 7 * (k + 1) by omega] at h12

theorem walkPairsE :
    ∀ (q : ℕ) (l r : ListBlank (Fin 2)),
      ((([1] : List (Fin 2)) ^ (2 * q) +> l) <{{4}} r) [tm]⊢^{2 * q}
        (l <{{4}} (([1, 0] : List (Fin 2)) ^ q +> r))
  | 0, l, r => rfl
  | q + 1, l, r => by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      set l' := ([1] : List (Fin 2)) ^ (2 * q) +> l
      have s1 : (([1] +> ([1] +> l')) <{{4}} r) [tm]⊢^{1}
          (([1] +> l') <{{0}} ([0] +> r)) :=
        step_headLeft_left rfl ([1] +> l') r
      have s2 : (([1] +> l') <{{0}} ([0] +> r)) [tm]⊢^{1}
          (l' <{{4}} ([1, 0] +> r)) :=
        step_headLeft_left rfl l' ([0] +> r)
      have h1 : (([1, 1] +> l') <{{4}} r) [tm]⊢^{2}
          (l' <{{4}} ([1, 0] +> r)) :=
        multiStep_trans s1 s2
      have h2 := walkPairsE q l ([1, 0] +> r)
      rw [pow_one_snoc [1, 0] q r] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 2 + 2 * q = (2 * q + 1) + 1 by omega] at h12

theorem sweepElW001 :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      ((([0, 0, 1] : List (Fin 2)) ^ k +> l) <{{4}} r) [tm]⊢^{3 * k}
        (l <{{4}} (([1] : List (Fin 2)) ^ (3 * k) +> r))
  | 0, l, r => rfl
  | k + 1, l, r => by
      set l' := ([0, 0, 1] : List (Fin 2)) ^ k +> l
      have s1 : (([0] +> ([0, 1] +> l')) <{{4}} r) [tm]⊢^{1}
          (([0, 1] +> l') <{{3}} ([1] +> r)) :=
        step_headLeft_left rfl ([0, 1] +> l') r
      have s2 : (([0] +> ([1] +> l')) <{{3}} ([1] +> r)) [tm]⊢^{1}
          (([1] +> l') <{{0}} ([1, 1] +> r)) :=
        step_headLeft_left rfl ([1] +> l') ([1] +> r)
      have s3 : (([1] +> l') <{{0}} ([1, 1] +> r)) [tm]⊢^{1}
          (l' <{{4}} ([1, 1, 1] +> r)) :=
        step_headLeft_left rfl l' ([1, 1] +> r)
      have h1 : (([0, 0, 1] +> l') <{{4}} r) [tm]⊢^{3}
          (l' <{{4}} (([1] : List (Fin 2)) ^ 3 +> r)) :=
        multiStep_trans (multiStep_trans s1 s2) s3
      have h2 := sweepElW001 k l (([1] : List (Fin 2)) ^ 3 +> r)
      rw [← append_assoc_blank, ← list_pow_add, show 3 * k + 3 = 3 * (k + 1) by omega] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 3 + 3 * k = 3 * (k + 1) by omega] at h12

private theorem finishE_raw (m_ones : ℕ) (Lb : List (TokL × ℕ)) (d0 : ℕ) (r0 : List (TokR × ℕ)) :
    ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) <{{4}} eR ((.O1, d0) :: r0))
      [tm]⊢^{m_ones} evalCfg (finishE m_ones Lb ((.O1, d0) :: r0)) := by
  by_cases hm0 : m_ones = 0
  · subst hm0; rfl
  · dsimp only [finishE]
    rw [ite_eq_right hm0]
    set q := m_ones / 2
    set R := (.O1, d0) :: r0
    set R1 := if 1 ≤ q then push10sR q R else R
    have hR1 : eR R1 = (([1, 0] : List (Fin 2)) ^ q) +> eR R := by
      dsimp only [R1]
      by_cases hq1 : 1 ≤ q
      · rw [ite_eq_left hq1]; exact eR_push10sR hq1 d0 r0
      · have hq0 : q = 0 := by omega
        rw [ite_eq_right hq1, hq0]; rfl
    by_cases heven : m_ones % 2 = 0
    · rw [ite_eq_left heven, evalCfg_mk_el, hR1]
      have hm_eq : m_ones = 2 * q := by omega
      have hw := walkPairsE q (eL Lb) (eR R)
      rwa [← hm_eq] at hw
    · rw [ite_eq_right heven, evalCfg_mk_al0, hR1]
      have hm_eq : m_ones = 2 * q + 1 := by omega
      have hsplit : (([1] : List (Fin 2)) ^ m_ones) +> eL Lb =
          (([1] : List (Fin 2)) ^ (2 * q)) +> ([1] +> eL Lb) := by
        conv_lhs => rw [hm_eq]
        rw [← pow_one_snoc [1] (2 * q) (eL Lb)]
      rw [hsplit]
      have h1 := walkPairsE q ([1] +> eL Lb) (eR R)
      have h2 : (([1] +> eL Lb) <{{4}} (([1, 0] : List (Fin 2)) ^ q +> eR R))
          [tm]⊢^{1} ((eL Lb) <{{0}} ([0] +> (([1, 0] : List (Fin 2)) ^ q +> eR R))) :=
        step_headLeft_left rfl (eL Lb) _
      have h12 := multiStep_trans h1 h2
      rwa [← hm_eq] at h12

private theorem stepFromD_raw (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ))
    {s' : Sys} (hm : 2 ≤ m_ones) (hs : stepFromD m_ones Lb R = some s') :
    ∃ n, 9 ≤ n ∧ ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) {{3}}> eR R)
      [tm]⊢^{n} evalCfg s' := by
  cases R with
  | nil => nomatch hs
  | cons f0 r1 =>
      rcases f0 with ⟨t0, d⟩
      cases t0 with
      | O01 => nomatch hs
      | O1 =>
          rcases Nat.exists_eq_add_of_le hm with ⟨m', hm_eq⟩
          have hw : ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) {{3}}> eR ((.O1, d) :: r1))
              [tm]⊢^{7 * (d + 1)}
              ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) {{3}}> eR r1) := by
            rw [hm_eq, ← pow_add_blank [1] 2 m' (eL Lb), eR_O1]
            have h0 := walkOnesD (d + 1) ((([1] : List (Fin 2)) ^ m') +> eL Lb) (eR r1)
            change (([1, 1] +> ((([1] : List (Fin 2)) ^ m') +> eL Lb)) {{3}}>
              ((([1] : List (Fin 2)) ^ (d + 1)) +> eR r1)) [tm]⊢^{7 * (d + 1)} _ at h0
            rwa [pow_add_blank [1] (d + 1 + 2) m' (eL Lb),
              show (d + 1 + 2) + m' = 2 + m' + d + 1 by omega] at h0
          have hm_top : (([1] : List (Fin 2)) ^ (m_ones + d + 1)) +> eL Lb =
              [1] +> ((([1] : List (Fin 2)) ^ (m_ones + d)) +> eL Lb) := by
            rw [show m_ones + d + 1 = 1 + (m_ones + d) by omega,
              ← pow_add_blank [1] 1 (m_ones + d) (eL Lb)]
            rfl
          cases r1 with
          | nil =>
              dsimp only [stepFromD] at hs; injection hs with heq; subst heq
              have h0 : eR [] = [0] +> (default : ListBlank (Fin 2)) :=
                ListBlank.cons_zero_default.symm
              set l_sub := (([1] : List (Fin 2)) ^ (m_ones + d)) +> eL Lb
              have hturn : ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) {{3}}> eR [])
                  [tm]⊢^{2} (l_sub <{{4}} eR [(.O1, 1)]) := by
                rw [hm_top, h0]
                exact multiStep_trans (step1_RL rfl ([1] +> l_sub) default)
                  (step1_LL rfl l_sub ([1] +> default))
              have hf := finishE_raw (m_ones + d) Lb 1 []
              exact ⟨7 * (d + 1) + 2 + (m_ones + d), by omega,
                multiStep_trans (multiStep_trans hw hturn) hf⟩
          | cons f2 r2 =>
              rcases f2 with ⟨t2, d2⟩
              cases t2 with
              | O1 => nomatch hs
              | O01 =>
                  dsimp only [stepFromD] at hs; injection hs with heq; subst heq
                  set l_sub := (([1] : List (Fin 2)) ^ (m_ones + d)) +> eL Lb
                  set r_rem := eR (peelO01 d2 r2)
                  have hpR : ∃ d_p r_p, pushO1 2 (peelO01 d2 r2) = (.O1, d_p) :: r_p := by
                    cases peelO01 d2 r2 with
                    | nil => exact ⟨2, [], rfl⟩
                    | cons g gs => rcases g with ⟨tg, _⟩; cases tg <;> exact ⟨_, _, rfl⟩
                  rcases hpR with ⟨d_p, r_p, hpush_eq⟩
                  have hturn : ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) {{3}}>
                      eR ((.O01, d2) :: r2))
                      [tm]⊢^{2} (l_sub <{{4}} eR (pushO1 2 (peelO01 d2 r2))) := by
                    rw [hm_top, ← eR_peelO01 d2 r2, eR_pushO1 2]
                    exact multiStep_trans (step1_RL rfl ([1] +> l_sub) ([1] +> r_rem))
                      (step1_LL rfl l_sub ([1, 1] +> r_rem))
                  have hf := finishE_raw (m_ones + d) Lb d_p r_p
                  rw [← hpush_eq] at hf
                  exact ⟨7 * (d + 1) + 2 + (m_ones + d), by omega,
                    multiStep_trans (multiStep_trans hw hturn) hf⟩

private theorem stepFromC_raw (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ))
    {s' : Sys} (hm : 1 ≤ m_ones) (hs : stepFromC m_ones Lb R = some s') :
    ∃ n, 4 ≤ n ∧ ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) {{2}}> eR R)
      [tm]⊢^{n} evalCfg s' := by
  cases R with
  | nil =>
      dsimp only [stepFromC] at hs; injection hs with heq; subst heq
      have h0 : eR [] = [0] +> (default : ListBlank (Fin 2)) :=
        ListBlank.cons_zero_default.symm
      set l_sub := (([1] : List (Fin 2)) ^ m_ones) +> eL Lb
      have h3 : (l_sub {{2}}> eR []) [tm]⊢^{3} (l_sub <{{4}} eR [(.O1, 1)]) := by
        rw [h0]
        have s1 := step1_RR (q := 2) (q' := 3) (a := 0) (w := 1) rfl l_sub default
        rw [← ListBlank.cons_zero_default] at s1
        exact multiStep_trans s1 (multiStep_trans (step1_RL rfl ([1] +> l_sub) default)
          (step1_LL rfl l_sub ([1] +> default)))
      have hf := finishE_raw m_ones Lb 1 []
      exact ⟨3 + m_ones, by omega, multiStep_trans h3 hf⟩
  | cons f0 rest =>
      rcases f0 with ⟨t0, d⟩
      cases t0 with
      | O01 =>
          dsimp only [stepFromC] at hs
          rcases stepFromD_raw (m_ones + 1) Lb (pushO1 0 (peelO01 d rest)) (by omega) hs with
            ⟨nd, hnd, hrd⟩
          have s1 : ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) {{2}}> eR ((.O01, d) :: rest))
              [tm]⊢^{1}
              ((([1] : List (Fin 2)) ^ (m_ones + 1) +> eL Lb) {{3}}>
                eR (pushO1 0 (peelO01 d rest))) := by
            rw [← eR_peelO01 d rest, eR_pushO1 0,
              show m_ones + 1 = 1 + m_ones by omega,
              ← pow_add_blank [1] 1 m_ones (eL Lb)]
            exact chk 1 2 3 [] [0, 1] [1] [1] _ (eR (peelO01 d rest)) rfl rfl (by decide)
          exact ⟨1 + nd, by omega, multiStep_trans s1 hrd⟩
      | O1 =>
          rcases Nat.exists_eq_add_of_le hm with ⟨m', hm_eq⟩
          have hw : ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) {{2}}> eR ((.O1, d) :: rest))
              [tm]⊢^{5 * (d + 1)}
              ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) {{2}}> eR rest) := by
            rw [hm_eq, ← pow_add_blank [1] 1 m' (eL Lb), eR_O1]
            have h0 := walkOnesC (d + 1) ((([1] : List (Fin 2)) ^ m') +> eL Lb) (eR rest)
            change (([1] +> ((([1] : List (Fin 2)) ^ m') +> eL Lb)) {{2}}>
              ((([1] : List (Fin 2)) ^ (d + 1)) +> eR rest)) [tm]⊢^{5 * (d + 1)} _ at h0
            rwa [pow_add_blank [1] (d + 1 + 1) m' (eL Lb),
              show (d + 1 + 1) + m' = 1 + m' + d + 1 by omega] at h0
          cases rest with
          | nil =>
              dsimp only [stepFromC] at hs; injection hs with heq; subst heq
              have h0 : eR [] = [0] +> (default : ListBlank (Fin 2)) :=
                ListBlank.cons_zero_default.symm
              set l_sub := (([1] : List (Fin 2)) ^ (m_ones + d + 1)) +> eL Lb
              have h3 : (l_sub {{2}}> eR []) [tm]⊢^{3} (l_sub <{{4}} eR [(.O1, 1)]) := by
                rw [h0]
                have s1 := step1_RR (q := 2) (q' := 3) (a := 0) (w := 1) rfl l_sub default
                rw [← ListBlank.cons_zero_default] at s1
                exact multiStep_trans s1 (multiStep_trans (step1_RL rfl ([1] +> l_sub) default)
                  (step1_LL rfl l_sub ([1] +> default)))
              have hf := finishE_raw (m_ones + d + 1) Lb 1 []
              exact ⟨5 * (d + 1) + 3 + (m_ones + d + 1), by omega,
                multiStep_trans (multiStep_trans hw h3) hf⟩
          | cons f2 r2 =>
              rcases f2 with ⟨t2, d2⟩
              cases t2 with
              | O1 => nomatch hs
              | O01 =>
                  dsimp only [stepFromC] at hs
                  rcases stepFromD_raw (m_ones + d + 2) Lb (pushO1 0 (peelO01 d2 r2))
                    (by omega) hs with ⟨nd, hnd, hrd⟩
                  have s1 : ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) {{2}}>
                      eR ((.O01, d2) :: r2))
                      [tm]⊢^{1}
                      ((([1] : List (Fin 2)) ^ (m_ones + d + 2) +> eL Lb) {{3}}>
                        eR (pushO1 0 (peelO01 d2 r2))) := by
                    rw [← eR_peelO01 d2 r2, eR_pushO1 0,
                      show m_ones + d + 2 = 1 + (m_ones + d + 1) by omega,
                      ← pow_add_blank [1] 1 (m_ones + d + 1) (eL Lb)]
                    exact chk 1 2 3 [] [0, 1] [1] [1] _ (eR (peelO01 d2 r2)) rfl rfl (by decide)
                  exact ⟨5 * (d + 1) + 1 + nd, by omega,
                    multiStep_trans (multiStep_trans hw s1) hrd⟩

private theorem bounceEl3Zeros_raw (l_sub : ListBlank (Fin 2)) (dR : ℕ) (xs : List (TokR × ℕ)) :
    (([0, 0, 0] +> l_sub) <{{4}} eR ((.O1, dR) :: xs))
      [tm]⊢^{dR + 6}
    ((((([0] : List (Fin 2)) ^ (dR + 2)) +> ([0, 1] +> l_sub))) {{1}}> eR xs) := by
  rw [eR_O1]
  set r0 := (([1] : List (Fin 2)) ^ (dR + 1)) +> eR xs
  have s1 : (([0] +> ([0, 0] +> l_sub)) <{{4}} r0) [tm]⊢^{1}
      (([0, 0] +> l_sub) <{{3}} ([1] +> r0)) :=
    step_headLeft_left rfl ([0, 0] +> l_sub) r0
  have s2 : (([0] +> ([0] +> l_sub)) <{{3}} ([1] +> r0)) [tm]⊢^{1}
      (([0] +> l_sub) <{{0}} ([1, 1] +> r0)) :=
    step_headLeft_left rfl ([0] +> l_sub) ([1] +> r0)
  have s3 : (([0] +> l_sub) <{{0}} ([1, 1] +> r0)) [tm]⊢^{1}
      (([1] +> l_sub) {{1}}> ([1, 1] +> r0)) :=
    step_headLeft_right rfl l_sub ([1, 1] +> r0)
  have h123 : (([0, 0, 0] +> l_sub) <{{4}} r0) [tm]⊢^{3}
      (([1] +> l_sub) {{1}}> ((([1] : List (Fin 2)) ^ (dR + 3)) +> eR xs)) := by
    have h := multiStep_trans (multiStep_trans s1 s2) s3
    rwa [show ([1, 1] : List (Fin 2)) +> r0 =
      (([1] : List (Fin 2)) ^ (dR + 3)) +> eR xs by
        dsimp only [r0]
        rw [show ([1, 1] : List (Fin 2)) = ([1] : List (Fin 2)) ^ 2 from rfl,
          pow_add_blank [1] 2 (dR + 1) (eR xs), show 2 + (dR + 1) = dR + 3 by omega]] at h
  have hw := walkOnesB1 (dR + 3) ([1] +> l_sub) (eR xs)
  have hrew : (([0] : List (Fin 2)) ^ (dR + 3)) +> ([1] +> l_sub) =
      (([0] : List (Fin 2)) ^ (dR + 2)) +> ([0, 1] +> l_sub) := by
    rw [← pow_one_snoc [0] (dR + 2) ([1] +> l_sub)]; rfl
  rw [hrew] at hw
  have htot := multiStep_trans h123 hw
  rwa [show 3 + (dR + 3) = dR + 6 by omega] at htot

private theorem stepEl_nil_raw (dR : ℕ) (xs : List (TokR × ℕ)) :
    (evalCfg (mkSys .EL [] ((.O1, dR) :: xs)))
      [tm]⊢^{dR + 6}
    evalCfg (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs) := by
  rw [evalCfg_mk_el, evalCfg_mk_br, eL_pushZerosL, eL_f (t := .W01)]
  have h0 : eL [] = [0, 0, 0] +> (default : ListBlank (Fin 2)) := by
    have hz : ([0] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = default :=
      ListBlank.cons_zero_default
    change (default : ListBlank (Fin 2)) = [0] +> ([0] +> ([0] +> default))
    rw [hz, hz, hz]
  conv_lhs => rw [h0]
  exact bounceEl3Zeros_raw (eL []) dR xs

private theorem stepEl_W001_raw (d : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) :
    (evalCfg (mkSys .EL ((.W001, d) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{3 * (d + 1)}
    evalCfg (mkSys .EL rest ((.O1, dR + 3 * d + 3) :: xs)) := by
  rw [evalCfg_mk_el, evalCfg_mk_el, eL_W001, eR_O1, eR_O1]
  have hw := sweepElW001 (d + 1) (eL rest) ((([1] : List (Fin 2)) ^ (dR + 1)) +> eR xs)
  rwa [← append_assoc_blank, ← list_pow_add,
    show 3 * (d + 1) + (dR + 1) = dR + 3 * d + 3 + 1 by omega] at hw

private theorem stepEl_W01_raw (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) :
    (evalCfg (mkSys .EL ((.W01, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{5 + (peelZeroL rest).1}
    evalCfg (finishE (peelZeroL rest).1 (peelZeroL rest).2 ((.O1, dR + 3) :: xs)) := by
  rw [evalCfg_mk_el, eL_f (t := .W01), eL_peelZeroL rest]
  set l_rem := (([1] : List (Fin 2)) ^ (peelZeroL rest).1) +> eL (peelZeroL rest).2
  set r0 := eR ((.O1, dR) :: xs)
  have s1 : (([0] +> ([1, 0] +> l_rem)) <{{4}} r0) [tm]⊢^{1}
      (([1, 0] +> l_rem) <{{3}} ([1] +> r0)) :=
    step_headLeft_left rfl ([1, 0] +> l_rem) r0
  have s2 : (([1] +> ([0] +> l_rem)) <{{3}} ([1] +> r0)) [tm]⊢^{1}
      (([0] +> l_rem) <{{2}} ([0, 1] +> r0)) :=
    step_headLeft_left rfl ([0] +> l_rem) ([1] +> r0)
  have s3 : (([0] +> l_rem) <{{2}} ([0, 1] +> r0)) [tm]⊢^{1}
      (([1] +> l_rem) {{3}}> ([0, 1] +> r0)) :=
    step_headLeft_right rfl l_rem ([0, 1] +> r0)
  have s4 : (([1] +> l_rem) {{3}}> ([0, 1] +> r0)) [tm]⊢^{1}
      (([1] +> l_rem) <{{0}} ([1, 1] +> r0)) :=
    step_headRight_left rfl ([1] +> l_rem) ([1] +> r0)
  have s5 : (([1] +> l_rem) <{{0}} ([1, 1] +> r0)) [tm]⊢^{1}
      (l_rem <{{4}} ([1, 1, 1] +> r0)) :=
    step_headLeft_left rfl l_rem ([1, 1] +> r0)
  have h5 : (([0, 1] +> ([0] +> l_rem)) <{{4}} r0) [tm]⊢^{5}
      (l_rem <{{4}} eR ((.O1, dR + 3) :: xs)) := by
    have h := multiStep_trans (multiStep_trans (multiStep_trans (multiStep_trans s1 s2) s3) s4) s5
    rwa [eR_O1_add3 dR xs] at h
  exact multiStep_trans h5 (finishE_raw (peelZeroL rest).1 (peelZeroL rest).2 (dR + 3) xs)

private theorem stepEl_Z00_ex0_raw (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ))
    (hex : (peelZeroL rest).1 = 0) :
    (evalCfg (mkSys .EL ((.Z00, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{dR + 6}
    evalCfg (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: (peelZeroL rest).2)) xs) := by
  rw [evalCfg_mk_el, evalCfg_mk_br, eL_f (t := .Z00), eL_peelZeroL rest, hex,
    eL_pushZerosL, eL_f (t := .W01)]
  exact bounceEl3Zeros_raw (eL (peelZeroL rest).2) dR xs

private theorem stepEl_Z00_ex1_raw (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ))
    (hex : (peelZeroL rest).1 = 1) :
    (evalCfg (mkSys .EL ((.Z00, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{dR + 6}
    evalCfg (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: (peelZeroL rest).2)) xs) := by
  rw [evalCfg_mk_el, evalCfg_mk_br, eL_f (t := .Z00), eL_peelZeroL rest, hex,
    eL_pushZerosL, eL_f (t := .D011)]
  exact bounceEl3Zeros_raw ([1] +> eL (peelZeroL rest).2) dR xs

private theorem stepEl_D0011_raw (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) :
    (evalCfg (mkSys .EL ((.D0011, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{4}
    evalCfg (mkSys .AL0 rest ((.O1, dR + 3) :: xs)) := by
  rw [evalCfg_mk_el, evalCfg_mk_al0, eL_f (t := .D0011)]
  set l := eL rest
  set r0 := eR ((.O1, dR) :: xs)
  have s1 : (([0] +> ([0, 1, 1] +> l)) <{{4}} r0) [tm]⊢^{1}
      (([0, 1, 1] +> l) <{{3}} ([1] +> r0)) :=
    step_headLeft_left rfl ([0, 1, 1] +> l) r0
  have s2 : (([0] +> ([1, 1] +> l)) <{{3}} ([1] +> r0)) [tm]⊢^{1}
      (([1, 1] +> l) <{{0}} ([1, 1] +> r0)) :=
    step_headLeft_left rfl ([1, 1] +> l) ([1] +> r0)
  have s3 : (([1] +> ([1] +> l)) <{{0}} ([1, 1] +> r0)) [tm]⊢^{1}
      (([1] +> l) <{{4}} ([1, 1, 1] +> r0)) :=
    step_headLeft_left rfl ([1] +> l) ([1, 1] +> r0)
  have s4 : (([1] +> l) <{{4}} ([1, 1, 1] +> r0)) [tm]⊢^{1}
      (l <{{0}} ([0] +> ([1, 1, 1] +> r0))) :=
    step_headLeft_left rfl l ([1, 1, 1] +> r0)
  have h4 := multiStep_trans (multiStep_trans (multiStep_trans s1 s2) s3) s4
  rwa [eR_O1_add3 dR xs] at h4

private theorem eL_head_zero (L : List (TokL × ℕ)) : ∃ l_sub, eL L = [0] +> l_sub := by
  cases L with
  | nil => exact ⟨default, ListBlank.cons_zero_default.symm⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | W001 => exact ⟨[0, 1] +> eL (peelW001 d rest), (eL_peelW001 d rest).symm⟩
      | Z00 => exact ⟨[0] +> eL rest, eL_f d rest⟩
      | W01 => exact ⟨[1] +> eL rest, eL_f d rest⟩
      | D011 => exact ⟨[1, 1] +> eL rest, eL_f d rest⟩
      | D0011 => exact ⟨[0, 1, 1] +> eL rest, eL_f d rest⟩

private theorem stepEl_D011_halts (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ)
    (xs : List (TokR × ℕ)) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧
      ((evalCfg (mkSys .EL ((.D011, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{n_h} cfg_h) ∧
      (step tm cfg_h).isNone := by
  rcases eL_head_zero rest with ⟨l_sub, hl⟩
  set r0 := eR ((.O1, dR) :: xs)
  refine ⟨3, ([0] +> l_sub) <{{5}} ([1, 0, 1] +> r0), by omega, by omega, ?_,
    by simp [step, tm]⟩
  rw [evalCfg_mk_el, eL_f (t := .D011), hl]
  have s1 : (([0] +> ([1, 1] +> ([0] +> l_sub))) <{{4}} r0) [tm]⊢^{1}
      (([1, 1] +> ([0] +> l_sub)) <{{3}} ([1] +> r0)) :=
    step_headLeft_left rfl _ r0
  have s2 : (([1] +> ([1] +> ([0] +> l_sub))) <{{3}} ([1] +> r0)) [tm]⊢^{1}
      (([1] +> ([0] +> l_sub)) <{{2}} ([0, 1] +> r0)) :=
    step_headLeft_left rfl _ ([1] +> r0)
  have s3 : (([1] +> ([0] +> l_sub)) <{{2}} ([0, 1] +> r0)) [tm]⊢^{1}
      (([0] +> l_sub) <{{5}} ([1, 0, 1] +> r0)) :=
    step_headLeft_left rfl _ ([0, 1] +> r0)
  exact multiStep_trans (multiStep_trans s1 s2) s3

private theorem stepBr_raw (L : List (TokL × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) {s' : Sys}
    (hs : stepFromC 1 L (pushO1 0 (peelO01 d rest)) = some s') :
    ∃ n, 5 ≤ n ∧ (evalCfg (mkSys .BR L ((.O01, d) :: rest))) [tm]⊢^{n} evalCfg s' := by
  rw [evalCfg_mk_br, ← eR_peelO01 d rest]
  rcases stepFromC_raw 1 L (pushO1 0 (peelO01 d rest)) (by omega) hs with ⟨nc, hnc, hrc⟩
  rw [eR_pushO1 0] at hrc
  have s1 : ((eL L) {{1}}> ([0, 1] +> eR (peelO01 d rest))) [tm]⊢^{1}
      ((([1] : List (Fin 2)) ^ 1 +> eL L) {{2}}> ([1] +> eR (peelO01 d rest))) :=
    step_headRight_right rfl (eL L) ([1] +> eR (peelO01 d rest))
  exact ⟨1 + nc, by omega, multiStep_trans s1 hrc⟩

private theorem stepAl0_raw (L : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) {s' : Sys}
    (hs : stepFromC ((peelZeroL L).1 + 2) (peelZeroL L).2 ((.O1, dR) :: xs) = some s') :
    ∃ n, 6 ≤ n ∧ (evalCfg (mkSys .AL0 L ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s' := by
  rw [evalCfg_mk_al0, eL_peelZeroL L]
  set ex := (peelZeroL L).1
  set Ls := (peelZeroL L).2
  set l_rem := (([1] : List (Fin 2)) ^ ex) +> eL Ls
  set r0 := eR ((.O1, dR) :: xs)
  rcases stepFromC_raw (ex + 2) Ls ((.O1, dR) :: xs) (by omega) hs with ⟨nc, hnc, hrc⟩
  have s1 : (([0] +> l_rem) <{{0}} ([0] +> r0)) [tm]⊢^{1}
      (([1] +> l_rem) {{1}}> ([0] +> r0)) :=
    step_headLeft_right rfl l_rem ([0] +> r0)
  have s2 : (([1] +> l_rem) {{1}}> ([0] +> r0)) [tm]⊢^{1}
      ((([1] : List (Fin 2)) ^ (ex + 2) +> eL Ls) {{2}}> r0) := by
    rw [show ex + 2 = 2 + ex by omega, list_pow_split, append_assoc_blank]
    exact step_headRight_right rfl ([1] +> l_rem) r0
  exact ⟨2 + nc, by omega, multiStep_trans (multiStep_trans s1 s2) hrc⟩

-- ============================================================================
-- 4. Structural Frame & Progress Lemmas (`MergedRunFrames`, `AnchoredFrames`)
-- ============================================================================

theorem anchoredR_all (R : List (TokR × ℕ)) : AnchoredFrames specR R :=
  anchoredFrames_of_all_nonzero specR (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) R

private theorem mrgL_nil : MergedRunFrames specL [] := trivial
private theorem mrgR_nil : MergedRunFrames specR [] := trivial

private theorem mrgR_pushO1 (n : ℕ) {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR (pushO1 n R) :=
  mergedRunFrames_pushRun (by decide) n h

private theorem mrgR_pushO01 (n : ℕ) {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR (pushO01 n R) :=
  mergedRunFrames_pushRun (by decide) n h

private theorem mrgL_pushW001 (n : ℕ) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL (pushW001 n L) :=
  mergedRunFrames_pushRun (by decide) n h

private theorem mrgR_peelO1 (d : ℕ) {r : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.O1, d) :: r)) : MergedRunFrames specR (peelO1 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

private theorem mrgR_peelO01 (d : ℕ) {r : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.O01, d) :: r)) : MergedRunFrames specR (peelO01 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

private theorem mrgR_push10sR {q : ℕ} (_hq : 1 ≤ q) {d0 : ℕ} {r0 : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.O1, d0) :: r0)) :
    MergedRunFrames specR (push10sR q ((.O1, d0) :: r0)) := by
  dsimp only [push10sR]
  have hp := mrgR_pushO01 (q - 1) (mrgR_peelO1 d0 h)
  have hhead : ∃ d_p r_p, pushO01 (q - 1) (peelO1 d0 r0) = (.O01, d_p) :: r_p := by
    cases peelO1 d0 r0 with
    | nil => exact ⟨q - 1, [], rfl⟩
    | cons g gs => rcases g with ⟨tg, _⟩; cases tg <;> exact ⟨_, _, rfl⟩
  rcases hhead with ⟨d_p, r_p, heq⟩
  rw [heq] at hp ⊢
  exact mrgR_pushO1 0 hp

private theorem ancL_nz {t : TokL} (ht : t ≠ .Z00) (d : ℕ) {L : List (TokL × ℕ)}
    (h : AnchoredFrames specL L) : AnchoredFrames specL ((t, d) :: L) :=
  anchoredFrames_cons_nonzero
    (by cases t <;> first | exact absurd rfl ht | exact ⟨1, by decide, by decide⟩) d h

private theorem ancL_pushW001 (n : ℕ) {L : List (TokL × ℕ)}
    (h : AnchoredFrames specL L) : AnchoredFrames specL (pushW001 n L) :=
  anchoredFrames_pushRun ⟨1, by decide, by decide⟩ n h

private theorem z00_not_last {d : ℕ} (h : AnchoredFrames specL [(.Z00, d)]) : False := by
  rcases h with ⟨x, hx, hne⟩ | ⟨x, hx, _⟩
  · simp only [specL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hne rfl
  · nomatch hx

private theorem bumpZeroL_ne_nil : ∀ {L : List (TokL × ℕ)}, L ≠ [] → bumpZeroL L ≠ []
  | [], h => absurd rfl h
  | (t, d) :: r, _ => by
      cases t with
      | W01 => exact pushRun_ne_nil .W001 0 r
      | Z00 | W001 | D011 | D0011 => intro hc; nomatch hc

private theorem mrgL_peelW001 (d : ℕ) {r : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.W001, d) :: r)) : MergedRunFrames specL (peelW001 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

private theorem ancL_peelW001 (d : ℕ) {r : List (TokL × ℕ)}
    (h : AnchoredFrames specL ((.W001, d) :: r)) : AnchoredFrames specL (peelW001 d r) := by
  cases d with
  | zero => exact anchoredFrames_tail h
  | succ k => exact ancL_nz (by decide) k (anchoredFrames_tail h)

private theorem mrgL_bumpZeroL :
    ∀ {L : List (TokL × ℕ)}, MergedRunFrames specL L → MergedRunFrames specL (bumpZeroL L)
  | [], _ => trivial
  | (.Z00, _) :: r, h => mergedRunFrames_cons_fixed rfl (mrgL_bumpZeroL (mergedRunFrames_tail h))
  | (.W01, _) :: r, h => mergedRunFrames_pushRun (by decide) 0 (mergedRunFrames_tail h)
  | (.W001, d) :: r, h =>
      mergedRunFrames_cons_fixed rfl
        (mergedRunFrames_cons_fixed rfl (mrgL_peelW001 d h))
  | (.D011, _) :: r, h => mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h)
  | (.D0011, _) :: r, h =>
      mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h))

private theorem ancL_bumpZeroL :
    ∀ {L : List (TokL × ℕ)}, AnchoredFrames specL L → AnchoredFrames specL (bumpZeroL L)
  | [], _ => trivial
  | [(.Z00, _)], h => False.elim (z00_not_last h)
  | (.Z00, _) :: f2 :: r2, h => by
      dsimp only [bumpZeroL]
      exact anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
        (bumpZeroL_ne_nil (L := f2 :: r2) (fun hc => nomatch hc))
        (ancL_bumpZeroL (anchoredFrames_tail h))
  | (.W01, _) :: r, h => ancL_pushW001 0 (anchoredFrames_tail h)
  | (.W001, d) :: r, h => by
      dsimp only [bumpZeroL]
      exact anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
        (xs := (TokL.W01, 0) :: peelW001 d r) (fun hc => nomatch hc)
        (ancL_nz (t := TokL.W01) (by decide) 0 (ancL_peelW001 d h))
  | (.D011, _) :: r, h => ancL_nz (t := TokL.D0011) (by decide) 0 (anchoredFrames_tail h)
  | (.D0011, _) :: r, h => by
      dsimp only [bumpZeroL]
      exact anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
        (xs := (TokL.D011, 0) :: r) (fun hc => nomatch hc)
        (ancL_nz (t := TokL.D011) (by decide) 0 (anchoredFrames_tail h))

private theorem mrgL_prependZ00 :
    ∀ (q : ℕ) {L : List (TokL × ℕ)}, MergedRunFrames specL L →
      MergedRunFrames specL (prependZ00 q L)
  | 0, _, h => h
  | q + 1, _, h => mergedRunFrames_cons_fixed rfl (mrgL_prependZ00 q h)

private theorem prependZ00_ne_nil :
    ∀ (q : ℕ) {L : List (TokL × ℕ)}, L ≠ [] → prependZ00 q L ≠ []
  | 0, _, hne => hne
  | _ + 1, _, _ => fun hc => nomatch hc

private theorem ancL_prependZ00 :
    ∀ (q : ℕ) {L : List (TokL × ℕ)}, L ≠ [] → AnchoredFrames specL L →
      AnchoredFrames specL (prependZ00 q L)
  | 0, _, _, ha => ha
  | q + 1, _, hne, ha => by
      dsimp only [prependZ00]
      exact anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
        (prependZ00_ne_nil q hne) (ancL_prependZ00 q hne ha)

private theorem mrgL_pushZerosL (cnt : ℕ) {L : List (TokL × ℕ)}
    (hm : MergedRunFrames specL L) : MergedRunFrames specL (pushZerosL cnt L) := by
  dsimp only [pushZerosL]
  split_ifs
  · exact mrgL_prependZ00 (cnt / 2) (mrgL_bumpZeroL hm)
  · exact mrgL_prependZ00 (cnt / 2) hm

private theorem ancL_pushZerosL (cnt : ℕ) {L : List (TokL × ℕ)} (hne : L ≠ [])
    (ha : AnchoredFrames specL L) : AnchoredFrames specL (pushZerosL cnt L) := by
  dsimp only [pushZerosL]
  split_ifs
  · exact ancL_prependZ00 (cnt / 2) (bumpZeroL_ne_nil hne) (ancL_bumpZeroL ha)
  · exact ancL_prependZ00 (cnt / 2) hne ha

private theorem mrgL_peelZeroL :
    ∀ {L : List (TokL × ℕ)}, MergedRunFrames specL L → MergedRunFrames specL (peelZeroL L).2
  | [], _ => trivial
  | (.Z00, _) :: _r, h => mrgL_bumpZeroL (mergedRunFrames_tail h)
  | (.W001, d) :: _r, h => mergedRunFrames_cons_fixed rfl (mrgL_peelW001 d h)
  | (.D0011, _) :: _r, h => mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h)
  | (.W01, _) :: _r, h => mergedRunFrames_tail h
  | (.D011, _) :: _r, h => mergedRunFrames_tail h

private theorem ancL_peelZeroL :
    ∀ {L : List (TokL × ℕ)}, AnchoredFrames specL L → AnchoredFrames specL (peelZeroL L).2
  | [], _ => trivial
  | (.Z00, _) :: r, h => ancL_bumpZeroL (anchoredFrames_tail h)
  | (.W001, d) :: r, h => ancL_nz (by decide) 0 (ancL_peelW001 d h)
  | (.D0011, _) :: r, h => ancL_nz (by decide) 0 (anchoredFrames_tail h)
  | (.W01, _) :: r, h => anchoredFrames_tail h
  | (.D011, _) :: r, h => anchoredFrames_tail h

private theorem bitLenR_O1 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.O1, d) :: r) = d + 1 + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega

private theorem bitLenR_O01 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.O01, d) :: r) = 2 * d + 2 + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega

private theorem bitLenL_Z00 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.Z00, d) :: r) = 2 + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

private theorem bitLenL_W01 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.W01, d) :: r) = 2 + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

private theorem bitLenL_D011 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.D011, d) :: r) = 3 + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

private theorem bitLenL_D0011 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.D0011, d) :: r) = 4 + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

private theorem bitLenL_W001 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.W001, d) :: r) = 3 * (d + 1) + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

private theorem bitLenL_pushW001_zero (r : List (TokL × ℕ)) :
    stackBitLen specL (pushW001 0 r) = 3 + stackBitLen specL r := by
  have h := stackBitLen_pushRun_eq specL (t := .W001) rfl rfl 0 r
  simpa [specL] using h

private theorem bitLenL_peelW001 :
    ∀ (d : ℕ) (r : List (TokL × ℕ)),
      stackBitLen specL (peelW001 d r) = 3 * d + stackBitLen specL r
  | 0, r => by simp [peelW001]
  | d + 1, r => by simp only [peelW001, bitLenL_W001]

private theorem bitLenL_bumpZeroL_eq :
    ∀ {L : List (TokL × ℕ)}, MergedRunFrames specL L → AnchoredFrames specL L → L ≠ [] →
      stackBitLen specL (bumpZeroL L) = 1 + stackBitLen specL L
  | [], _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: f2 :: r2, hm, ha, _ => by
      have ih := bitLenL_bumpZeroL_eq (mergedRunFrames_tail hm) (anchoredFrames_tail ha)
        (fun hc => nomatch hc)
      simp only [bumpZeroL, bitLenL_Z00]; omega
  | (.W01, d) :: r, _, _, _ => by
      simp only [bumpZeroL, bitLenL_pushW001_zero, bitLenL_W01]; omega
  | (.W001, d) :: r, _, _, _ => by
      simp only [bumpZeroL, bitLenL_Z00, bitLenL_W01, bitLenL_W001, bitLenL_peelW001]; omega
  | (.D011, d) :: r, _, _, _ => by
      simp only [bumpZeroL, bitLenL_D0011, bitLenL_D011]; omega
  | (.D0011, d) :: r, _, _, _ => by
      simp only [bumpZeroL, bitLenL_Z00, bitLenL_D011, bitLenL_D0011]; omega

private theorem bitLenL_prependZ00 :
    ∀ (q : ℕ) (L : List (TokL × ℕ)),
      stackBitLen specL (prependZ00 q L) = 2 * q + stackBitLen specL L
  | 0, L => by simp [prependZ00]
  | q + 1, L => by
      have ih := bitLenL_prependZ00 q L
      simp only [prependZ00, bitLenL_Z00]; omega

private theorem bitLenL_pushZerosL_eq (cnt : ℕ) {L : List (TokL × ℕ)}
    (hm : MergedRunFrames specL L) (ha : AnchoredFrames specL L) (hne : L ≠ []) :
    stackBitLen specL (pushZerosL cnt L) = cnt + stackBitLen specL L := by
  dsimp only [pushZerosL]
  rw [bitLenL_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd, bitLenL_bumpZeroL_eq hm ha hne]; omega
  · rw [ite_eq_right hodd]; omega

private theorem bitLenL_peelZeroL_eq0 :
    ∀ {L : List (TokL × ℕ)}, MergedRunFrames specL L → AnchoredFrames specL L →
      L ≠ [] → (peelZeroL L).1 = 0 →
      stackBitLen specL L = 1 + stackBitLen specL (peelZeroL L).2
  | [], _, _, hne, _ => absurd rfl hne
  | [(.Z00, _)], _, ha, _, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: f2 :: r2, hm, ha, _, _ => by
      have hb := bitLenL_bumpZeroL_eq (mergedRunFrames_tail hm) (anchoredFrames_tail ha)
        (fun hc => nomatch hc)
      simp only [peelZeroL, bitLenL_Z00]; omega
  | (.W001, d) :: r, _, _, _, _ => by
      simp only [peelZeroL, bitLenL_W001, bitLenL_W01, bitLenL_peelW001]; omega
  | (.D0011, d) :: r, _, _, _, _ => by
      simp only [peelZeroL, bitLenL_D0011, bitLenL_D011]; omega
  | (.W01, _) :: _, _, _, _, hp => nomatch hp
  | (.D011, _) :: _, _, _, _, hp => nomatch hp

private theorem progL {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hL : stackBitLen specL s.L ≤ stackBitLen specL s'.L)
    (hpopR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  strictFrameProgress_of_growL hn
    (fun ⟨t, _⟩ => by cases t <;> (simp only [frameBitLen, specL, List.length]; omega)) hL hpopR

private theorem progR {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hR : stackBitLen specR s.R ≤ stackBitLen specR s'.R)
    (hpopL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  strictFrameProgress_of_growR hn
    (fun ⟨t, _⟩ => by cases t <;> (simp only [frameBitLen, specR, List.length]; omega)) hR hpopL

private theorem popL_peelZeroL_le {L : List (TokL × ℕ)} (hmL : MergedRunFrames specL L)
    (hp : PopsTop L (peelZeroL L).2) : topFrameBitLen specL L ≤ 3 := by
  cases L with
  | nil => nomatch hp
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z00 =>
          have hd0 : d = 0 := by cases r with | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
          subst hd0; simp [topFrameBitLen, frameBitLen, specL]
      | W01 =>
          have hd0 : d = 0 := by cases r with | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
          subst hd0; simp [topFrameBitLen, frameBitLen, specL]
      | D011 =>
          have hd0 : d = 0 := by cases r with | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
          subst hd0; simp [topFrameBitLen, frameBitLen, specL]
      | D0011 =>
          rcases hp with ⟨_, heq⟩
          dsimp only [peelZeroL] at heq
          have hl := congrArg List.length heq; simp at hl
      | W001 =>
          rcases hp with ⟨_, heq⟩
          dsimp only [peelZeroL] at heq
          have hl := congrArg List.length heq
          cases d <;> simp [peelW001] at hl


-- ============================================================================
-- 5. Algebraic R-Stack Lemmas (`compSl`, `validSl0`, `validSl1`, `stepBr_alg`, `stepAl0_alg`)
-- ============================================================================

private theorem pow2_pos_le (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)

private theorem validSlTail_o1_arith {d c2 b2 : ℕ}
    (hd : d % 2 = 1) (hb2 : b2 % 2 = 1) (_hb2_pos : 1 ≤ b2)
    (hc2_le : c2 + 1 ≤ 2 ^ ((b2 - 1) / 2)) :
    (d + 1 + b2) % 2 = 1 ∧
    1 ≤ d + 1 + b2 ∧
    ((2 ^ ((d + 1) / 2)) * c2) % 2 = 0 ∧
    (2 ^ ((d + 1) / 2)) * c2 + 1 ≤ 2 ^ ((d + 1 + b2 - 1) / 2) := by
  have hk_ex : ∃ k, (d + 1) / 2 = k + 1 := ⟨(d + 1) / 2 - 1, by clear hb2 hc2_le; omega⟩
  rcases hk_ex with ⟨k, hk⟩
  have hexp : (d + 1 + b2 - 1) / 2 = (k + 1) + (b2 - 1) / 2 := by
    clear hc2_le; omega
  have h1 : (d + 1 + b2) % 2 = 1 ∧ 1 ≤ d + 1 + b2 := by
    clear hk hexp hc2_le; omega
  rw [hk, hexp, Nat.pow_add 2 (k + 1) ((b2 - 1) / 2), Nat.pow_succ 2 k]
  have hA : 1 ≤ 2 ^ k := pow2_pos_le k
  have hev : (2 ^ k * 2 * c2) % 2 = 0 := by
    rw [show 2 ^ k * 2 * c2 = 2 * (2 ^ k * c2) by ac_rfl, Nat.mul_mod_right]
  have hmul : (2 ^ k * 2) * (c2 + 1) ≤ (2 ^ k * 2) * (2 ^ ((b2 - 1) / 2)) :=
    Nat.mul_le_mul_left (2 ^ k * 2) hc2_le
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hle : (2 ^ k * 2) * c2 + 1 ≤ (2 ^ k * 2) * (2 ^ ((b2 - 1) / 2)) := by
    clear hd hb2 hk hexp h1 hev hc2_le
    omega
  exact ⟨h1.1, h1.2, hev, hle⟩

private theorem validSlTail_o01_arith {d c2 b2 : ℕ}
    (hb2 : b2 % 2 = 1) (_hb2_pos : 1 ≤ b2)
    (hc2_le : c2 + 1 ≤ 2 ^ ((b2 - 1) / 2)) :
    (2 * d + 2 + b2) % 2 = 1 ∧
    1 ≤ 2 * d + 2 + b2 ∧
    ((2 ^ (d + 1)) * (c2 + 1) - 1) % 2 = 1 ∧
    1 ≤ (2 ^ (d + 1)) * (c2 + 1) - 1 ∧
    (2 ^ (d + 1)) * (c2 + 1) - 1 < 2 ^ ((2 * d + 2 + b2 - 1) / 2) := by
  have h1 : (2 * d + 2 + b2) % 2 = 1 ∧ 1 ≤ 2 * d + 2 + b2 := by
    clear hc2_le; omega
  have hexp : (2 * d + 2 + b2 - 1) / 2 = (d + 1) + (b2 - 1) / 2 := by
    clear hc2_le h1; omega
  rw [hexp, Nat.pow_add 2 (d + 1) ((b2 - 1) / 2), Nat.pow_succ 2 d]
  have hA : 1 ≤ 2 ^ d := pow2_pos_le d
  have hu_pos : 1 ≤ (2 ^ d) * (c2 + 1) :=
    Nat.le_trans hA (Nat.le_mul_of_pos_right _ (Nat.succ_pos c2))
  have h2u : (2 ^ d * 2) * (c2 + 1) = 2 * ((2 ^ d) * (c2 + 1)) := by ac_rfl
  rw [h2u]
  have hmul : (2 ^ d * 2) * (c2 + 1) ≤ (2 ^ d * 2) * (2 ^ ((b2 - 1) / 2)) :=
    Nat.mul_le_mul_left (2 ^ d * 2) hc2_le
  rw [h2u] at hmul
  have hrest : (2 * ((2 ^ d) * (c2 + 1)) - 1) % 2 = 1 ∧
      1 ≤ 2 * ((2 ^ d) * (c2 + 1)) - 1 ∧
      2 * ((2 ^ d) * (c2 + 1)) - 1 < (2 ^ d * 2) * (2 ^ ((b2 - 1) / 2)) := by
    generalize (2 ^ d) * (c2 + 1) = u, (2 ^ d * 2) * (2 ^ ((b2 - 1) / 2)) = W at hu_pos hmul ⊢
    clear _hb2_pos hb2 hc2_le h1 hexp hA h2u d c2 b2
    omega
  exact ⟨h1.1, h1.2, hrest.1, hrest.2.1, hrest.2.2⟩

private theorem validSlTail_props :
    ∀ {xs : List (TokR × ℕ)}, MergedRunFrames specR xs → validSlTail xs = true →
      stackBitLen specR xs % 2 = 1 ∧
      1 ≤ stackBitLen specR xs ∧
      (∀ d r, xs = (.O1, d) :: r → compSl xs % 2 = 0 ∧ compSl xs + 1
        ≤ 2 ^ ((stackBitLen specR xs - 1) / 2)) ∧
      (∀ d r, xs = (.O01, d) :: r → compSl xs % 2 = 1 ∧ 1 ≤ compSl xs ∧
        compSl xs < 2 ^ ((stackBitLen specR xs - 1) / 2))
  | [], _, hv => nomatch hv
  | [(.O01, _)], _, hv => nomatch hv
  | [(.O1, d)], _, hv => by
      simp only [validSlTail, decide_eq_true_eq] at hv
      have hb : stackBitLen specR [(.O1, d)] = d + 1 := by
        simp only [stackBitLen, frameBitLen, specR, List.length]; omega
      refine ⟨by rw [hb]; omega, by rw [hb]; omega, ?_, fun _ _ hc => by cases hc⟩
      intro d' r' hc; injection hc with h1 h2; injection h1 with _ hd'; subst hd' h2
      exact ⟨rfl, pow2_pos_le _⟩
  | (.O1, d) :: f2 :: rest, hm, hv => by
      simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨hodd, hv2⟩
      have hm2 := mergedRunFrames_tail hm
      rcases validSlTail_props hm2 hv2 with ⟨hb2, hb2_pos, _, ho01⟩
      have hf2 : ∃ d2, f2 = (.O01, d2) := by
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | O1 => exact False.elim (hm.2.1 (by decide) rfl)
        | O01 => exact ⟨d2, rfl⟩
      rcases hf2 with ⟨d2, rfl⟩
      rcases ho01 d2 rest rfl with ⟨_, _, hc2_lt⟩
      rcases validSlTail_o1_arith hodd hb2 hb2_pos hc2_lt with ⟨hbo, hbp, hce, hcle⟩
      rw [← bitLenR_O1 d ((.O01, d2) :: rest)] at hbo hbp hcle
      refine ⟨hbo, hbp, ?_, fun _ _ hc => by cases hc⟩
      intro d' r' hc; injection hc with h1 h2; injection h1 with _ hd'; subst hd' h2
      exact ⟨hce, hcle⟩
  | (.O01, d) :: f2 :: rest, hm, hv => by
      simp only [validSlTail] at hv
      have hm2 := mergedRunFrames_tail hm
      rcases validSlTail_props hm2 hv with ⟨hb2, hb2_pos, ho1, _⟩
      have hf2 : ∃ d2, f2 = (.O1, d2) := by
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | O01 => exact False.elim (hm.2.1 (by decide) rfl)
        | O1 => exact ⟨d2, rfl⟩
      rcases hf2 with ⟨d2, rfl⟩
      rcases ho1 d2 rest rfl with ⟨_, hc2_le⟩
      rcases validSlTail_o01_arith hb2 hb2_pos hc2_le with ⟨hbo, hbp, hco, hcp, hclt⟩
      rw [← bitLenR_O01 d ((.O1, d2) :: rest)] at hbo hbp hclt
      refine ⟨hbo, hbp, (fun _ _ hc => by cases hc), ?_⟩
      intro d' r' hc; injection hc with h1 h2; injection h1 with _ hd'; subst hd' h2
      exact ⟨hco, hcp, hclt⟩

private theorem validSl0_props {xs : List (TokR × ℕ)}
    (hm : MergedRunFrames specR xs) (hv : validSl0 xs = true) :
    stackBitLen specR xs % 2 = 1 ∧ 5 ≤ stackBitLen specR xs ∧
    compSl xs % 2 = 1 ∧ 1 ≤ compSl xs ∧
    compSl xs < 2 ^ ((stackBitLen specR xs - 1) / 2) := by
  cases xs with
  | nil => nomatch hv
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      cases t1 with
      | O1 => nomatch hv
      | O01 =>
          cases r1 with
          | nil => nomatch hv
          | cons f2 r2 =>
              simp only [validSl0, Bool.and_eq_true, decide_eq_true_eq] at hv
              rcases validSlTail_props hm hv.1 with ⟨hb, _, _, ho01⟩
              rcases ho01 d1 (f2 :: r2) rfl with ⟨hodd, hpos, hlt⟩
              exact ⟨hb, hv.2, hodd, hpos, hlt⟩

private theorem pow2_succ_succ_mul_sub1_mod4 (d1' y : ℕ) :
    ((2 ^ (1 + d1' + 1)) * (y + 1) - 1) % 4 = 3 ∧
    3 ≤ (2 ^ (1 + d1' + 1)) * (y + 1) - 1 := by
  rw [show 1 + d1' + 1 = 2 + d1' by omega, Nat.pow_add 2 2 d1']
  have hp : 1 ≤ 2 ^ d1' := pow2_pos_le d1'
  have hpos : 1 ≤ (2 ^ d1') * (y + 1) := Nat.le_trans hp (Nat.le_mul_of_pos_right _
    (Nat.succ_pos y))
  have h4 : (2 ^ 2 * 2 ^ d1') * (y + 1) = 4 * ((2 ^ d1') * (y + 1)) :=
    Nat.mul_assoc 4 (2 ^ d1') (y + 1)
  rw [h4]
  generalize (2 ^ d1') * (y + 1) = u at hpos ⊢
  clear hp h4 d1' y
  omega

private theorem validSl1_props {xs : List (TokR × ℕ)}
    (hm : MergedRunFrames specR xs) (hv : validSl1 xs = true) :
    stackBitLen specR xs % 2 = 1 ∧ 7 ≤ stackBitLen specR xs ∧
    compSl xs % 4 = 3 ∧ 3 ≤ compSl xs ∧
    compSl xs < 2 ^ ((stackBitLen specR xs - 1) / 2) := by
  cases xs with
  | nil => nomatch hv
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      cases t1 with
      | O1 => nomatch hv
      | O01 =>
          cases r1 with
          | nil => nomatch hv
          | cons f2 r2 =>
              simp only [validSl1, Bool.and_eq_true, decide_eq_true_eq] at hv
              rcases hv with ⟨⟨hd1, hvt⟩, h7⟩
              rcases validSlTail_props hm hvt with ⟨hb, _, _, ho01⟩
              rcases ho01 d1 (f2 :: r2) rfl with ⟨_, _, hlt⟩
              rcases Nat.exists_eq_add_of_le hd1 with ⟨d1', rfl⟩
              have hmod4 := pow2_succ_succ_mul_sub1_mod4 d1' (compSl (f2 :: r2))
              exact ⟨hb, h7, hmod4.1, hmod4.2, hlt⟩

private theorem rBase_cs_zero_cons_arith (q' d3 c4 : ℕ) :
    (2 ^ (q' + 1)) * ((2 ^ ((d3 + 2 + 1) / 2)) * c4 + 1) - 1 + 1 =
      (2 ^ (q' + 1)) * ((2 ^ 1) * ((2 ^ ((d3 + 1) / 2)) * c4 + 1) - 1) := by
  have hexp : (d3 + 2 + 1) / 2 = 1 + (d3 + 1) / 2 := by clear q' c4; omega
  rw [hexp, Nat.pow_add 2 1 ((d3 + 1) / 2)]
  have hQ : 1 ≤ 2 ^ (q' + 1) := pow2_pos_le (q' + 1)
  have h2x : (2 ^ 1 * 2 ^ ((d3 + 1) / 2)) * c4 = 2 * ((2 ^ ((d3 + 1) / 2)) * c4) := by ac_rfl
  rw [h2x]
  generalize 2 ^ (q' + 1) = Q, (2 ^ ((d3 + 1) / 2)) * c4 = X at hQ ⊢
  clear hexp h2x q' d3 c4
  have hpos : 1 ≤ Q * (2 * X + 1) := Nat.le_trans hQ (Nat.le_mul_of_pos_right _ (by omega))
  have heq : 2 * X + 1 = (2 ^ 1) * (X + 1) - 1 := by omega
  rw [Nat.sub_add_cancel hpos, heq]

private theorem rBase_cs_succ_arith (q' k c3 : ℕ) :
    (2 ^ (q' + 1)) * ((2 ^ 1) * ((2 ^ (k + 1)) * (c3 + 1) - 1) + 1) - 1 + 1 =
      (2 ^ (q' + 1)) * ((2 ^ (k + 1 + 1)) * (c3 + 1) - 1) := by
  have hQ : 1 ≤ 2 ^ (q' + 1) := pow2_pos_le (q' + 1)
  have hPk : 1 ≤ 2 ^ (k + 1) := pow2_pos_le (k + 1)
  have hP : 1 ≤ (2 ^ (k + 1)) * (c3 + 1) :=
    Nat.le_trans hPk (Nat.le_mul_of_pos_right _ (Nat.succ_pos c3))
  rw [show k + 1 + 1 = 1 + (k + 1) by omega, Nat.pow_add 2 1 (k + 1)]
  have h2P : (2 ^ 1 * 2 ^ (k + 1)) * (c3 + 1) = 2 * ((2 ^ (k + 1)) * (c3 + 1)) :=
    Nat.mul_assoc 2 (2 ^ (k + 1)) (c3 + 1)
  rw [h2P]
  generalize 2 ^ (q' + 1) = Q, (2 ^ (k + 1)) * (c3 + 1) = P at hQ hP ⊢
  clear hPk h2P q' k c3
  have hpos : 1 ≤ Q * ((2 ^ 1) * (P - 1) + 1) :=
    Nat.le_trans hQ (Nat.le_mul_of_pos_right _ (by omega))
  have heq : (2 ^ 1) * (P - 1) + 1 = 2 * P - 1 := by omega
  rw [Nat.sub_add_cancel hpos, heq]

private theorem rBaseAfterD_props {d2 : ℕ} {r2 : List (TokR × ℕ)} {q : ℕ}
    (hq : 1 ≤ q)
    (hm : MergedRunFrames specR ((.O01, d2) :: r2))
    (hvt : validSlTail r2 = true) :
    ∃ xs_o,
      push10sR q (pushO1 2 (peelO01 d2 r2)) = (.O1, 0) :: xs_o ∧
      MergedRunFrames specR ((.O1, 0) :: xs_o) ∧
      MergedRunFrames specR xs_o ∧
      stackBitLen specR xs_o = stackBitLen specR ((.O01, d2) :: r2) + 2 * q ∧
      compSl xs_o + 1 = (2 ^ q) * compSl ((.O01, d2) :: r2) ∧
      validSl0 xs_o = true ∧
      ((2 ≤ q ∧ 7 ≤ stackBitLen specR xs_o) → validSl1 xs_o = true) := by
  cases r2 with
  | nil => nomatch hvt
  | cons f3 r3 =>
      have hf3 : ∃ d3, f3 = (.O1, d3) := by
        rcases f3 with ⟨t3, d3⟩
        cases t3 with
        | O01 => exact False.elim (hm.2.1 (by decide) rfl)
        | O1 => exact ⟨d3, rfl⟩
      rcases hf3 with ⟨d3, rfl⟩
      rcases Nat.exists_eq_add_of_le hq with ⟨q', rfl⟩
      rw [Nat.one_add]
      have hm_p2 : MergedRunFrames specR (pushO1 2 (peelO01 d2 ((.O1, d3) :: r3))) :=
        mrgR_pushO1 2 (mrgR_peelO01 d2 hm)
      rcases validSlTail_props (mergedRunFrames_tail hm) hvt with ⟨_, hb_sub_pos, _, _⟩
      cases d2 with
      | zero =>
          have hp_eq : push10sR (q' + 1) (pushO1 2 (peelO01 0 ((.O1, d3) :: r3))) =
              (.O1, 0) :: (.O01, q') :: (.O1, d3 + 2) :: r3 := by
            simp [push10sR, peelO01, pushO1, pushRun, peelO1, pushO01]
          have hm_full : MergedRunFrames specR ((.O1, 0) :: (.O01, q') :: (.O1, d3 + 2) :: r3) := by
            rw [← hp_eq]; exact mrgR_push10sR (Nat.succ_pos q') hm_p2
          have hvt' : validSlTail ((.O1, d3 + 2) :: r3) = true := by
            cases r3 with
            | nil =>
                simp only [validSlTail, decide_eq_true_eq] at hvt ⊢
                clear hm hm_p2 hb_sub_pos hp_eq hm_full; omega
            | cons f4 r4 =>
                simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt ⊢
                exact ⟨by have := hvt.1; clear hm hm_p2 hb_sub_pos hp_eq hm_full hvt; omega, hvt.2⟩
          have hbl : stackBitLen specR ((.O01, q') :: (.O1, d3 + 2) :: r3) =
              stackBitLen specR ((.O01, 0) :: (.O1, d3) :: r3) + 2 * (q' + 1) := by
            simp only [bitLenR_O01, bitLenR_O1]
            generalize stackBitLen specR r3 = br3
            clear hm hm_p2 hvt hb_sub_pos hp_eq hm_full hvt'; omega
          have hcs : compSl ((.O01, q') :: (.O1, d3 + 2) :: r3) + 1 =
              (2 ^ (q' + 1)) * compSl ((.O01, 0) :: (.O1, d3) :: r3) := by
            cases r3 with
            | nil =>
                simp only [compSl]
                have hp : 1 ≤ 2 ^ (q' + 1) := pow2_pos_le (q' + 1)
                generalize 2 ^ (q' + 1) = Q at hp ⊢
                clear hm hm_p2 hvt hb_sub_pos hp_eq hm_full hvt' hbl; omega
            | cons f4 r4 =>
                simp only [compSl]
                exact rBase_cs_zero_cons_arith q' d3 (compSl (f4 :: r4))
          have hv0 : validSl0 ((.O01, q') :: (.O1, d3 + 2) :: r3) = true := by
            simp only [validSl0, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hvt', ?_⟩
            rw [hbl, bitLenR_O01]
            clear hm hm_p2 hvt hp_eq hm_full hvt' hbl hcs; omega
          refine ⟨(.O01, q') :: (.O1, d3 + 2) :: r3, hp_eq, hm_full, mergedRunFrames_tail hm_full,
            hbl, hcs, hv0, ?_⟩
          rintro ⟨hq2, h7⟩
          simp only [validSl1, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by clear hm hm_p2 hvt hb_sub_pos hp_eq hm_full hvt' hbl hcs hv0 h7; omega, hvt'⟩,
            h7⟩
      | succ k =>
          have hp_eq : push10sR (q' + 1) (pushO1 2 (peelO01 (k + 1) ((.O1, d3) :: r3))) =
              (.O1, 0) :: (.O01, q') :: (.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3 := by
            simp [push10sR, peelO01, pushO1, pushRun, peelO1, pushO01]
          have hm_full : MergedRunFrames specR
              ((.O1, 0) :: (.O01, q') :: (.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) := by
            rw [← hp_eq]; exact mrgR_push10sR (Nat.succ_pos q') hm_p2
          have hvt' : validSlTail ((.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) = true := by
            simp [validSlTail, hvt]
          have hbl : stackBitLen specR ((.O01, q') :: (.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) =
              stackBitLen specR ((.O01, k + 1) :: (.O1, d3) :: r3) + 2 * (q' + 1) := by
            simp only [bitLenR_O01, bitLenR_O1]
            generalize stackBitLen specR r3 = br3
            clear hm hm_p2 hvt hb_sub_pos hp_eq hm_full hvt'; omega
          have hcs : compSl ((.O01, q') :: (.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) + 1 =
              (2 ^ (q' + 1)) * compSl ((.O01, k + 1) :: (.O1, d3) :: r3) := by
            simp only [compSl]
            exact rBase_cs_succ_arith q' k (compSl ((.O1, d3) :: r3))
          have hv0 : validSl0 ((.O01, q') :: (.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) = true := by
            simp only [validSl0, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hvt', ?_⟩
            rw [hbl, bitLenR_O01]
            clear hm hm_p2 hvt hp_eq hm_full hvt' hbl hcs; omega
          refine ⟨(.O01, q') :: (.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3, hp_eq, hm_full,
            mergedRunFrames_tail hm_full, hbl, hcs, hv0, ?_⟩
          rintro ⟨hq2, h7⟩
          simp only [validSl1, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by clear hm hm_p2 hvt hb_sub_pos hp_eq hm_full hvt' hbl hcs hv0 h7; omega, hvt'⟩,
            h7⟩

private theorem stepD_case2_arith {m_d d1 c2 b2 cs_o bl_o : ℕ}
    (hm_d : 3 ≤ m_d) (hd1 : d1 % 2 = 1) (hc2 : 1 ≤ c2)
    (hcs : cs_o + 1 = (2 ^ ((m_d + d1 + 1) / 2)) * c2)
    (hbl : bl_o = b2 + 2 * ((m_d + d1 + 1) / 2)) :
    let cX := (2 ^ 1) * ((2 ^ ((d1 + 1) / 2)) * c2 + 1) - 1
    let bX := 2 + (d1 + 1) + b2
    let m_E := m_d + d1 + 1
    2 ≤ m_E ∧ 1 ≤ m_E / 2 ∧
    1 < cX ∧ cX % 4 = 1 ∧ m_E % 2 = m_d % 2 ∧ 2 ≤ m_E / 2 ∧
    cs_o = (2 ^ (m_d / 2 - 1)) * (cX - 1) - 1 ∧
    bl_o = bX + 2 * (m_d / 2 - 1) := by
  dsimp only
  have hexp_d1 : (d1 + 1) / 2 = 1 + (d1 - 1) / 2 := by clear hc2 hcs hbl; omega
  have hq_split : (m_d + d1 + 1) / 2 = (m_d / 2 - 1) + 2 + (d1 - 1) / 2 := by
    clear hc2 hcs hbl hexp_d1; omega
  have hp_d1 : 1 ≤ 2 ^ ((d1 - 1) / 2) := pow2_pos_le _
  have hS_pos : 1 ≤ (2 ^ ((d1 - 1) / 2)) * c2 := Nat.mul_le_mul hp_d1 hc2
  have hcX_eq : (2 ^ 1) * ((2 ^ ((d1 + 1) / 2)) * c2 + 1) - 1 = 4 * ((2 ^ ((d1 - 1) / 2)) * c2)
    + 1 := by
    rw [hexp_d1, Nat.pow_add 2 1 ((d1 - 1) / 2)]
    have h2 : (2 ^ 1 * 2 ^ ((d1 - 1) / 2)) * c2 = 2 * ((2 ^ ((d1 - 1) / 2)) * c2) := by ac_rfl
    rw [h2]
    generalize (2 ^ ((d1 - 1) / 2)) * c2 = S
    clear hm_d hd1 hc2 hcs hbl hexp_d1 hq_split hp_d1 hS_pos h2 m_d d1 c2 b2 cs_o bl_o; omega
  have hcs_rhs : (2 ^ ((m_d + d1 + 1) / 2)) * c2 =
      (2 ^ (m_d / 2 - 1)) * (4 * ((2 ^ ((d1 - 1) / 2)) * c2)) := by
    rw [hq_split, Nat.pow_add 2 ((m_d / 2 - 1) + 2) ((d1 - 1) / 2), Nat.pow_add 2 (m_d / 2 - 1) 2]
    change (2 ^ (m_d / 2 - 1) * 4 * 2 ^ ((d1 - 1) / 2)) * c2 = _
    ac_rfl
  rw [hcs_rhs] at hcs
  rw [hcX_eq]
  generalize (2 ^ ((d1 - 1) / 2)) * c2 = S at hS_pos hcs ⊢
  generalize 2 ^ (m_d / 2 - 1) = Pm at hcs ⊢
  rw [Nat.add_sub_cancel (4 * S) 1]
  clear hc2 hexp_d1 hq_split hp_d1 hcX_eq hcs_rhs c2
  omega

private theorem stepD_case3_arith {m_d k c1 b1 cs_o bl_o : ℕ}
    (_hm_d : 3 ≤ m_d)
    (hcs : cs_o + 1 = (2 ^ (m_d / 2)) * ((2 ^ (k + 1)) * (c1 + 1) - 1))
    (hbl : bl_o = (2 * k + 2 + b1) + 2 * (m_d / 2)) :
    let cX := (2 ^ (k + 1 + 1)) * (c1 + 1) - 1
    let bX := 2 * (k + 1) + 2 + b1
    cX % 4 = 3 ∧
    cs_o = (2 ^ (m_d / 2)) * ((cX - 1) / 2) - 1 ∧
    bl_o = bX + 2 * (m_d / 2) - 2 := by
  dsimp only
  have hPk : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ 2 k]
    have h1 := pow2_pos_le k
    clear hcs hbl; omega
  have hP : 2 ≤ (2 ^ (k + 1)) * (c1 + 1) :=
    Nat.le_trans hPk (Nat.le_mul_of_pos_right _ (Nat.succ_pos c1))
  have hev : ((2 ^ (k + 1)) * (c1 + 1)) % 2 = 0 := by
    rw [Nat.pow_succ 2 k, show (2 ^ k * 2) * (c1 + 1) = 2 * ((2 ^ k) * (c1 + 1)) by ring,
      Nat.mul_mod_right]
  have h2P : (2 ^ (k + 1 + 1)) * (c1 + 1) = 2 * ((2 ^ (k + 1)) * (c1 + 1)) := by
    rw [show k + 1 + 1 = 1 + (k + 1) by omega, Nat.pow_add 2 1 (k + 1)]
    exact Nat.mul_assoc 2 (2 ^ (k + 1)) (c1 + 1)
  rw [h2P]
  generalize (2 ^ (k + 1)) * (c1 + 1) = P at hP hev hcs ⊢
  generalize 2 ^ (m_d / 2) = Q at hcs ⊢
  clear hPk h2P c1
  refine ⟨by omega, ?_, by omega⟩
  have hdiv : (2 * P - 1 - 1) / 2 = P - 1 := by omega
  rw [hdiv]; omega

private theorem stepFromD_master_alg (m_d : ℕ) (Lb : List (TokL × ℕ)) {d_x : ℕ}
    {r1 : List (TokR × ℕ)}
    (hm_d : 3 ≤ m_d)
    (hmX : MergedRunFrames specR ((.O01, d_x) :: r1))
    (hvt : validSlTail r1 = true) :
    let X := (.O01, d_x) :: r1
    let cX := compSl X
    let bX := stackBitLen specR X
    ∃ xs_o m_E,
      2 ≤ m_E ∧
      stepFromD m_d Lb (pushO1 0 (peelO01 d_x r1)) =
        some (mkSys (if m_E % 2 = 0 then .EL else .AL0) Lb ((.O1, 0) :: xs_o)) ∧
      MergedRunFrames specR ((.O1, 0) :: xs_o) ∧
      MergedRunFrames specR xs_o ∧
      validSl0 xs_o = true ∧
      ((2 ≤ m_E / 2 ∧ 7 ≤ stackBitLen specR xs_o) → validSl1 xs_o = true) ∧
      ((cX = 1 ∧ m_E = m_d + bX - 2 ∧
          compSl xs_o = (2 ^ (m_E / 2)) - 1 ∧ stackBitLen specR xs_o = 2 * (m_E / 2) + 1) ∨
       (1 < cX ∧ cX % 4 = 1 ∧ m_E % 2 = m_d % 2 ∧ 2 ≤ m_E / 2 ∧
          compSl xs_o = (2 ^ (m_d / 2 - 1)) * (cX - 1) - 1 ∧
          stackBitLen specR xs_o = bX + 2 * (m_d / 2 - 1)) ∨
       (cX % 4 = 3 ∧ m_E = m_d ∧
          compSl xs_o = (2 ^ (m_d / 2)) * ((cX - 1) / 2) - 1 ∧
          stackBitLen specR xs_o = bX + 2 * (m_d / 2) - 2)) := by
  dsimp only
  cases r1 with
  | nil => nomatch hvt
  | cons f1 r2 =>
      have hf1 : ∃ d1, f1 = (.O1, d1) := by
        rcases f1 with ⟨t1, d1⟩
        cases t1 with
        | O01 => exact False.elim (hmX.2.1 (by decide) rfl)
        | O1 => exact ⟨d1, rfl⟩
      rcases hf1 with ⟨d1, rfl⟩
      cases d_x with
      | zero =>
          cases r2 with
          | nil =>
              simp only [validSlTail, decide_eq_true_eq] at hvt
              have hcX1 : compSl [(.O01, 0), (.O1, d1)] = 1 := rfl
              have hbX : stackBitLen specR [(.O01, 0), (.O1, d1)] = d1 + 3 := by
                rw [bitLenR_O01, bitLenR_O1]; simp only [stackBitLen]
                clear hm_d hmX hvt hcX1; omega
              have hq2 : 2 ≤ (m_d + d1 + 1) / 2 := by clear hmX hvt hcX1 hbX; omega
              have hm0 : m_d + d1 + 1 ≠ 0 := by clear hmX hvt hcX1 hbX hq2; omega
              have hq1 : 1 ≤ (m_d + d1 + 1) / 2 := Nat.le_trans (by decide) hq2
              have hsd : stepFromD m_d Lb (pushO1 0 (peelO01 0 [(.O1, d1)])) =
                  some (mkSys (if (m_d + d1 + 1) % 2 = 0 then .EL else .AL0) Lb
                    ((.O1, 0) :: [(.O01, (m_d + d1 + 1) / 2 - 1), (.O1, 0)])) := by
                change stepFromD m_d Lb [(.O1, d1 + 1)] = _
                dsimp only [stepFromD, finishE]
                rw [show m_d + (d1 + 1) = m_d + d1 + 1 by ac_rfl, ite_eq_right hm0, ite_eq_left hq1]
                by_cases hev : (m_d + d1 + 1) % 2 = 0
                · rw [ite_eq_left hev, ite_eq_left hev]; simp [push10sR, pushO01, peelO1, pushRun]
                · rw [ite_eq_right hev, ite_eq_right hev]; simp [push10sR, pushO01, peelO1, pushRun]
              have hm_xs : MergedRunFrames specR [(.O01, (m_d + d1 + 1) / 2 - 1), (.O1, 0)] :=
                mrgR_pushO01 _ (mrgR_pushO1 0 mrgR_nil)
              have hm_full : MergedRunFrames specR
                  ((.O1, 0) :: [(.O01, (m_d + d1 + 1) / 2 - 1), (.O1, 0)]) :=
                mrgR_pushO1 0 hm_xs
              have hbl_xs : stackBitLen specR [(.O01, (m_d + d1 + 1) / 2 - 1), (.O1, 0)] =
                  2 * ((m_d + d1 + 1) / 2) + 1 := by
                rw [bitLenR_O01, bitLenR_O1]; simp only [stackBitLen]
                generalize (m_d + d1 + 1) / 2 = q at hq1 ⊢
                clear hm_d hmX hvt hcX1 hbX hq2 hm0 hsd hm_xs hm_full; omega
              have hcs_xs : compSl [(.O01, (m_d + d1 + 1) / 2 - 1), (.O1, 0)] =
                  (2 ^ ((m_d + d1 + 1) / 2)) - 1 := by
                simp only [compSl, show (m_d + d1 + 1) / 2 - 1 + 1 = (m_d + d1 + 1) / 2 by
                  generalize (m_d + d1 + 1) / 2 = q at hq1 ⊢; omega, Nat.zero_add, Nat.mul_one]
              have hv0 : validSl0 [(.O01, (m_d + d1 + 1) / 2 - 1), (.O1, 0)] = true := by
                dsimp only [validSl0, validSlTail]
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨trivial, ?_⟩
                rw [hbl_xs]
                generalize (m_d + d1 + 1) / 2 = q at hq2 ⊢
                clear hm_d hmX hvt hcX1 hbX hm0 hq1 hsd hm_xs hm_full hbl_xs hcs_xs; omega
              refine ⟨[(.O01, (m_d + d1 + 1) / 2 - 1), (.O1, 0)], m_d + d1 + 1,
                by clear hmX hvt hcX1 hbX hq2 hm0 hq1 hsd hm_xs hm_full hbl_xs hcs_xs hv0; omega,
                hsd, hm_full, hm_xs, hv0, ?_,
                Or.inl ⟨hcX1, by
                  rw [hbX]; clear hmX hvt hcX1 hbX hq2 hm0 hq1 hsd hm_xs hm_full hbl_xs hcs_xs hv0;
                  omega,
                  hcs_xs, hbl_xs⟩⟩
              rintro ⟨_, h7⟩
              dsimp only [validSl1, validSlTail]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by generalize (m_d + d1 + 1) / 2 = q at hq2 ⊢; omega, trivial⟩, h7⟩
          | cons f2 r3 =>
              simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt
              rcases hvt with ⟨hd1_odd, hvt2⟩
              have hm2 := mergedRunFrames_tail (mergedRunFrames_tail hmX)
              have hf2 : ∃ d2, f2 = (.O01, d2) := by
                rcases f2 with ⟨t2, d2⟩
                cases t2 with
                | O1 => exact False.elim ((mergedRunFrames_tail hmX).2.1 (by decide) rfl)
                | O01 => exact ⟨d2, rfl⟩
              rcases hf2 with ⟨d2, rfl⟩
              rcases (validSlTail_props hm2 hvt2).2.2.2 d2 r3 rfl with ⟨_, hc2_pos, _⟩
              have hvt_r3 : validSlTail r3 = true := by
                cases r3 with
                | nil => nomatch hvt2
                | cons _ _ => exact hvt2
              have hq1 : 1 ≤ (m_d + d1 + 1) / 2 := by
                clear hmX hd1_odd hvt2 hm2 hc2_pos hvt_r3; omega
              rcases rBaseAfterD_props (q := (m_d + d1 + 1) / 2) hq1 hm2 hvt_r3 with
                ⟨xs_o, hp10_eq, hm_full, hm_xs, hbl_xs, hcs_xs, hv0, hv1_fn⟩
              have hm0 : m_d + d1 + 1 ≠ 0 := by
                clear hmX hd1_odd hvt2 hm2 hc2_pos hvt_r3 hq1 hp10_eq hm_full hm_xs hbl_xs hcs_xs
                  hv0 hv1_fn;
                omega
              have hsd : stepFromD m_d Lb (pushO1 0 (peelO01 0 ((.O1, d1) :: (.O01, d2) :: r3))) =
                  some (mkSys (if (m_d + d1 + 1) % 2 = 0 then .EL else .AL0) Lb
                    ((.O1, 0) :: xs_o)) := by
                change stepFromD m_d Lb ((.O1, d1 + 1) :: (.O01, d2) :: r3) = _
                dsimp only [stepFromD, finishE]
                rw [show m_d + (d1 + 1) = m_d + d1 + 1 by ac_rfl, ite_eq_right hm0, ite_eq_left hq1,
                  hp10_eq]
                by_cases hev : (m_d + d1 + 1) % 2 = 0
                · rw [ite_eq_left hev, ite_eq_left hev]
                · rw [ite_eq_right hev, ite_eq_right hev]
              have har := stepD_case2_arith hm_d hd1_odd hc2_pos hcs_xs hbl_xs
              dsimp only at har
              have hbX_full : stackBitLen specR ((.O01, 0) :: (.O1, d1) :: (.O01, d2) :: r3) =
                  2 + (d1 + 1) + stackBitLen specR ((.O01, d2) :: r3) := by
                rw [bitLenR_O01, bitLenR_O1]; ac_rfl
              rw [← hbX_full] at har
              exact ⟨xs_o, m_d + d1 + 1, har.1, hsd, hm_full, hm_xs, hv0, hv1_fn,
                Or.inr (Or.inl ⟨har.2.2.1, har.2.2.2.1, har.2.2.2.2.1, har.2.2.2.2.2.1,
                  har.2.2.2.2.2.2.1, har.2.2.2.2.2.2.2⟩)⟩
      | succ k =>
          have hm_peel : MergedRunFrames specR ((.O01, k) :: (.O1, d1) :: r2) :=
            mrgR_peelO01 (k + 1) hmX
          have hq1 : 1 ≤ m_d / 2 := by clear hmX hvt hm_peel; omega
          rcases rBaseAfterD_props hq1 hm_peel hvt with
            ⟨xs_o, hp10_eq, hm_full, hm_xs, hbl_xs, hcs_xs, hv0, hv1_fn⟩
          have hm0 : m_d ≠ 0 := by
            clear hmX hvt hm_peel hq1 hp10_eq hm_full hm_xs hbl_xs hcs_xs hv0 hv1_fn; omega
          have hsd : stepFromD m_d Lb (pushO1 0 (peelO01 (k + 1) ((.O1, d1) :: r2))) =
              some (mkSys (if m_d % 2 = 0 then .EL else .AL0) Lb ((.O1, 0) :: xs_o)) := by
            change stepFromD m_d Lb ((.O1, 0) :: (.O01, k) :: (.O1, d1) :: r2) = _
            dsimp only [stepFromD, finishE]
            rw [Nat.add_zero, ite_eq_right hm0, ite_eq_left hq1, hp10_eq]
            by_cases hev : m_d % 2 = 0
            · rw [ite_eq_left hev, ite_eq_left hev]
            · rw [ite_eq_right hev, ite_eq_right hev]
          rw [bitLenR_O01] at hbl_xs
          have har := stepD_case3_arith hm_d hcs_xs hbl_xs
          dsimp only at har
          rw [← bitLenR_O01 (k + 1) ((.O1, d1) :: r2)] at har
          exact ⟨xs_o, m_d, Nat.le_trans (by decide) hm_d, hsd, hm_full, hm_xs, hv0, hv1_fn,
            Or.inr (Or.inr ⟨har.1, rfl, har.2.1, har.2.2⟩)⟩

private theorem compSl_O01_succ (d_x : ℕ) (f1 : TokR × ℕ) (r2 : List (TokR × ℕ)) :
    compSl ((.O01, d_x + 1) :: f1 :: r2) = 2 * compSl ((.O01, d_x) :: f1 :: r2) + 1 ∧
    stackBitLen specR ((.O01, d_x + 1) :: f1 :: r2) =
      stackBitLen specR ((.O01, d_x) :: f1 :: r2) + 2 := by
  refine ⟨?_, by simp only [bitLenR_O01]; generalize stackBitLen specR (f1 :: r2) = br; omega⟩
  simp only [compSl]
  have hp : 1 ≤ 2 ^ (d_x + 1) := pow2_pos_le (d_x + 1)
  have hP : 1 ≤ (2 ^ (d_x + 1)) * (compSl (f1 :: r2) + 1) :=
    Nat.le_trans hp (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [show d_x + 1 + 1 = 1 + (d_x + 1) by omega, Nat.pow_add 2 1 (d_x + 1)]
  have h2P : (2 ^ 1 * 2 ^ (d_x + 1)) * (compSl (f1 :: r2) + 1) =
      2 * ((2 ^ (d_x + 1)) * (compSl (f1 :: r2) + 1)) :=
    Nat.mul_assoc 2 (2 ^ (d_x + 1)) (compSl (f1 :: r2) + 1)
  rw [h2P]
  generalize (2 ^ (d_x + 1)) * (compSl (f1 :: r2) + 1) = P at hP ⊢
  clear hp h2P d_x f1 r2; omega

private theorem stepBr_case1_arith {c cX b bX m_E : ℕ}
    (hc_rel : c = 2 * cX + 1) (hb_rel : b = bX + 2)
    (hb7 : 7 ≤ b) (hb_odd : b % 2 = 1) (hcX1 : cX = 1) (hmE : m_E = 3 + bX - 2) :
    c = 3 ∧ m_E % 2 = 0 ∧ m_E / 2 = (b - 5) / 2 + 2 ∧ 2 * (m_E / 2) + 1 = b ∧ 2 ≤ m_E / 2 := by
  omega

private theorem stepBr_case2_arith {c cX b bX cs_o bl_o : ℕ}
    (hc_rel : c = 2 * cX + 1) (hb_rel : b = bX + 2) (hcX_gt1 : 1 < cX)
    (hcs : cs_o = (2 ^ (3 / 2 - 1)) * (cX - 1) - 1)
    (hbl : bl_o = bX + 2 * (3 / 2 - 1)) :
    c ≠ 3 ∧ cs_o = (c - 5) / 2 ∧ bl_o = b - 2 := by
  simp only [show 3 / 2 - 1 = 0 by decide, Nat.pow_zero, Nat.one_mul, Nat.mul_zero,
    Nat.add_zero] at hcs hbl
  omega

private theorem stepBr_case3_arith {c cX b bX cs_o bl_o : ℕ}
    (hc_rel : c = 2 * cX + 1) (hb_rel : b = bX + 2) (hcX_m3 : cX % 4 = 3)
    (hcs : cs_o = (2 ^ (3 / 2)) * ((cX - 1) / 2) - 1)
    (hbl : bl_o = bX + 2 * (3 / 2) - 2) :
    c ≠ 3 ∧ cs_o = (c - 5) / 2 ∧ bl_o = b - 2 := by
  simp only [show 3 / 2 = 1 by decide, Nat.pow_one] at hcs hbl
  omega

private theorem stepBr_alg {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hmR : MergedRunFrames specR R) (hvR : validSl1 R = true)
    (hok : okBr (compSl R) (stackBitLen specR R) L 2 = true) :
    ∃ xs_o md_o,
      stepMacro1 (mkSys .BR L R) = some (mkSys md_o L ((.O1, 0) :: xs_o)) ∧
      MergedRunFrames specR ((.O1, 0) :: xs_o) ∧
      validStateBool md_o L ((.O1, 0) :: xs_o) = true ∧
      (PopsTop R ((.O1, 0) :: xs_o) → topFrameBitLen specR R ≤ 2) := by
  rcases validSl1_props hmR hvR with ⟨hb_odd, hb7, hc_mod4, hc3, _⟩
  cases hR : R with
  | nil => rw [hR] at hvR; nomatch hvR
  | cons f0 r1 =>
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | O1 => rw [hR] at hvR; nomatch hvR
      | O01 =>
          cases r1 with
          | nil => rw [hR] at hvR; nomatch hvR
          | cons f1 r2 =>
              have hvR_in := hvR
              rw [hR] at hvR_in
              simp only [validSl1, Bool.and_eq_true, decide_eq_true_eq] at hvR_in
              rcases hvR_in with ⟨⟨hd0_ge1, hvt⟩, _⟩
              rcases Nat.exists_eq_add_of_le hd0_ge1 with ⟨d_x, hd0_eq⟩
              rw [Nat.add_comm 1 d_x] at hd0_eq
              subst hd0_eq hR
              have hmX : MergedRunFrames specR ((.O01, d_x) :: f1 :: r2) :=
                mrgR_peelO01 (d_x + 1) hmR
              rcases compSl_O01_succ d_x f1 r2 with ⟨hc_rel, hb_rel⟩
              rcases stepFromD_master_alg 3 L (by decide) hmX hvt with
                ⟨xs_o, m_E, _, hsd, hm_full, hm_xs, hv0, hv1_fn, hcases⟩
              have hsm : stepMacro1 (mkSys .BR L ((.O01, d_x + 1) :: f1 :: r2)) =
                  some (mkSys (if m_E % 2 = 0 then .EL else .AL0) L ((.O1, 0) :: xs_o)) :=
                hsd
              have hpop_no : PopsTop ((.O01, d_x + 1) :: f1 :: r2) ((.O1, 0) :: xs_o) →
                  topFrameBitLen specR ((.O01, d_x + 1) :: f1 :: r2) ≤ 2 := by
                rintro ⟨_, heq⟩
                injection heq with _ htl
                have hf1_o1 : ∃ d1, f1 = (.O1, d1) := by
                  rcases f1 with ⟨t1, d1⟩
                  cases t1 with
                  | O01 => exact False.elim (hmR.2.1 (by decide) rfl)
                  | O1 => exact ⟨d1, rfl⟩
                rcases hf1_o1 with ⟨d1, rfl⟩
                cases r2 with
                | nil =>
                    injection htl with _ hnil
                    rw [← hnil] at hv0; nomatch hv0
                | cons f3 r3 =>
                    simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt
                    injection htl with hd1_z _
                    injection hd1_z with _ hd1_eq0
                    subst hd1_eq0; nomatch hvt.1
              have hguard := guard_el_false hc3 hc_mod4 hb7 hb_odd
              rw [okBr_eq, ite_eq_right (Bool.eq_false_iff.mp hguard)] at hok
              rcases hcases with ⟨hcX1, hmE_eq, hcs_o, hbl_o⟩ |
                ⟨hcX_gt1, _, hmE_odd, _, hcs_o, hbl_o⟩ |
                ⟨hcX_m3, hmE_3, hcs_o, hbl_o⟩
              · rcases stepBr_case1_arith hc_rel hb_rel hb7 hb_odd hcX1 hmE_eq with
                  ⟨hc_eq3, hmE_ev, hq_eq, hbl_b, hq2⟩
                rw [ite_eq_left hc_eq3] at hok
                rw [ite_eq_left hmE_ev] at hsm
                have hbl_eq_b : stackBitLen specR xs_o =
                    stackBitLen specR ((.O01, d_x + 1) :: f1 :: r2) := hbl_o.trans hbl_b
                have hv1_ok : validSl1 xs_o = true := hv1_fn ⟨hq2, hbl_eq_b.symm ▸ hb7⟩
                refine ⟨xs_o, .EL, hsm, hm_full, ?_, hpop_no⟩
                dsimp only [validStateBool]
                rw [hv1_ok, hcs_o, hq_eq, hbl_eq_b]
                simpa using hok
              · rcases stepBr_case2_arith hc_rel hb_rel hcX_gt1 hcs_o hbl_o with
                  ⟨hc_ne3, hcs_eq, hbl_eq⟩
                rw [ite_eq_right hc_ne3] at hok
                have hmE_nev : ¬ (m_E % 2 = 0) := by rw [hmE_odd]; decide
                rw [ite_eq_right hmE_nev] at hsm
                refine ⟨xs_o, .AL0, hsm, hm_full, ?_, hpop_no⟩
                dsimp only [validStateBool]
                rw [hv0, Bool.true_and, hcs_eq, hbl_eq]
                exact hok
              · rcases stepBr_case3_arith hc_rel hb_rel hcX_m3 hcs_o hbl_o with
                  ⟨hc_ne3, hcs_eq, hbl_eq⟩
                rw [ite_eq_right hc_ne3] at hok
                have hmE_nev : ¬ (m_E % 2 = 0) := by rw [hmE_3]; decide
                rw [ite_eq_right hmE_nev] at hsm
                refine ⟨xs_o, .AL0, hsm, hm_full, ?_, hpop_no⟩
                dsimp only [validStateBool]
                rw [hv0, Bool.true_and, hcs_eq, hbl_eq]
                exact hok

private theorem okAl0_empty_arith {c_o b_o : ℕ} (hc3 : 3 ≤ c_o) (hcm4 : c_o % 4 = 3)
    (hb5 : 5 ≤ b_o) :
    c_o ≠ 1 ∧ ¬ (c_o % 4 = 1) ∧ (2 ^ 2) * ((c_o - 1) / 2) - 1 = 2 * c_o - 3 ∧
    b_o + 2 * 2 - 2 = b_o + 2 ∧ 7 ≤ b_o + 2 * 2 - 2 := by
  omega

private theorem okAl0_empty_step {c_o b_o ar : ℕ}
    (h : (decide (3 ≤ c_o && c_o % 4 = 3 && 5 ≤ b_o) &&
      okEl 0 (2 * c_o - 3) (b_o + 2) [] ar) = true)
    (hb_odd : b_o % 2 = 1) :
    okAl0 0 c_o b_o [] ar = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hc3, hcm4⟩, hb5⟩, hok_el⟩
  rcases okAl0_empty_arith hc3 hcm4 hb5 with ⟨hne1, hnm1, hc_calc, hb_calc, hb7⟩
  have hc_odd : c_o % 2 = 1 := by clear hb5 hb_odd hok_el hne1 hnm1 hc_calc hb_calc hb7; omega
  have hguard := guard_al0_false (Nat.le_trans (by decide) hc3) hc_odd hb5 hb_odd
  rw [okAl0_eq, ite_eq_right (Bool.eq_false_iff.mp hguard), ite_eq_right hne1, ite_eq_right hnm1,
    ite_eq_right (by simp)]
  dsimp only
  have htot_ev : (0 + (peelZeroL []).1 + 4) % 2 = 0 := rfl
  have hb_eq : b_o + 2 * ((0 + (peelZeroL []).1 + 4) / 2) - 2 = b_o + 2 := by
    change b_o + 2 * 2 - 2 = b_o + 2; exact hb_calc
  have hc_eq : (2 ^ ((0 + (peelZeroL []).1 + 4) / 2)) * ((c_o - 1) / 2) - 1 = 2 * c_o - 3 := by
    change (2 ^ 2) * ((c_o - 1) / 2) - 1 = 2 * c_o - 3; exact hc_calc
  have hp2 : (peelZeroL []).2 = [] := rfl
  have hb7_ok : 7 ≤ b_o + 2 := by
    clear hguard hok_el hc3 hcm4 hc_odd hne1 hnm1 hc_calc; omega
  rw [ite_eq_left htot_ev, hb_eq, hc_eq, hp2, decide_eq_true hb7_ok, Bool.true_and]
  exact hok_el

private theorem stepAl0_c1_arith {ex b bl_o m_E : ℕ}
    (hb5 : 5 ≤ b) (hb_odd : b % 2 = 1)
    (hmE : m_E = (ex + 0 + 4) + b - 2)
    (_hbl : bl_o = 2 * (m_E / 2) + 1) :
    m_E = ex + b + 2 ∧ 0 + 1 + b ≤ 0 + 1 + (2 * ((ex + b + 2) / 2) + 1) ∧
    2 ≤ (ex + b + 2) / 2 ∧ (2 * ((ex + b + 2) / 2) + 1) % 2 = 1 := by
  omega

private theorem stepAl0_m1_arith {ex b m_E bl_o : ℕ}
    (hb_odd : b % 2 = 1)
    (hmE_mod : m_E % 2 = (ex + 0 + 4) % 2)
    (_hbl : bl_o = b + 2 * ((ex + 0 + 4) / 2 - 1)) :
    (ex + 0 + 4) / 2 - 1 = (ex + 2) / 2 ∧
    m_E % 2 = (ex + 2) % 2 ∧
    0 + 1 + b ≤ 0 + 1 + (b + 2 * ((ex + 2) / 2)) ∧
    (b + 2 * ((ex + 2) / 2)) % 2 = 1 := by
  omega

private theorem stepAl0_m3_arith {ex dR b bl_o : ℕ}
    (hb5 : 5 ≤ b) (hb_odd : b % 2 = 1)
    (_hdR_m3 : dR = 0 ∨ dR % 3 = 0)
    (_hdR_b7 : 0 < dR → 7 ≤ b)
    (hbl : bl_o = b + 2 * ((dR + ex + 4) / 2) - 2) :
    ex + dR + 4 = dR + ex + 4 ∧
    dR + 1 + b ≤ 0 + 1 + bl_o ∧
    (b + 2 * ((dR + ex + 4) / 2) - 2) % 2 = 1 ∧
    2 ≤ (dR + ex + 4) / 2 := by
  omega

private theorem stepAl0_alg {L : List (TokL × ℕ)} {dR : ℕ} {xs : List (TokR × ℕ)}
    (hmR : MergedRunFrames specR ((.O1, dR) :: xs))
    (hvx : (dR = 0 ∧ validSl0 xs = true) ∨ (dR ≠ 0 ∧ dR % 3 = 0 ∧ validSl1 xs = true))
    (hok : okAl0 dR (compSl xs) (stackBitLen specR xs) L 2 = true) :
    ∃ xs_o md_o,
      stepFromC ((peelZeroL L).1 + 2) (peelZeroL L).2 ((.O1, dR) :: xs) =
        some (mkSys md_o (peelZeroL L).2 ((.O1, 0) :: xs_o)) ∧
      MergedRunFrames specR ((.O1, 0) :: xs_o) ∧
      stackBitLen specR ((.O1, dR) :: xs) ≤ stackBitLen specR ((.O1, 0) :: xs_o) ∧
      validStateBool md_o (peelZeroL L).2 ((.O1, 0) :: xs_o) = true := by
  have hm_xs := mergedRunFrames_tail hmR
  have hv0_xs : validSl0 xs = true := by
    rcases hvx with ⟨_, hv0⟩ | ⟨_, _, hv1⟩
    · exact hv0
    · cases xs with
      | nil => nomatch hv1
      | cons f0 r1 =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 => nomatch hv1
          | O01 =>
              cases r1 with
              | nil => nomatch hv1
              | cons f1 r2 =>
                  simp only [validSl1, validSl0, Bool.and_eq_true, decide_eq_true_eq] at hv1 ⊢
                  exact ⟨hv1.1.2, Nat.le_trans (by decide) hv1.2⟩
  rcases validSl0_props hm_xs hv0_xs with ⟨hb_odd, hb5, hc_odd, hc1, _⟩
  cases hxs : xs with
  | nil => rw [hxs] at hv0_xs; nomatch hv0_xs
  | cons f0 r1 =>
      rcases f0 with ⟨t0, d_x⟩
      cases t0 with
      | O1 => rw [hxs] at hv0_xs; nomatch hv0_xs
      | O01 =>
          cases r1 with
          | nil => rw [hxs] at hv0_xs; nomatch hv0_xs
          | cons f1 r2 =>
              have hvt : validSlTail (f1 :: r2) = true := by
                rw [hxs] at hv0_xs
                simp only [validSl0, Bool.and_eq_true] at hv0_xs
                exact hv0_xs.1
              subst hxs
              have hm_d3 : 3 ≤ (peelZeroL L).1 + dR + 4 := by
                clear hmR hvx hok hm_xs hv0_xs hb_odd hb5 hc_odd hc1 hvt; omega
              rcases stepFromD_master_alg ((peelZeroL L).1 + dR + 4)
                (peelZeroL L).2 hm_d3 hm_xs hvt with
                ⟨xs_o, m_E, _, hsd, hm_full, _, hv0_o, hv1_fn, hcases⟩
              have hsc : stepFromC ((peelZeroL L).1 + 2) (peelZeroL L).2
                ((.O1, dR) :: (.O01, d_x) :: f1 :: r2) =
                  some (mkSys (if m_E % 2 = 0 then .EL else .AL0) (peelZeroL L).2
                    ((.O1, 0) :: xs_o)) := by
                dsimp only [stepFromC]
                rw [show (peelZeroL L).1 + 2 + dR + 2 = (peelZeroL L).1 + dR + 4 by
                  generalize (peelZeroL L).1 = ex;
                  clear hmR hvx hok hm_xs hv0_xs hb_odd hb5 hc_odd hc1 hvt hm_d3 hsd hm_full hv0_o
                    hv1_fn hcases;
                  omega]
                exact hsd
              have hguard := guard_al0_false hc1 hc_odd hb5 hb_odd
              rw [okAl0_eq, ite_eq_right (Bool.eq_false_iff.mp hguard)] at hok
              dsimp only at hok
              rcases hcases with ⟨hc_eq1, hmE_eq, hcs_o, hbl_o⟩ |
                ⟨hc_gt1, hc_m1, hmE_mod, hq2, hcs_o, hbl_o⟩ |
                ⟨hc_m3, hmE_eq, hcs_o, hbl_o⟩
              · rw [ite_eq_left hc_eq1] at hok
                have hdR0 : dR = 0 := by
                  by_cases hdRz : dR = 0
                  · exact hdRz
                  · rw [ite_eq_left hdRz] at hok; nomatch hok
                subst hdR0
                rw [ite_eq_right (by decide)] at hok
                rcases stepAl0_c1_arith hb5 hb_odd hmE_eq hbl_o with ⟨hmE_tot, hgrow_raw, hq2_c1,
                  hb_o_odd⟩
                rw [hmE_tot] at hsc hcs_o hbl_o hv1_fn
                have hgrowR : stackBitLen specR ((.O1, 0) :: (.O01, d_x) :: f1 :: r2) ≤
                    stackBitLen specR ((.O1, 0) :: xs_o) := by
                  rw [bitLenR_O1, bitLenR_O1, hbl_o]; exact hgrow_raw
                by_cases htot_ev : ((peelZeroL L).1 + stackBitLen specR ((.O01, d_x) :: f1 :: r2)
                  + 2) % 2 = 0
                · rw [ite_eq_left htot_ev] at hok hsc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                  have hv1_ok : validSl1 xs_o = true := hv1_fn ⟨hq2_c1, hbl_o ▸ hok.1⟩
                  refine ⟨xs_o, .EL, hsc, hm_full, hgrowR, ?_⟩
                  dsimp only [validStateBool]
                  rw [hv1_ok, hcs_o, hbl_o]
                  simpa using hok.2
                · rw [ite_eq_right htot_ev] at hok hsc
                  refine ⟨xs_o, .AL0, hsc, hm_full, hgrowR, ?_⟩
                  dsimp only [validStateBool]
                  rw [hv0_o, Bool.true_and, hcs_o, hbl_o]
                  cases L with
                  | nil => exact okAl0_empty_step hok hb_o_odd
                  | cons fh rt => exact hok
              · have hc_ne1 : compSl ((.O01, d_x) :: f1 :: r2) ≠ 1 := Nat.ne_of_gt hc_gt1
                rw [ite_eq_right hc_ne1, ite_eq_left hc_m1] at hok
                have hdR0_b7 : dR = 0 ∧ 7 ≤ stackBitLen specR ((.O01, d_x) :: f1 :: r2) := by
                  by_cases hbad : (dR ≠ 0 || stackBitLen specR ((.O01, d_x) :: f1 :: r2) < 7) = true
                  · rw [ite_eq_left hbad] at hok; nomatch hok
                  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_ne_iff,
                      not_lt] at hbad
                    exact hbad
                rcases hdR0_b7 with ⟨rfl, hb7⟩
                have hnb : ¬ ((0 ≠ 0 || stackBitLen specR ((.O01, d_x) :: f1 :: r2) < 7)
                  = true) := by
                  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or,
                    decide_eq_true_eq, not_lt]
                  exact hb7
                rw [ite_eq_right hnb] at hok
                rcases stepAl0_m1_arith hb_odd hmE_mod hbl_o with ⟨hq_calc, hmod_calc, hgrow_raw,
                  hb_o_odd⟩
                rw [hq_calc] at hcs_o hbl_o
                have hgrowR : stackBitLen specR ((.O1, 0) :: (.O01, d_x) :: f1 :: r2) ≤
                    stackBitLen specR ((.O1, 0) :: xs_o) := by
                  rw [bitLenR_O1, bitLenR_O1, hbl_o]; exact hgrow_raw
                by_cases htot_ev : ((peelZeroL L).1 + 2) % 2 = 0
                · have hmE_ev : m_E % 2 = 0 := hmod_calc.trans htot_ev
                  rw [ite_eq_left htot_ev] at hok
                  rw [ite_eq_left hmE_ev] at hsc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                  have hv1_ok : validSl1 xs_o = true := hv1_fn ⟨hq2, hbl_o ▸ hok.1⟩
                  refine ⟨xs_o, .EL, hsc, hm_full, hgrowR, ?_⟩
                  dsimp only [validStateBool]
                  rw [hv1_ok, hcs_o, hbl_o]
                  simpa using hok.2
                · have hmE_nev : ¬ (m_E % 2 = 0) := fun h => htot_ev (hmod_calc.symm.trans h)
                  rw [ite_eq_right htot_ev] at hok
                  rw [ite_eq_right hmE_nev] at hsc
                  refine ⟨xs_o, .AL0, hsc, hm_full, hgrowR, ?_⟩
                  dsimp only [validStateBool]
                  rw [hv0_o, Bool.true_and, hcs_o, hbl_o]
                  cases L with
                  | nil => exact okAl0_empty_step hok hb_o_odd
                  | cons fh rt => exact hok
              · have hc_ne1 : compSl ((.O01, d_x) :: f1 :: r2) ≠ 1 := by
                  intro h1; rw [h1] at hc_m3; nomatch hc_m3
                have hc_nm1 : ¬ (compSl ((.O01, d_x) :: f1 :: r2) % 4 = 1) := by
                  rw [hc_m3]; decide
                rw [ite_eq_right hc_ne1, ite_eq_right hc_nm1] at hok
                have hnotbad : ¬ ((0 < dR && stackBitLen specR ((.O01, d_x) :: f1 :: r2) < 7)
                  = true) := by
                  intro hbad; rw [ite_eq_left hbad] at hok; nomatch hok
                rw [ite_eq_right hnotbad] at hok
                have hdR_m3 : dR = 0 ∨ dR % 3 = 0 := by
                  rcases hvx with ⟨h0, _⟩ | ⟨_, hm3, _⟩
                  · exact Or.inl h0
                  · exact Or.inr hm3
                have hdR_b7 : 0 < dR → 7 ≤ stackBitLen specR ((.O01, d_x) :: f1 :: r2) := by
                  intro hpos
                  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at hnotbad
                  exact hnotbad hpos
                have hm_d_comm : (peelZeroL L).1 + dR + 4 = dR + (peelZeroL L).1 + 4 := by ac_rfl
                rw [hm_d_comm] at hmE_eq hcs_o hbl_o
                rw [hmE_eq] at hsc hv1_fn
                rcases stepAl0_m3_arith hb5 hb_odd hdR_m3 hdR_b7 hbl_o with
                  ⟨_, hgrow_raw, hb_o_odd, hq2_m3⟩
                have hgrowR : stackBitLen specR ((.O1, dR) :: (.O01, d_x) :: f1 :: r2) ≤
                    stackBitLen specR ((.O1, 0) :: xs_o) := by
                  rw [bitLenR_O1, bitLenR_O1]; exact hgrow_raw
                by_cases htot_ev : (dR + (peelZeroL L).1 + 4) % 2 = 0
                · rw [ite_eq_left htot_ev] at hok hsc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                  have hv1_ok : validSl1 xs_o = true := hv1_fn ⟨hq2_m3, hbl_o ▸ hok.1⟩
                  refine ⟨xs_o, .EL, hsc, hm_full, hgrowR, ?_⟩
                  dsimp only [validStateBool]
                  rw [hv1_ok, hcs_o, hbl_o]
                  simpa using hok.2
                · rw [ite_eq_right htot_ev] at hok hsc
                  refine ⟨xs_o, .AL0, hsc, hm_full, hgrowR, ?_⟩
                  dsimp only [validStateBool]
                  rw [hv0_o, Bool.true_and, hcs_o, hbl_o]
                  cases L with
                  | nil => exact okAl0_empty_step hok hb_o_odd
                  | cons fh rt => exact hok



-- ============================================================================
-- 6. L-Stack Unary Zero-Counter Identities & `ValidState` Closure
-- ============================================================================

private theorem pushW001_zero_peelW001 (d : ℕ) {r : List (TokL × ℕ)}
    (hm : MergedRunFrames specL ((.W001, d) :: r)) :
    pushW001 0 (peelW001 d r) = (.W001, d) :: r := by
  cases d with
  | zero =>
      dsimp [peelW001]
      cases r with
      | nil => rfl
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | W001 => exact False.elim (hm.2.1 (by decide) rfl)
          | Z00 | W01 | D011 | D0011 => rfl
  | succ k =>
      simp [peelW001, pushW001, pushRun]

private theorem bumpZeroL_bumpZeroL :
    ∀ {L : List (TokL × ℕ)}, MergedRunFrames specL L → AnchoredFrames specL L → L ≠ [] →
      bumpZeroL (bumpZeroL L) = (.Z00, 0) :: L
  | [], _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: f2 :: r2, hm, ha, _ => by
      have hd0 : d = 0 := hm.1 rfl; subst hd0
      have ih := bumpZeroL_bumpZeroL (mergedRunFrames_tail hm) (anchoredFrames_tail ha)
        (fun hc => nomatch hc)
      simp [bumpZeroL, ih]
  | (.W01, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0
      cases r with
      | nil => rfl
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg <;> simp [bumpZeroL, pushW001, pushRun, peelW001]
  | (.W001, d) :: r, hm, _, _ => by
      dsimp [bumpZeroL]
      rw [pushW001_zero_peelW001 d hm]
  | (.D011, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0; rfl
  | (.D0011, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0; rfl

private theorem peelZeroL_bumpZeroL :
    ∀ {L : List (TokL × ℕ)}, MergedRunFrames specL L → AnchoredFrames specL L → L ≠ [] →
      peelZeroL (bumpZeroL L) = (0, L)
  | [], _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: f2 :: r2, hm, ha, _ => by
      have hd0 : d = 0 := hm.1 rfl; subst hd0
      dsimp [bumpZeroL, peelZeroL]
      rw [bumpZeroL_bumpZeroL (mergedRunFrames_tail hm) (anchoredFrames_tail ha) (fun hc =>
        nomatch hc)]
  | (.W01, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0
      cases r with
      | nil => rfl
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg <;> simp [bumpZeroL, pushW001, pushRun, peelZeroL, peelW001]
  | (.W001, d) :: r, hm, _, _ => by
      dsimp [bumpZeroL, peelZeroL]
      rw [pushW001_zero_peelW001 d hm]
  | (.D011, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0; rfl
  | (.D0011, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0; rfl

private theorem bumpZeroL_prependZ00 :
    ∀ (q : ℕ) (L : List (TokL × ℕ)),
      bumpZeroL (prependZ00 q L) = prependZ00 q (bumpZeroL L)
  | 0, _ => rfl
  | q + 1, L => by simp [prependZ00, bumpZeroL, bumpZeroL_prependZ00 q L]

private theorem prependZ00_snoc :
    ∀ (q : ℕ) (L : List (TokL × ℕ)),
      prependZ00 q ((.Z00, 0) :: L) = (.Z00, 0) :: prependZ00 q L
  | 0, _ => rfl
  | q + 1, L => by simp [prependZ00, prependZ00_snoc q L]

private theorem pushZerosL_ne_nil (cnt : ℕ) {L : List (TokL × ℕ)} (hne : L ≠ []) :
    pushZerosL cnt L ≠ [] := by
  dsimp [pushZerosL]
  split_ifs
  · exact prependZ00_ne_nil (cnt / 2) (bumpZeroL_ne_nil hne)
  · exact prependZ00_ne_nil (cnt / 2) hne

private theorem pushZerosL_succ (cnt : ℕ) {L : List (TokL × ℕ)}
    (hm : MergedRunFrames specL L) (ha : AnchoredFrames specL L) (hne : L ≠ []) :
    pushZerosL (cnt + 1) L = bumpZeroL (pushZerosL cnt L) := by
  dsimp [pushZerosL]
  by_cases hodd : cnt % 2 = 1
  · have hev : ¬ ((cnt + 1) % 2 = 1) := by omega
    have hq : (cnt + 1) / 2 = cnt / 2 + 1 := by omega
    rw [ite_eq_left hodd, ite_eq_right hev, hq, bumpZeroL_prependZ00, bumpZeroL_bumpZeroL hm ha hne,
      prependZ00_snoc]
    rfl
  · have hod2 : (cnt + 1) % 2 = 1 := by omega
    have hq : (cnt + 1) / 2 = cnt / 2 := by omega
    rw [ite_eq_right hodd, ite_eq_left hod2, hq, bumpZeroL_prependZ00]

private theorem peelZeroL_pushZerosL_succ (cnt : ℕ) {L : List (TokL × ℕ)}
    (hm : MergedRunFrames specL L) (ha : AnchoredFrames specL L) (hne : L ≠ []) :
    peelZeroL (pushZerosL (cnt + 1) L) = (0, pushZerosL cnt L) := by
  rw [pushZerosL_succ cnt hm ha hne]
  exact peelZeroL_bumpZeroL (mrgL_pushZerosL cnt hm) (ancL_pushZerosL cnt hne ha)
    (pushZerosL_ne_nil cnt hne)

private theorem pushZerosL_two_add (cnt : ℕ) {L : List (TokL × ℕ)}
    (hm : MergedRunFrames specL L) (ha : AnchoredFrames specL L) (hne : L ≠ []) :
    pushZerosL (cnt + 2) L = (.Z00, 0) :: pushZerosL cnt L := by
  rw [show cnt + 2 = (cnt + 1) + 1 by omega,
    pushZerosL_succ (cnt + 1) hm ha hne,
    pushZerosL_succ cnt hm ha hne,
    bumpZeroL_bumpZeroL (mrgL_pushZerosL cnt hm) (ancL_pushZerosL cnt hne ha)
      (pushZerosL_ne_nil cnt hne)]

private theorem ite_mono_true {P : Prop} [Decidable P] {a1 a2 b1 b2 : Bool}
    (ha : a1 = true → a2 = true) (hb : b1 = true → b2 = true)
    (h : (if P then a1 else b1) = true) : (if P then a2 else b2) = true := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h ⊢; exact ha h
  · rw [ite_eq_right hp] at h ⊢; exact hb h

private theorem and_mono_right {c : Bool} {a1 a2 : Bool}
    (ha : a1 = true → a2 = true) (h : (c && a1) = true) : (c && a2) = true := by
  simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, ha h.2⟩

private theorem okElOnes_mono_fn
    {fBr1 fBr2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fAl1 fAl2 : ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fZ1 fZ2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    (hBr : ∀ c b L, fBr1 c b L = true → fBr2 c b L = true)
    (hAl : ∀ dR c b L, fAl1 dR c b L = true → fAl2 dR c b L = true)
    (hZ : ∀ c b L, fZ1 c b L = true → fZ2 c b L = true) :
    ∀ (of k c b : ℕ) (L : List (TokL × ℕ)),
      okElOnes fBr1 fAl1 fZ1 of k c b L = true →
      okElOnes fBr2 fAl2 fZ2 of k c b L = true
  | 0, _, _, _, _, h => nomatch h
  | of + 1, k, c, b, L, h => by
      dsimp only [okElOnes] at h ⊢
      refine ite_mono_true id ?_ h
      intro h
      cases L with
      | nil =>
          dsimp only at h ⊢
          exact ite_mono_true id (ite_mono_true (hBr _ _ _) id) h
      | cons f rest =>
          rcases f with ⟨t, d0⟩
          cases t with
          | D011 => exact h
          | W001 => exact okElOnes_mono_fn hBr hAl hZ of (k + d0 + 1) c b rest h
          | D0011 => exact and_mono_right (hAl _ _ _ _) h
          | W01 =>
              cases rest with
              | nil =>
                  dsimp only at h ⊢
                  exact ite_mono_true id (ite_mono_true id (ite_mono_true (hBr _ _ _) id)) h
              | cons g gs =>
                  dsimp only at h ⊢
                  exact ite_mono_true id
                    (ite_mono_true (okElOnes_mono_fn hBr hAl hZ of (k + 1) c b _)
                      (ite_mono_true (hAl _ _ _ _) id)) h
          | Z00 =>
              cases rest with
              | nil => nomatch h
              | cons g gs =>
                  dsimp only at h ⊢
                  exact ite_mono_true id
                    (ite_mono_true
                      (ite_mono_true (ite_mono_true (hBr _ _ _) (ite_mono_true (hBr _ _ _) id)) id)
                      (ite_mono_true (ite_mono_true (hZ _ _ _) (ite_mono_true (hZ _ _ _) id)) id)) h

private theorem okElC_mono_fn
    {fBr1 fBr2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fAl1 fAl2 : ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool}
    (hBr : ∀ c b L, fBr1 c b L = true → fBr2 c b L = true)
    (hAl : ∀ dR c b L, fAl1 dR c b L = true → fAl2 dR c b L = true) :
    ∀ (cf k c b : ℕ) (L : List (TokL × ℕ)),
      okElC fBr1 fAl1 cf k c b L = true →
      okElC fBr2 fAl2 cf k c b L = true
  | 0, _, _, _, _, h => nomatch h
  | cf + 1, k, c, b, L, h =>
      okElOnes_mono_fn hBr hAl
        (fun c' b' L' h' => okElC_mono_fn hBr hAl cf 0 c' b' L' h')
        (onesL L + 1) k c b L h

private theorem okAl0Fuel_mono_fn
    {fBr1 fBr2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    (hBr : ∀ c b L, fBr1 c b L = true → fBr2 c b L = true) :
    ∀ (af dR c b : ℕ) (L : List (TokL × ℕ)),
      okAl0Fuel fBr1 af dR c b L = true →
      okAl0Fuel fBr2 af dR c b L = true
  | 0, _, _, _, _, h => nomatch h
  | af + 1, dR, c, b, L, h => by
      have ih := okAl0Fuel_mono_fn hBr af
      have hEl : ∀ c' b' L',
          okElC fBr1 (okAl0Fuel fBr1 af) (c' / 8 + 1) 0 c' b' L' = true →
          okElC fBr2 (okAl0Fuel fBr2 af) (c' / 8 + 1) 0 c' b' L' = true :=
        fun c' b' L' h' => okElC_mono_fn hBr ih (c' / 8 + 1) 0 c' b' L' h'
      cases L with
      | nil =>
          dsimp only [okAl0Fuel] at h ⊢
          exact ite_mono_true id
            (ite_mono_true
              (ite_mono_true id (ite_mono_true (and_mono_right (hEl _ _ _))
                (and_mono_right (hEl _ _ _))))
              (ite_mono_true
                (ite_mono_true id (ite_mono_true (and_mono_right (hEl _ _ _))
                  (and_mono_right (hEl _ _ _))))
                (ite_mono_true id (ite_mono_true (and_mono_right (hEl _ _ _))
                  (and_mono_right (hEl _ _ _)))))) h
      | cons f_hd r_tl =>
          dsimp only [okAl0Fuel] at h ⊢
          exact ite_mono_true id
            (ite_mono_true
              (ite_mono_true id (ite_mono_true (and_mono_right (hEl _ _ _)) (ih _ _ _ _)))
              (ite_mono_true
                (ite_mono_true id (ite_mono_true (and_mono_right (hEl _ _ _)) (ih _ _ _ _)))
                (ite_mono_true id (ite_mono_true (and_mono_right (hEl _ _ _)) (ih _ _ _ _))))) h

private theorem okBrAr_mono_fn
    {fBr1 fBr2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    (hBr : ∀ c b L, fBr1 c b L = true → fBr2 c b L = true)
    (c b : ℕ) (L : List (TokL × ℕ)) (h : okBrAr fBr1 c b L = true) :
    okBrAr fBr2 c b L = true := by
  dsimp only [okBrAr, okElAr, okAl0Ar] at h ⊢
  exact ite_mono_true id
    (ite_mono_true
      (okElC_mono_fn hBr (fun dR' c' b' L' h' => okAl0Fuel_mono_fn hBr _ dR' c' b' L' h') _ _ _ _ _)
      (okAl0Fuel_mono_fn hBr _ _ _ _ _)) h

private theorem fnBrOfAr_mono :
    ∀ (ar1 ar2 : ℕ), ar1 ≤ ar2 → ∀ c b L, fnBrOfAr ar1 c b L = true → fnBrOfAr ar2 c b L = true
  | 0, _, _, _, _, _, h => nomatch h
  | _ + 1, 0, har, _, _, _, _ => absurd har (by omega)
  | ar1 + 1, ar2 + 1, har, c, b, L, h =>
      okBrAr_mono_fn (fnBrOfAr_mono ar1 ar2 (by omega)) c b L h

private theorem okBr_mono (c b : ℕ) (L : List (TokL × ℕ)) (ar1 ar2 : ℕ)
    (har : ar1 ≤ ar2) (h : okBr c b L ar1 = true) :
    okBr c b L ar2 = true :=
  okBrAr_mono_fn (fnBrOfAr_mono ar1 ar2 har) c b L h

private theorem okEl_mono (k c b : ℕ) (L : List (TokL × ℕ)) (ar1 ar2 : ℕ)
    (har : ar1 ≤ ar2) (h : okEl k c b L ar1 = true) :
    okEl k c b L ar2 = true :=
  okElC_mono_fn (fnBrOfAr_mono ar1 ar2 har)
    (fun dR' c' b' L' h' => okAl0Fuel_mono_fn (fnBrOfAr_mono ar1 ar2 har) _ dR' c' b' L' h')
    _ k c b L h


private theorem okEl_w01_unified (k c b d0 : ℕ) (rest : List (TokL × ℕ)) (ar : ℕ)
    (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3) (hb7 : 7 ≤ b) (hbodd : b % 2 = 1) (hk : 2 * k + 3 ≤ b) :
    okEl k c b ((.W01, d0) :: rest) ar =
      let p := peelZeroL rest
      if p.1 = 0 then okEl (k + 1) c b p.2 ar
      else if p.1 = 1 then okAl0 (3 * k + 3) c b p.2 ar
      else false := by
  have hbad : (c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hkb : (!(decide (2 * k + 3 ≤ b))) = false := by simp only [decide_eq_true hk, Bool.not_true]
  cases rest with
  | nil =>
      dsimp [peelZeroL]
      conv_lhs => rw [okEl_eq]; rw [ite_eq_right (Bool.eq_false_iff.mp hbad)]; dsimp only;
      rw [ite_eq_right (Bool.eq_false_iff.mp hkb)]
      conv_rhs => rw [okEl_eq]; rw [ite_eq_right (Bool.eq_false_iff.mp hbad)]; dsimp only
  | cons g gs =>
      conv_lhs => rw [okEl_eq]; rw [ite_eq_right (Bool.eq_false_iff.mp hbad)]; dsimp only;
      rw [ite_eq_right (Bool.eq_false_iff.mp hkb)]

private def qd (m d : ℕ) (T : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushZerosL (3 * m + 1) ((.W01, 0) :: peelW001 d T)

private theorem mrgL_peelW001_of_not_w001 :
    ∀ (d : ℕ) {T : List (TokL × ℕ)},
      MergedRunFrames specL T → (∀ d' r', T ≠ (.W001, d') :: r') →
      MergedRunFrames specL (peelW001 d T)
  | 0, _, hm, _ => hm
  | k + 1, T, hm, hnw => by
      have heq : peelW001 (k + 1) T = pushW001 k T := by
        cases T with
        | nil => rfl
        | cons f r' =>
            rcases f with ⟨t, d'⟩
            cases t with
            | W001 => exact False.elim (hnw d' r' rfl)
            | Z00 | W01 | D011 | D0011 => rfl
      rw [heq]
      exact mergedRunFrames_pushRun (by decide) k hm

private theorem ancL_peelW001_of_anc :
    ∀ (d : ℕ) {T : List (TokL × ℕ)}, AnchoredFrames specL T → AnchoredFrames specL (peelW001 d T)
  | 0, _, ha => ha
  | k + 1, _, ha => ancL_nz (t := .W001) (by decide) k ha

private theorem qd_zero (d : ℕ) {T : List (TokL × ℕ)} (hnw : ∀ d' r', T ≠ (.W001, d') :: r') :
    qd 0 d T = (.W001, d) :: T := by
  dsimp [qd, pushZerosL, prependZ00]
  cases d with
  | zero =>
      dsimp [peelW001, bumpZeroL, pushW001, pushRun]
      cases T with
      | nil => rfl
      | cons f r =>
          rcases f with ⟨t, d'⟩
          cases t with
          | W001 => exact False.elim (hnw d' r rfl)
          | Z00 | W01 | D011 | D0011 => rfl
  | succ k => rfl

private theorem qd_succ_head_z00 (m d : ℕ) {T : List (TokL × ℕ)}
    (hmT : MergedRunFrames specL T) (haT : AnchoredFrames specL T)
    (hnw : ∀ d' r', T ≠ (.W001, d') :: r') :
    qd (m + 1) d T = (.Z00, 0) :: pushZerosL (3 * m + 2) ((.W01, 0) :: peelW001 d T) := by
  dsimp [qd]
  rw [show 3 * (m + 1) + 1 = (3 * m + 2) + 2 by omega]
  exact pushZerosL_two_add (3 * m + 2)
    (mergedRunFrames_cons_fixed rfl (mrgL_peelW001_of_not_w001 d hmT hnw))
    (ancL_nz (by decide) 0 (ancL_peelW001_of_anc d haT))
    (fun hc => nomatch hc)

private theorem all2L_qd_eq :
    ∀ (m d : ℕ) {T : List (TokL × ℕ)},
      MergedRunFrames specL T → AnchoredFrames specL T →
      (∀ d' r', T ≠ (.W001, d') :: r') →
      all2L (qd m d T) = all2L T
  | 0, d, T, _, _, hnw => by rw [qd_zero d hnw]; rfl
  | 1, d, T, _, _, _ => by
      have h1 : qd 1 d T = (.Z00, 0) :: (.Z00, 0) :: (.W01, 0) :: peelW001 d T := rfl
      rw [h1]
      cases d <;> rfl
  | 2, d, T, hmT, haT, hnw => by
      have h2 : qd 2 d T = (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: qd 0 d T := by
        dsimp [qd]
        have hm0 : MergedRunFrames specL ((.W01, 0) :: peelW001 d T) :=
          mergedRunFrames_cons_fixed rfl (mrgL_peelW001_of_not_w001 d hmT hnw)
        have ha0 : AnchoredFrames specL ((.W01, 0) :: peelW001 d T) :=
          ancL_nz (t := .W01) (by decide) 0 (ancL_peelW001_of_anc d haT)
        have hne0 : ((.W01, 0) :: peelW001 d T) ≠ [] := fun hc => nomatch hc
        rw [show (7 : ℕ) = ((1 + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
      rw [h2, qd_zero d hnw]
      rfl
  | m + 3, d, T, hmT, haT, hnw => by
      have hm0 : MergedRunFrames specL ((.W01, 0) :: peelW001 d T) :=
        mergedRunFrames_cons_fixed rfl (mrgL_peelW001_of_not_w001 d hmT hnw)
      have ha0 : AnchoredFrames specL ((.W01, 0) :: peelW001 d T) :=
        ancL_nz (t := .W01) (by decide) 0 (ancL_peelW001_of_anc d haT)
      have hne0 : ((.W01, 0) :: peelW001 d T) ≠ [] := fun hc => nomatch hc
      have h3 : qd (m + 3) d T = (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: qd (m + 1) d T := by
        dsimp [qd]
        rw [show 3 * (m + 3) + 1 = (((3 * (m + 1) + 1) + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
      rw [h3, qd_succ_head_z00 m d hmT haT hnw]
      dsimp [all2L]
      rw [← qd_succ_head_z00 m d hmT haT hnw]
      exact all2L_qd_eq (m + 1) d hmT haT hnw

private theorem drain_c11 {P Q c : ℕ} (hP : 1 ≤ P) (hQ : 2 ≤ Q)
    (hc : 8 * P * (Q - 1) + 3 ≤ c) : 11 ≤ c := by
  have h1 : 8 ≤ 8 * P * (Q - 1) :=
    calc 8 = 8 * 1 * 1 := rfl
      _ ≤ 8 * P * (Q - 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hP) (by omega)
  omega

private theorem drain_lin_eq {Q : ℕ} (hQ : 1 ≤ Q) :
    8 + 16 * (Q - 1) = 8 * (Q * 2 - 1) := by omega

private theorem drain_pow_ident (a b : ℕ) :
    8 * (2 ^ a) + 8 * (2 ^ (a + 1)) * (2 ^ b - 1) = 8 * (2 ^ a) * (2 ^ (b + 1) - 1) := by
  have hQ : 1 ≤ 2 ^ b := Nat.one_le_pow _ 2 (by decide)
  rw [Nat.pow_succ 2 a, Nat.pow_succ 2 b]
  calc 8 * 2 ^ a + 8 * (2 ^ a * 2) * (2 ^ b - 1)
      = (2 ^ a) * (8 + 16 * (2 ^ b - 1)) := by ring
    _ = (2 ^ a) * (8 * (2 ^ b * 2 - 1)) := by rw [drain_lin_eq hQ]
    _ = 8 * (2 ^ a) * (2 ^ b * 2 - 1) := by ring

private theorem drain_qd_m0_bounds {k0 c b : ℕ}
    (hc : 8 * (2 ^ k0) * (2 ^ 1 - 1) + 3 ≤ c) (hcm4 : c % 4 = 3)
    (hb : 2 * (k0 + 1) + 3 ≤ b) :
    11 ≤ c ∧ 2 * k0 + 3 ≤ b ∧
    8 * (2 ^ 0) * (2 ^ k0 - 1) + 3 ≤ c - 8 ∧ (c - 8) % 4 = 3 ∧
    2 * (0 + k0) + 3 ≤ b ∧
    c - 8 - 8 * (2 ^ 0) * (2 ^ k0 - 1) = c - 8 * (2 ^ k0) * (2 ^ 1 - 1) := by
  have hp : 1 ≤ 2 ^ k0 := Nat.one_le_pow _ 2 (by decide)
  simp only [Nat.pow_zero, Nat.pow_one] at hc ⊢
  omega

private theorem drain_qd_step_bounds {k0 m1 c b : ℕ}
    (hc : 8 * (2 ^ k0) * (2 ^ (m1 + 2) - 1) + 3 ≤ c) (hcm4 : c % 4 = 3)
    (hb : 2 * (k0 + (m1 + 2)) + 3 ≤ b) :
    11 ≤ c ∧ 2 * k0 + 3 ≤ b ∧
    (8 * (2 ^ 0) * (2 ^ k0 - 1) + 3 ≤ c - 8 ∧ (c - 8) % 4 = 3 ∧ 2 * (0 + k0) + 3 ≤ b) ∧
    c - 8 - 8 * (2 ^ 0) * (2 ^ k0 - 1) = c - 8 * (2 ^ k0) ∧
    (8 * (2 ^ (k0 + 1)) * (2 ^ (m1 + 1) - 1) + 3 ≤ c - 8 * (2 ^ k0) ∧
      (c - 8 * (2 ^ k0)) % 4 = 3 ∧ 2 * (k0 + 1 + (m1 + 1)) + 3 ≤ b) ∧
    c - 8 * (2 ^ k0) - 8 * (2 ^ (k0 + 1)) * (2 ^ (m1 + 1) - 1) =
      c - 8 * (2 ^ k0) * (2 ^ (m1 + 2) - 1) := by
  have hp_k0 : 1 ≤ 2 ^ k0 := Nat.one_le_pow _ 2 (by decide)
  have hp4 : 4 ≤ 2 ^ (m1 + 2) :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (m1 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc11 := drain_c11 hp_k0 (Nat.le_trans (by decide) hp4) hc
  have h2 : 8 * (2 ^ k0) * 2 ≤ 8 * (2 ^ k0) * (2 ^ (m1 + 2) - 1) :=
    Nat.mul_le_mul_left (8 * (2 ^ k0)) (by omega)
  have hident : 8 * (2 ^ k0) + 8 * (2 ^ (k0 + 1)) * (2 ^ (m1 + 1) - 1) =
      8 * (2 ^ k0) * (2 ^ (m1 + 2) - 1) := drain_pow_ident k0 (m1 + 1)
  simp only [Nat.pow_zero]
  generalize 8 * (2 ^ k0) * (2 ^ (m1 + 2) - 1) = A,
    8 * (2 ^ (k0 + 1)) * (2 ^ (m1 + 1) - 1) = B, 2 ^ k0 = P at hp_k0 hc11 h2 hident hc ⊢
  clear hp4
  omega

private theorem okEl_drain_qd_zero (k0 d c b : ℕ) (T : List (TokL × ℕ)) (ar : ℕ)
    (hnw : ∀ d' r', T ≠ (.W001, d') :: r')
    (hc3 : 3 ≤ c) (hc_m4 : c % 4 = 3) (hb7 : 7 ≤ b) (hb_odd : b % 2 = 1) :
    okEl k0 c b (qd 0 d T) ar =
      okEl (k0 + 0 + d + 1) (c - 8 * (2 ^ k0) * (2 ^ 0 - 1)) b T ar := by
  rw [qd_zero d hnw]
  have hbad := guard_el_false hc3 hc_m4 hb7 hb_odd
  conv_lhs => rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  simp only [Nat.pow_zero, Nat.sub_self, Nat.mul_zero, Nat.sub_zero, Nat.add_zero]

private theorem okEl_drain_qd_inner (S : ℕ)
    (ihS : ∀ (m k0 d c b : ℕ) (T : List (TokL × ℕ)) (ar : ℕ),
      k0 + m ≤ S →
      MergedRunFrames specL T → AnchoredFrames specL T → all2L T = false →
      (∀ d' r', T ≠ (.W001, d') :: r') →
      8 * (2 ^ k0) * (2 ^ m - 1) + 3 ≤ c → c % 4 = 3 →
      2 * (k0 + m) + 3 ≤ b → 7 ≤ b → b % 2 = 1 →
      okEl k0 c b (qd m d T) ar =
        okEl (k0 + m + d + 1) (c - 8 * (2 ^ k0) * (2 ^ m - 1)) b T ar) :
    ∀ (m k0 d c b : ℕ) (T : List (TokL × ℕ)) (ar : ℕ),
      k0 + m ≤ S + 1 →
      MergedRunFrames specL T → AnchoredFrames specL T → all2L T = false →
      (∀ d' r', T ≠ (.W001, d') :: r') →
      8 * (2 ^ k0) * (2 ^ m - 1) + 3 ≤ c → c % 4 = 3 →
      2 * (k0 + m) + 3 ≤ b → 7 ≤ b → b % 2 = 1 →
      okEl k0 c b (qd m d T) ar =
        okEl (k0 + m + d + 1) (c - 8 * (2 ^ k0) * (2 ^ m - 1)) b T ar
  | 0, k0, d, c, b, T, ar, _, _, _, _, hnw, hc_ge, hc_m4, _, hb7, hb_odd =>
      okEl_drain_qd_zero k0 d c b T ar hnw (by omega) hc_m4 hb7 hb_odd
  | 1, k0, d, c, b, T, ar, hS, hmT, haT, hallF, hnw, hc_ge, hc_m4, hb_ge, hb7, hb_odd => by
      have hm0_base : MergedRunFrames specL ((.W01, 0) :: peelW001 d T) :=
        mergedRunFrames_cons_fixed rfl (mrgL_peelW001_of_not_w001 d hmT hnw)
      have ha0_base : AnchoredFrames specL ((.W01, 0) :: peelW001 d T) :=
        ancL_nz (t := .W01) (by decide) 0 (ancL_peelW001_of_anc d haT)
      have hne0_base : ((.W01, 0) :: peelW001 d T) ≠ [] := fun hc => nomatch hc
      have hhead := qd_succ_head_z00 0 d hmT haT hnw
      have hno_short : (all2L ((.Z00, 0) :: pushZerosL 2 ((.W01, 0) :: peelW001 d T)) &&
          decide (dropAll2 k0 ((.Z00, 0) :: pushZerosL 2 ((.W01, 0) :: peelW001 d T)) < c))
            = false := by
        rw [← hhead, all2L_qd_eq 1 d hmT haT hnw, hallF]; rfl
      have hp_rest : peelZeroL (pushZerosL 2 ((.W01, 0) :: peelW001 d T)) = (0, qd 0 d T) :=
        peelZeroL_pushZerosL_succ 1 hm0_base ha0_base hne0_base
      rcases drain_qd_m0_bounds hc_ge hc_m4 hb_ge with
        ⟨hc11, hkb, hc_s, hcm4_s, hb_s, hc_fin⟩
      rw [hhead, okEl_z00_drain0_eq k0 c b 0 ar (pushZerosL_ne_nil 2 hne0_base) hno_short
        hc11 hc_m4 hb7 hb_odd hkb (congrArg Prod.fst hp_rest), congrArg Prod.snd hp_rest]
      have hqd0 : pushZerosL (3 * k0 + 1) ((.W01, 0) :: qd 0 d T) = qd k0 (d + 1) T := by
        rw [qd_zero d hnw]; rfl
      rw [hqd0, ihS k0 0 (d + 1) (c - 8) b T ar (by omega) hmT haT hallF hnw
        hc_s hcm4_s hb_s hb7 hb_odd, hc_fin,
        show 0 + k0 + (d + 1) + 1 = k0 + 1 + d + 1 by omega]
  | m1 + 2, k0, d, c, b, T, ar, hS, hmT, haT, hallF, hnw, hc_ge, hc_m4, hb_ge, hb7, hb_odd => by
      have hm0_base : MergedRunFrames specL ((.W01, 0) :: peelW001 d T) :=
        mergedRunFrames_cons_fixed rfl (mrgL_peelW001_of_not_w001 d hmT hnw)
      have ha0_base : AnchoredFrames specL ((.W01, 0) :: peelW001 d T) :=
        ancL_nz (t := .W01) (by decide) 0 (ancL_peelW001_of_anc d haT)
      have hne0_base : ((.W01, 0) :: peelW001 d T) ≠ [] := fun hc => nomatch hc
      have hhead := qd_succ_head_z00 (m1 + 1) d hmT haT hnw
      have hno_short : (all2L ((.Z00, 0) :: pushZerosL (3 * (m1 + 1) + 2)
        ((.W01, 0) :: peelW001 d T)) &&
          decide (dropAll2 k0 ((.Z00, 0) :: pushZerosL (3 * (m1 + 1) + 2)
            ((.W01, 0) :: peelW001 d T)) < c)) = false := by
        rw [← hhead, all2L_qd_eq (m1 + 2) d hmT haT hnw, hallF]; rfl
      have hp_rest : peelZeroL (pushZerosL (3 * (m1 + 1) + 2) ((.W01, 0) :: peelW001 d T)) =
          (0, qd (m1 + 1) d T) := by
        rw [show 3 * (m1 + 1) + 2 = (3 * (m1 + 1) + 1) + 1 by omega]
        exact peelZeroL_pushZerosL_succ (3 * (m1 + 1) + 1) hm0_base ha0_base hne0_base
      rcases drain_qd_step_bounds hc_ge hc_m4 hb_ge with
        ⟨hc11, hkb, ⟨hc_k0, hcm4_k0, hb_k0⟩, hc_rem, ⟨hc_nx, hcm4_nx, hb_nx⟩, hc_fin⟩
      rw [hhead, okEl_z00_drain0_eq k0 c b 0 ar (pushZerosL_ne_nil _ hne0_base) hno_short
        hc11 hc_m4 hb7 hb_odd hkb (congrArg Prod.fst hp_rest), congrArg Prod.snd hp_rest]
      have hm_qdm : MergedRunFrames specL (qd (m1 + 1) d T) :=
        mrgL_pushZerosL (3 * (m1 + 1) + 1) hm0_base
      have ha_qdm : AnchoredFrames specL (qd (m1 + 1) d T) :=
        ancL_pushZerosL (3 * (m1 + 1) + 1) hne0_base ha0_base
      have hall_qdm : all2L (qd (m1 + 1) d T) = false := by
        rw [all2L_qd_eq (m1 + 1) d hmT haT hnw, hallF]
      have hnw_qdm : ∀ d' r', qd (m1 + 1) d T ≠ (.W001, d') :: r' := by
        intro d' r' hc
        rw [qd_succ_head_z00 m1 d hmT haT hnw] at hc
        nomatch hc
      have hqd_wrap : pushZerosL (3 * k0 + 1) ((.W01, 0) :: qd (m1 + 1) d T) =
          qd k0 0 (qd (m1 + 1) d T) := rfl
      rw [hqd_wrap, ihS k0 0 0 (c - 8) b (qd (m1 + 1) d T) ar (by omega)
        hm_qdm ha_qdm hall_qdm hnw_qdm hc_k0 hcm4_k0 hb_k0 hb7 hb_odd,
        show 0 + k0 + 0 + 1 = k0 + 1 by omega, hc_rem,
        okEl_drain_qd_inner S ihS (m1 + 1) (k0 + 1) d (c - 8 * (2 ^ k0)) b T ar (by omega)
          hmT haT hallF hnw hc_nx hcm4_nx hb_nx hb7 hb_odd,
        show k0 + 1 + (m1 + 1) + d + 1 = k0 + (m1 + 2) + d + 1 by omega, hc_fin]

private theorem okEl_drain_qd_outer :
    ∀ (S m k0 d c b : ℕ) (T : List (TokL × ℕ)) (ar : ℕ),
      k0 + m ≤ S →
      MergedRunFrames specL T → AnchoredFrames specL T → all2L T = false →
      (∀ d' r', T ≠ (.W001, d') :: r') →
      8 * (2 ^ k0) * (2 ^ m - 1) + 3 ≤ c → c % 4 = 3 →
      2 * (k0 + m) + 3 ≤ b → 7 ≤ b → b % 2 = 1 →
      okEl k0 c b (qd m d T) ar =
        okEl (k0 + m + d + 1) (c - 8 * (2 ^ k0) * (2 ^ m - 1)) b T ar
  | 0, 0, k0, d, c, b, T, ar, _, _, _, _, hnw, hc_ge, hc_m4, _, hb7, hb_odd =>
      okEl_drain_qd_zero k0 d c b T ar hnw (by omega) hc_m4 hb7 hb_odd
  | 0, _ + 1, _, _, _, _, _, _, hS, _, _, _, _, _, _, _, _, _ => absurd hS (by omega)
  | S + 1, m, k0, d, c, b, T, ar, hS, hmT, haT, hallF, hnw, hc_ge, hc_m4, hb_ge, hb7, hb_odd =>
      okEl_drain_qd_inner S (okEl_drain_qd_outer S) m k0 d c b T ar hS
        hmT haT hallF hnw hc_ge hc_m4 hb_ge hb7 hb_odd

private theorem okEl_drain_qd (k0 m d c b : ℕ) (T : List (TokL × ℕ)) (ar : ℕ)
    (hmT : MergedRunFrames specL T)
    (haT : AnchoredFrames specL T)
    (hallF : all2L T = false)
    (hnw : ∀ d' r', T ≠ (.W001, d') :: r')
    (hc_ge : 8 * (2 ^ k0) * (2 ^ m - 1) + 3 ≤ c)
    (hc_m4 : c % 4 = 3)
    (hb_ge : 2 * (k0 + m) + 3 ≤ b)
    (hb7 : 7 ≤ b)
    (hb_odd : b % 2 = 1) :
    okEl k0 c b (qd m d T) ar =
      okEl (k0 + m + d + 1) (c - 8 * (2 ^ k0) * (2 ^ m - 1)) b T ar :=
  okEl_drain_qd_outer (k0 + m) m k0 d c b T ar le_rfl
    hmT haT hallF hnw hc_ge hc_m4 hb_ge hb7 hb_odd

private theorem drain_3k_step_bounds {m k c b : ℕ}
    (hc : 8 * (2 ^ m) * (2 ^ (k + 1) - 1) + 3 ≤ c) (hcm4 : c % 4 = 3)
    (hb : 2 * (m + (k + 1)) + 3 ≤ b) :
    11 ≤ c ∧ 2 * m + 3 ≤ b ∧
    (8 * (2 ^ 0) * (2 ^ m - 1) + 3 ≤ c - 8 ∧ (c - 8) % 4 = 3 ∧ 2 * (0 + m) + 3 ≤ b) ∧
    c - 8 - 8 * (2 ^ 0) * (2 ^ m - 1) = c - 8 * (2 ^ m) ∧
    (8 * (2 ^ (m + 1)) * (2 ^ k - 1) + 3 ≤ c - 8 * (2 ^ m) ∧
      (c - 8 * (2 ^ m)) % 4 = 3 ∧ 2 * (m + 1 + k) + 3 ≤ b) ∧
    c - 8 * (2 ^ m) - 8 * (2 ^ (m + 1)) * (2 ^ k - 1) =
      c - 8 * (2 ^ m) * (2 ^ (k + 1) - 1) := by
  have hp_m : 1 ≤ 2 ^ m := Nat.one_le_pow _ 2 (by decide)
  have hp_k1 : 2 ≤ 2 ^ (k + 1) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc11 := drain_c11 hp_m hp_k1 hc
  have hle : 8 * (2 ^ m) ≤ 8 * (2 ^ m) * (2 ^ (k + 1) - 1) :=
    Nat.le_mul_of_pos_right (8 * (2 ^ m)) (by omega)
  have hident := drain_pow_ident m k
  simp only [Nat.pow_zero]
  generalize 8 * (2 ^ m) * (2 ^ (k + 1) - 1) = A,
    8 * (2 ^ (m + 1)) * (2 ^ k - 1) = B, 2 ^ m = P at hp_m hc11 hle hident hc ⊢
  clear hp_k1
  omega

private theorem okEl_drain_3k :
    ∀ (k m c b : ℕ) (X : List (TokL × ℕ)) (ar : ℕ),
      MergedRunFrames specL X →
      AnchoredFrames specL X →
      X ≠ [] →
      (∀ n, all2L (pushZerosL (3 * n) X) = false) →
      (∀ d' r', X ≠ (.W001, d') :: r') →
      8 * (2 ^ m) * (2 ^ k - 1) + 3 ≤ c →
      c % 4 = 3 →
      2 * (m + k) + 3 ≤ b →
      7 ≤ b →
      b % 2 = 1 →
      okEl m c b (pushZerosL (3 * k) X) ar =
        okEl (m + k) (c - 8 * (2 ^ m) * (2 ^ k - 1)) b X ar
  | 0, m, c, b, X, ar, _, _, _, _, _, _, _, _, _, _ => by
      simp [pushZerosL, prependZ00]
  | k + 1, m, c, b, X, ar, hmX, haX, hneX, hallX, hnwX, hc_ge, hc_m4, hb_ge, hb7, hb_odd => by
      have hhead : pushZerosL (3 * (k + 1)) X = (.Z00, 0) :: pushZerosL (3 * k + 1) X := by
        rw [show 3 * (k + 1) = (3 * k + 1) + 2 by omega]
        exact pushZerosL_two_add (3 * k + 1) hmX haX hneX
      have hp_rest : peelZeroL (pushZerosL (3 * k + 1) X) = (0, pushZerosL (3 * k) X) := by
        rw [show 3 * k + 1 = (3 * k) + 1 by omega]
        exact peelZeroL_pushZerosL_succ (3 * k) hmX haX hneX
      have hno_short : (all2L ((.Z00, 0) :: pushZerosL (3 * k + 1) X) &&
          decide (dropAll2 m ((.Z00, 0) :: pushZerosL (3 * k + 1) X) < c)) = false := by
        rw [← hhead, hallX (k + 1)]; rfl
      rcases drain_3k_step_bounds hc_ge hc_m4 hb_ge with
        ⟨hc11, hkb, ⟨hc_m, hcm4_m, hb_m⟩, hc_rem, ⟨hc_nx, hcm4_nx, hb_nx⟩, hc_fin⟩
      rw [hhead, okEl_z00_drain0_eq m c b 0 ar (pushZerosL_ne_nil _ hneX) hno_short
        hc11 hc_m4 hb7 hb_odd hkb (congrArg Prod.fst hp_rest), congrArg Prod.snd hp_rest]
      have hnw_3k : ∀ d' r', pushZerosL (3 * k) X ≠ (.W001, d') :: r' := by
        cases k with
        | zero => simpa [pushZerosL, prependZ00] using hnwX
        | succ k' =>
            intro d' r' hc
            rw [show 3 * (k' + 1) = (3 * k' + 1) + 2 by omega,
              pushZerosL_two_add (3 * k' + 1) hmX haX hneX] at hc
            nomatch hc
      have hqd_wrap : pushZerosL (3 * m + 1) ((.W01, 0) :: pushZerosL (3 * k) X) =
          qd m 0 (pushZerosL (3 * k) X) := rfl
      rw [hqd_wrap, okEl_drain_qd 0 m 0 (c - 8) b (pushZerosL (3 * k) X) ar
        (mrgL_pushZerosL (3 * k) hmX) (ancL_pushZerosL (3 * k) hneX haX)
        (hallX k) hnw_3k hc_m hcm4_m hb_m hb7 hb_odd,
        show 0 + m + 0 + 1 = m + 1 by omega, hc_rem,
        okEl_drain_3k k (m + 1) (c - 8 * (2 ^ m)) b X ar
          hmX haX hneX hallX hnwX hc_nx hcm4_nx hb_nx hb7 hb_odd,
        show m + 1 + k = m + (k + 1) by omega, hc_fin]

private theorem all2L_3k_w01 (Ls : List (TokL × ℕ)) (hmLs : MergedRunFrames specL Ls)
    (haLs : AnchoredFrames specL Ls) :
    ∀ n, all2L (pushZerosL (3 * n) ((.W01, 0) :: Ls)) = false
  | 0 => rfl
  | 1 => by
      dsimp [pushZerosL, prependZ00, bumpZeroL, pushW001, pushRun]
      cases Ls with
      | nil => rfl
      | cons g gs => rcases g with ⟨tg, _⟩; cases tg <;> rfl
  | 2 => rfl
  | n + 3 => by
      have hm0 : MergedRunFrames specL ((.W01, 0) :: Ls) := mergedRunFrames_cons_fixed rfl hmLs
      have ha0 : AnchoredFrames specL ((.W01, 0) :: Ls) := ancL_nz (by decide) 0 haLs
      have hne0 : ((.W01, 0) :: Ls) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosL (3 * (n + 3)) ((.W01, 0) :: Ls) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * (n + 1)) ((.W01, 0) :: Ls) := by
        rw [show 3 * (n + 3) = (((3 * (n + 1)) + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
      have hz : pushZerosL (3 * (n + 1)) ((.W01, 0) :: Ls) =
          (.Z00, 0) :: pushZerosL (3 * n + 1) ((.W01, 0) :: Ls) := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega]
        exact pushZerosL_two_add _ hm0 ha0 hne0
      rw [hstep, hz]; dsimp [all2L]; rw [← hz]
      exact all2L_3k_w01 Ls hmLs haLs (n + 1)

private theorem all2L_3k_d0011 (Ls : List (TokL × ℕ)) (hmLs : MergedRunFrames specL Ls)
    (haLs : AnchoredFrames specL Ls) :
    ∀ n, all2L (pushZerosL (3 * n) ((.D0011, 0) :: Ls)) = false
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
      have hm0 : MergedRunFrames specL ((.D0011, 0) :: Ls) := mergedRunFrames_cons_fixed rfl hmLs
      have ha0 : AnchoredFrames specL ((.D0011, 0) :: Ls) := ancL_nz (by decide) 0 haLs
      have hne0 : ((.D0011, 0) :: Ls) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosL (3 * (n + 3)) ((.D0011, 0) :: Ls) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * (n + 1)) ((.D0011, 0) :: Ls) := by
        rw [show 3 * (n + 3) = (((3 * (n + 1)) + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
      have hz : pushZerosL (3 * (n + 1)) ((.D0011, 0) :: Ls) =
          (.Z00, 0) :: pushZerosL (3 * n + 1) ((.D0011, 0) :: Ls) := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega]
        exact pushZerosL_two_add _ hm0 ha0 hne0
      rw [hstep, hz]; dsimp [all2L]; rw [← hz]
      exact all2L_3k_d0011 Ls hmLs haLs (n + 1)

private theorem all2L_3k_d011 (Ls : List (TokL × ℕ)) (hmLs : MergedRunFrames specL Ls)
    (haLs : AnchoredFrames specL Ls) :
    ∀ n, all2L (pushZerosL (3 * n) ((.D011, 0) :: Ls)) = false
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
      have hm0 : MergedRunFrames specL ((.D011, 0) :: Ls) := mergedRunFrames_cons_fixed rfl hmLs
      have ha0 : AnchoredFrames specL ((.D011, 0) :: Ls) := ancL_nz (by decide) 0 haLs
      have hne0 : ((.D011, 0) :: Ls) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosL (3 * (n + 3)) ((.D011, 0) :: Ls) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * (n + 1)) ((.D011, 0) :: Ls) := by
        rw [show 3 * (n + 3) = (((3 * (n + 1)) + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
      have hz : pushZerosL (3 * (n + 1)) ((.D011, 0) :: Ls) =
          (.Z00, 0) :: pushZerosL (3 * n + 1) ((.D011, 0) :: Ls) := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega]
        exact pushZerosL_two_add _ hm0 ha0 hne0
      rw [hstep, hz]; dsimp [all2L]; rw [← hz]
      exact all2L_3k_d011 Ls hmLs haLs (n + 1)

private theorem all2L_3k_z00_w01 (Ls : List (TokL × ℕ)) (hmLs : MergedRunFrames specL Ls)
    (haLs : AnchoredFrames specL Ls) :
    ∀ n, all2L (pushZerosL (3 * n) ((.Z00, 0) :: (.W01, 0) :: Ls)) = false
  | 0 => rfl
  | 1 => by
      dsimp [pushZerosL, prependZ00, bumpZeroL, pushW001, pushRun]
      cases Ls with
      | nil => rfl
      | cons g gs => rcases g with ⟨tg, _⟩; cases tg <;> rfl
  | n + 2 => by
      have hm0 : MergedRunFrames specL ((.Z00, 0) :: (.W01, 0) :: Ls) :=
        mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl hmLs)
      have ha0 : AnchoredFrames specL ((.Z00, 0) :: (.W01, 0) :: Ls) :=
        anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (fun hc => by cases hc)
          (ancL_nz (t := .W01) (by decide) 0 haLs)
      have hne0 : ((.Z00, 0) :: (.W01, 0) :: Ls) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosL (3 * (n + 2)) ((.Z00, 0) :: (.W01, 0) :: Ls) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * n)
            ((.Z00, 0) :: (.W01, 0) :: Ls) := by
        rw [show 3 * (n + 2) = (((3 * n) + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
      have hz : ∃ d4 r4, pushZerosL (3 * n) ((.Z00, 0) :: (.W01, 0) :: Ls) = (.Z00, d4) :: r4 := by
        cases n with
        | zero => exact ⟨0, (.W01, 0) :: Ls, rfl⟩
        | succ n' =>
            refine ⟨0, pushZerosL (3 * n' + 1) ((.Z00, 0) :: (.W01, 0) :: Ls), ?_⟩
            rw [show 3 * (n' + 1) = (3 * n' + 1) + 2 by omega]
            exact pushZerosL_two_add _ hm0 ha0 hne0
      rcases hz with ⟨d4, r4, heqz⟩
      rw [hstep, heqz]; dsimp [all2L]; rw [← heqz]
      exact all2L_3k_z00_w01 Ls hmLs haLs n

private theorem all2L_3k_z00_z00_w001 :
    ∀ n, all2L (pushZerosL (3 * n) [(.Z00, 0), (.Z00, 0), (.W001, 0)]) = false
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have hm0 : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
        mergedRunFrames_cons_fixed rfl
          (mergedRunFrames_cons_fixed rfl (mrgL_pushW001 0 mrgL_nil))
      have ha0 : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
        anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (fun hc => by cases hc)
          (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (fun hc => by cases hc)
            (ancL_nz (t := .W001) (by decide) 0 trivial))
      have hne0 : ([(.Z00, 0), (.Z00, 0), (.W001, 0)] : List (TokL × ℕ)) ≠ [] :=
        fun hc => nomatch hc
      have hstep : pushZerosL (3 * (n + 2)) [(.Z00, 0), (.Z00, 0), (.W001, 0)] =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) ::
            pushZerosL (3 * n) [(.Z00, 0), (.Z00, 0), (.W001, 0)] := by
        rw [show 3 * (n + 2) = (((3 * n) + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
      have hz : ∃ d4 r4, pushZerosL (3 * n) [(.Z00, 0), (.Z00, 0), (.W001, 0)] =
          (.Z00, d4) :: r4 := by
        cases n with
        | zero => exact ⟨0, [(.Z00, 0), (.W001, 0)], rfl⟩
        | succ n' =>
            refine ⟨0, pushZerosL (3 * n' + 1) [(.Z00, 0), (.Z00, 0), (.W001, 0)], ?_⟩
            rw [show 3 * (n' + 1) = (3 * n' + 1) + 2 by omega]
            exact pushZerosL_two_add _ hm0 ha0 hne0
      rcases hz with ⟨d4, r4, heqz⟩
      rw [hstep, heqz]; dsimp [all2L]; rw [← heqz]
      exact all2L_3k_z00_z00_w001 n

private theorem kAfterAll2_shift :
    ∀ (L : List (TokL × ℕ)), all2L L = true → ∀ a b : ℕ,
      kAfterAll2 (a + b) L = a + kAfterAll2 b L
  | [], _, a, b => by simp [kAfterAll2]
  | (.W001, d) :: r1, h, a, b => by
      dsimp [all2L] at h; dsimp [kAfterAll2]
      rw [show a + b + d + 1 = a + (b + d + 1) by omega, kAfterAll2_shift r1 h a (b + d + 1)]
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3, h, a, b => by
      dsimp [all2L] at h; dsimp [kAfterAll2]
      rw [show a + b + 2 = a + (b + 2) by omega, kAfterAll2_shift r3 h a (b + 2)]
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4, h, a, b => by
      dsimp [all2L] at h; dsimp [kAfterAll2]
      rw [show a + b + d3 + 3 = a + (b + d3 + 3) by omega, kAfterAll2_shift r4 h a (b + d3 + 3)]
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4, h, a, b => by
      dsimp [all2L] at h; dsimp [kAfterAll2]
      rw [show a + b + 2 = a + (b + 2) by omega, kAfterAll2_shift ((.Z00, d4) :: r4) h a (b + 2)]
  | [(.Z00, _)], h, _, _ => nomatch h
  | [(.Z00, _), (.Z00, _)], h, _, _ => nomatch h
  | (.Z00, _) :: (.W01, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.W001, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | [(.Z00, _), (.Z00, _), (.Z00, _)], h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.W01, _) :: _, h, _, _ => nomatch h
  | (.D011, _) :: _, h, _, _ => nomatch h
  | (.D0011, _) :: _, h, _, _ => nomatch h

private theorem kAfterAll2_zero_shift {L : List (TokL × ℕ)} (h : all2L L = true) (a : ℕ) :
    kAfterAll2 a L = a + kAfterAll2 0 L := by
  have heq := kAfterAll2_shift L h a 0
  rwa [Nat.add_zero] at heq

private theorem dropAll2_shift :
    ∀ (L : List (TokL × ℕ)), all2L L = true → ∀ a b : ℕ,
      dropAll2 (a + b) L = (2 ^ a) * dropAll2 b L
  | [], _, a, b => by simp [dropAll2]
  | (.W001, d) :: r1, h, a, b => by
      dsimp [all2L] at h; dsimp [dropAll2]
      rw [show a + b + d + 1 = a + (b + d + 1) by omega, dropAll2_shift r1 h a (b + d + 1)]
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3, h, a, b => by
      dsimp [all2L] at h; dsimp [dropAll2]
      rw [show a + b + 2 = a + (b + 2) by omega, dropAll2_shift r3 h a (b + 2), Nat.pow_add 2 a b]
      ring
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4, h, a, b => by
      dsimp [all2L] at h; dsimp [dropAll2]
      rw [show a + b + d3 + 3 = a + (b + d3 + 3) by omega, dropAll2_shift r4 h a (b + d3 + 3),
        Nat.pow_add 2 a b]
      ring
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4, h, a, b => by
      dsimp [all2L] at h; dsimp [dropAll2]
      rw [show a + b + 2 = a + (b + 2) by omega, dropAll2_shift ((.Z00, d4) :: r4) h a (b + 2),
        Nat.pow_add 2 a b]
      ring
  | [(.Z00, _)], h, _, _ => nomatch h
  | [(.Z00, _), (.Z00, _)], h, _, _ => nomatch h
  | (.Z00, _) :: (.W01, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.W001, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | [(.Z00, _), (.Z00, _), (.Z00, _)], h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.W01, _) :: _, h, _, _ => nomatch h
  | (.D011, _) :: _, h, _, _ => nomatch h
  | (.D0011, _) :: _, h, _, _ => nomatch h

private theorem dropAll2_zero_shift {L : List (TokL × ℕ)} (h : all2L L = true) (a : ℕ) :
    dropAll2 a L = (2 ^ a) * dropAll2 0 L := by
  have heq := dropAll2_shift L h a 0
  rwa [Nat.add_zero] at heq

private theorem dropAll2_step_le {P D K : ℕ} (hP : 2 ≤ P) (h : D + 4 ≤ 4 * K) :
    P * D + 8 ≤ 4 * (P * K) := by
  have h1 : P * (D + 4) ≤ P * (4 * K) := Nat.mul_le_mul_left P h
  have h2 : 8 ≤ 4 * P := by omega
  calc P * D + 8 ≤ P * D + 4 * P := Nat.add_le_add_left h2 (P * D)
    _ = P * (D + 4) := by ring
    _ ≤ P * (4 * K) := h1
    _ = 4 * (P * K) := by ring

private theorem dropAll2_z2_le {D K : ℕ} (h : D + 4 ≤ 4 * K) :
    2 * 4 + 4 * D + 8 ≤ 4 * (4 * K) := by omega

private theorem dropAll2_z3_le {P D K : ℕ} (hP : 8 ≤ P) (h : D + 4 ≤ 4 * K) :
    6 * 4 + P * D + 8 ≤ 4 * (P * K) := by
  have h1 : P * (D + 4) ≤ P * (4 * K) := Nat.mul_le_mul_left P h
  have h2 : 32 ≤ 4 * P := by omega
  calc 6 * 4 + P * D + 8 = P * D + 32 := by ring
    _ ≤ P * D + 4 * P := Nat.add_le_add_left h2 (P * D)
    _ = P * (D + 4) := by ring
    _ ≤ P * (4 * K) := h1
    _ = 4 * (P * K) := by ring

private theorem dropAll2_z4_le {D K : ℕ} (h : D + 8 ≤ 4 * K) :
    6 * 4 + 4 * D + 8 ≤ 4 * (4 * K) := by omega

private theorem dropAll2_if_le4 {D K : ℕ} {P : Prop} [Decidable P]
    (h : D + (if P then 4 else 8) ≤ 4 * K) : D + 4 ≤ 4 * K := by
  split_ifs at h <;> omega

private theorem dropAll2_lt_bound :
    ∀ (L : List (TokL × ℕ)), all2L L = true →
      dropAll2 0 L + (if L = [] then 4 else 8) ≤ 4 * (2 ^ kAfterAll2 0 L)
  | [], _ => by simp [dropAll2, kAfterAll2]
  | (.W001, d) :: r1, h => by
      dsimp [all2L] at h
      have ih4 := dropAll2_if_le4 (dropAll2_lt_bound r1 h)
      simp only [reduceCtorEq, ↓reduceIte]
      dsimp [dropAll2, kAfterAll2]
      rw [dropAll2_zero_shift h (0 + d + 1), kAfterAll2_zero_shift h (0 + d + 1),
        Nat.pow_add 2 (0 + d + 1) (kAfterAll2 0 r1)]
      have hp : 2 ≤ 2 ^ (0 + d + 1) :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (0 + d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact dropAll2_step_le hp ih4
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3, h => by
      dsimp [all2L] at h
      have ih4 := dropAll2_if_le4 (dropAll2_lt_bound r3 h)
      simp only [reduceCtorEq, ↓reduceIte]
      dsimp [dropAll2, kAfterAll2]
      rw [dropAll2_zero_shift h 2, kAfterAll2_zero_shift h 2, Nat.pow_add 2 2 (kAfterAll2 0 r3)]
      exact dropAll2_z2_le ih4
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4, h => by
      dsimp [all2L] at h
      have ih4 := dropAll2_if_le4 (dropAll2_lt_bound r4 h)
      simp only [reduceCtorEq, ↓reduceIte]
      dsimp [dropAll2, kAfterAll2]
      rw [dropAll2_zero_shift h (0 + d3 + 3), kAfterAll2_zero_shift h (0 + d3 + 3),
        Nat.pow_add 2 (0 + d3 + 3) (kAfterAll2 0 r4)]
      have hp : 8 ≤ 2 ^ (0 + d3 + 3) :=
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ (0 + d3 + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      exact dropAll2_z3_le hp ih4
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4, h => by
      dsimp [all2L] at h
      have ih := dropAll2_lt_bound ((.Z00, d4) :: r4) h
      simp only [reduceCtorEq, ↓reduceIte] at ih ⊢
      dsimp [dropAll2, kAfterAll2]
      rw [dropAll2_zero_shift h 2, kAfterAll2_zero_shift h 2,
        Nat.pow_add 2 2 (kAfterAll2 0 ((.Z00, d4) :: r4))]
      exact dropAll2_z4_le ih
  | [(.Z00, _)], h => nomatch h
  | [(.Z00, _), (.Z00, _)], h => nomatch h
  | (.Z00, _) :: (.W01, _) :: _, h => nomatch h
  | (.Z00, _) :: (.W001, _) :: _, h => nomatch h
  | (.Z00, _) :: (.D011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.D0011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h => nomatch h
  | [(.Z00, _), (.Z00, _), (.Z00, _)], h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h => nomatch h
  | (.W01, _) :: _, h => nomatch h
  | (.D011, _) :: _, h => nomatch h
  | (.D0011, _) :: _, h => nomatch h

private theorem all2L_push3m1 :
    ∀ (m : ℕ) {sub : List (TokL × ℕ)},
      MergedRunFrames specL sub → AnchoredFrames specL sub → all2L sub = true →
      let L := pushZerosL (3 * m + 1) ((.W01, 0) :: sub)
      all2L L = true ∧
      kAfterAll2 0 L = m + 1 + kAfterAll2 0 sub ∧
      dropAll2 0 L = 8 * (2 ^ m - 1) + (2 ^ (m + 1)) * dropAll2 0 sub
  | 0, sub, _, _, hall => by
      dsimp [pushZerosL, prependZ00, bumpZeroL]
      cases sub with
      | nil => simp [pushW001, pushRun, all2L, kAfterAll2, dropAll2]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | W001 =>
              dsimp [all2L] at hall
              dsimp [pushW001, pushRun, all2L, kAfterAll2, dropAll2]
              refine ⟨hall, ?_, ?_⟩
              · rw [show 0 + (d + 1) + 1 = 1 + (0 + d + 1) by omega,
                  kAfterAll2_shift r hall 1 (0 + d + 1)]
              · rw [show 0 + (d + 1) + 1 = 1 + (0 + d + 1) by omega,
                  dropAll2_shift r hall 1 (0 + d + 1)]; simp
          | Z00 =>
              dsimp [pushW001, pushRun, all2L, kAfterAll2, dropAll2]
              refine ⟨hall, ?_, ?_⟩
              · rw [kAfterAll2_zero_shift hall 1]
              · rw [dropAll2_zero_shift hall 1]; simp
          | W01 | D011 | D0011 => nomatch hall
  | 1, sub, _, _, hall => by
      have hL : pushZerosL 4 ((.W01, 0) :: sub) = (.Z00, 0) :: (.Z00, 0) :: (.W01, 0) :: sub := rfl
      dsimp; rw [hL]; dsimp [all2L, kAfterAll2, dropAll2]
      refine ⟨hall, ?_, ?_⟩
      · rw [kAfterAll2_zero_shift hall 2]
      · rw [dropAll2_zero_shift hall 2]; simp
  | 2, sub, hm, ha, hall => by
      have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
      have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (t := .W01) (by decide) 0 ha
      have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
      have hL : pushZerosL 7 ((.W01, 0) :: sub) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushW001 0 sub := by
        rw [show (7 : ℕ) = ((1 + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
        rfl
      dsimp; rw [hL]
      cases sub with
      | nil => simp [pushW001, pushRun, all2L, kAfterAll2, dropAll2]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | W001 =>
              dsimp [all2L] at hall
              dsimp [pushW001, pushRun, all2L, kAfterAll2, dropAll2]
              refine ⟨hall, ?_, ?_⟩
              · rw [show 0 + (d + 1) + 3 = 3 + (0 + d + 1) by omega,
                  kAfterAll2_shift r hall 3 (0 + d + 1)]
              · rw [show 0 + (d + 1) + 3 = 3 + (0 + d + 1) by omega,
                  dropAll2_shift r hall 3 (0 + d + 1)]; simp
          | Z00 =>
              dsimp [pushW001, pushRun, all2L, kAfterAll2, dropAll2]
              refine ⟨hall, ?_, ?_⟩
              · rw [kAfterAll2_zero_shift hall 3]
              · rw [dropAll2_zero_shift hall 3]; simp
          | W01 | D011 | D0011 => nomatch hall
  | m + 3, sub, hm, ha, hall => by
      have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
      have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (t := .W01) (by decide) 0 ha
      have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
      have ih := all2L_push3m1 (m + 1) hm ha hall
      dsimp at ih ⊢
      have hstep : pushZerosL (3 * (m + 3) + 1) ((.W01, 0) :: sub) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * (m + 1) + 1)
            ((.W01, 0) :: sub) := by
        rw [show 3 * (m + 3) + 1 = (((3 * (m + 1) + 1) + 2) + 2) + 2 by omega,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0,
          pushZerosL_two_add _ hm0 ha0 hne0]
      have hz : pushZerosL (3 * (m + 1) + 1) ((.W01, 0) :: sub) =
          (.Z00, 0) :: pushZerosL (3 * m + 2) ((.W01, 0) :: sub) := by
        rw [show 3 * (m + 1) + 1 = (3 * m + 2) + 2 by omega]
        exact pushZerosL_two_add _ hm0 ha0 hne0
      rw [hstep, hz]
      dsimp [all2L, kAfterAll2, dropAll2]
      rw [← hz]
      refine ⟨ih.1, ?_, ?_⟩
      · rw [kAfterAll2_zero_shift ih.1 2, ih.2.1]; omega
      · rw [dropAll2_zero_shift ih.1 2, ih.2.2]
        have hp1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by omega)
        rw [show m + 3 + 1 = 2 + (m + 1 + 1) by omega, show m + 3 = 2 + (m + 1) by omega,
          Nat.pow_add 2 2 (m + 1), Nat.pow_add 2 2 (m + 1 + 1)]
        change 24 * 1 + 4 * (8 * (2 ^ (m + 1) - 1) + 2 ^ (m + 1 + 1) * dropAll2 0 sub) =
          8 * (4 * 2 ^ (m + 1) - 1) + (4 * 2 ^ (m + 1 + 1)) * dropAll2 0 sub
        rw [Nat.mul_assoc 4 (2 ^ (m + 1 + 1)) (dropAll2 0 sub)]
        omega

private theorem all2L_peelW001 (d : ℕ) (r : List (TokL × ℕ)) :
    all2L (peelW001 d r) = all2L r := by
  cases d <;> rfl

private theorem all2L_decomp :
    ∀ {L : List (TokL × ℕ)},
      MergedRunFrames specL L → AnchoredFrames specL L → all2L L = true → L ≠ [] →
      ∃ m sub,
        MergedRunFrames specL sub ∧
        AnchoredFrames specL sub ∧
        all2L sub = true ∧
        lMeasure sub + 3 ≤ lMeasure L ∧
        L = pushZerosL (3 * m + 1) ((.W01, 0) :: sub)
  | [], _, _, _, hne => absurd rfl hne
  | (.W001, d) :: r1, hm, ha, hall, _ => by
      dsimp [all2L] at hall
      refine ⟨0, peelW001 d r1, mrgL_peelW001 d hm, ancL_peelW001 d ha,
        (all2L_peelW001 d r1).symm ▸ hall, ?_, ?_⟩
      · simp [lMeasure, lMeasure_peelW001]; omega
      · dsimp [pushZerosL, prependZ00, bumpZeroL]
        exact (pushW001_zero_peelW001 d hm).symm
  | (.Z00, d0) :: (.Z00, d1) :: (.W01, d2) :: r3, hm, ha, hall, _ => by
      dsimp [all2L] at hall
      have hd0 : d0 = 0 := hm.1 rfl
      have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
      have hm2 := mergedRunFrames_tail (mergedRunFrames_tail hm)
      have hd2 : d2 = 0 := by
        cases r3 with
        | nil => exact hm2 rfl
        | cons _ _ => exact hm2.1 rfl
      subst hd0 hd1 hd2
      refine ⟨1, r3, mergedRunFrames_tail hm2,
        anchoredFrames_tail (anchoredFrames_tail (anchoredFrames_tail ha)),
        hall, by simp [lMeasure]; omega, rfl⟩
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.W001, d3) :: r4, hm, ha, hall, _ => by
      dsimp [all2L] at hall
      have hd0 : d0 = 0 := hm.1 rfl
      have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
      have hd2 : d2 = 0 := (mergedRunFrames_tail (mergedRunFrames_tail hm)).1 rfl
      have hm3 := mergedRunFrames_tail (mergedRunFrames_tail (mergedRunFrames_tail hm))
      have ha3 := anchoredFrames_tail (anchoredFrames_tail (anchoredFrames_tail ha))
      subst hd0 hd1 hd2
      have hm_sub := mrgL_peelW001 d3 hm3
      have ha_sub := ancL_peelW001 d3 ha3
      refine ⟨2, peelW001 d3 r4, hm_sub, ha_sub, (all2L_peelW001 d3 r4).symm ▸ hall,
        by simp [lMeasure, lMeasure_peelW001]; omega, ?_⟩
      have hm0 : MergedRunFrames specL ((.W01, 0) :: peelW001 d3 r4) :=
        mergedRunFrames_cons_fixed rfl hm_sub
      have ha0 : AnchoredFrames specL ((.W01, 0) :: peelW001 d3 r4) :=
        ancL_nz (t := .W01) (by decide) 0 ha_sub
      have hne0 : ((.W01, 0) :: peelW001 d3 r4) ≠ [] := fun hc => nomatch hc
      rw [show (3 * 2 + 1 : ℕ) = ((1 + 2) + 2) + 2 by omega,
        pushZerosL_two_add _ hm0 ha0 hne0,
        pushZerosL_two_add _ hm0 ha0 hne0,
        pushZerosL_two_add _ hm0 ha0 hne0]
      dsimp [pushZerosL, prependZ00, bumpZeroL]
      rw [pushW001_zero_peelW001 d3 hm3]
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.Z00, d3) :: r4, hm, ha, hall, _ => by
      dsimp [all2L] at hall
      have hd0 : d0 = 0 := hm.1 rfl
      have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
      have hd2 : d2 = 0 := (mergedRunFrames_tail (mergedRunFrames_tail hm)).1 rfl
      have hm3 := mergedRunFrames_tail (mergedRunFrames_tail (mergedRunFrames_tail hm))
      have ha3 := anchoredFrames_tail (anchoredFrames_tail (anchoredFrames_tail ha))
      subst hd0 hd1 hd2
      rcases all2L_decomp hm3 ha3 hall (fun hc => nomatch hc) with
        ⟨m, sub, hm_sub, ha_sub, hall_sub, hlt_sub, heq_sub⟩
      have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_sub
      have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (t := .W01) (by decide) 0 ha_sub
      have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
      refine ⟨m + 2, sub, hm_sub, ha_sub, hall_sub, by simp [lMeasure] at hlt_sub ⊢; omega, ?_⟩
      rw [show 3 * (m + 2) + 1 = (((3 * m + 1) + 2) + 2) + 2 by omega,
        pushZerosL_two_add _ hm0 ha0 hne0,
        pushZerosL_two_add _ hm0 ha0 hne0,
        pushZerosL_two_add _ hm0 ha0 hne0, ← heq_sub]
  | [(.Z00, _)], _, _, hall, _ => nomatch hall
  | [(.Z00, _), (.Z00, _)], _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.W01, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.W001, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.D011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.D0011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, _, _, hall, _ => nomatch hall
  | [(.Z00, _), (.Z00, _), (.Z00, _)], _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, _, _, hall, _ => nomatch hall
  | (.W01, _) :: _, _, _, hall, _ => nomatch hall
  | (.D011, _) :: _, _, _, hall, _ => nomatch hall
  | (.D0011, _) :: _, _, _, hall, _ => nomatch hall

private theorem peel_ke_ident (k m' K : ℕ) :
    k + 1 + (m' + 1 + K) = k + (m' + 1 + 1 + K) := by omega

private theorem peel_drop_ident (k m' D : ℕ) :
    8 * (2 ^ k - 1) + 2 ^ (k + 1) * (8 * (2 ^ m' - 1) + 2 ^ (m' + 1) * D) + 8 =
      2 ^ k * (8 * (2 ^ (m' + 1) - 1) + 2 ^ (m' + 1 + 1) * D) := by
  have hPk : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
  have hPm : 1 ≤ 2 ^ m' := Nat.one_le_pow _ 2 (by decide)
  have hPk8 : 8 * (2 ^ k - 1) + 8 = 8 * (2 ^ k) := by omega
  rw [Nat.pow_succ 2 k, Nat.pow_succ 2 (m' + 1), Nat.pow_succ 2 m']
  calc 8 * (2 ^ k - 1) + (2 ^ k * 2) * (8 * (2 ^ m' - 1) + (2 ^ m' * 2) * D) + 8
      = (8 * (2 ^ k - 1) + 8) + (2 ^ k * 2) * (8 * (2 ^ m' - 1) + (2 ^ m' * 2) * D) := by ring
    _ = 8 * (2 ^ k) + (2 ^ k * 2) * (8 * (2 ^ m' - 1) + (2 ^ m' * 2) * D) := by rw [hPk8]
    _ = (2 ^ k) * ((8 + 16 * (2 ^ m' - 1)) + (2 ^ m' * 2 * 2) * D) := by ring
    _ = (2 ^ k) * (8 * (2 ^ m' * 2 - 1) + (2 ^ m' * 2 * 2) * D) := by rw [drain_lin_eq hPm]

private theorem all2L_z00_peel_props {d0 : ℕ} {rest : List (TokL × ℕ)} (k : ℕ)
    (hm : MergedRunFrames specL ((.Z00, d0) :: rest))
    (ha : AnchoredFrames specL ((.Z00, d0) :: rest))
    (hall : all2L ((.Z00, d0) :: rest) = true) :
    let Ls1 := (peelZeroL rest).2
    let L_after := pushZerosL (3 * k + 1) ((.W01, 0) :: Ls1)
    rest ≠ [] ∧
    (peelZeroL rest).1 = 0 ∧
    MergedRunFrames specL Ls1 ∧
    AnchoredFrames specL Ls1 ∧
    all2L Ls1 = true ∧
    1 ≤ kAfterAll2 0 Ls1 ∧
    all2L L_after = true ∧
    kAfterAll2 0 L_after = kAfterAll2 k ((.Z00, d0) :: rest) ∧
    dropAll2 0 L_after + 8 = dropAll2 k ((.Z00, d0) :: rest) := by
  rcases all2L_decomp hm ha hall (fun hc => nomatch hc) with
    ⟨m, sub, hm_sub, ha_sub, hall_sub, _, heq⟩
  have hm_ge1 : 1 ≤ m := by
    cases m with
    | zero =>
        dsimp [pushZerosL, prependZ00, bumpZeroL, pushW001, pushRun] at heq
        cases sub with
        | nil => nomatch heq
        | cons g gs => rcases g with ⟨tg, _⟩; cases tg <;> nomatch heq
    | succ m' => exact Nat.succ_pos m'
  rcases Nat.exists_eq_add_of_le hm_ge1 with ⟨m', rfl⟩
  rw [Nat.one_add] at heq
  have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_sub
  have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (t := .W01) (by decide) 0 ha_sub
  have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
  have hhead : pushZerosL (3 * (m' + 1) + 1) ((.W01, 0) :: sub) =
      (.Z00, 0) :: pushZerosL (3 * m' + 2) ((.W01, 0) :: sub) := by
    rw [show 3 * (m' + 1) + 1 = (3 * m' + 2) + 2 by omega]
    exact pushZerosL_two_add _ hm0 ha0 hne0
  rw [hhead] at heq
  injection heq with hhead_eq hrest
  injection hhead_eq with _ hd0_z
  subst hd0_z hrest
  have hp : peelZeroL (pushZerosL (3 * m' + 2) ((.W01, 0) :: sub)) =
      (0, pushZerosL (3 * m' + 1) ((.W01, 0) :: sub)) := by
    rw [show 3 * m' + 2 = (3 * m' + 1) + 1 by omega]
    exact peelZeroL_pushZerosL_succ (3 * m' + 1) hm0 ha0 hne0
  dsimp only
  rw [hp]
  dsimp only
  rcases all2L_push3m1 m' hm_sub ha_sub hall_sub with ⟨hall_Ls1, hke_Ls1, hdr_Ls1⟩
  have hm_Ls1 := mrgL_pushZerosL (3 * m' + 1) hm0
  have ha_Ls1 := ancL_pushZerosL (3 * m' + 1) hne0 ha0
  rcases all2L_push3m1 k hm_Ls1 ha_Ls1 hall_Ls1 with ⟨hall_af, hke_af, hdr_af⟩
  rcases all2L_push3m1 (m' + 1) hm_sub ha_sub hall_sub with ⟨hall_in, hke_in, hdr_in⟩
  refine ⟨pushZerosL_ne_nil (3 * m' + 2) hne0, rfl, hm_Ls1, ha_Ls1, hall_Ls1,
    by rw [hke_Ls1]; exact Nat.le_add_right_of_le (Nat.le_add_left 1 m'), hall_af, ?_, ?_⟩
  · rw [← hhead, kAfterAll2_zero_shift hall_in k, hke_af, hke_Ls1, hke_in]
    exact peel_ke_ident k m' (kAfterAll2 0 sub)
  · rw [← hhead, dropAll2_zero_shift hall_in k, hdr_af, hdr_Ls1, hdr_in]
    exact peel_drop_ident k m' (dropAll2 0 sub)

private theorem okEl_all2L_shortcut :
    ∀ (k c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ),
      3 ≤ c → c % 4 = 3 → 7 ≤ b → b % 2 = 1 →
      all2L L = true → okAll2Core k c b L = true → okEl k c b L ar = true
  | k, c, b, [], ar, hc3, hcm4, hb7, hbodd, _, hcore => by
      have hbad : (c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [okEl_eq]; rw [ite_eq_right (Bool.eq_false_iff.mp hbad)]; dsimp only;
      rw [ite_eq_left hcore]
  | k, c, b, (.W001, d0) :: rest, ar, hc3, hcm4, hb7, hbodd, hall, hcore => by
      have hbad : (c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      dsimp [all2L] at hall
      rw [okEl_eq]; rw [ite_eq_right (Bool.eq_false_iff.mp hbad)]
      exact okEl_all2L_shortcut (k + d0 + 1) c b rest ar hc3 hcm4 hb7 hbodd hall hcore
  | k, c, b, (.Z00, d0) :: rest, ar, hc3, hcm4, hb7, hbodd, hall, hcore => by
      cases rest with
      | nil => nomatch hall
      | cons g gs =>
          have hbad : (c < 3 || c % 4 ≠ 3 || b < 7 || b % 2 ≠ 1) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
          have hdr : decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c) = true := by
            rw [okAll2Core_iff] at hcore
            exact decide_eq_true hcore.1.2
          rw [okEl_eq]; rw [ite_eq_right (Bool.eq_false_iff.mp hbad)]; dsimp
          rw [hall, hdr]
          simp [hcore]
  | _, _, _, (.W01, _) :: _, _, _, _, _, _, hall, _ => nomatch hall
  | _, _, _, (.D011, _) :: _, _, _, _, _, _, hall, _ => nomatch hall
  | _, _, _, (.D0011, _) :: _, _, _, _, _, _, hall, _ => nomatch hall

private theorem all2L_peelZeroL_eq0 :
    ∀ {L : List (TokL × ℕ)}, all2L L = true → (peelZeroL L).1 = 0
  | [], _ => rfl
  | (.W001, _) :: _, _ => rfl
  | (.Z00, _) :: _, _ => rfl
  | (.W01, _) :: _, h => nomatch h
  | (.D011, _) :: _, h => nomatch h
  | (.D0011, _) :: _, h => nomatch h

private theorem c_mod4_3_rep {c : ℕ} (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3) :
    ∃ u : ℕ, c = 4 * u + 3 := ⟨(c - 3) / 4, by omega⟩

private theorem w_pos_props {W : ℕ} (hW : 1 ≤ W) :
    (7 ≤ 8 * W - 1 ∧ (8 * W - 1) % 4 = 3) ∧
    (2 * (8 * W - 1) - 3 = 16 * W - 5 ∧
      (2 ^ 2) * ((8 * W - 1 - 1) / 2) - 1 = 16 * W - 5 ∧
      11 ≤ 16 * W - 5 ∧ (16 * W - 5) % 4 = 3) ∧
    ((2 ^ 2) * ((16 * W - 5 - 1) / 2) - 1 = 32 * W - 13 ∧
      19 ≤ 32 * W - 13 ∧ (32 * W - 13) % 4 = 3) := by omega

private theorem al0_w_chain {q c : ℕ} (hq3 : 3 ≤ q) (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3) :
    ∃ W : ℕ, 1 ≤ W ∧
      (2 ^ q) * ((c - 1) / 2) - 1 = 8 * W - 1 ∧
      8 * W = (2 ^ (q - 1)) * (c - 1) ∧
      16 * W = (2 ^ q) * (c - 1) ∧
      32 * W = (2 ^ (q + 1)) * (c - 1) := by
  rcases c_mod4_3_rep hc3 hcm4 with ⟨u, rfl⟩
  have hP : 1 ≤ 2 ^ (q - 3) := Nat.one_le_pow _ 2 (by decide)
  refine ⟨(2 ^ (q - 3)) * (2 * u + 1),
    Nat.le_trans hP (Nat.le_mul_of_pos_right _ (by omega)), ?_, ?_, ?_, ?_⟩
  · have hq_eq : q = 3 + (q - 3) := by omega
    have hhalf : (4 * u + 3 - 1) / 2 = 2 * u + 1 := by omega
    conv_lhs => rw [hq_eq, Nat.pow_add 2 3 (q - 3), hhalf]
    exact congrArg (· - 1) (by ring)
  · have hq1 : q - 1 = 2 + (q - 3) := by omega
    have hc1 : 4 * u + 3 - 1 = 2 * (2 * u + 1) := by omega
    conv_rhs => rw [hq1, Nat.pow_add 2 2 (q - 3), hc1]
    ring
  · have hq0 : q = 3 + (q - 3) := by omega
    have hc1 : 4 * u + 3 - 1 = 2 * (2 * u + 1) := by omega
    conv_rhs => rw [hq0, Nat.pow_add 2 3 (q - 3), hc1]
    ring
  · have hqp1 : q + 1 = 4 + (q - 3) := by omega
    have hc1 : 4 * u + 3 - 1 = 2 * (2 * u + 1) := by omega
    conv_rhs => rw [hqp1, Nat.pow_add 2 4 (q - 3), hc1]
    ring

private theorem pushZerosL_add :
    ∀ (a b : ℕ) {L : List (TokL × ℕ)},
      MergedRunFrames specL L → AnchoredFrames specL L → L ≠ [] →
      pushZerosL (a + b) L = pushZerosL a (pushZerosL b L)
  | 0, b, L, _, _, _ => by simp [pushZerosL, prependZ00]
  | a + 1, b, L, hm, ha, hne => by
      rw [Nat.succ_add, pushZerosL_succ (a + b) hm ha hne,
        pushZerosL_succ a (mrgL_pushZerosL b hm) (ancL_pushZerosL b hne ha)
          (pushZerosL_ne_nil b hne),
        pushZerosL_add a b hm ha hne]

private theorem mul_le_four_mul {P c X B : ℕ} (h : c + X ≤ 4 * B) :
    P * c + X * P ≤ 4 * (P * B) := by
  calc P * c + X * P = P * (c + X) := by ring
    _ ≤ P * (4 * B) := Nat.mul_le_mul_left P h
    _ = 4 * (P * B) := by ring

private theorem okAl0_m3_guard {dR c M : ℕ}
    (hM2 : 2 ≤ M) (hdR : 0 < dR → 3 ≤ M) (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3) :
    (c = 0 || c % 2 = 0 || 2 * M + 1 < 5 || (2 * M + 1) % 2 ≠ 1) = false ∧
    c ≠ 1 ∧ c % 4 ≠ 1 ∧ (0 < dR && 2 * M + 1 < 7) = false := by
  refine ⟨guard_al0_false (by omega) (by omega) (by omega) (by omega),
    by omega, by omega, ?_⟩
  by_cases hpos : 0 < dR
  · have h3 := hdR hpos
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

private theorem okAl0_m3_even (dR c M : ℕ) (L : List (TokL × ℕ)) (ar : ℕ)
    (hM2 : 2 ≤ M) (hdR : 0 < dR → 3 ≤ M)
    (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3)
    (htot_ev : (dR + (peelZeroL L).1 + 4) % 2 = 0)
    (hb_o7 : 3 ≤ M + (dR + (peelZeroL L).1 + 4) / 2 - 1) :
    okAl0 dR c (2 * M + 1) L ar =
      okEl 0 ((2 ^ ((dR + (peelZeroL L).1 + 4) / 2)) * ((c - 1) / 2) - 1)
        (2 * (M + (dR + (peelZeroL L).1 + 4) / 2 - 1) + 1) (peelZeroL L).2 ar := by
  rcases okAl0_m3_guard hM2 hdR hc3 hcm4 with ⟨hbad, hc1, hcm1, hdRb⟩
  have hb_eq : 2 * M + 1 + 2 * ((dR + (peelZeroL L).1 + 4) / 2) - 2 =
      2 * (M + (dR + (peelZeroL L).1 + 4) / 2 - 1) + 1 := by
    have hq2 : 2 ≤ (dR + (peelZeroL L).1 + 4) / 2 := by omega
    omega
  rw [okAl0_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right hc1, ite_eq_right hcm1,
    ite_eq_right (Bool.eq_false_iff.mp hdRb)]
  dsimp only
  rw [ite_eq_left htot_ev, hb_eq, decide_eq_true (by omega), Bool.true_and]

private theorem m3_odd_nil_arith {dR c M : ℕ}
    (hM2 : 2 ≤ M) (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3) (htot_odd : (dR + 4) % 2 = 1) :
    let q := (dR + 4) / 2
    ¬ ((dR + 4) % 2 = 0) ∧
    2 * M + 1 + 2 * q - 2 + 2 = 2 * (M + q) + 1 ∧
    3 ≤ (2 ^ q) * ((c - 1) / 2) - 1 ∧
    ((2 ^ q) * ((c - 1) / 2) - 1) % 4 = 3 ∧
    5 ≤ 2 * M + 1 + 2 * q - 2 := by
  dsimp only
  rcases c_mod4_3_rep hc3 hcm4 with ⟨u, rfl⟩
  have hhalf : (4 * u + 3 - 1) / 2 = 2 * u + 1 := by omega
  have hq2 : 2 ≤ (dR + 4) / 2 := by omega
  have hexp : (dR + 4) / 2 = 2 + ((dR + 4) / 2 - 2) := by omega
  have hp : 1 ≤ 2 ^ ((dR + 4) / 2 - 2) := Nat.one_le_pow _ 2 (by decide)
  have hpos : 1 ≤ (2 ^ ((dR + 4) / 2 - 2)) * (2 * u + 1) :=
    Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : (2 ^ ((dR + 4) / 2)) * ((4 * u + 3 - 1) / 2) =
      4 * ((2 ^ ((dR + 4) / 2 - 2)) * (2 * u + 1)) := by
    rw [hhalf]; conv_lhs => rw [hexp, Nat.pow_add 2 2 _]
    ring
  rw [h4]
  generalize (2 ^ ((dR + 4) / 2 - 2)) * (2 * u + 1) = X at hpos ⊢
  clear hhalf hexp hp h4
  omega

private theorem okAl0_m3_odd_nil (dR c M : ℕ) (ar : ℕ)
    (hM2 : 2 ≤ M) (hdR : 0 < dR → 3 ≤ M)
    (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3)
    (htot_odd : (dR + 4) % 2 = 1) :
    let q := (dR + 4) / 2
    let c_o := (2 ^ q) * ((c - 1) / 2) - 1
    okAl0 dR c (2 * M + 1) [] ar =
      okEl 0 (2 * c_o - 3) (2 * (M + q) + 1) [] ar := by
  rcases okAl0_m3_guard hM2 hdR hc3 hcm4 with ⟨hbad, hc1, hcm1, hdRb⟩
  rcases m3_odd_nil_arith hM2 hc3 hcm4 htot_odd with ⟨hnot_ev, hb_eq, hco3, hco_m4, hb5⟩
  dsimp only
  rw [okAl0_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right hc1, ite_eq_right hcm1,
    ite_eq_right (Bool.eq_false_iff.mp hdRb)]
  dsimp [peelZeroL]
  rw [ite_eq_right hnot_ev]
  have hdec : decide (3 ≤ (2 ^ ((dR + 4) / 2)) * ((c - 1) / 2) - 1 &&
      ((2 ^ ((dR + 4) / 2)) * ((c - 1) / 2) - 1) % 4 = 3 &&
      5 ≤ 2 * M + 1 + 2 * ((dR + 4) / 2) - 2) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hco3, hco_m4⟩, hb5⟩
  rw [hdec, Bool.true_and, hb_eq]

private theorem okAl0_m3_odd_cons (dR c M : ℕ) {L : List (TokL × ℕ)} (ar : ℕ)
    (hne : L ≠ [])
    (hM2 : 2 ≤ M) (hdR : 0 < dR → 3 ≤ M)
    (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3)
    (htot_odd : (dR + (peelZeroL L).1 + 4) % 2 = 1) :
    let q := (dR + (peelZeroL L).1 + 4) / 2
    okAl0 dR c (2 * M + 1) L ar =
      okAl0 0 ((2 ^ q) * ((c - 1) / 2) - 1) (2 * (M + q - 1) + 1) (peelZeroL L).2 ar := by
  cases L with
  | nil => exact absurd rfl hne
  | cons f_hd r_tl =>
      rcases okAl0_m3_guard hM2 hdR hc3 hcm4 with ⟨hbad, hc1, hcm1, hdRb⟩
      have hb_eq : 2 * M + 1 + 2 * ((dR + (peelZeroL (f_hd :: r_tl)).1 + 4) / 2) - 2 =
          2 * (M + (dR + (peelZeroL (f_hd :: r_tl)).1 + 4) / 2 - 1) + 1 := by
        have hq2 : 2 ≤ (dR + (peelZeroL (f_hd :: r_tl)).1 + 4) / 2 := by omega
        omega
      have hnot_ev : ¬ ((dR + (peelZeroL (f_hd :: r_tl)).1 + 4) % 2 = 0) := by omega
      dsimp only
      conv_lhs =>
        rw [okAl0_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right hc1, ite_eq_right hcm1,
          ite_eq_right (Bool.eq_false_iff.mp hdRb)]
        dsimp only
        rw [ite_eq_right hnot_ev, hb_eq]

private theorem okBr_ge11_arith {c M : ℕ}
    (hM3 : 3 ≤ M) (hc11 : 11 ≤ c) (hcm4 : c % 4 = 3) (hc15 : 15 ≤ c → 4 ≤ M) :
    let c1 := (c - 5) / 2
    c ≠ 3 ∧ 2 * M + 1 - 2 = 2 * (M - 1) + 1 ∧ 3 ≤ c1 ∧ c1 % 2 = 1 ∧ c1 ≠ 1 ∧
    ((c1 % 4 = 1 ∧ 7 ≤ 2 * (M - 1) + 1 ∧ 2 * (M - 1) + 1 + 2 * 1 = 2 * M + 1 ∧
        (2 ^ 1) * (c1 - 1) - 1 = c - 8) ∨
     (c1 % 4 = 3 ∧ 2 ≤ M - 1 ∧ M - 1 + 2 - 1 = M ∧
        (2 ^ 2) * ((c1 - 1) / 2) - 1 = c - 8)) := by
  rcases c_mod4_3_rep (Nat.le_trans (by decide) hc11) hcm4 with ⟨u, rfl⟩
  have hu2 : 2 ≤ u := by clear hc15; omega
  have hc1_eq : (4 * u + 3 - 5) / 2 = 2 * u - 1 := by clear hc15; omega
  dsimp only; rw [hc1_eq]
  by_cases hu_odd : u % 2 = 1
  · have hM4 : 4 ≤ M := hc15 (by clear hc1_eq; omega)
    have hm : 4 * u + 3 ≠ 3 ∧ 2 * M + 1 - 2 = 2 * (M - 1) + 1 ∧ 3 ≤ 2 * u - 1 ∧
        (2 * u - 1) % 2 = 1 ∧ 2 * u - 1 ≠ 1 ∧
        ((2 * u - 1) % 4 = 1 ∧ 7 ≤ 2 * (M - 1) + 1 ∧ 2 * (M - 1) + 1 + 2 * 1 = 2 * M + 1 ∧
          (2 ^ 1) * (2 * u - 1 - 1) - 1 = 4 * u + 3 - 8) := by
      clear hc15 hc1_eq; omega
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, Or.inl hm.2.2.2.2.2⟩
  · have hm : 4 * u + 3 ≠ 3 ∧ 2 * M + 1 - 2 = 2 * (M - 1) + 1 ∧ 3 ≤ 2 * u - 1 ∧
        (2 * u - 1) % 2 = 1 ∧ 2 * u - 1 ≠ 1 ∧
        ((2 * u - 1) % 4 = 3 ∧ 2 ≤ M - 1 ∧ M - 1 + 2 - 1 = M ∧
          (2 ^ 2) * ((2 * u - 1 - 1) / 2) - 1 = 4 * u + 3 - 8) := by
      clear hc15 hc1_eq; omega
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, Or.inr hm.2.2.2.2.2⟩

private theorem okBr_ge11_eq_okEl (c M : ℕ) {L : List (TokL × ℕ)} (ar : ℕ)
    (hM3 : 3 ≤ M) (hc11 : 11 ≤ c) (hcm4 : c % 4 = 3) (hc15 : 15 ≤ c → 4 ≤ M)
    (_hne : L ≠ []) (hp0 : (peelZeroL L).1 = 0) :
    okBr c (2 * M + 1) L ar = okEl 0 (c - 8) (2 * M + 1) (peelZeroL L).2 ar := by
  have hbad_br := guard_el_false (c := c) (b := 2 * M + 1)
    (Nat.le_trans (by decide) hc11) hcm4 (by omega) (by omega)
  rcases okBr_ge11_arith hM3 hc11 hcm4 hc15 with ⟨hc_ne3, hb_sub, hc1_3, hc1_odd, hc1_ne1, hcase⟩
  rw [okBr_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_br), ite_eq_right hc_ne3, hb_sub]
  rcases hcase with ⟨hcm1, hb7_m1, hb_eq, hc_eq⟩ | ⟨hcm3, hM2_m1, hb_eq, hc_eq⟩
  · have hbad_al := guard_al0_false (c := (c - 5) / 2) (b := 2 * (M - 1) + 1)
      (Nat.le_trans (by decide) hc1_3) hc1_odd (Nat.le_trans (by decide) hb7_m1) (by omega)
    have hdRb : ((0 : ℕ) ≠ 0 || 2 * (M - 1) + 1 < 7) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [okAl0_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_al), ite_eq_right hc1_ne1,
      ite_eq_left hcm1, ite_eq_right (Bool.eq_false_iff.mp hdRb)]
    dsimp only
    rw [hp0]
    simp only [show (0 + 2) % 2 = 0 by decide, ↓reduceIte, show (0 + 2) / 2 = 1 by decide]
    rw [hb_eq, hc_eq, decide_eq_true (show 7 ≤ 2 * M + 1 by omega), Bool.true_and]
  · rw [okAl0_m3_even 0 ((c - 5) / 2) (M - 1) L ar hM2_m1 (fun h => nomatch h) hc1_3 hcm3
      (by rw [hp0]) (by rw [hp0]; omega)]
    rw [hp0]
    simp only [show (0 + 0 + 4) / 2 = 2 by decide]
    rw [hb_eq, hc_eq]

private theorem w01_all2L_nil_arith {k0 c M : ℕ}
    (hM3 : 3 ≤ M) (hkeM : k0 + 2 ≤ M)
    (hlo : 3 ≤ c) (hhi : c + 8 * (2 ^ (k0 + 1)) ≤ 4 * (2 ^ M)) :
    (3 ≤ c ∧ 7 ≤ 2 * M + 1 ∧ (2 * M + 1) % 2 = 1 ∧ 2 * k0 + 3 ≤ 2 * M + 1) ∧
    (2 * (k0 + 1) + 3 ≤ 2 * M + 1 ∧ 0 < c) ∧
    c + 8 * (2 ^ (k0 + 1)) ≤ 4 * (2 ^ ((2 * M + 1 - 1) / 2)) := by
  have hdiv : (2 * M + 1 - 1) / 2 = M := by omega
  rw [hdiv]
  exact ⟨⟨hlo, by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, hhi⟩

private theorem okEl_w01_all2L_nil (k0 c M : ℕ)
    (hM3 : 3 ≤ M) (hkeM : k0 + kAfterAll2 0 [] + 2 ≤ M) (hcm4 : c % 4 = 3)
    (hlo : dropAll2 (k0 + 1) [] + 3 ≤ c)
    (hhi : c + 8 * (2 ^ (k0 + 1 + kAfterAll2 0 [])) ≤ dropAll2 (k0 + 1) [] + 4 * (2 ^ M)) :
    okEl k0 c (2 * M + 1) [(.W01, 0)] 0 = true := by
  simp only [kAfterAll2, dropAll2, Nat.add_zero, Nat.zero_add] at hkeM hlo hhi
  rcases w01_all2L_nil_arith hM3 hkeM hlo hhi with ⟨⟨hc3, hb7, hb_odd, hkb⟩, hcore1, hcore2⟩
  rw [okEl_w01_unified k0 c (2 * M + 1) 0 [] 0 hc3 hcm4 hb7 hb_odd hkb]
  dsimp [peelZeroL]
  apply okEl_all2L_shortcut (k0 + 1) c (2 * M + 1) [] 0 hc3 hcm4 hb7 hb_odd rfl
  rw [okAll2Core_iff]
  simp only [kAfterAll2, dropAll2, Nat.zero_add]
  exact ⟨hcore1, hcore2⟩

private theorem w01_all2L_step_arith {k0 m1 ke1 D1 c M : ℕ}
    (hM3 : 3 ≤ M) (hkeM : k0 + (m1 + 1 + ke1) + 2 ≤ M) (hcm4 : c % 4 = 3)
    (hlo : (8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1) + D1) + 3 ≤ c)
    (hhi : c + 8 * (2 ^ (k0 + 1 + (m1 + 1 + ke1))) ≤
      (8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1) + D1) + 4 * (2 ^ M)) :
    (3 ≤ c ∧ 7 ≤ 2 * M + 1 ∧ (2 * M + 1) % 2 = 1 ∧ 2 * k0 + 3 ≤ 2 * M + 1) ∧
    (8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1) + 3 ≤ c ∧
      2 * ((k0 + 1) + m1) + 3 ≤ 2 * M + 1) ∧
    ((k0 + 1 + m1) + ke1 + 2 ≤ M ∧
      (c - 8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1)) % 4 = 3 ∧
      D1 + 3 ≤ c - 8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1) ∧
      (c - 8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1)) + 8 * (2 ^ ((k0 + 1 + m1) + 1 + ke1)) ≤
        D1 + 4 * (2 ^ M)) := by
  have hexp : (k0 + 1 + m1) + 1 + ke1 = k0 + 1 + (m1 + 1 + ke1) := by omega
  have hmul8 : 8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1) = 8 * ((2 ^ (k0 + 1)) * (2 ^ m1 - 1)) :=
    Nat.mul_assoc 8 (2 ^ (k0 + 1)) (2 ^ m1 - 1)
  rw [hexp]
  rw [hmul8] at hlo hhi ⊢
  omega

private theorem le_of_add3_le {a b n : ℕ} (h1 : a + 3 ≤ b) (h2 : b ≤ n + 1) : a ≤ n := by omega

private theorem okEl_w01_all2L :
    ∀ (N : ℕ) {sub : List (TokL × ℕ)},
      lMeasure sub ≤ N →
      MergedRunFrames specL sub →
      AnchoredFrames specL sub →
      all2L sub = true →
      ∀ k0 c M : ℕ,
        3 ≤ M →
        k0 + kAfterAll2 0 sub + 2 ≤ M →
        c % 4 = 3 →
        dropAll2 (k0 + 1) sub + 3 ≤ c →
        c + 8 * (2 ^ (k0 + 1 + kAfterAll2 0 sub)) ≤ dropAll2 (k0 + 1) sub + 4 * (2 ^ M) →
        okEl k0 c (2 * M + 1) ((.W01, 0) :: sub) 0 = true
  | 0, [], _, _, _, _, k0, c, M, hM3, hkeM, hcm4, hlo, hhi =>
      okEl_w01_all2L_nil k0 c M hM3 hkeM hcm4 hlo hhi
  | 0, (t, _) :: _, hN, _, _, _, _, _, _, _, _, _, _, _ => by
      cases t <;> simp [lMeasure] at hN
  | N' + 1, sub, hN, hm, ha, hall, k0, c, M, hM3, hkeM, hcm4, hlo, hhi => by
      by_cases hnil : sub = []
      · subst hnil; exact okEl_w01_all2L_nil k0 c M hM3 hkeM hcm4 hlo hhi
      · rcases all2L_decomp hm ha hall hnil with ⟨m1, sub1, hm1, ha1, hall1, hmeas1, hsub_eq⟩
        rcases all2L_push3m1 m1 hm1 ha1 hall1 with ⟨_, hke_eq, hdr_eq⟩
        have hke_sub : kAfterAll2 0 sub = m1 + 1 + kAfterAll2 0 sub1 := by rw [hsub_eq, hke_eq]
        have hdr_sub : dropAll2 (k0 + 1) sub =
            8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1) + dropAll2 (k0 + 1 + m1 + 1) sub1 := by
          rw [dropAll2_zero_shift hall (k0 + 1), hsub_eq, hdr_eq,
            dropAll2_zero_shift hall1 (k0 + 1 + m1 + 1),
            show k0 + 1 + m1 + 1 = (k0 + 1) + (m1 + 1) by omega,
            Nat.pow_add 2 (k0 + 1) (m1 + 1)]
          ring
        rw [hke_sub] at hkeM hhi
        rw [hdr_sub] at hlo hhi
        rcases w01_all2L_step_arith hM3 hkeM hcm4 hlo hhi with
          ⟨⟨hc3, hb7, hb_odd, hkb⟩, ⟨hdr_lo, hdr_b⟩, ⟨hke_nx, hcm4_nx, hlo_nx, hhi_nx⟩⟩
        have hm0_1 : MergedRunFrames specL ((.W01, 0) :: sub1) := mergedRunFrames_cons_fixed rfl hm1
        have ha0_1 : AnchoredFrames specL ((.W01, 0) :: sub1) := ancL_nz (t := .W01) (by
          decide) 0 ha1
        have hne0_1 : ((.W01, 0) :: sub1) ≠ [] := fun hc => nomatch hc
        have hp_sub : peelZeroL sub = (0, pushZerosL (3 * m1) ((.W01, 0) :: sub1)) := by
          rw [hsub_eq]
          exact peelZeroL_pushZerosL_succ (3 * m1) hm0_1 ha0_1 hne0_1
        rw [okEl_w01_unified k0 c (2 * M + 1) 0 sub 0 hc3 hcm4 hb7 hb_odd hkb]
        dsimp only
        rw [hp_sub, ite_eq_left rfl,
          okEl_drain_3k m1 (k0 + 1) c (2 * M + 1) ((.W01, 0) :: sub1) 0
            hm0_1 ha0_1 hne0_1 (all2L_3k_w01 sub1 hm1 ha1) (fun _ _ hc => nomatch hc)
            hdr_lo hcm4 hdr_b hb7 hb_odd]
        exact okEl_w01_all2L N' (le_of_add3_le hmeas1 hN) hm1 ha1 hall1 (k0 + 1 + m1)
          (c - 8 * (2 ^ (k0 + 1)) * (2 ^ m1 - 1)) M hM3 hke_nx hcm4_nx hlo_nx hhi_nx

private theorem p0_all2L_arith {mv ke D c M : ℕ}
    (hM3 : 3 ≤ M) (hmM : mv + ke + 2 ≤ M) (hcm4 : c % 4 = 3)
    (hlo : (8 * (2 ^ mv - 1) + D) + 3 ≤ c)
    (hhi : c + 8 * (2 ^ (mv + 1 + ke)) ≤ (8 * (2 ^ mv - 1) + D) + 4 * (2 ^ M)) :
    (8 * (2 ^ 0) * (2 ^ mv - 1) + 3 ≤ c ∧ 2 * (0 + mv) + 3 ≤ 2 * M + 1 ∧
      7 ≤ 2 * M + 1 ∧ (2 * M + 1) % 2 = 1) ∧
    ((c - 8 * (2 ^ mv - 1)) % 4 = 3 ∧
      D + 3 ≤ c - 8 * (2 ^ mv - 1) ∧
      (c - 8 * (2 ^ mv - 1)) + 8 * (2 ^ (mv + 1 + ke)) ≤ D + 4 * (2 ^ M)) := by
  simp only [Nat.pow_zero]
  omega

private theorem okEl_p0_all2L {sub : List (TokL × ℕ)} (mv c M : ℕ)
    (hm : MergedRunFrames specL sub)
    (ha : AnchoredFrames specL sub)
    (hall : all2L sub = true)
    (hM3 : 3 ≤ M)
    (hmM : mv + kAfterAll2 0 sub + 2 ≤ M)
    (hcm4 : c % 4 = 3)
    (hlo : dropAll2 0 (pushZerosL (3 * mv + 1) ((.W01, 0) :: sub)) + 3 ≤ c)
    (hhi : c + 8 * (2 ^ (mv + 1 + kAfterAll2 0 sub)) ≤
      dropAll2 0 (pushZerosL (3 * mv + 1) ((.W01, 0) :: sub)) + 4 * (2 ^ M)) :
    okEl 0 c (2 * M + 1) (pushZerosL (3 * mv) ((.W01, 0) :: sub)) 0 = true := by
  rcases all2L_push3m1 mv hm ha hall with ⟨_, _, hdr_p1⟩
  have hdr_eq : dropAll2 0 (pushZerosL (3 * mv + 1) ((.W01, 0) :: sub)) =
      8 * (2 ^ mv - 1) + dropAll2 (mv + 1) sub := by
    rw [hdr_p1, dropAll2_zero_shift hall (mv + 1)]
  rw [hdr_eq] at hlo hhi
  rcases p0_all2L_arith hM3 hmM hcm4 hlo hhi with
    ⟨⟨hdr_lo, hdr_b, hb7, hb_odd⟩, ⟨hcm4_nx, hlo_nx, hhi_nx⟩⟩
  have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
  have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (t := .W01) (by decide) 0 ha
  have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
  rw [okEl_drain_3k mv 0 c (2 * M + 1) ((.W01, 0) :: sub) 0
    hm0 ha0 hne0 (all2L_3k_w01 sub hm ha) (fun _ _ hc => nomatch hc)
    hdr_lo hcm4 hdr_b hb7 hb_odd, Nat.zero_add]
  simp only [Nat.pow_zero]
  exact okEl_w01_all2L (lMeasure sub) le_rfl hm ha hall mv (c - 8 * (2 ^ mv - 1)) M
    hM3 hmM hcm4_nx hlo_nx hhi_nx

private theorem push3m2_rew {L0 : List (TokL × ℕ)} (mv : ℕ) :
    pushZerosL (3 * mv + 2) L0 = pushZerosL (3 * mv) ((.Z00, 0) :: L0) := by
  dsimp [pushZerosL]
  have hq : (3 * mv + 2) / 2 = (3 * mv) / 2 + 1 := by omega
  have hmod : (3 * mv + 2) % 2 = (3 * mv) % 2 := by omega
  rw [hq, hmod]
  by_cases hodd : (3 * mv) % 2 = 1
  · rw [ite_eq_left hodd, ite_eq_left hodd]; dsimp [bumpZeroL]; rw [prependZ00_snoc]; rfl
  · rw [ite_eq_right hodd, ite_eq_right hodd]; rw [prependZ00_snoc]; rfl

private theorem push3m1_d011_rew (mv : ℕ) (sub : List (TokL × ℕ)) :
    pushZerosL (3 * mv + 1) ((.D011, 0) :: sub) = pushZerosL (3 * mv) ((.D0011, 0) :: sub) := by
  dsimp [pushZerosL]
  by_cases hodd : (3 * mv) % 2 = 1
  · have hev2 : ¬ ((3 * mv + 1) % 2 = 1) := by omega
    have hq2 : (3 * mv + 1) / 2 = (3 * mv) / 2 + 1 := by omega
    rw [ite_eq_left hodd, ite_eq_right hev2, hq2]; dsimp [bumpZeroL]; rw [prependZ00_snoc]; rfl
  · have hod2 : (3 * mv + 1) % 2 = 1 := by omega
    have hq2 : (3 * mv + 1) / 2 = (3 * mv) / 2 := by omega
    rw [ite_eq_right hodd, ite_eq_left hod2, hq2]; rfl

private theorem a3_odd_nil_arith {k c M W : ℕ}
    (hM3 : 3 ≤ M) (hkM : k + 1 ≤ M) (hk_odd : k % 2 = 1) (hW1 : 1 ≤ W)
    (h8W : 8 * W = (2 ^ ((3 * k + 7) / 2 - 1)) * (c - 1))
    (hhi : c + 8 * (2 ^ k) ≤ 4 * (2 ^ M)) :
    let q := (3 * k + 7) / 2
    let M_o := M + q - 1
    (3 * k + 3 + 0 + 4) % 2 = 0 ∧ 3 ≤ M + q - 1 ∧
    3 ≤ 8 * W - 1 ∧ (8 * W - 1) % 4 = 3 ∧
    7 ≤ 2 * M_o + 1 ∧ (2 * M_o + 1) % 2 = 1 ∧
    ((2 * 0 + 3 ≤ 2 * M_o + 1 ∧ 0 < 8 * W - 1) ∧
      (8 * W - 1) + 8 * 1 ≤ 0 + 4 * (2 ^ ((2 * M_o + 1 - 1) / 2))) := by
  dsimp only
  set q := (3 * k + 7) / 2
  have hq5 : 5 ≤ q := by omega
  have hdiv : (2 * (M + q - 1) + 1 - 1) / 2 = (q - 1) + M := by omega
  rw [hdiv, Nat.pow_add 2 (q - 1) M]
  have hp_k : 2 ≤ 2 ^ k :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hp_q1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by decide)
  have hc_le : (c - 1) + 16 ≤ 4 * (2 ^ M) := by omega
  have hmul := mul_le_four_mul (P := 2 ^ (q - 1)) hc_le
  have h16 : 16 ≤ 16 * (2 ^ (q - 1)) := Nat.le_mul_of_pos_right 16 hp_q1
  generalize 2 ^ (q - 1) = PQ, 2 ^ M = PM, 2 ^ k = PK at hp_k hp_q1 hc_le hmul h16 h8W hhi ⊢
  clear hdiv
  omega

private theorem a3_odd_cons_arith {k m1 ke1 D c M W : ℕ}
    (hM3 : 3 ≤ M) (hkM : k + (m1 + 1 + ke1) + 1 ≤ M) (hk_odd : k % 2 = 1)
    (hc3 : 3 ≤ c) (hW1 : 1 ≤ W)
    (h8W : 8 * W = (2 ^ ((3 * k + 7) / 2 - 1)) * (c - 1))
    (hke_lo : 2 * (2 ^ (m1 + 1 + ke1)) ≤ c + 9)
    (hhi : c + 8 * (2 ^ (k + (m1 + 1 + ke1))) ≤ 4 * (2 ^ M))
    (hdr_b : D + 8 ≤ 4 * (2 ^ (m1 + 1 + ke1))) :
    let q := (3 * k + 7) / 2
    let M_o := M + q - 1
    (3 * k + 3 + 0 + 4) % 2 = 0 ∧ 3 ≤ M_o ∧ m1 + ke1 + 2 ≤ M_o ∧
    (8 * W - 1) % 4 = 3 ∧
    D + 3 ≤ 8 * W - 1 ∧
    (8 * W - 1) + 8 * (2 ^ (m1 + 1 + ke1)) ≤ D + 4 * (2 ^ M_o) := by
  dsimp only
  set q := (3 * k + 7) / 2
  set ke := m1 + 1 + ke1
  have hq5 : 5 ≤ q := by clear h8W hke_lo hhi hdr_b; omega
  have hp16 : 16 ≤ 2 ^ (q - 1) :=
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by decide) (by clear h8W hke_lo hhi hdr_b; omega)
  have h16c : 16 * (c - 1) ≤ (2 ^ (q - 1)) * (c - 1) := Nat.mul_le_mul_right _ hp16
  have hMo_eq : M + q - 1 = (q - 1) + M := by clear h8W hke_lo hhi hdr_b hp16 h16c; omega
  rw [hMo_eq, Nat.pow_add 2 (q - 1) M]
  have hp_le : 2 * (2 ^ ke) ≤ 2 ^ (k + ke) :=
    calc 2 * (2 ^ ke) = 2 ^ (1 + ke) := by rw [Nat.pow_add 2 1 ke]
      _ ≤ 2 ^ (k + ke) := Nat.pow_le_pow_right (by decide) (by
        clear h8W hke_lo hhi hdr_b hp16 h16c hMo_eq; omega)
  have hc_le : (c - 1) + 16 * (2 ^ ke) ≤ 4 * (2 ^ M) := by
    generalize 2 ^ ke = PKE, 2 ^ (k + ke) = PKKE, 2 ^ M = PM at hp_le hke_lo hhi ⊢
    clear h8W hdr_b hp16 h16c hMo_eq; omega
  have hmul := mul_le_four_mul (P := 2 ^ (q - 1)) hc_le
  have h16ke : 16 * (2 ^ ke) ≤ (16 * (2 ^ ke)) * (2 ^ (q - 1)) :=
    Nat.le_mul_of_pos_right _ (Nat.le_trans (by decide) hp16)
  generalize 2 ^ (q - 1) = PQ, 2 ^ M = PM, 2 ^ ke = PKE,
    2 ^ (k + ke) = PKKE at hp16 h16c hp_le hc_le hmul h16ke h8W hke_lo hhi hdr_b ⊢
  clear hMo_eq
  omega

private theorem q3k7_props (k M : ℕ) (hM3 : 3 ≤ M) :
    3 ≤ (3 * k + 7) / 2 ∧
    (3 * k + 3 + 0 + 4) / 2 = (3 * k + 7) / 2 ∧
    (3 * k + 3 + 4) / 2 = (3 * k + 7) / 2 ∧
    2 ≤ M + (3 * k + 7) / 2 - 1 ∧
    M + (3 * k + 7) / 2 - 1 + 1 = M + (3 * k + 7) / 2 ∧
    M + (3 * k + 7) / 2 - 1 + 2 - 1 = M + (3 * k + 7) / 2 ∧
    2 ≤ M + (3 * k + 7) / 2 ∧
    M + (3 * k + 7) / 2 + 2 - 1 = M + (3 * k + 7) / 2 + 1 ∧
    3 ≤ M + (3 * k + 7) / 2 - 1 + 2 - 1 ∧
    3 ≤ M + (3 * k + 7) / 2 + 2 - 1 := by omega

private theorem odd_3k_even_tot {k : ℕ} (hk_ev : ¬ (k % 2 = 1)) :
    (3 * k + 3 + 0 + 4) % 2 = 1 := by omega

private theorem mul3_succ_p2 (m : ℕ) : 3 * (m + 1) = (3 * m + 2) + 1 := by omega

private theorem okAl0_a3_odd {sub : List (TokL × ℕ)} (k c M : ℕ)
    (hm : MergedRunFrames specL sub) (ha : AnchoredFrames specL sub) (hall : all2L sub = true)
    (hM3 : 3 ≤ M) (hkM : k + kAfterAll2 0 sub + 1 ≤ M) (hk_odd : k % 2 = 1)
    (hcm4 : c % 4 = 3) (hc3 : 3 ≤ c)
    (hke_lo : 2 * (2 ^ kAfterAll2 0 sub) ≤ c + 9)
    (hhi : c + 8 * (2 ^ (k + kAfterAll2 0 sub)) ≤ 4 * (2 ^ M)) :
    okAl0 (3 * k + 3) c (2 * M + 1) sub 0 = true := by
  have hp0 := all2L_peelZeroL_eq0 hall
  rcases q3k7_props k M hM3 with ⟨hq3, hq_0, _, _, _, _, _, _, _, _⟩
  rcases al0_w_chain hq3 hc3 hcm4 with ⟨W, hW1, hco_W, h8W, _, _⟩
  by_cases hnil : sub = []
  · subst hnil
    simp only [kAfterAll2, Nat.add_zero] at hkM hhi
    rcases a3_odd_nil_arith hM3 hkM hk_odd hW1 h8W hhi with
      ⟨htot_ev0, hb_o7_0, hc_3, hc_m4, hb7, hb_odd, hcore1, hcore2⟩
    rw [okAl0_m3_even (3 * k + 3) c M [] 0 (Nat.le_trans (by decide) hM3) (fun _ => hM3) hc3 hcm4
      (by dsimp [peelZeroL]; exact htot_ev0) (by dsimp [peelZeroL]; exact hb_o7_0)]
    dsimp [peelZeroL]
    rw [hq_0, hco_W]
    apply okEl_all2L_shortcut 0 (8 * W - 1) (2 * (M + (3 * k + 7) / 2 - 1) + 1) [] 0
      hc_3 hc_m4 hb7 hb_odd rfl
    rw [okAll2Core_iff]
    simp only [kAfterAll2, dropAll2, Nat.pow_zero]
    exact ⟨hcore1, hcore2⟩
  · rcases all2L_decomp hm ha hall hnil with ⟨m1, sub1, hm1, ha1, hall1, _, hsub_eq⟩
    rcases all2L_push3m1 m1 hm1 ha1 hall1 with ⟨_, hke_eq, _⟩
    have hke_def : kAfterAll2 0 sub = m1 + 1 + kAfterAll2 0 sub1 := by rw [hsub_eq, hke_eq]
    have hdr_b := dropAll2_lt_bound sub hall
    rw [ite_eq_right hnil] at hdr_b
    rw [hke_def] at hkM hke_lo hhi hdr_b
    rcases a3_odd_cons_arith hM3 hkM hk_odd hc3 hW1 h8W hke_lo hhi hdr_b with
      ⟨htot_ev0, hMo3, hmM_o, hc_m4, hlo_o, hhi_o⟩
    rw [okAl0_m3_even (3 * k + 3) c M sub 0 (Nat.le_trans (by decide) hM3) (fun _ => hM3) hc3 hcm4
      (by rw [hp0]; exact htot_ev0) (by rw [hp0]; exact hMo3)]
    rw [hp0, hq_0, hco_W]
    have hm0_1 : MergedRunFrames specL ((.W01, 0) :: sub1) := mergedRunFrames_cons_fixed rfl hm1
    have ha0_1 : AnchoredFrames specL ((.W01, 0) :: sub1) := ancL_nz (t := .W01) (by decide) 0 ha1
    have hne0_1 : ((.W01, 0) :: sub1) ≠ [] := fun hc => nomatch hc
    have hp_sub : (peelZeroL sub).2 = pushZerosL (3 * m1) ((.W01, 0) :: sub1) := by
      rw [hsub_eq, peelZeroL_pushZerosL_succ (3 * m1) hm0_1 ha0_1 hne0_1]
    rw [hp_sub]
    apply okEl_p0_all2L m1 (8 * W - 1) (M + (3 * k + 7) / 2 - 1) hm1 ha1 hall1 hMo3 hmM_o hc_m4
    · rw [← hsub_eq]; exact hlo_o
    · rw [← hsub_eq]; exact hhi_o

private theorem a3_even_nil_arith {k c M W : ℕ}
    (hM3 : 3 ≤ M) (hk_ev : ¬ (k % 2 = 1)) (hW1 : 1 ≤ W)
    (h16W : 16 * W = (2 ^ ((3 * k + 7) / 2)) * (c - 1))
    (hhi : c + 8 * (2 ^ k) ≤ 4 * (2 ^ M)) :
    let q := (3 * k + 7) / 2
    (3 * k + 3 + 4) % 2 = 1 ∧
    3 ≤ 16 * W - 5 ∧ (16 * W - 5) % 4 = 3 ∧
    7 ≤ 2 * (M + q) + 1 ∧ (2 * (M + q) + 1) % 2 = 1 ∧
    ((2 * 0 + 3 ≤ 2 * (M + q) + 1 ∧ 0 < 16 * W - 5) ∧
      (16 * W - 5) + 8 * 1 ≤ 0 + 4 * (2 ^ ((2 * (M + q) + 1 - 1) / 2))) := by
  dsimp only
  set q := (3 * k + 7) / 2
  have hdiv : (2 * (M + q) + 1 - 1) / 2 = q + M := by clear h16W hhi; omega
  rw [hdiv, Nat.pow_add 2 q M]
  have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
  have hp_q : 1 ≤ 2 ^ q := Nat.one_le_pow _ 2 (by decide)
  have hc_le : (c - 1) + 8 ≤ 4 * (2 ^ M) := by
    generalize 2 ^ k = PK, 2 ^ M = PM at hp_k hhi ⊢
    clear h16W hdiv hp_q; omega
  have hmul := mul_le_four_mul (P := 2 ^ q) hc_le
  have h8 : 8 ≤ 8 * (2 ^ q) := Nat.le_mul_of_pos_right 8 hp_q
  generalize 2 ^ q = PQ, 2 ^ M = PM, 2 ^ k = PK at hp_k hp_q hc_le hmul h8 h16W hhi ⊢
  clear hdiv
  omega

private theorem okAl0_a3_even_nil (k c M : ℕ)
    (hM3 : 3 ≤ M) (hk_ev : ¬ (k % 2 = 1)) (hcm4 : c % 4 = 3) (hc3 : 3 ≤ c)
    (hhi : c + 8 * (2 ^ (k + kAfterAll2 0 [])) ≤ 4 * (2 ^ M)) :
    okAl0 (3 * k + 3) c (2 * M + 1) [] 0 = true := by
  simp only [kAfterAll2, Nat.add_zero] at hhi
  rcases q3k7_props k M hM3 with ⟨hq3, _, hq_4, _, _, _, _, _, _, _⟩
  rcases al0_w_chain hq3 hc3 hcm4 with ⟨W, hW1, hco_W, _, h16W, _⟩
  rcases w_pos_props hW1 with ⟨_, ⟨h2co, _, _, _⟩, _⟩
  rcases a3_even_nil_arith hM3 hk_ev hW1 h16W hhi with
    ⟨htot_odd, hc_3, hc_m4, hb7, hb_odd, hcore1, hcore2⟩
  rw [okAl0_m3_odd_nil (3 * k + 3) c M 0 (Nat.le_trans (by decide) hM3) (fun _ =>
    hM3) hc3 hcm4 htot_odd]
  rw [hq_4, hco_W, h2co]
  apply okEl_all2L_shortcut 0 (16 * W - 5) (2 * (M + (3 * k + 7) / 2) + 1) [] 0
    hc_3 hc_m4 hb7 hb_odd rfl
  rw [okAll2Core_iff]
  simp only [kAfterAll2, dropAll2, Nat.pow_zero]
  exact ⟨hcore1, hcore2⟩

private theorem a3_even_m0_nil_arith {k c M W : ℕ}
    (hM3 : 3 ≤ M) (hW1 : 1 ≤ W)
    (h32W : 32 * W = (2 ^ ((3 * k + 7) / 2 + 1)) * (c - 1))
    (hhi : c + 8 * (2 ^ (k + 1)) ≤ 4 * (2 ^ M)) :
    let q := (3 * k + 7) / 2
    3 ≤ 32 * W - 13 ∧ (32 * W - 13) % 4 = 3 ∧
    7 ≤ 2 * (M + q + 1) + 1 ∧ (2 * (M + q + 1) + 1) % 2 = 1 ∧
    ((2 * 0 + 3 ≤ 2 * (M + q + 1) + 1 ∧ 0 < 32 * W - 13) ∧
      (32 * W - 13) + 8 * 1 ≤ 0 + 4 * (2 ^ ((2 * (M + q + 1) + 1 - 1) / 2))) := by
  dsimp only
  set q := (3 * k + 7) / 2
  have hdiv : (2 * (M + q + 1) + 1 - 1) / 2 = (q + 1) + M := by clear h32W hhi; omega
  rw [hdiv, Nat.pow_add 2 (q + 1) M]
  have hp_k1 : 2 ≤ 2 ^ (k + 1) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
  have hp_q1 : 1 ≤ 2 ^ (q + 1) := Nat.one_le_pow _ 2 (by decide)
  have hc_le : (c - 1) + 16 ≤ 4 * (2 ^ M) := by
    generalize 2 ^ (k + 1) = PK1, 2 ^ M = PM at hp_k1 hhi ⊢
    clear h32W hdiv hp_q1; omega
  have hmul := mul_le_four_mul (P := 2 ^ (q + 1)) hc_le
  have h16 : 16 ≤ 16 * (2 ^ (q + 1)) := Nat.le_mul_of_pos_right 16 hp_q1
  generalize 2 ^ (q + 1) = PQ1, 2 ^ M = PM,
    2 ^ (k + 1) = PK1 at hp_k1 hp_q1 hc_le hmul h16 h32W hhi ⊢
  clear hdiv
  omega

private theorem a3_even_m0_cons_arith {k m2 ke2 D1 c M W : ℕ}
    (hM3 : 3 ≤ M) (hkM : k + (1 + (m2 + 1 + ke2)) + 1 ≤ M)
    (hc3 : 3 ≤ c) (hW1 : 1 ≤ W)
    (h32W : 32 * W = (2 ^ ((3 * k + 7) / 2 + 1)) * (c - 1))
    (hke_lo : 2 * (2 ^ (1 + (m2 + 1 + ke2))) ≤ c + 9)
    (hhi : c + 8 * (2 ^ (k + (1 + (m2 + 1 + ke2)))) ≤ 4 * (2 ^ M))
    (hdr1 : D1 + 8 ≤ 4 * (2 ^ (m2 + 1 + ke2))) :
    let q := (3 * k + 7) / 2
    3 ≤ M + q + 1 ∧ m2 + ke2 + 2 ≤ M + q + 1 ∧ (32 * W - 13) % 4 = 3 ∧
    D1 + 3 ≤ 32 * W - 13 ∧
    (32 * W - 13) + 8 * (2 ^ (m2 + 1 + ke2)) ≤ D1 + 4 * (2 ^ (M + q + 1)) := by
  dsimp only
  set q := (3 * k + 7) / 2
  set ke1 := m2 + 1 + ke2
  have hp16_q1 : 16 ≤ 2 ^ (q + 1) :=
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by clear h32W hke_lo hhi hdr1; omega)
  have h16c : 16 * (c - 1) ≤ (2 ^ (q + 1)) * (c - 1) := Nat.mul_le_mul_right _ hp16_q1
  have h2ke : 2 ^ (1 + ke1) = 2 * (2 ^ ke1) := Nat.pow_add 2 1 ke1
  rw [h2ke] at hke_lo
  have hp_le : 2 * (2 ^ ke1) ≤ 2 ^ (k + (1 + ke1)) := by
    rw [← h2ke]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hc_le : (c - 1) + 16 * (2 ^ ke1) ≤ 4 * (2 ^ M) := by
    generalize 2 ^ ke1 = PKE1, 2 ^ (k + (1 + ke1)) = PKKE, 2 ^ M = PM at hp_le hke_lo hhi ⊢
    clear h32W hdr1 hp16_q1 h16c h2ke; omega
  have hmul := mul_le_four_mul (P := 2 ^ (q + 1)) hc_le
  have hMq1 : M + q + 1 = (q + 1) + M := by
    clear h32W hke_lo hhi hdr1 hp16_q1 h16c h2ke hp_le hc_le hmul; omega
  rw [hMq1, Nat.pow_add 2 (q + 1) M]
  have h16_ke1 : 16 * (2 ^ ke1) ≤ (16 * (2 ^ ke1)) * (2 ^ (q + 1)) :=
    Nat.le_mul_of_pos_right _ (Nat.le_trans (by decide) hp16_q1)
  generalize 2 ^ (q + 1) = PQ1, 2 ^ M = PM, 2 ^ ke1 = PKE1,
    2 ^ (k + (1 + ke1)) = PKKE at hp16_q1 h16c hp_le hc_le hmul h16_ke1 h32W hke_lo hhi hdr1 ⊢
  clear h2ke hMq1
  omega

private theorem okAl0_a3_even_m0 {sub1 : List (TokL × ℕ)} (k c M W : ℕ)
    (hm1 : MergedRunFrames specL sub1) (ha1 : AnchoredFrames specL sub1) (hall1 : all2L sub1 = true)
    (hM3 : 3 ≤ M) (hkM : k + (1 + kAfterAll2 0 sub1) + 1 ≤ M)
    (hc3 : 3 ≤ c) (hW1 : 1 ≤ W)
    (h32W : 32 * W = (2 ^ ((3 * k + 7) / 2 + 1)) * (c - 1))
    (hke_lo : 2 * (2 ^ (1 + kAfterAll2 0 sub1)) ≤ c + 9)
    (hhi : c + 8 * (2 ^ (k + (1 + kAfterAll2 0 sub1))) ≤ 4 * (2 ^ M)) :
    let q := (3 * k + 7) / 2
    okAl0 0 (8 * W - 1) (2 * (M + q - 1) + 1) ((.W01, 0) :: sub1) 0 = true := by
  dsimp only
  rcases q3k7_props k M hM3 with ⟨_, _, _, hMq_ge2, hMq_p1, _, hMq_2, hMq_p2_1, _, hMq_o3⟩
  set q := (3 * k + 7) / 2
  rcases w_pos_props hW1 with ⟨⟨hc_o7, hc_om4⟩, ⟨_, hco2_W, hco2_11, hco2_m4⟩, ⟨hco3_W, _, _⟩⟩
  rw [okAl0_m3_odd_cons 0 (8 * W - 1) (M + q - 1) (L := (.W01, 0) :: sub1) 0 (fun hc => nomatch hc)
    hMq_ge2 (fun h => nomatch h) (Nat.le_trans (by decide) hc_o7) hc_om4
    (by dsimp only [peelZeroL])]
  dsimp [peelZeroL]
  rw [show 4 * ((8 * W - 1 - 1) / 2) - 1 = 16 * W - 5 from hco2_W, hMq_p1]
  have hp0_1 := all2L_peelZeroL_eq0 hall1
  rw [okAl0_m3_even 0 (16 * W - 5) (M + q) sub1 0 hMq_2 (fun h => nomatch h)
    (Nat.le_trans (by decide) hco2_11) hco2_m4
    (by rw [hp0_1]) (by rw [hp0_1]; exact hMq_o3)]
  rw [hp0_1]
  simp only [show (0 + 0 + 4) / 2 = 2 by decide]
  rw [hco3_W, hMq_p2_1]
  by_cases hnil1 : sub1 = []
  · subst hnil1
    simp only [kAfterAll2, Nat.add_zero] at hhi
    rcases a3_even_m0_nil_arith hM3 hW1 h32W hhi with
      ⟨hc_3, hc_m4, hb7, hb_odd, hcore1, hcore2⟩
    dsimp [peelZeroL]
    apply okEl_all2L_shortcut 0 (32 * W - 13) (2 * (M + q + 1) + 1) [] 0
      hc_3 hc_m4 hb7 hb_odd rfl
    rw [okAll2Core_iff]
    simp only [kAfterAll2, dropAll2, Nat.pow_zero]
    exact ⟨hcore1, hcore2⟩
  · rcases all2L_decomp hm1 ha1 hall1 hnil1 with ⟨m2, sub2, hm2, ha2, hall2, _, hsub1_eq⟩
    rcases all2L_push3m1 m2 hm2 ha2 hall2 with ⟨_, hke2_eq, _⟩
    have hke1_def : kAfterAll2 0 sub1 = m2 + 1 + kAfterAll2 0 sub2 := by rw [hsub1_eq, hke2_eq]
    have hdr1 := dropAll2_lt_bound sub1 hall1
    rw [ite_eq_right hnil1] at hdr1
    rw [hke1_def] at hkM hke_lo hhi hdr1
    rcases a3_even_m0_cons_arith hM3 hkM hc3 hW1 h32W hke_lo hhi hdr1 with
      ⟨hMq1_3, hm2_M, hc_m4, hlo2, hhi2⟩
    have hm0_2 : MergedRunFrames specL ((.W01, 0) :: sub2) := mergedRunFrames_cons_fixed rfl hm2
    have ha0_2 : AnchoredFrames specL ((.W01, 0) :: sub2) := ancL_nz (t := .W01) (by decide) 0 ha2
    have hne0_2 : ((.W01, 0) :: sub2) ≠ [] := fun hc => nomatch hc
    have hp_sub1 : (peelZeroL sub1).2 = pushZerosL (3 * m2) ((.W01, 0) :: sub2) := by
      rw [hsub1_eq, peelZeroL_pushZerosL_succ (3 * m2) hm0_2 ha0_2 hne0_2]
    rw [hp_sub1]
    apply okEl_p0_all2L m2 (32 * W - 13) (M + q + 1) hm2 ha2 hall2 hMq1_3 hm2_M hc_m4
    · rw [← hsub1_eq]; exact hlo2
    · rw [← hsub1_eq]; exact hhi2

private theorem a3_even_succ_arith {k m1' ke1 c M W : ℕ}
    (hM3 : 3 ≤ M) (hkM : k + (m1' + 2 + ke1) + 1 ≤ M)
    (hc3 : 3 ≤ c) (hcm4 : c % 4 = 3) (hW1 : 1 ≤ W)
    (h16W : 16 * W = (2 ^ ((3 * k + 7) / 2)) * (c - 1))
    (hke_lo : 2 * (2 ^ (m1' + 2 + ke1)) ≤ c + 9)
    (hhi : c + 8 * (2 ^ (k + (m1' + 2 + ke1))) ≤ 4 * (2 ^ M)) :
    let q := (3 * k + 7) / 2
    3 ≤ M + q ∧ m1' + ke1 + 1 ≤ M + q ∧ (16 * W - 5) % 4 = 3 ∧
    16 * (2 ^ m1') ≤ (16 * W - 5) + 5 ∧
    16 * (2 ^ m1') + 2 * (2 ^ ke1) ≤ (16 * W - 5) + 17 ∧
    (16 * W - 5) + 8 * (2 ^ (m1' + ke1)) ≤ 4 * (2 ^ (M + q)) + 8 * (2 ^ m1') := by
  dsimp only
  set q := (3 * k + 7) / 2
  set ke := m1' + 2 + ke1
  have hq3 : 3 ≤ q := by clear h16W hke_lo hhi; omega
  have hp8_q : 8 ≤ 2 ^ q :=
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq3
  have h8c : 8 * (c - 1) ≤ (2 ^ q) * (c - 1) := Nat.mul_le_mul_right _ hp8_q
  have hb1 : 16 * (2 ^ m1') ≤ (16 * W - 5) + 5 ∧
      16 * (2 ^ m1') + 2 * (2 ^ ke1) ≤ (16 * W - 5) + 17 := by
    by_cases hc_eq3 : c = 3
    · subst hc_eq3
      have hke_lt3 : ke < 3 := by
        by_contra hge3
        have hp8 : 8 ≤ 2 ^ ke :=
          calc 8 = 2 ^ 3 := rfl
            _ ≤ 2 ^ ke := Nat.pow_le_pow_right (by decide) (by
              clear h16W hke_lo hhi hp8_q h8c; omega)
        generalize 2 ^ ke = PKE at hp8 hke_lo
        clear h16W hhi hp8_q h8c hge3; omega
      have hm0 : m1' = 0 := by clear h16W hke_lo hhi hp8_q h8c; omega
      have hk0 : ke1 = 0 := by clear h16W hke_lo hhi hp8_q h8c; omega
      rw [hm0, hk0, Nat.pow_zero]
      clear h16W hke_lo hhi hp8_q h8c hke_lt3; omega
    · have hc7 : 7 ≤ c := by clear h16W hke_lo hhi hp8_q h8c; omega
      have h4m : 4 * (2 ^ m1') ≤ 2 ^ ke :=
        calc 4 * (2 ^ m1') = 2 ^ (2 + m1') := by rw [Nat.pow_add 2 2 m1']
          _ ≤ 2 ^ ke := Nat.pow_le_pow_right (by decide) (by clear h16W hke_lo hhi hp8_q h8c; omega)
      by_cases hk0 : ke1 = 0
      · rw [hk0, Nat.pow_zero]
        generalize 2 ^ m1' = PM1, 2 ^ ke = PKE, 2 ^ q = PQ at h4m hke_lo h8c h16W ⊢
        clear hhi hp8_q; omega
      · have h8m : 8 * (2 ^ m1') ≤ 2 ^ ke :=
          calc 8 * (2 ^ m1') = 2 ^ (3 + m1') := by rw [Nat.pow_add 2 3 m1']
            _ ≤ 2 ^ ke := Nat.pow_le_pow_right (by decide) (by
              clear h16W hke_lo hhi hp8_q h8c h4m; omega)
        have h4k1 : 4 * (2 ^ ke1) ≤ 2 ^ ke :=
          calc 4 * (2 ^ ke1) = 2 ^ (2 + ke1) := by rw [Nat.pow_add 2 2 ke1]
            _ ≤ 2 ^ ke := Nat.pow_le_pow_right (by decide) (by
              clear h16W hke_lo hhi hp8_q h8c h4m h8m; omega)
        generalize 2 ^ m1' = PM1, 2 ^ ke1 = PKE1, 2 ^ ke = PKE, 2 ^ q
          = PQ at h8m h4k1 hke_lo h8c h16W ⊢
        clear hhi hp8_q h4m; omega
  have hexp_le : 4 * (2 ^ (m1' + ke1)) ≤ 2 ^ (k + ke) :=
    calc 4 * (2 ^ (m1' + ke1)) = 2 ^ (2 + (m1' + ke1)) := by rw [Nat.pow_add 2 2 _]
      _ ≤ 2 ^ (k + ke) := Nat.pow_le_pow_right (by decide) (by
        clear h16W hke_lo hhi hp8_q h8c hb1; omega)
  have hc_le : (c - 1) + 32 * (2 ^ (m1' + ke1)) ≤ 4 * (2 ^ M) := by
    generalize 2 ^ (m1' + ke1) = PMK, 2 ^ (k + ke) = PKKE, 2 ^ M = PM at hexp_le hhi ⊢
    clear h16W hke_lo hp8_q h8c hb1; omega
  have hmul := mul_le_four_mul (P := 2 ^ q) hc_le
  have hMq : M + q = q + M := by clear h16W hke_lo hhi hp8_q h8c hb1 hexp_le hc_le hmul; omega
  rw [hMq, Nat.pow_add 2 q M]
  have h8_le : 8 * (2 ^ (m1' + ke1)) ≤ (32 * (2 ^ (m1' + ke1))) * (2 ^ q) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 32))
      (Nat.le_mul_of_pos_right _ (Nat.le_trans (by decide) hp8_q))
  generalize 2 ^ q = PQ, 2 ^ M = PM, 2 ^ (m1' + ke1) = PMK, 2 ^ m1' = PM1, 2 ^ ke1 = PKE1,
    2 ^ (k + ke) = PKKE at hp8_q h8c hb1 hexp_le hc_le hmul h8_le h16W hhi ⊢
  clear hke_lo hMq
  omega

private theorem grow_p2_arith {mv ke c M : ℕ}
    (hM3 : 3 ≤ M) (hmM : mv + ke + 1 ≤ M) (hcm4 : c % 4 = 3)
    (h16_lo : 16 * (2 ^ mv) ≤ c + 5)
    (hsum_lo : 16 * (2 ^ mv) + 2 * (2 ^ ke) ≤ c + 17)
    (hhi : c + 8 * (2 ^ (mv + ke)) ≤ 4 * (2 ^ M) + 8 * (2 ^ mv)) :
    (8 * (2 ^ 0) * (2 ^ mv - 1) + 3 ≤ c ∧ 2 * (0 + mv) + 3 ≤ 2 * M + 1 ∧
      7 ≤ 2 * M + 1 ∧ (2 * M + 1) % 2 = 1) ∧
    (c - 8 * (2 ^ 0) * (2 ^ mv - 1) = c + 8 - 8 * (2 ^ mv) ∧
      11 ≤ c + 8 - 8 * (2 ^ mv) ∧ (c + 8 - 8 * (2 ^ mv)) % 4 = 3 ∧
      2 * mv + 3 ≤ 2 * M + 1 ∧
      c + 8 - 8 * (2 ^ mv) - 8 = c - 8 * (2 ^ mv)) ∧
    (8 * (2 ^ 0) * (2 ^ mv - 1) + 3 ≤ c - 8 * (2 ^ mv) ∧
      (c - 8 * (2 ^ mv)) % 4 = 3 ∧
      c - 8 * (2 ^ mv) - 8 * (2 ^ 0) * (2 ^ mv - 1) = c + 8 - 16 * (2 ^ mv)) ∧
    (3 ≤ c + 8 - 16 * (2 ^ mv) ∧ (c + 8 - 16 * (2 ^ mv)) % 4 = 3 ∧
      2 * (2 ^ ke) ≤ (c + 8 - 16 * (2 ^ mv)) + 9 ∧
      (c + 8 - 16 * (2 ^ mv)) + 8 * (2 ^ (mv + ke)) ≤ 4 * (2 ^ M)) := by
  have hp_mv : 1 ≤ 2 ^ mv := Nat.one_le_pow _ 2 (by decide)
  simp only [Nat.pow_zero]
  generalize 2 ^ mv = PMV, 2 ^ ke = PKE, 2 ^ (mv + ke) = PMK,
    2 ^ M = PM at hp_mv h16_lo hsum_lo hhi ⊢
  omega

private theorem okEl_grow_p2_of_a3 {sub : List (TokL × ℕ)}
    (hm : MergedRunFrames specL sub) (ha : AnchoredFrames specL sub)
    (hA3 : ∀ k c M : ℕ,
      3 ≤ M → k + kAfterAll2 0 sub + 1 ≤ M → c % 4 = 3 → 3 ≤ c →
      2 * (2 ^ kAfterAll2 0 sub) ≤ c + 9 →
      c + 8 * (2 ^ (k + kAfterAll2 0 sub)) ≤ 4 * (2 ^ M) →
      okAl0 (3 * k + 3) c (2 * M + 1) sub 0 = true) :
    ∀ mv c M : ℕ,
      3 ≤ M → mv + kAfterAll2 0 sub + 1 ≤ M → c % 4 = 3 →
      16 * (2 ^ mv) ≤ c + 5 →
      16 * (2 ^ mv) + 2 * (2 ^ kAfterAll2 0 sub) ≤ c + 17 →
      c + 8 * (2 ^ (mv + kAfterAll2 0 sub)) ≤ 4 * (2 ^ M) + 8 * (2 ^ mv) →
      okEl 0 c (2 * M + 1) (pushZerosL (3 * mv + 2) ((.W01, 0) :: sub)) 0 = true := by
  intro mv c M hM3 hmM hcm4 h16_lo hsum_lo hhi
  rcases grow_p2_arith hM3 hmM hcm4 h16_lo hsum_lo hhi with
    ⟨⟨hdr1_lo, hdr1_b, hb7, hb_odd⟩, ⟨hc_mid, hmid11, hmid_m4, hkb_mv, hc_sub8⟩,
     ⟨hdr2_lo, hdr2_m4, hc_end⟩, ⟨hend3, hend_m4, hend_ke, hend_hi⟩⟩
  have hm0_w : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
  have ha0_w : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (t := .W01) (by decide) 0 ha
  have hne0_w : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
  have hm_zw : MergedRunFrames specL ((.Z00, 0) :: (.W01, 0) :: sub) :=
    mergedRunFrames_cons_fixed rfl hm0_w
  have ha_zw : AnchoredFrames specL ((.Z00, 0) :: (.W01, 0) :: sub) :=
    anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) hne0_w ha0_w
  rw [push3m2_rew mv,
    okEl_drain_3k mv 0 c (2 * M + 1) ((.Z00, 0) :: (.W01, 0) :: sub) 0
      hm_zw ha_zw (fun hc => nomatch hc) (all2L_3k_z00_w01 sub hm ha)
      (fun _ _ hc => nomatch hc) hdr1_lo hcm4 hdr1_b hb7 hb_odd,
    Nat.zero_add, hc_mid,
    okEl_z00_drain1_eq mv (c + 8 - 8 * (2 ^ mv)) (2 * M + 1) 0 0 hne0_w rfl
      hmid11 hmid_m4 hb7 hb_odd hkb_mv rfl]
  dsimp only [peelZeroL]
  have hm_d00 : MergedRunFrames specL ((.D0011, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
  have ha_d00 : AnchoredFrames specL ((.D0011, 0) :: sub) := ancL_nz (t := .D0011) (by decide) 0 ha
  rw [hc_sub8, push3m1_d011_rew mv sub,
    okEl_drain_3k mv 0 (c - 8 * (2 ^ mv)) (2 * M + 1) ((.D0011, 0) :: sub) 0
      hm_d00 ha_d00 (fun hc => nomatch hc) (all2L_3k_d0011 sub hm ha)
      (fun _ _ hc => nomatch hc) hdr2_lo hdr2_m4 hdr1_b hb7 hb_odd,
    Nat.zero_add, hc_end]
  have hbad_end := guard_el_false hend3 hend_m4 hb7 hb_odd
  rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_end)]
  dsimp only
  rw [decide_eq_true hkb_mv, Bool.true_and]
  exact hA3 mv (c + 8 - 16 * (2 ^ mv)) M hM3 hmM hend_m4 hend3 hend_ke hend_hi

private theorem all2L_grow_ok_a3 :
    ∀ (N : ℕ) {sub : List (TokL × ℕ)},
      lMeasure sub ≤ N →
      MergedRunFrames specL sub →
      AnchoredFrames specL sub →
      all2L sub = true →
      ∀ k c M : ℕ,
        3 ≤ M → k + kAfterAll2 0 sub + 1 ≤ M → c % 4 = 3 → 3 ≤ c →
        2 * (2 ^ kAfterAll2 0 sub) ≤ c + 9 →
        c + 8 * (2 ^ (k + kAfterAll2 0 sub)) ≤ 4 * (2 ^ M) →
        okAl0 (3 * k + 3) c (2 * M + 1) sub 0 = true
  | 0, [], _, hm, ha, hall, k, c, M, hM3, hkM, hcm4, hc3, hke_lo, hhi => by
      by_cases hk_odd : k % 2 = 1
      · exact okAl0_a3_odd k c M hm ha hall hM3 hkM hk_odd hcm4 hc3 hke_lo hhi
      · exact okAl0_a3_even_nil k c M hM3 hk_odd hcm4 hc3 hhi
  | 0, (t, _) :: _, hN, _, _, _, _, _, _, _, _, _, _, _, _ => by
      cases t <;> simp [lMeasure] at hN
  | N' + 1, sub, hN, hm, ha, hall, k, c, M, hM3, hkM, hcm4, hc3, hke_lo, hhi => by
      by_cases hk_odd : k % 2 = 1
      · exact okAl0_a3_odd k c M hm ha hall hM3 hkM hk_odd hcm4 hc3 hke_lo hhi
      · by_cases hnil : sub = []
        · subst hnil; exact okAl0_a3_even_nil k c M hM3 hk_odd hcm4 hc3 hhi
        · have hp0 := all2L_peelZeroL_eq0 hall
          rcases q3k7_props k M hM3 with ⟨hq3, hq_0, _, hMq_ge2, _, hMq_p2_1, _, _, hMq_o3, _⟩
          rcases al0_w_chain hq3 hc3 hcm4 with
            ⟨W, hW1, hco_W, _, h16W, h32W⟩
          rw [okAl0_m3_odd_cons (3 * k + 3) c M 0 hnil (Nat.le_trans (by decide) hM3)
            (fun _ => hM3) hc3 hcm4 (by rw [hp0]; exact odd_3k_even_tot hk_odd)]
          rw [hp0, hq_0, hco_W]
          rcases all2L_decomp hm ha hall hnil with ⟨m1, sub1, hm1, ha1, hall1, hmeas1, hsub_eq⟩
          rcases all2L_push3m1 m1 hm1 ha1 hall1 with ⟨_, hke_eq, _⟩
          have hke_def : kAfterAll2 0 sub = m1 + 1 + kAfterAll2 0 sub1 := by rw [hsub_eq, hke_eq]
          have hm0_1 : MergedRunFrames specL ((.W01, 0) :: sub1) :=
            mergedRunFrames_cons_fixed rfl hm1
          have ha0_1 : AnchoredFrames specL ((.W01, 0) :: sub1) := ancL_nz (t := .W01) (by
            decide) 0 ha1
          have hne0_1 : ((.W01, 0) :: sub1) ≠ [] := fun hc => nomatch hc
          have hp_sub : (peelZeroL sub).2 = pushZerosL (3 * m1) ((.W01, 0) :: sub1) := by
            rw [hsub_eq, peelZeroL_pushZerosL_succ (3 * m1) hm0_1 ha0_1 hne0_1]
          rw [hp_sub]
          cases m1 with
          | zero =>
              dsimp [pushZerosL, prependZ00]
              rw [hke_def, Nat.zero_add] at hkM hke_lo hhi
              exact okAl0_a3_even_m0 k c M W hm1 ha1 hall1 hM3 hkM hc3 hW1 h32W hke_lo hhi
          | succ m1' =>
              have hke_def' : kAfterAll2 0 sub = m1' + 2 + kAfterAll2 0 sub1 := hke_def
              rw [hke_def'] at hkM hke_lo hhi
              rcases w_pos_props hW1 with ⟨⟨hc_o7, hc_om4⟩, ⟨_, hco2_W, _, _⟩, _⟩
              rcases a3_even_succ_arith hM3 hkM hc3 hcm4 hW1 h16W hke_lo hhi with
                ⟨hMq3, hm1_Mq, hcm4_p, h16_p, hsum_p, hhi_p⟩
              have hp_Ls : peelZeroL (pushZerosL (3 * (m1' + 1)) ((.W01, 0) :: sub1)) =
                  (0, pushZerosL (3 * m1' + 2) ((.W01, 0) :: sub1)) := by
                rw [mul3_succ_p2 m1']
                exact peelZeroL_pushZerosL_succ (3 * m1' + 2) hm0_1 ha0_1 hne0_1
              have hp_Ls0 : (peelZeroL (pushZerosL (3 * (m1' + 1)) ((.W01, 0) :: sub1))).1 = 0 :=
                congrArg Prod.fst hp_Ls
              rw [okAl0_m3_even 0 (8 * W - 1) (M + (3 * k + 7) / 2 - 1)
                (pushZerosL (3 * (m1' + 1)) ((.W01, 0) :: sub1)) 0
                hMq_ge2 (fun h => nomatch h) (Nat.le_trans (by decide) hc_o7) hc_om4
                (by rw [hp_Ls0]) (by rw [hp_Ls0]; exact hMq_o3)]
              rw [hp_Ls]; dsimp only
              rw [show (0 + 0 + 4) / 2 = 2 by decide, hco2_W, hMq_p2_1]
              exact okEl_grow_p2_of_a3 hm1 ha1
                (all2L_grow_ok_a3 N' (le_of_add3_le hmeas1 hN) hm1 ha1 hall1)
                m1' (16 * W - 5) (M + (3 * k + 7) / 2) hMq3 hm1_Mq hcm4_p h16_p hsum_p hhi_p

private theorem all2L_grow_ok (N : ℕ) {sub : List (TokL × ℕ)}
    (hN : lMeasure sub ≤ N)
    (hm : MergedRunFrames specL sub)
    (ha : AnchoredFrames specL sub)
    (hall : all2L sub = true) :
    let ke := kAfterAll2 0 sub
    (∀ k c M : ℕ,
      3 ≤ M → k + ke + 1 ≤ M → c % 4 = 3 → 3 ≤ c →
      2 * (2 ^ ke) ≤ c + 9 →
      c + 8 * (2 ^ (k + ke)) ≤ 4 * (2 ^ M) →
      okAl0 (3 * k + 3) c (2 * M + 1) sub 0 = true) ∧
    (∀ mv c M : ℕ,
      3 ≤ M → mv + ke + 1 ≤ M → c % 4 = 3 →
      16 * (2 ^ mv) ≤ c + 5 →
      16 * (2 ^ mv) + 2 * (2 ^ ke) ≤ c + 17 →
      c + 8 * (2 ^ (mv + ke)) ≤ 4 * (2 ^ M) + 8 * (2 ^ mv) →
      okEl 0 c (2 * M + 1) (pushZerosL (3 * mv + 2) ((.W01, 0) :: sub)) 0 = true) :=
  let hA3 := all2L_grow_ok_a3 N hN hm ha hall
  ⟨hA3, okEl_grow_p2_of_a3 hm ha hA3⟩

private theorem pow2_M_props {M : ℕ} (hM3 : 3 ≤ M) :
    7 ≤ 2 ^ M - 1 ∧ (2 ^ M - 1) % 4 = 3 ∧
    (2 ^ 2) * ((2 ^ M - 1 - 1) / 2) - 1 = 2 ^ (M + 1) - 5 ∧
    11 ≤ 2 ^ (M + 1) - 5 ∧ (2 ^ (M + 1) - 5) % 4 = 3 := by
  have hp : 1 ≤ 2 ^ (M - 3) := Nat.one_le_pow _ 2 (by decide)
  have hM : 2 ^ M = 8 * (2 ^ (M - 3)) := by
    conv_lhs => rw [show M = 3 + (M - 3) by omega, Nat.pow_add 2 3 (M - 3)]
  have hM1 : 2 ^ (M + 1) = 16 * (2 ^ (M - 3)) := by
    conv_lhs => rw [show M + 1 = 4 + (M - 3) by omega, Nat.pow_add 2 4 (M - 3)]
  rw [hM, hM1]
  omega

private theorem okBr_seven_to_okEl {tail : List (TokL × ℕ)} {t0 : TokL} (k M : ℕ)
    (ht0 : t0 = .W01 ∨ t0 = .D011)
    (hm : MergedRunFrames specL tail)
    (ha : AnchoredFrames specL tail)
    (hM3 : 3 ≤ M) :
    okBr 7 (2 * M + 1) (pushZerosL (3 * k + 2) ((t0, 0) :: tail)) 0 =
      okEl 0 (2 ^ (M + 1) - 5) (2 * (M + 1) + 1) (pushZerosL (3 * k) ((t0, 0) :: tail)) 0 := by
  have hm0 : MergedRunFrames specL ((t0, 0) :: tail) := by
    rcases ht0 with rfl | rfl <;> exact mergedRunFrames_cons_fixed rfl hm
  have ha0 : AnchoredFrames specL ((t0, 0) :: tail) := by
    rcases ht0 with rfl | rfl <;> exact ancL_nz (by decide) 0 ha
  have hne0 : ((t0, 0) :: tail) ≠ [] := fun hc => nomatch hc
  have hp1 : peelZeroL (pushZerosL (3 * k + 2) ((t0, 0) :: tail)) =
      (0, pushZerosL (3 * k + 1) ((t0, 0) :: tail)) := by
    rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
    exact peelZeroL_pushZerosL_succ (3 * k + 1) hm0 ha0 hne0
  have hp2 : peelZeroL (pushZerosL (3 * k + 1) ((t0, 0) :: tail)) =
      (0, pushZerosL (3 * k) ((t0, 0) :: tail)) :=
    peelZeroL_pushZerosL_succ (3 * k) hm0 ha0 hne0
  have hstep1 : okBr 7 (2 * M + 1) (pushZerosL (3 * k + 2) ((t0, 0) :: tail)) 0 =
      okAl0 0 (2 ^ M - 1) (2 * M + 1) (pushZerosL (3 * k + 1) ((t0, 0) :: tail)) 0 := by
    have hbad_br := guard_el_false (c := 7) (b := 2 * M + 1) (by decide) (by decide) (by omega) (by
      omega)
    rw [okBr_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_br), ite_eq_right (by decide)]
    simp only [show (7 - 5) / 2 = 1 by decide]
    cases hL : pushZerosL (3 * k + 2) ((t0, 0) :: tail) with
    | nil => exact False.elim (pushZerosL_ne_nil _ hne0 hL)
    | cons fh rt =>
        have hbad_al := guard_al0_false (c := 1) (b := 2 * M + 1 - 2) (by decide) (by decide) (by
          omega) (by omega)
        have htot_odd : ¬ ((0 + (2 * M + 1 - 2) + 2) % 2 = 0) := by omega
        have hq : (0 + (2 * M + 1 - 2) + 2) / 2 = M := by omega
        conv_lhs =>
          rw [okAl0_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_al), ite_eq_left rfl,
            ite_eq_right (by decide)]
          dsimp only
          rw [← hL, hp1]
          dsimp only
          rw [ite_eq_right htot_odd, hq]
  rw [hstep1]
  rcases pow2_M_props hM3 with ⟨h2M_7, h2M_m4, hc_el, _, _⟩
  rw [okAl0_m3_even 0 (2 ^ M - 1) M (pushZerosL (3 * k + 1) ((t0, 0) :: tail)) 0
    (Nat.le_trans (by decide) hM3) (fun h => nomatch h) (Nat.le_trans (by decide) h2M_7) h2M_m4
    (by rw [hp2]; dsimp only) (by rw [hp2]; dsimp only; omega)]
  rw [hp2]; dsimp only
  rw [show (0 + 0 + 4) / 2 = 2 by decide, show M + 2 - 1 = M + 1 by omega, hc_el]

private theorem br7_all2L_arith {k ke D M : ℕ}
    (hM3 : 3 ≤ M) (hkeM : k + ke + 2 ≤ M)
    (hdr_b : D + 8 ≤ 4 * (2 ^ (k + 1 + ke))) :
    3 ≤ M + 1 ∧ k + ke + 2 ≤ M + 1 ∧ (2 ^ (M + 1) - 5) % 4 = 3 ∧
    D + 3 ≤ 2 ^ (M + 1) - 5 ∧
    (2 ^ (M + 1) - 5) + 8 * (2 ^ (k + 1 + ke)) ≤ D + 4 * (2 ^ (M + 1)) := by
  rcases pow2_M_props hM3 with ⟨_, _, _, _, hm4⟩
  have h4ke_le : 4 * (2 ^ (k + 1 + ke)) ≤ 2 ^ (M + 1) :=
    calc 4 * (2 ^ (k + 1 + ke)) = 2 ^ (2 + (k + 1 + ke)) := by rw [Nat.pow_add 2 2 _]
      _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨by omega, by omega, hm4, by omega, by omega⟩

private theorem okBr_seven_all2L {sub : List (TokL × ℕ)} (k M : ℕ)
    (hm : MergedRunFrames specL sub)
    (ha : AnchoredFrames specL sub)
    (hall : all2L sub = true)
    (hM3 : 3 ≤ M)
    (hkeM : k + kAfterAll2 0 sub + 2 ≤ M) :
    okBr 7 (2 * M + 1) (pushZerosL (3 * k + 2) ((.W01, 0) :: sub)) 0 = true := by
  rw [okBr_seven_to_okEl k M (Or.inl rfl) hm ha hM3]
  rcases all2L_push3m1 k hm ha hall with ⟨hall_af, hke_af, _⟩
  have hdr_b := dropAll2_lt_bound (pushZerosL (3 * k + 1) ((.W01, 0) :: sub)) hall_af
  rw [ite_eq_right (pushZerosL_ne_nil (3 * k + 1) (L := (.W01, 0) :: sub) (fun hc => nomatch hc)),
    hke_af] at hdr_b
  rcases br7_all2L_arith hM3 hkeM hdr_b with ⟨hM1_3, hkeM1, hm4, hlo, hhi⟩
  exact okEl_p0_all2L k (2 ^ (M + 1) - 5) (M + 1) hm ha hall hM1_3 hkeM1 hm4 hlo hhi

private theorem br7_zw_arith (kp : ℕ) :
    2 ^ (kp + 3 + 1) - 5 = 16 * (2 ^ kp) - 5 ∧
    (8 * (2 ^ 0) * (2 ^ kp - 1) + 3 ≤ 16 * (2 ^ kp) - 5 ∧
      (16 * (2 ^ kp) - 5) % 4 = 3 ∧
      2 * (0 + kp) + 3 ≤ 2 * (kp + 4) + 1 ∧
      7 ≤ 2 * (kp + 4) + 1 ∧ (2 * (kp + 4) + 1) % 2 = 1) ∧
    (16 * (2 ^ kp) - 5 - 8 * (2 ^ 0) * (2 ^ kp - 1) = 8 * (2 ^ kp) + 3 ∧
      3 ≤ 8 * (2 ^ kp) + 3 ∧ (8 * (2 ^ kp) + 3) % 4 = 3 ∧
      2 * kp + 3 ≤ 2 * (kp + 4) + 1) ∧
    ((2 * (kp + 1 + 0 + 1) + 3 ≤ 2 * (kp + 4) + 1 ∧ 0 < 8 * (2 ^ kp) + 3) ∧
      (8 * (2 ^ kp) + 3) + 8 * (2 ^ (kp + 1 + 0 + 1)) ≤
        0 + 4 * (2 ^ ((2 * (kp + 4) + 1 - 1) / 2))) := by
  have hp : 1 ≤ 2 ^ kp := Nat.one_le_pow _ 2 (by decide)
  have h16 : 2 ^ (kp + 3 + 1) = 16 * (2 ^ kp) := by
    rw [show kp + 3 + 1 = 4 + kp by omega, Nat.pow_add 2 4 kp]
  have hdiv : (2 * (kp + 4) + 1 - 1) / 2 = kp + 3 + 1 := by omega
  have hexp2 : 2 ^ (kp + 1 + 0 + 1) = 4 * (2 ^ kp) := by
    rw [show kp + 1 + 0 + 1 = 2 + kp by omega, Nat.pow_add 2 2 kp]
  rw [hdiv, h16, hexp2]
  refine ⟨rfl, ?_⟩
  simp only [Nat.pow_zero, Nat.mul_one]
  omega

private theorem okBr_seven_z00_w01 (kp : ℕ) :
    okBr 7 (2 * (kp + 3) + 1)
      (pushZerosL (3 * kp + 2) [(.W01, 0), (.Z00, 0), (.W01, 0)]) 0 = true := by
  have hm_tl : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
    mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
  have ha_tl : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
    anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (fun hc => by cases hc)
      (ancL_nz (t := .W01) (by decide) 0 trivial)
  have hm0 : MergedRunFrames specL [(.W01, 0), (.Z00, 0), (.W01, 0)] :=
    mergedRunFrames_cons_fixed rfl hm_tl
  have ha0 : AnchoredFrames specL [(.W01, 0), (.Z00, 0), (.W01, 0)] :=
    ancL_nz (t := .W01) (by decide) 0 ha_tl
  rw [okBr_seven_to_okEl kp (kp + 3) (Or.inl rfl) hm_tl ha_tl (by omega)]
  rcases br7_zw_arith kp with
    ⟨hc_16, ⟨hdr_lo, hdr_m4, hdr_b, hb7, hb_odd⟩, ⟨hc_rem, hc8_3, hc8_m4, hkb⟩, hcore1, hcore2⟩
  rw [hc_16, show kp + 3 + 1 = kp + 4 by omega,
    okEl_drain_3k kp 0 (16 * (2 ^ kp) - 5) (2 * (kp + 4) + 1)
      [(.W01, 0), (.Z00, 0), (.W01, 0)] 0
      hm0 ha0 (fun hc => nomatch hc) (all2L_3k_w01 _ hm_tl ha_tl) (fun _ _ hc => nomatch hc)
      hdr_lo hdr_m4 hdr_b hb7 hb_odd,
    Nat.zero_add, hc_rem,
    okEl_w01_unified kp (8 * (2 ^ kp) + 3) (2 * (kp + 4) + 1) 0 [(.Z00, 0), (.W01, 0)] 0
      hc8_3 hc8_m4 hb7 hb_odd hkb]
  dsimp [peelZeroL, bumpZeroL, pushW001, pushRun]
  have hbad_w := guard_el_false hc8_3 hc8_m4 hb7 hb_odd
  rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_w)]
  apply okEl_all2L_shortcut (kp + 1 + 0 + 1) (8 * (2 ^ kp) + 3) (2 * (kp + 4) + 1) [] 0
    hc8_3 hc8_m4 hb7 hb_odd rfl
  rw [okAll2Core_iff]
  simp only [kAfterAll2, dropAll2, Nat.add_zero]
  exact ⟨hcore1, hcore2⟩

private theorem br7_d011_arith {k M : ℕ} (hM3 : 3 ≤ M) (hkM : k + 2 ≤ M) :
    (8 * (2 ^ 0) * (2 ^ k - 1) + 3 ≤ 2 ^ (M + 1) - 5 ∧
      (2 ^ (M + 1) - 5) % 4 = 3 ∧
      2 * (0 + k) + 3 ≤ 2 * (M + 1) + 1 ∧
      7 ≤ 2 * (M + 1) + 1 ∧ (2 * (M + 1) + 1) % 2 = 1) ∧
    (3 ≤ 2 ^ (M + 1) - 5 - 8 * (2 ^ 0) * (2 ^ k - 1) ∧
      (2 ^ (M + 1) - 5 - 8 * (2 ^ 0) * (2 ^ k - 1)) % 4 = 3) := by
  rcases pow2_M_props hM3 with ⟨_, _, _, _, hm4⟩
  have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
  have h8k_le : 8 * (2 ^ k) ≤ 2 ^ (M + 1) :=
    calc 8 * (2 ^ k) = 2 ^ (3 + k) := by rw [Nat.pow_add 2 3 k]
      _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nat.pow_zero]
  omega

private theorem okBr_seven_d011 {sub : List (TokL × ℕ)} (k M : ℕ)
    (hm : MergedRunFrames specL sub)
    (ha : AnchoredFrames specL sub)
    (hM3 : 3 ≤ M)
    (hkM : k + 2 ≤ M) :
    okBr 7 (2 * M + 1) (pushZerosL (3 * k + 2) ((.D011, 0) :: sub)) 0 = true := by
  rw [okBr_seven_to_okEl k M (Or.inr rfl) hm ha hM3]
  rcases br7_d011_arith hM3 hkM with
    ⟨⟨hdr_lo, hdr_m4, hdr_b, hb7, hb_odd⟩, ⟨hend3, hend_m4⟩⟩
  have hm0 : MergedRunFrames specL ((.D011, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
  have ha0 : AnchoredFrames specL ((.D011, 0) :: sub) := ancL_nz (t := .D011) (by decide) 0 ha
  rw [okEl_drain_3k k 0 (2 ^ (M + 1) - 5) (2 * (M + 1) + 1) ((.D011, 0) :: sub) 0
    hm0 ha0 (fun hc => nomatch hc) (all2L_3k_d011 sub hm ha) (fun _ _ hc => nomatch hc)
    hdr_lo hdr_m4 hdr_b hb7 hb_odd]
  have hbad_end := guard_el_false hend3 hend_m4 hb7 hb_odd
  rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_end)]

private theorem br3_subC_arith {k ke M : ℕ}
    (hM3 : 3 ≤ M) (hkeM : k + ke + 2 ≤ M) (hk4 : k + 4 ≤ M) :
    k + ke + 1 ≤ M ∧ (2 ^ M - 1) % 4 = 3 ∧
    16 * (2 ^ k) ≤ (2 ^ M - 1) + 5 ∧
    16 * (2 ^ k) + 2 * (2 ^ ke) ≤ (2 ^ M - 1) + 17 ∧
    (2 ^ M - 1) + 8 * (2 ^ (k + ke)) ≤ 4 * (2 ^ M) + 8 * (2 ^ k) := by
  rcases pow2_M_props hM3 with ⟨_, hm4, _, _, _⟩
  have h16k : 16 * (2 ^ k) ≤ 2 ^ M :=
    calc 16 * (2 ^ k) = 2 ^ (4 + k) := by rw [Nat.pow_add 2 4 k]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
  have h4kke : 4 * (2 ^ (k + ke)) ≤ 2 ^ M :=
    calc 4 * (2 ^ (k + ke)) = 2 ^ (2 + (k + ke)) := by rw [Nat.pow_add 2 2 _]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : 16 * (2 ^ k) + 2 * (2 ^ ke) ≤ (2 ^ M - 1) + 17 := by
    by_cases hke2 : ke ≤ 2
    · have hp4 : 2 ^ ke ≤ 4 :=
        calc 2 ^ ke ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hke2
          _ = 4 := rfl
      omega
    · have h8k : 8 * (2 ^ k) ≤ 2 ^ (k + ke) :=
        calc 8 * (2 ^ k) = 2 ^ (3 + k) := by rw [Nat.pow_add 2 3 k]
          _ ≤ 2 ^ (k + ke) := Nat.pow_le_pow_right (by decide) (by omega)
      have hke_le : 2 ^ ke ≤ 2 ^ (k + ke) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left ke k)
      generalize 2 ^ k = PK, 2 ^ ke = PKE, 2 ^ (k + ke) = PKK, 2 ^ M = PM at h16k h4kke h8k hke_le ⊢
      clear hm4 hM3 hkeM hk4 hke2; omega
  generalize 2 ^ M = PM, 2 ^ k = PK, 2 ^ ke = PKE, 2 ^ (k + ke) = PKK at hm4 h16k h4kke hsum ⊢
  omega

private theorem br3_subB_arith (k : ℕ) :
    8 * (2 ^ 0) * (2 ^ k - 1) + 3 ≤ 2 ^ (k + 3) - 1 ∧
    (2 ^ (k + 3) - 1) % 4 = 3 ∧
    2 * (0 + k) + 3 ≤ 2 * (k + 3) + 1 ∧
    7 ≤ 2 * (k + 3) + 1 ∧ (2 * (k + 3) + 1) % 2 = 1 ∧
    2 ^ (k + 3) - 1 - 8 * (2 ^ 0) * (2 ^ k - 1) = 7 ∧
    2 * k + 3 ≤ 2 * (k + 3) + 1 := by
  have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
  have h8k : 2 ^ (k + 3) = 8 * (2 ^ k) := by
    rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k]
  rw [h8k]
  simp only [Nat.pow_zero]
  omega

private theorem okBr_three_all2L {sub : List (TokL × ℕ)} (k M : ℕ)
    (hm : MergedRunFrames specL sub)
    (ha : AnchoredFrames specL sub)
    (hall : all2L sub = true)
    (hM3 : 3 ≤ M)
    (hkeM : k + kAfterAll2 0 sub + 2 ≤ M) :
    okBr 3 (2 * M + 1) (pushZerosL (3 * k + 2) ((.W01, 0) :: sub)) 1 = true := by
  have hbad_br := guard_el_false (c := 3) (b := 2 * M + 1) (by decide) (by decide) (by omega) (by
    omega)
  rw [okBr_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_br), ite_eq_left rfl]
  dsimp only
  rw [show (2 * M + 1 - 5) / 2 + 2 = M by omega]
  by_cases hk4 : k + 4 ≤ M
  · apply okEl_mono 0 (2 ^ M - 1) (2 * M + 1) _ 0 1 (by decide)
    rcases all2L_grow_ok (lMeasure sub) le_rfl hm ha hall with ⟨_, hP2⟩
    rcases br3_subC_arith hM3 hkeM hk4 with ⟨hke1, hm4, h16k, hsum, hhi⟩
    exact hP2 k (2 ^ M - 1) M hM3 hke1 hm4 h16k hsum hhi
  · by_cases hk3 : M = k + 3
    · subst hk3
      rcases br3_subB_arith k with ⟨hdr_lo, hdr_m4, hdr_b, hb7, hb_odd, hc7, hkb⟩
      have hm0_w : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
      have ha0_w : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (t := .W01) (by decide) 0 ha
      have hne0_w : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
      have hm_zw : MergedRunFrames specL ((.Z00, 0) :: (.W01, 0) :: sub) :=
        mergedRunFrames_cons_fixed rfl hm0_w
      have ha_zw : AnchoredFrames specL ((.Z00, 0) :: (.W01, 0) :: sub) :=
        anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) hne0_w ha0_w
      rw [push3m2_rew k,
        okEl_drain_3k k 0 (2 ^ (k + 3) - 1) (2 * (k + 3) + 1)
          ((.Z00, 0) :: (.W01, 0) :: sub) 1
          hm_zw ha_zw (fun hc => nomatch hc) (all2L_3k_z00_w01 sub hm ha)
          (fun _ _ hc => nomatch hc) hdr_lo hdr_m4 hdr_b hb7 hb_odd,
        Nat.zero_add, hc7]
      have hbad7 := guard_el_false (c := 7) (b := 2 * (k + 3) + 1) (by decide) (by
        decide) hb7 hb_odd
      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad7)]
      dsimp [all2L, peelZeroL]
      rw [ite_eq_left (show (decide (1 ≤ 1) && decide (2 * k + 3 ≤ 2 * (k + 3) + 1)) = true by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨le_rfl, hkb⟩)]
      exact okBr_seven_d011 k (k + 3) hm ha hM3 (by omega)
    · have hM_eq : M = k + 2 := by omega
      have hke0 : kAfterAll2 0 sub = 0 := by omega
      have hnil : sub = [] := by
        by_cases hs : sub = []
        · exact hs
        · rcases all2L_decomp hm ha hall hs with ⟨m1, sub1, hm1, ha1, hall1, _, hsub_eq⟩
          rcases all2L_push3m1 m1 hm1 ha1 hall1 with ⟨_, hke_eq, _⟩
          rw [hsub_eq, hke_eq] at hke0; omega
      subst hnil hM_eq
      obtain ⟨kp, rfl⟩ : ∃ kp, k = kp + 1 := ⟨k - 1, by omega⟩
      have hrew_kp : pushZerosL (3 * (kp + 1) + 2) [(.W01, 0)] =
          pushZerosL (3 * kp) [(.Z00, 0), (.Z00, 0), (.W001, 0)] := by
        have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
        have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (t := .W01) (by decide) 0 trivial
        rw [show 3 * (kp + 1) + 2 = 3 * kp + 5 by omega,
          pushZerosL_add (3 * kp) 5 hm0 ha0 (fun hc => nomatch hc)]
        rfl
      rw [hrew_kp, show kp + 1 + 2 = kp + 3 by omega]
      rcases br3_subB_arith kp with ⟨hdr_lo, hdr_m4, hdr_b, hb7, hb_odd, hc7, hkb⟩
      have hm_z2 : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
        mergedRunFrames_cons_fixed rfl
          (mergedRunFrames_cons_fixed rfl (mrgL_pushW001 0 mrgL_nil))
      have ha_z2 : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
        anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (fun hc => by cases hc)
          (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (fun hc => by cases hc)
            (ancL_nz (t := .W001) (by decide) 0 trivial))
      rw [okEl_drain_3k kp 0 (2 ^ (kp + 3) - 1) (2 * (kp + 3) + 1)
        [(.Z00, 0), (.Z00, 0), (.W001, 0)] 1
        hm_z2 ha_z2 (fun hc => nomatch hc) all2L_3k_z00_z00_w001
        (fun _ _ hc => nomatch hc) hdr_lo hdr_m4 hdr_b hb7 hb_odd,
        Nat.zero_add, hc7]
      have hbad7 := guard_el_false (c := 7) (b := 2 * (kp + 3) + 1) (by decide) (by
        decide) hb7 hb_odd
      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad7)]
      dsimp [all2L, peelZeroL, bumpZeroL, peelW001]
      rw [ite_eq_left (show (decide (1 ≤ 1) && decide (2 * kp + 3 ≤ 2 * (kp + 3) + 1)) = true by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨le_rfl, hkb⟩)]
      exact okBr_seven_z00_w01 kp

private theorem all2L_hit_ok {d0 : ℕ} {rest : List (TokL × ℕ)} (k c M : ℕ)
    (hm : MergedRunFrames specL ((.Z00, d0) :: rest))
    (ha : AnchoredFrames specL ((.Z00, d0) :: rest))
    (hall : all2L ((.Z00, d0) :: rest) = true)
    (hM3 : 3 ≤ M)
    (hkeM : kAfterAll2 k ((.Z00, d0) :: rest) + 1 ≤ M)
    (hc37 : c = 3 ∨ c = 7) :
    let Ls1 := (peelZeroL rest).2
    okBr c (2 * M + 1) (pushZerosL (3 * k + 2) ((.W01, 0) :: Ls1)) 1 = true := by
  rcases all2L_z00_peel_props k hm ha hall with
    ⟨_, _, hm_Ls1, ha_Ls1, hall_Ls1, _, _, hke_af, _⟩
  rcases all2L_push3m1 k hm_Ls1 ha_Ls1 hall_Ls1 with ⟨_, hke_split, _⟩
  have hke2 : k + kAfterAll2 0 (peelZeroL rest).2 + 2 ≤ M := by omega
  rcases hc37 with rfl | rfl
  · exact okBr_three_all2L k M hm_Ls1 ha_Ls1 hall_Ls1 hM3 hke2
  · exact okBr_mono 7 (2 * M + 1) _ 0 1 (by decide)
      (okBr_seven_all2L k M hm_Ls1 ha_Ls1 hall_Ls1 hM3 hke2)

private theorem descent_z00_arith {cf c k ke1 D_af D_in M : ℕ}
    (hcf : c / 8 < cf + 1) (hM3 : 3 ≤ M)
    (hke_af : k + 1 + ke1 + 1 ≤ M) (hcm4 : c % 4 = 3) (_hc3 : 3 ≤ c)
    (hc_le : c ≤ D_in) (hdr_af : D_af + 8 = D_in) :
    ¬ (D_in < c) ∧ 2 * k + 3 ≤ 2 * M + 1 ∧ 7 ≤ 2 * M + 1 ∧ (2 * M + 1) % 2 = 1 ∧
    ((c = 3 ∨ c = 7) ∨
      (11 ≤ c ∧ (c - 8) / 8 < cf ∧ (c - 8) % 4 = 3 ∧ 3 ≤ c - 8 ∧ c - 8 ≤ D_af)) := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  by_cases hc37 : c = 3 ∨ c = 7
  · exact Or.inl hc37
  · exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem all2L_descent_L (cf c : ℕ)
    (ihF : ∀ (c' : ℕ) (L' : List (TokL × ℕ)) (k' M' : ℕ),
      c' / 8 < cf →
      MergedRunFrames specL L' → AnchoredFrames specL L' → all2L L' = true →
      3 ≤ M' → kAfterAll2 k' L' + 1 ≤ M' → c' % 4 = 3 → 3 ≤ c' → c' ≤ dropAll2 k' L' →
      okEl k' c' (2 * M' + 1) L' 2 = true)
    (hcf : c / 8 < cf + 1) :
    ∀ (L : List (TokL × ℕ)) (k M : ℕ),
      MergedRunFrames specL L → AnchoredFrames specL L → all2L L = true →
      3 ≤ M → kAfterAll2 k L + 1 ≤ M → c % 4 = 3 → 3 ≤ c → c ≤ dropAll2 k L →
      okEl k c (2 * M + 1) L 2 = true
  | [], _, _, _, _, _, _, _, _, hc3, hc_le => by
      simp [dropAll2] at hc_le; omega
  | (.W001, d0) :: rest, k, M, hm, ha, hall, hM3, hkeM, hcm4, hc3, hc_le => by
      dsimp [all2L] at hall
      dsimp [kAfterAll2] at hkeM
      dsimp [dropAll2] at hc_le
      have hbad := guard_el_false (c := c) (b := 2 * M + 1) hc3 hcm4 (by omega) (by omega)
      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
      exact all2L_descent_L cf c ihF hcf rest (k + d0 + 1) M
        (mergedRunFrames_tail hm) (anchoredFrames_tail ha) hall hM3 hkeM hcm4 hc3 hc_le
  | (.Z00, d0) :: rest, k, M, hm, ha, hall, hM3, hkeM, hcm4, hc3, hc_le => by
      rcases all2L_z00_peel_props k hm ha hall with
        ⟨hne_rest, hp0_rest, hm_Ls1, ha_Ls1, hall_Ls1, _, hall_af, hke_af, hdr_af⟩
      rcases all2L_push3m1 k hm_Ls1 ha_Ls1 hall_Ls1 with ⟨_, hke_split, _⟩
      have hke_af_bound : k + 1 + kAfterAll2 0 (peelZeroL rest).2 + 1 ≤ M := by
        rw [← hke_split, hke_af]; exact hkeM
      rcases descent_z00_arith hcf hM3 hke_af_bound hcm4 hc3 hc_le hdr_af with
        ⟨hdr_not_lt, hkb, hb7, hb_odd, hc37 | ⟨hc11, hcf_nx, hcm4_nx, hc3_nx, hle_nx⟩⟩
      · cases hrest : rest with
        | nil => exact absurd hrest hne_rest
        | cons g gs =>
            have hhit := all2L_hit_ok k c M hm ha hall hM3 hkeM hc37
            dsimp only at hhit
            have hbad := guard_el_false hc3 hcm4 hb7 hb_odd
            have h37_b : (c = 3 || c = 7) = true := by rcases hc37 with rfl | rfl <;> rfl
            have hbnc : (decide (1 ≤ 2) && decide (2 * k + 3 ≤ 2 * M + 1)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by decide, hkb⟩
            have hno_s : (all2L ((.Z00, d0) :: g :: gs) &&
                decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c)) = false := by
              rw [← hrest, decide_eq_false hdr_not_lt, Bool.and_false]
            rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]; dsimp only
            rw [hno_s, ite_eq_right Bool.false_ne_true, h37_b, ite_eq_left rfl, hbnc,
              ite_eq_left rfl,
              ← hrest, hp0_rest, ite_eq_left rfl]
            exact hhit
      · have hno_s : (all2L ((.Z00, d0) :: rest) &&
            decide (dropAll2 k ((.Z00, d0) :: rest) < c)) = false := by
          rw [decide_eq_false hdr_not_lt, Bool.and_false]
        rw [okEl_z00_drain0_eq k c (2 * M + 1) d0 2 hne_rest hno_s
          hc11 hcm4 hb7 hb_odd hkb hp0_rest]
        have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL rest).2) :=
          mergedRunFrames_cons_fixed rfl hm_Ls1
        have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL rest).2) :=
          ancL_nz (t := .W01) (by decide) 0 ha_Ls1
        have hne0 : ((.W01, 0) :: (peelZeroL rest).2) ≠ [] := fun hc => nomatch hc
        exact ihF (c - 8) (pushZerosL (3 * k + 1) ((.W01, 0) :: (peelZeroL rest).2)) 0 M
          hcf_nx (mrgL_pushZerosL _ hm0) (ancL_pushZerosL _ hne0 ha0) hall_af hM3
          (by rw [hke_af]; exact hkeM) hcm4_nx hc3_nx hle_nx
  | (.W01, _) :: _, _, _, _, _, hall, _, _, _, _, _ => nomatch hall
  | (.D011, _) :: _, _, _, _, _, hall, _, _, _, _, _ => nomatch hall
  | (.D0011, _) :: _, _, _, _, _, hall, _, _, _, _, _ => nomatch hall

private theorem all2L_descent_fuel :
    ∀ (cf c : ℕ) (L : List (TokL × ℕ)) (k M : ℕ),
      c / 8 < cf →
      MergedRunFrames specL L → AnchoredFrames specL L → all2L L = true →
      3 ≤ M → kAfterAll2 k L + 1 ≤ M → c % 4 = 3 → 3 ≤ c → c ≤ dropAll2 k L →
      okEl k c (2 * M + 1) L 2 = true
  | 0, _, _, _, _, hcf, _, _, _, _, _, _, _, _ => absurd hcf (by omega)
  | cf + 1, c, L, k, M, hcf, hm, ha, hall, hM3, hkeM, hcm4, hc3, hc_le =>
      all2L_descent_L cf c (all2L_descent_fuel cf)
        hcf L k M hm ha hall hM3 hkeM hcm4 hc3 hc_le

private theorem all2L_descent_ok (c : ℕ) (L : List (TokL × ℕ)) {k M : ℕ}
    (hm : MergedRunFrames specL L)
    (ha : AnchoredFrames specL L)
    (hall : all2L L = true)
    (hM3 : 3 ≤ M)
    (hkeM : kAfterAll2 k L + 1 ≤ M)
    (hcm4 : c % 4 = 3)
    (hc3 : 3 ≤ c)
    (hc_le : c ≤ dropAll2 k L) :
    okEl k c (2 * M + 1) L 2 = true :=
  all2L_descent_fuel (c / 8 + 1) c L k M (Nat.lt_succ_self _) hm ha hall hM3 hkeM hcm4 hc3 hc_le

private theorem c15_imp_M4 {c M : ℕ} (hc_lt : c < 2 ^ M) (hc15 : 15 ≤ c) : 4 ≤ M := by
  by_contra hlt4
  have hle3 : M ≤ 3 := by omega
  have hp8 : 2 ^ M ≤ 8 :=
    calc 2 ^ M ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle3
      _ = 8 := rfl
  omega

private theorem empty_bounce_arith {k c b : ℕ}
    (hb_odd : b % 2 = 1) (hb7 : 7 ≤ b) (hc_m4 : c % 4 = 3) (_hc3 : 3 ≤ c)
    (hk_b : 2 * k + 3 ≤ b) (hc_hi : c + 8 * (2 ^ k) ≤ 4 * (2 ^ ((b - 1) / 2))) :
    let M := (b - 1) / 2
    b = 2 * M + 1 ∧ 3 ≤ M ∧ k + 2 ≤ M ∧
    ((c = 3 ∨ c = 7) ∨
      (11 ≤ c ∧ 3 ≤ c - 8 ∧ (c - 8) % 4 = 3 ∧ 2 * (k + 1) + 3 ≤ 2 * M + 1 ∧
        (c - 8) + 8 * (2 ^ (k + 1)) ≤ 8 * (2 ^ k - 1) + 4 * (2 ^ M))) := by
  dsimp only
  set M := (b - 1) / 2
  have hk2_M : k + 2 ≤ M := by
    by_cases hkM1 : M ≤ k + 1
    · have hMeq : M = k + 1 := by omega
      rw [hMeq, Nat.pow_succ] at hc_hi; omega
    · omega
  refine ⟨by omega, by omega, hk2_M, ?_⟩
  by_cases hc37 : c = 3 ∨ c = 7
  · exact Or.inl hc37
  · right
    have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
    rw [Nat.pow_succ]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem empty_L_bounce {k c b : ℕ}
    (hb_odd : b % 2 = 1) (hb7 : 7 ≤ b)
    (hc_m4 : c % 4 = 3) (hc3 : 3 ≤ c)
    (hc_lt : c < 2 ^ ((b - 1) / 2))
    (hok : okEl k c b [] 2 = true) :
    okBr c b (pushZerosL (3 * k + 2) [(.W01, 0)]) 2 = true := by
  have hc15 : 15 ≤ c → 4 ≤ (b - 1) / 2 := c15_imp_M4 hc_lt
  have hbad := guard_el_false hc3 hc_m4 hb7 hb_odd
  rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
  dsimp only at hok
  by_cases hcore : okAll2Core k c b [] = true
  · rw [okAll2Core_iff] at hcore
    simp only [kAfterAll2, dropAll2, Nat.zero_add] at hcore
    rcases empty_bounce_arith hb_odd hb7 hc_m4 hc3 hcore.1.1 hcore.2 with
      ⟨hb_eq, hM3, hk2_M, (rfl | rfl) | ⟨hc11, hc8_3, hc8_m4, hk1_b, hc8_hi⟩⟩
    · rw [hb_eq]
      exact okBr_mono 3 _ _ 1 2 (by decide)
        (okBr_three_all2L k ((b - 1) / 2) mrgL_nil trivial rfl hM3 (by
          simpa [kAfterAll2] using hk2_M))
    · rw [hb_eq]
      exact okBr_mono 7 _ _ 0 2 (by decide)
        (okBr_seven_all2L k ((b - 1) / 2) mrgL_nil trivial rfl hM3 (by
          simpa [kAfterAll2] using hk2_M))
    · rw [hb_eq]
      have hm0_w : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
      have ha0_w : AnchoredFrames specL [(.W01, 0)] := ancL_nz (t := .W01) (by decide) 0 trivial
      have hne0_w : ([(.W01, 0)] : List (TokL × ℕ)) ≠ [] := fun hc => nomatch hc
      set Lp := pushZerosL (3 * k + 1) [(.W01, 0)]
      have hp_br : peelZeroL (pushZerosL (3 * k + 2) [(.W01, 0)]) = (0, Lp) := by
        rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
        exact peelZeroL_pushZerosL_succ (3 * k + 1) hm0_w ha0_w hne0_w
      rw [okBr_ge11_eq_okEl c ((b - 1) / 2) 2 hM3 hc11 hc_m4 hc15
        (pushZerosL_ne_nil _ hne0_w) (congrArg Prod.fst hp_br),
        congrArg Prod.snd hp_br]
      rcases all2L_push3m1 k (sub := []) mrgL_nil trivial rfl with ⟨hall_Lp, hke_Lp, hdr_Lp⟩
      have hke_Lp_eq : kAfterAll2 0 Lp = k + 1 := by simpa [kAfterAll2] using hke_Lp
      have hdr_Lp_eq : dropAll2 0 Lp = 8 * (2 ^ k - 1) := by simpa [dropAll2] using hdr_Lp
      have hm_Lp := mrgL_pushZerosL (3 * k + 1) hm0_w
      have ha_Lp := ancL_pushZerosL (3 * k + 1) hne0_w ha0_w
      by_cases hdr_lt : dropAll2 0 Lp < c - 8
      · apply okEl_all2L_shortcut 0 (c - 8) (2 * ((b - 1) / 2) + 1) Lp 2
          hc8_3 hc8_m4 (by omega) (by omega) hall_Lp
        rw [okAll2Core_iff, show (2 * ((b - 1) / 2) + 1 - 1) / 2 = (b - 1) / 2 by omega,
          hke_Lp_eq, hdr_Lp_eq]
        rw [hdr_Lp_eq] at hdr_lt
        exact ⟨⟨hk1_b, hdr_lt⟩, hc8_hi⟩
      · exact all2L_descent_ok (c - 8) Lp hm_Lp ha_Lp hall_Lp hM3
          (by rw [hke_Lp_eq]; exact hk2_M) hc8_m4 hc8_3 (Nat.not_lt.mp hdr_lt)
  · rw [ite_eq_right hcore] at hok
    by_cases hbnc : (decide (1 ≤ 2) && (decide (c = 3) || decide (c = 7)) && decide (2 * k + 3 ≤ b))
      = true
    · rw [ite_eq_left hbnc] at hok
      exact okBr_mono c b _ 1 2 (by decide) hok
    · rw [ite_eq_right hbnc] at hok; nomatch hok

private theorem z00_short_arith {c b ke_in D_af D_in : ℕ}
    (hb_odd : b % 2 = 1) (hb7 : 7 ≤ b) (hc_m4 : c % 4 = 3) (_hc3 : 3 ≤ c)
    (hdr_lt : D_in < c) (hke_b : 2 * ke_in + 3 ≤ b)
    (hc_hi : c + 8 * (2 ^ ke_in) ≤ D_in + 4 * (2 ^ ((b - 1) / 2)))
    (hdr_af : D_af + 8 = D_in) :
    let M := (b - 1) / 2
    b = 2 * M + 1 ∧ 3 ≤ M ∧ ke_in + 1 ≤ M ∧
    ((c = 3 ∨ c = 7) ∨
      (11 ≤ c ∧ 3 ≤ c - 8 ∧ (c - 8) % 4 = 3 ∧ 2 * ke_in + 3 ≤ 2 * M + 1 ∧
        D_af < c - 8 ∧ (c - 8) + 8 * (2 ^ ke_in) ≤ D_af + 4 * (2 ^ M))) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_⟩
  by_cases hc37 : c = 3 ∨ c = 7
  · exact Or.inl hc37
  · exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem z00_step_ok {k c b d0 : ℕ} {rest : List (TokL × ℕ)}
    (hm : MergedRunFrames specL ((.Z00, d0) :: rest))
    (ha : AnchoredFrames specL ((.Z00, d0) :: rest))
    (hb_odd : b % 2 = 1) (hb7 : 7 ≤ b)
    (hc_m4 : c % 4 = 3) (hc3 : 3 ≤ c)
    (hc_lt : c < 2 ^ ((b - 1) / 2))
    (hok : okEl k c b ((.Z00, d0) :: rest) 2 = true) :
    rest ≠ [] ∧
    (((peelZeroL rest).1 = 0 ∧
        okBr c b (pushZerosL (3 * k + 2) ((.W01, 0) :: (peelZeroL rest).2)) 2 = true) ∨
     ((peelZeroL rest).1 = 1 ∧
        okBr c b (pushZerosL (3 * k + 2) ((.D011, 0) :: (peelZeroL rest).2)) 2 = true)) := by
  have hc15 : 15 ≤ c → 4 ≤ (b - 1) / 2 := c15_imp_M4 hc_lt
  have hbad := guard_el_false hc3 hc_m4 hb7 hb_odd
  cases rest with
  | nil =>
      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
      nomatch hok
  | cons g gs =>
      refine ⟨(fun hc => nomatch hc), ?_⟩
      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
      dsimp only at hok
      by_cases hshort : (all2L ((.Z00, d0) :: g :: gs) &&
          decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c)) = true
      · rw [ite_eq_left hshort] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hshort
        rcases hshort with ⟨hall, hdr_lt⟩
        rw [okAll2Core_iff] at hok
        rcases all2L_z00_peel_props k hm ha hall with
          ⟨_, hp0, hm_Ls1, ha_Ls1, _, _, hall_af, hke_af, hdr_af⟩
        rcases z00_short_arith hb_odd hb7 hc_m4 hc3 hdr_lt hok.1.1 hok.2 hdr_af with
          ⟨hb_eq, hM3, hkeM, hc37 | ⟨hc11, hc8_3, hc8_m4, hke_b', hdr_lt', hc_hi'⟩⟩
        · exact Or.inl ⟨hp0, hb_eq ▸ okBr_mono c _ _ 1 2 (by decide)
            (all2L_hit_ok k c ((b - 1) / 2) hm ha hall hM3 hkeM hc37)⟩
        · refine Or.inl ⟨hp0, ?_⟩
          rw [hb_eq]
          have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
            mergedRunFrames_cons_fixed rfl hm_Ls1
          have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
            ancL_nz (by decide) 0 ha_Ls1
          have hne0 : ((.W01, 0) :: (peelZeroL (g :: gs)).2) ≠ [] := fun hc => nomatch hc
          have hp_br : peelZeroL (pushZerosL (3 * k + 2) ((.W01, 0) :: (peelZeroL (g :: gs)).2)) =
              (0, pushZerosL (3 * k + 1) ((.W01, 0) :: (peelZeroL (g :: gs)).2)) := by
            rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
            exact peelZeroL_pushZerosL_succ (3 * k + 1) hm0 ha0 hne0
          rw [okBr_ge11_eq_okEl c ((b - 1) / 2) 2 hM3 hc11 hc_m4 hc15
            (pushZerosL_ne_nil _ hne0) (congrArg Prod.fst hp_br),
            congrArg Prod.snd hp_br]
          apply okEl_all2L_shortcut 0 (c - 8) (2 * ((b - 1) / 2) + 1) _ 2
            hc8_3 hc8_m4 (by omega) (by omega) hall_af
          rw [okAll2Core_iff, show (2 * ((b - 1) / 2) + 1 - 1) / 2 = (b - 1) / 2 by omega, hke_af]
          exact ⟨⟨hke_b', hdr_lt'⟩, hc_hi'⟩
      · rw [ite_eq_right hshort] at hok
        by_cases hc37 : (c = 3 || c = 7) = true
        · rw [ite_eq_left hc37] at hok
          by_cases hbnc : (decide (1 ≤ 2) && decide (2 * k + 3 ≤ b)) = true
          · rw [ite_eq_left hbnc] at hok
            by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
            · rw [ite_eq_left hp0] at hok
              exact Or.inl ⟨hp0, okBr_mono c b _ 1 2 (by decide) hok⟩
            · rw [ite_eq_right hp0] at hok
              by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
              · rw [ite_eq_left hp1] at hok
                exact Or.inr ⟨hp1, okBr_mono c b _ 1 2 (by decide) hok⟩
              · rw [ite_eq_right hp1] at hok; nomatch hok
          · rw [ite_eq_right hbnc] at hok; nomatch hok
        · rw [ite_eq_right hc37] at hok
          have hc11 : 11 ≤ c := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc37; omega
          have hb_eq : b = 2 * ((b - 1) / 2) + 1 := by omega
          have hM3 : 3 ≤ (b - 1) / 2 := by omega
          by_cases hcond11 : (decide (11 ≤ c) && decide (2 * k + 3 ≤ b)) = true
          · rw [ite_eq_left hcond11] at hok
            have hm_Ls1 := mrgL_peelZeroL (mergedRunFrames_tail hm)
            have ha_Ls1 := ancL_peelZeroL (anchoredFrames_tail ha)
            by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
            · rw [ite_eq_left hp0] at hok
              refine Or.inl ⟨hp0, ?_⟩
              have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                mergedRunFrames_cons_fixed rfl hm_Ls1
              have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                ancL_nz (by decide) 0 ha_Ls1
              have hne0 : ((.W01, 0) :: (peelZeroL (g :: gs)).2) ≠ [] := fun hc => nomatch hc
              have hp_br : peelZeroL (pushZerosL (3 * k + 2) ((.W01, 0) :: (peelZeroL (g :: gs)).2))
                =
                  (0, pushZerosL (3 * k + 1) ((.W01, 0) :: (peelZeroL (g :: gs)).2)) := by
                rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
                exact peelZeroL_pushZerosL_succ (3 * k + 1) hm0 ha0 hne0
              rw [hb_eq] at hok ⊢
              rw [okBr_ge11_eq_okEl c ((b - 1) / 2) 2 hM3 hc11 hc_m4 hc15
                (pushZerosL_ne_nil _ hne0) (congrArg Prod.fst hp_br),
                congrArg Prod.snd hp_br]
              exact hok
            · rw [ite_eq_right hp0] at hok
              by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
              · rw [ite_eq_left hp1] at hok
                refine Or.inr ⟨hp1, ?_⟩
                have hm0 : MergedRunFrames specL ((.D011, 0) :: (peelZeroL (g :: gs)).2) :=
                  mergedRunFrames_cons_fixed rfl hm_Ls1
                have ha0 : AnchoredFrames specL ((.D011, 0) :: (peelZeroL (g :: gs)).2) :=
                  ancL_nz (by decide) 0 ha_Ls1
                have hne0 : ((.D011, 0) :: (peelZeroL (g :: gs)).2) ≠ [] := fun hc => nomatch hc
                have hp_br : peelZeroL (pushZerosL (3 * k + 2) ((.D011, 0)
                  :: (peelZeroL (g :: gs)).2)) =
                    (0, pushZerosL (3 * k + 1) ((.D011, 0) :: (peelZeroL (g :: gs)).2)) := by
                  rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
                  exact peelZeroL_pushZerosL_succ (3 * k + 1) hm0 ha0 hne0
                rw [hb_eq] at hok ⊢
                rw [okBr_ge11_eq_okEl c ((b - 1) / 2) 2 hM3 hc11 hc_m4 hc15
                  (pushZerosL_ne_nil _ hne0) (congrArg Prod.fst hp_br),
                  congrArg Prod.snd hp_br]
                exact hok
              · rw [ite_eq_right hp1] at hok; nomatch hok
          · rw [ite_eq_right hcond11] at hok; nomatch hok


-- ============================================================================
-- 7. Main Macro-Step Soundness (`word_run_step_sound`) & Halting Branch
-- ============================================================================

private theorem evalCfg_eq_mkSys (s : Sys) : evalCfg s = evalCfg (mkSys s.mode s.L s.R) := by
  rcases s with ⟨m, rL, rR, L, R⟩
  cases m with
  | EL => rw [evalCfg_mk_el, evalCfg_mk_el]
  | BR => rw [evalCfg_mk_br, evalCfg_mk_br]
  | AL0 => rw [evalCfg_mk_al0, evalCfg_mk_al0]

private theorem evalCfg_mkSys_eq (m : WordMode) (rL rR : Fin 0 → ℕ)
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg (mkSys m L R) = evalCfg ⟨m, rL, rR, L, R⟩ :=
  (evalCfg_eq_mkSys ⟨m, rL, rR, L, R⟩).symm

private theorem stepMacro1_el_w01_sound
    (rL rR : Fin 0 → ℕ) (restL : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ))
    (hmL : MergedRunFrames specL ((.W01, 0) :: restL))
    (haL : AnchoredFrames specL ((.W01, 0) :: restL))
    (hmR_add : ∀ n_add : ℕ, MergedRunFrames specR ((.O1, n_add) :: xs))
    (hdR_m3 : dR % 3 = 0) (hv1 : validSl1 xs = true)
    (hb_odd : stackBitLen specR xs % 2 = 1) (hb7 : 7 ≤ stackBitLen specR xs)
    (hc_m4 : compSl xs % 4 = 3) (hc3 : 3 ≤ compSl xs)
    (hok : okEl (dR / 3) (compSl xs) (stackBitLen specR xs) ((.W01, 0) :: restL) 2 = true) :
    let s' := finishE (peelZeroL restL).1 (peelZeroL restL).2 ((.O1, dR + 3) :: xs)
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR
      ⟨.EL, rL, rR, (.W01, 0) :: restL, (.O1, dR) :: xs⟩ s' n ∧
      ((evalCfg ⟨.EL, rL, rR, (.W01, 0) :: restL, (.O1, dR) :: xs⟩) [tm]⊢^{n} evalCfg s') := by
  dsimp only
  have hbad := guard_el_false hc3 hc_m4 hb7 hb_odd
  have hkb : 2 * (dR / 3) + 3 ≤ stackBitLen specR xs := by
    by_contra hlt
    have hkbf : (!(decide (2 * (dR / 3) + 3 ≤ stackBitLen specR xs))) = true := by
      simp only [decide_eq_false hlt, Bool.not_false]
    cases restL with
    | nil =>
        rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
        dsimp only at hok; rw [ite_eq_left hkbf] at hok; nomatch hok
    | cons g gs =>
        rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
        dsimp only at hok; rw [ite_eq_left hkbf] at hok; nomatch hok
  rw [okEl_w01_unified (dR / 3) (compSl xs) (stackBitLen specR xs) 0 restL 2
    hc3 hc_m4 hb7 hb_odd hkb] at hok
  dsimp only at hok
  have hraw := stepEl_W01_raw 0 restL dR xs
  rw [evalCfg_mkSys_eq _ rL rR] at hraw
  have hm_Ls := mrgL_peelZeroL (mergedRunFrames_tail hmL)
  have ha_Ls := ancL_peelZeroL (anchoredFrames_tail haL)
  by_cases hp0 : (peelZeroL restL).1 = 0
  · rw [ite_eq_left hp0] at hok
    rw [hp0] at hraw ⊢
    dsimp [finishE] at hraw ⊢
    have hdiv : (dR + 3) / 3 = dR / 3 + 1 := by omega
    have hvs' : validStateBool .EL (peelZeroL restL).2 ((.O1, dR + 3) :: xs) = true := by
      simp only [validStateBool, Bool.and_eq_true, decide_eq_true_eq]
      rw [hdiv]; exact ⟨⟨by omega, hv1⟩, hok⟩
    refine ⟨⟨hm_Ls, hmR_add _, ha_Ls, hvs'⟩, 5, ?_, hraw⟩
    apply progR (by decide)
    · dsimp; rw [bitLenR_O1, bitLenR_O1]; omega
    · intro _; simp [topFrameBitLen, frameBitLen, specL]
  · rw [ite_eq_right hp0] at hok
    by_cases hp1 : (peelZeroL restL).1 = 1
    · rw [ite_eq_left hp1] at hok
      rw [hp1] at hraw ⊢
      dsimp [finishE] at hraw ⊢
      have hdR3 : 3 * (dR / 3) + 3 = dR + 2 + 1 := by omega
      rw [hdR3] at hok
      have hvs' : validStateBool .AL0 (peelZeroL restL).2 ((.O1, dR + 3) :: xs) = true := by
        rw [show dR + 3 = (dR + 2) + 1 by omega]
        simp only [validStateBool, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, hv1⟩, hok⟩
      refine ⟨⟨hm_Ls, hmR_add _, ha_Ls, hvs'⟩, 6, ?_, hraw⟩
      apply progR (by decide)
      · dsimp; rw [bitLenR_O1, bitLenR_O1]; omega
      · intro _; simp [topFrameBitLen, frameBitLen, specL]
    · rw [ite_eq_right hp1] at hok; nomatch hok

private theorem stepMacro1_el_z00_sound
    (rL rR : Fin 0 → ℕ) (restL : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (s' : Sys)
    (hmL : MergedRunFrames specL ((.Z00, 0) :: restL))
    (haL : AnchoredFrames specL ((.Z00, 0) :: restL))
    (hm_xs : MergedRunFrames specR xs)
    (hdR_m3 : dR % 3 = 0) (hv1 : validSl1 xs = true)
    (hb_odd : stackBitLen specR xs % 2 = 1) (hb7 : 7 ≤ stackBitLen specR xs)
    (hc_m4 : compSl xs % 4 = 3) (hc3 : 3 ≤ compSl xs)
    (hc_lt : compSl xs < 2 ^ ((stackBitLen specR xs - 1) / 2))
    (hok : okEl (dR / 3) (compSl xs) (stackBitLen specR xs) ((.Z00, 0) :: restL) 2 = true)
    (hsm : stepMacro1 ⟨.EL, rL, rR, (.Z00, 0) :: restL, (.O1, dR) :: xs⟩ = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR
      ⟨.EL, rL, rR, (.Z00, 0) :: restL, (.O1, dR) :: xs⟩ s' n ∧
      ((evalCfg ⟨.EL, rL, rR, (.Z00, 0) :: restL, (.O1, dR) :: xs⟩) [tm]⊢^{n} evalCfg s') := by
  have hdR_eq : 3 * (dR / 3) + 2 = dR + 2 := by omega
  have hm_rest := mergedRunFrames_tail hmL
  have ha_rest := anchoredFrames_tail haL
  have hm_Ls := mrgL_peelZeroL hm_rest
  have ha_Ls := ancL_peelZeroL ha_rest
  rcases z00_step_ok hmL haL hb_odd hb7 hc_m4 hc3 hc_lt hok with
    ⟨hne_rest, ⟨hp0, hok_br⟩ | ⟨hp1, hok_br⟩⟩
  · rw [hdR_eq] at hok_br
    dsimp [stepMacro1] at hsm
    rw [ite_eq_left hp0] at hsm
    injection hsm with hs'; subst hs'
    have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL restL).2) :=
      mergedRunFrames_cons_fixed rfl hm_Ls
    have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL restL).2) :=
      ancL_nz (by decide) 0 ha_Ls
    have hne0 : ((.W01, 0) :: (peelZeroL restL).2) ≠ [] := fun hc => nomatch hc
    have hvs' : validStateBool .BR
        (pushZerosL (dR + 2) ((.W01, 0) :: (peelZeroL restL).2)) xs = true := by
      simp only [validStateBool, Bool.and_eq_true]
      exact ⟨hv1, hok_br⟩
    have hraw := stepEl_Z00_ex0_raw 0 restL dR xs hp0
    rw [evalCfg_mkSys_eq _ rL rR] at hraw
    have hbl_L_le : stackBitLen specL ((.Z00, 0) :: restL) ≤
        stackBitLen specL (pushZerosL (dR + 2) ((.W01, 0) :: (peelZeroL restL).2)) := by
      have hp_bl := bitLenL_peelZeroL_eq0 hm_rest ha_rest hne_rest hp0
      rw [bitLenL_Z00, bitLenL_pushZerosL_eq (dR + 2) hm0 ha0 hne0, bitLenL_W01]
      omega
    refine ⟨⟨mrgL_pushZerosL _ hm0, hm_xs, ancL_pushZerosL _ hne0 ha0, hvs'⟩,
      dR + 6, ?_, hraw⟩
    apply progL (by omega) hbl_L_le
    intro _
    simp [topFrameBitLen, frameBitLen, specR]
  · rw [hdR_eq] at hok_br
    have hp0_ne : (peelZeroL restL).1 ≠ 0 := by rw [hp1]; decide
    dsimp [stepMacro1] at hsm
    rw [ite_eq_right hp0_ne, ite_eq_left hp1] at hsm
    injection hsm with hs'; subst hs'
    have hm0 : MergedRunFrames specL ((.D011, 0) :: (peelZeroL restL).2) :=
      mergedRunFrames_cons_fixed rfl hm_Ls
    have ha0 : AnchoredFrames specL ((.D011, 0) :: (peelZeroL restL).2) :=
      ancL_nz (by decide) 0 ha_Ls
    have hne0 : ((.D011, 0) :: (peelZeroL restL).2) ≠ [] := fun hc => nomatch hc
    have hvs' : validStateBool .BR
        (pushZerosL (dR + 2) ((.D011, 0) :: (peelZeroL restL).2)) xs = true := by
      simp only [validStateBool, Bool.and_eq_true]
      exact ⟨hv1, hok_br⟩
    have hraw := stepEl_Z00_ex1_raw 0 restL dR xs hp1
    rw [evalCfg_mkSys_eq _ rL rR] at hraw
    have hbl_L_le : stackBitLen specL ((.Z00, 0) :: restL) ≤
        stackBitLen specL (pushZerosL (dR + 2) ((.D011, 0) :: (peelZeroL restL).2)) := by
      have hrest_w01 : restL = (.W01, 0) :: (peelZeroL restL).2 := by
        cases restL with
        | nil => nomatch hp1
        | cons gr gsr =>
            rcases gr with ⟨tgr, dgr⟩
            cases tgr with
            | Z00 | W001 | D0011 | D011 => nomatch hp1
            | W01 =>
                have hdgr0 : dgr = 0 := by
                  cases gsr with
                  | nil => exact hm_rest rfl
                  | cons _ _ => exact hm_rest.1 rfl
                subst hdgr0; rfl
      conv_lhs => rw [hrest_w01]
      rw [bitLenL_Z00, bitLenL_W01,
        bitLenL_pushZerosL_eq (dR + 2) hm0 ha0 hne0, bitLenL_D011]
      omega
    refine ⟨⟨mrgL_pushZerosL _ hm0, hm_xs, ancL_pushZerosL _ hne0 ha0, hvs'⟩,
      dR + 6, ?_, hraw⟩
    apply progL (by omega) hbl_L_le
    intro _
    simp [topFrameBitLen, frameBitLen, specR]

private theorem stepMacro1_sound :
    ∀ s s', ValidState s → stepMacro1 s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [tm]⊢^{n} evalCfg s') := by
  intro s s' hv hsm
  rcases s with ⟨m, rL, rR, L, R⟩
  rcases hv with ⟨hmL, hmR, haL, hvB⟩
  cases m with
  | BR =>
      simp only [validStateBool, Bool.and_eq_true] at hvB
      rcases hvB with ⟨hvR, hok⟩
      rcases stepBr_alg hmR hvR hok with ⟨xs_o, md_o, hsm1, hmR', hvs', hpopR⟩
      have hsm_eq : stepMacro1 ⟨.BR, rL, rR, L, R⟩ = stepMacro1 (mkSys .BR L R) := rfl
      rw [hsm_eq, hsm1] at hsm
      injection hsm with hs'; subst hs'
      cases hR : R with
      | nil => rw [hR] at hvR; nomatch hvR
      | cons f0 restR =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 => rw [hR] at hvR; nomatch hvR
          | O01 =>
              rw [hR] at hsm1 hpopR
              dsimp [stepMacro1] at hsm1
              rcases stepBr_raw L d0 restR hsm1 with ⟨n, hn5, hraw⟩
              rw [evalCfg_mkSys_eq _ rL rR] at hraw
              refine ⟨⟨hmL, hmR', haL, hvs'⟩, n, ?_, hraw⟩
              apply progL (by omega) (by dsimp; omega)
              intro hp
              have hle2 := hpopR hp
              omega
  | AL0 =>
      cases R with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, dR⟩
          cases t0 with
          | O01 =>
              cases dR <;> nomatch hvB
          | O1 =>
              have hvx : ((dR = 0 ∧ validSl0 xs = true) ∨
                  (dR ≠ 0 ∧ dR % 3 = 0 ∧ validSl1 xs = true)) ∧
                  okAl0 dR (compSl xs) (stackBitLen specR xs) L 2 = true := by
                cases dR with
                | zero =>
                    simp only [validStateBool, Bool.and_eq_true] at hvB
                    exact ⟨Or.inl ⟨rfl, hvB.1⟩, hvB.2⟩
                | succ dR' =>
                    simp only [validStateBool, Bool.and_eq_true, decide_eq_true_eq] at hvB
                    exact ⟨Or.inr ⟨Nat.succ_ne_zero _, hvB.1.1, hvB.1.2⟩, hvB.2⟩
              rcases stepAl0_alg hmR hvx.1 hvx.2 with ⟨xs_o, md_o, hsc, hmR', hgrowR, hvs'⟩
              dsimp [stepMacro1] at hsm
              rw [hsc] at hsm
              injection hsm with hs'; subst hs'
              rcases stepAl0_raw L dR xs hsc with ⟨n, hn6, hraw⟩
              rw [evalCfg_mkSys_eq _ rL rR] at hraw
              refine ⟨⟨mrgL_peelZeroL hmL, hmR', ancL_peelZeroL haL, hvs'⟩, n, ?_, hraw⟩
              apply progR (by omega) hgrowR
              intro hp
              have hle3 := popL_peelZeroL_le hmL hp
              omega
  | EL =>
      cases R with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, dR⟩
          cases t0 with
          | O01 => nomatch hvB
          | O1 =>
              simp only [validStateBool, Bool.and_eq_true, decide_eq_true_eq] at hvB
              rcases hvB with ⟨⟨hdR_m3, hv1⟩, hok⟩
              have hm_xs := mergedRunFrames_tail hmR
              rcases validSl1_props hm_xs hv1 with ⟨hb_odd, hb7, hc_m4, hc3, hc_lt⟩
              have hmR_add : ∀ n_add : ℕ, MergedRunFrames specR ((.O1, n_add) :: xs) := by
                intro n_add
                cases xs with
                | nil => nomatch hv1
                | cons g1 gr1 =>
                    rcases g1 with ⟨tg1, dg1⟩
                    cases tg1 with
                    | O1 => nomatch hv1
                    | O01 => exact mrgR_pushO1 n_add hm_xs
              cases L with
              | nil =>
                  dsimp [stepMacro1] at hsm
                  injection hsm with hs'; subst hs'
                  have hdR_eq : 3 * (dR / 3) + 2 = dR + 2 := by omega
                  have hbr_ok := empty_L_bounce hb_odd hb7 hc_m4 hc3 hc_lt hok
                  rw [hdR_eq] at hbr_ok
                  have hm0_w : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
                  have ha0_w : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
                  have hvs' : validStateBool .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs = true := by
                    simp only [validStateBool, Bool.and_eq_true]
                    exact ⟨hv1, hbr_ok⟩
                  have hraw := stepEl_nil_raw dR xs
                  rw [evalCfg_mkSys_eq _ rL rR] at hraw
                  refine ⟨⟨mrgL_pushZerosL _ hm0_w, hm_xs,
                    ancL_pushZerosL _ (fun hc => nomatch hc) ha0_w, hvs'⟩, dR + 6, ?_, hraw⟩
                  apply progL (by omega) (by simp [stackBitLen])
                  intro _
                  simp [topFrameBitLen, frameBitLen, specR]
              | cons fL restL =>
                  rcases fL with ⟨tL, dL⟩
                  cases tL with
                  | W001 =>
                      dsimp [stepMacro1] at hsm
                      injection hsm with hs'; subst hs'
                      have hbad := guard_el_false hc3 hc_m4 hb7 hb_odd
                      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
                      dsimp only at hok
                      have hdiv : (dR + 3 * dL + 3) / 3 = dR / 3 + dL + 1 := by omega
                      have hvs' : validStateBool .EL restL ((.O1, dR + 3 * dL + 3) :: xs)
                        = true := by
                        simp only [validStateBool, Bool.and_eq_true, decide_eq_true_eq]
                        rw [hdiv]
                        exact ⟨⟨by omega, hv1⟩, hok⟩
                      have hraw := stepEl_W001_raw dL restL dR xs
                      rw [evalCfg_mkSys_eq _ rL rR] at hraw
                      refine ⟨⟨mergedRunFrames_tail hmL, hmR_add _, anchoredFrames_tail haL, hvs'⟩,
                        3 * (dL + 1), ?_, hraw⟩
                      apply progR (by omega)
                      · dsimp; rw [bitLenR_O1, bitLenR_O1]; omega
                      · intro _; simp [topFrameBitLen, frameBitLen, specL]
                  | D011 =>
                      dsimp [stepMacro1] at hsm; nomatch hsm
                  | D0011 =>
                      dsimp [stepMacro1] at hsm
                      injection hsm with hs'; subst hs'
                      have hdL0 : dL = 0 := by
                        cases restL with
                        | nil => exact hmL rfl
                        | cons _ _ => exact hmL.1 rfl
                      subst hdL0
                      have hbad := guard_el_false hc3 hc_m4 hb7 hb_odd
                      rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
                      dsimp only at hok
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                      have hdR3 : 3 * (dR / 3) + 3 = dR + 2 + 1 := by omega
                      rw [hdR3] at hok
                      have hvs' : validStateBool .AL0 restL ((.O1, dR + 3) :: xs) = true := by
                        rw [show dR + 3 = (dR + 2) + 1 by omega]
                        simp only [validStateBool, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨⟨by omega, hv1⟩, hok.2⟩
                      have hraw := stepEl_D0011_raw 0 restL dR xs
                      rw [evalCfg_mkSys_eq _ rL rR] at hraw
                      refine ⟨⟨mergedRunFrames_tail hmL, hmR_add _, anchoredFrames_tail haL, hvs'⟩,
                        4, ?_, hraw⟩
                      apply progR (by decide)
                      · dsimp; rw [bitLenR_O1, bitLenR_O1]; omega
                      · intro _; simp [topFrameBitLen, frameBitLen, specL]
                  | W01 =>
                      dsimp [stepMacro1] at hsm
                      injection hsm with hs'; subst hs'
                      have hdL0 : dL = 0 := by
                        cases restL with
                        | nil => exact hmL rfl
                        | cons _ _ => exact hmL.1 rfl
                      subst hdL0
                      exact stepMacro1_el_w01_sound rL rR restL dR xs
                        hmL haL hmR_add hdR_m3 hv1 hb_odd hb7 hc_m4 hc3 hok
                  | Z00 =>
                      have hdL0 : dL = 0 := by
                        cases restL with
                        | nil => exact hmL rfl
                        | cons _ _ => exact hmL.1 rfl
                      subst hdL0
                      exact stepMacro1_el_z00_sound rL rR restL dR xs s'
                        hmL haL hm_xs hdR_m3 hv1 hb_odd hb7 hc_m4 hc3 hc_lt hok hsm

private theorem iterWordMacro_step1_sound :
    ∀ (k : ℕ) {s s' : Sys},
      1 ≤ k → ValidState s → iterWordMacro stepMacro1 k s = some s' →
      ValidState s' ∧ ∃ n, k ≤ n ∧ ((evalCfg s) [tm]⊢^{n} evalCfg s')
  | 0, _, _, hk, _, _ => absurd hk (by omega)
  | 1, s, s', _, hv, hit => by
      dsimp [iterWordMacro] at hit
      cases hs1 : stepMacro1 s with
      | none => rw [hs1] at hit; nomatch hit
      | some s1 =>
          rw [hs1] at hit; injection hit with heq; subst heq
          rcases stepMacro1_sound s s1 hv hs1 with ⟨hv1, n1, hp1, hr1⟩
          exact ⟨hv1, n1, hp1.1, hr1⟩
  | k + 2, s, s', _, hv, hit => by
      dsimp [iterWordMacro] at hit
      cases hs1 : stepMacro1 s with
      | none => rw [hs1] at hit; nomatch hit
      | some s1 =>
          rw [hs1] at hit
          rcases stepMacro1_sound s s1 hv hs1 with ⟨hv1, n1, hp1, hr1⟩
          rcases iterWordMacro_step1_sound (k + 1) (by omega) hv1 hit with ⟨hv', n2, hn2, hr2⟩
          exact ⟨hv', n1 + n2, by have := hp1.1; omega, multiStep_trans hr1 hr2⟩

theorem stepMacro_tm_sound :
    ∀ s s', ValidState s → stepMacro s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [tm]⊢^{n} evalCfg s') := by
  intro s s' hv hsm
  unfold stepMacro at hsm
  by_cases hfast : (decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3)) = true
  · rw [ite_eq_left hfast] at hsm
    cases hs8 : iterWordMacro stepMacro1 8 s with
    | some s8 =>
        rw [hs8] at hsm; injection hsm with heq; subst heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        rcases hfast with ⟨⟨_, topL3⟩, topR3⟩
        rcases iterWordMacro_step1_sound 8 (by decide) hv hs8 with ⟨hv8, n, hn8, hraw⟩
        refine ⟨hv8, n, ?_, hraw⟩
        exact ⟨by omega, fun _ _ => by omega, fun _ _ => by omega,
          fun _ => by omega, fun _ => by omega⟩
    | none =>
        rw [hs8] at hsm
        exact stepMacro1_sound s s' hv hsm
  · rw [ite_eq_right hfast] at hsm
    exact stepMacro1_sound s s' hv hsm

private theorem stepMacro1_none_halts :
    ∀ s, ValidState s → stepMacro1 s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone := by
  intro s hv hsm
  rcases s with ⟨m, rL, rR, L, R⟩
  rcases hv with ⟨hmL, hmR, haL, hvB⟩
  cases m with
  | BR =>
      simp only [validStateBool, Bool.and_eq_true] at hvB
      rcases stepBr_alg hmR hvB.1 hvB.2 with ⟨xs_o, md_o, hsm1, _⟩
      change stepMacro1 (mkSys .BR L R) = none at hsm
      rw [hsm1] at hsm; nomatch hsm
  | AL0 =>
      cases R with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, dR⟩
          cases t0 with
          | O01 => cases dR <;> nomatch hvB
          | O1 =>
              have hvx : ((dR = 0 ∧ validSl0 xs = true) ∨
                  (dR ≠ 0 ∧ dR % 3 = 0 ∧ validSl1 xs = true)) ∧
                  okAl0 dR (compSl xs) (stackBitLen specR xs) L 2 = true := by
                cases dR with
                | zero =>
                    simp only [validStateBool, Bool.and_eq_true] at hvB
                    exact ⟨Or.inl ⟨rfl, hvB.1⟩, hvB.2⟩
                | succ dR' =>
                    simp only [validStateBool, Bool.and_eq_true, decide_eq_true_eq] at hvB
                    exact ⟨Or.inr ⟨by omega, hvB.1.1, hvB.1.2⟩, hvB.2⟩
              rcases stepAl0_alg hmR hvx.1 hvx.2 with ⟨xs_o, md_o, hsc, _⟩
              dsimp [stepMacro1] at hsm
              rw [hsc] at hsm; nomatch hsm
  | EL =>
      cases R with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, dR⟩
          cases t0 with
          | O01 => nomatch hvB
          | O1 =>
              simp only [validStateBool, Bool.and_eq_true, decide_eq_true_eq] at hvB
              rcases hvB with ⟨⟨_, hv1⟩, hok⟩
              rcases validSl1_props (mergedRunFrames_tail hmR) hv1 with ⟨hb_odd, hb7, hc_m4, hc3,
                hc_lt⟩
              cases L with
              | nil => dsimp [stepMacro1] at hsm; nomatch hsm
              | cons fL restL =>
                  rcases fL with ⟨tL, dL⟩
                  cases tL with
                  | W001 | W01 | D0011 => dsimp [stepMacro1] at hsm; nomatch hsm
                  | D011 =>
                      rw [evalCfg_eq_mkSys]
                      exact stepEl_D011_halts dL restL dR xs
                  | Z00 =>
                      rcases z00_step_ok hmL haL hb_odd hb7 hc_m4 hc3 hc_lt hok with
                        ⟨_, ⟨hp0, _⟩ | ⟨hp1, _⟩⟩
                      · dsimp [stepMacro1] at hsm; rw [ite_eq_left hp0] at hsm; nomatch hsm
                      · have hp0_ne : (peelZeroL restL).1 ≠ 0 := by omega
                        dsimp [stepMacro1] at hsm; rw [ite_eq_right hp0_ne, ite_eq_left hp1] at hsm;
                        nomatch hsm

theorem stepMacro_tm_none_halts :
    ∀ s, ValidState s → stepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone := by
  intro s hv hsm
  unfold stepMacro at hsm
  by_cases hfast : (decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3)) = true
  · rw [ite_eq_left hfast] at hsm
    cases hs8 : iterWordMacro stepMacro1 8 s with
    | some _ => rw [hs8] at hsm; nomatch hsm
    | none => rw [hs8] at hsm; exact stepMacro1_none_halts s hv hsm
  · rw [ite_eq_right hfast] at hsm
    exact stepMacro1_none_halts s hv hsm

-- ============================================================================
-- 8. Unbounded Depth, Orbit Checkpoints, and Goal Theorem
-- ============================================================================

def altFrames : ℕ → List (TokR × ℕ)
  | 0 => [(.O01, 2), (.O1, 0)]
  | D + 1 => (.O01, 1) :: (.O1, 1) :: altFrames D

private theorem altFrames_props :
    ∀ D : ℕ,
      (∃ d0 f1 r1, altFrames D = (.O01, d0) :: f1 :: r1) ∧
      MergedRunFrames specR (altFrames D) ∧
      validSl1 (altFrames D) = true ∧
      D ≤ (altFrames D).length
  | 0 => ⟨⟨2, (.O1, 0), [], rfl⟩,
      mrgR_pushO01 2 (mrgR_pushO1 0 mrgR_nil),
      by decide, by simp [altFrames]⟩
  | D + 1 => by
      rcases altFrames_props D with ⟨⟨d0, f1, r1, heq⟩, hm, hv1, hlen⟩
      have hv1_in : validSlTail (f1 :: r1) = true ∧ 7 ≤ stackBitLen specR (altFrames D) := by
        rw [heq] at hv1
        simp only [validSl1, Bool.and_eq_true, decide_eq_true_eq] at hv1
        rw [heq]
        exact ⟨hv1.1.2, hv1.2⟩
      refine ⟨⟨1, (.O1, 1), altFrames D, rfl⟩, ?_, ?_, by simp [altFrames]; omega⟩
      · dsimp [altFrames]
        have hm1 : MergedRunFrames specR ((.O1, 1) :: altFrames D) := by
          rw [heq] at hm ⊢
          exact mrgR_pushO1 1 hm
        exact mrgR_pushO01 1 hm1
      · dsimp [altFrames]
        rw [heq]
        simp only [validSl1, validSlTail, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by decide, ⟨by decide, hv1_in.1⟩⟩, ?_⟩
        rw [← heq]; simp [bitLenR_O01, bitLenR_O1]; omega

theorem valid_s_depth (D : ℕ) :
    ValidState (mkSys .EL [] ((.O1, 0) :: altFrames D)) ∧
    D ≤ (mkSys .EL [] ((.O1, 0) :: altFrames D)).L.length +
      (mkSys .EL [] ((.O1, 0) :: altFrames D)).R.length := by
  rcases altFrames_props D with ⟨⟨d0, f1, r1, heq⟩, hm, hv1, hlen⟩
  rcases validSl1_props hm hv1 with ⟨hb_odd, hb7, hc_m4, hc3, hc_lt⟩
  refine ⟨⟨mrgL_nil, ?_, trivial, ?_⟩, by dsimp; omega⟩
  · rw [heq] at hm ⊢
    exact mrgR_pushO1 0 hm
  · dsimp [validStateBool]
    rw [hv1]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by trivial, trivial⟩, ?_⟩
    apply okEl_all2L_shortcut 0 (compSl (altFrames D)) (stackBitLen specR (altFrames D)) [] 2
      hc3 hc_m4 hb7 hb_odd rfl
    rw [okAll2Core_iff]
    simp only [kAfterAll2, dropAll2, Nat.pow_zero]
    set M := (stackBitLen specR (altFrames D) - 1) / 2
    have hM3 : 3 ≤ M := by omega
    have hp8 : 8 ≤ 2 ^ M := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM3
    exact ⟨⟨by omega, by omega⟩, by omega⟩

private def forceNatSys (n : ℕ) (k : ℕ → Option Sys) : Option Sys :=
  Nat.rec none (fun v _ => k v) (Nat.succ n)

private def forceFramesL : List (TokL × ℕ) → (List (TokL × ℕ) → Option Sys) → Option Sys
  | [], k => k []
  | (t, d) :: xs, k =>
      TokL.casesOn t
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.W001, d') :: xs'))
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.Z00, d') :: xs'))
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.W01, d') :: xs'))
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.D011, d') :: xs'))
        (forceNatSys d fun d' => forceFramesL xs fun xs' => k ((.D0011, d') :: xs'))

private theorem forceFramesL_eq :
    ∀ (xs : List (TokL × ℕ)) (k : List (TokL × ℕ) → Option Sys), forceFramesL xs k = k xs
  | [], _ => rfl
  | (t, d) :: xs, k => by
      cases t <;> dsimp only [forceFramesL, forceNatSys] <;> simp only [forceFramesL_eq]

private def forceFramesR : List (TokR × ℕ) → (List (TokR × ℕ) → Option Sys) → Option Sys
  | [], k => k []
  | (t, d) :: xs, k =>
      TokR.casesOn t
        (forceNatSys d fun d' => forceFramesR xs fun xs' => k ((.O1, d') :: xs'))
        (forceNatSys d fun d' => forceFramesR xs fun xs' => k ((.O01, d') :: xs'))

private theorem forceFramesR_eq :
    ∀ (xs : List (TokR × ℕ)) (k : List (TokR × ℕ) → Option Sys), forceFramesR xs k = k xs
  | [], _ => rfl
  | (t, d) :: xs, k => by
      cases t <;> dsimp only [forceFramesR, forceNatSys] <;> simp only [forceFramesR_eq]

private def forceSys (s : Sys) : Option Sys :=
  WordMode.casesOn s.mode
    (forceFramesL s.L fun L' => forceFramesR s.R fun R' => some (mkSys .EL L' R'))
    (forceFramesL s.L fun L' => forceFramesR s.R fun R' => some (mkSys .BR L' R'))
    (forceFramesL s.L fun L' => forceFramesR s.R fun R' => some (mkSys .AL0 L' R'))

private theorem forceSys_eq (s : Sys) : forceSys s = some s := by
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR]
  cases m <;> dsimp only [forceSys] <;> rw [forceFramesL_eq, forceFramesR_eq]

private def iterFast : ℕ → Sys → Option Sys
  | 0, s => some s
  | n + 1, s =>
      match stepMacro s with
      | none => none
      | some s1 =>
          match forceSys s1 with
          | none => none
          | some s1' => iterFast n s1'

private theorem iterFast_eq : ∀ (n : ℕ) (s : Sys), iterFast n s = iterWordMacro stepMacro n s
  | 0, _ => rfl
  | n + 1, s => by
      dsimp only [iterFast, iterWordMacro]
      cases stepMacro s with
      | none => rfl
      | some s1 =>
          dsimp only
          rw [forceSys_eq s1]
          dsimp only
          exact iterFast_eq n s1

private def beqMode : WordMode → WordMode → Bool
  | .EL, .EL | .BR, .BR | .AL0, .AL0 => true
  | _, _ => false

private def beqTokL : TokL → TokL → Bool
  | .W001, .W001 | .Z00, .Z00 | .W01, .W01 | .D011, .D011 | .D0011, .D0011 => true
  | _, _ => false

private def beqTokR : TokR → TokR → Bool
  | .O1, .O1 | .O01, .O01 => true
  | _, _ => false

private def beqFramesL : List (TokL × ℕ) → List (TokL × ℕ) → Bool
  | [], [] => true
  | (t1, d1) :: xs1, (t2, d2) :: xs2 =>
      beqTokL t1 t2 && Nat.beq d1 d2 && beqFramesL xs1 xs2
  | _, _ => false

private theorem beqFramesL_eq :
    ∀ {xs1 xs2 : List (TokL × ℕ)}, beqFramesL xs1 xs2 = true → xs1 = xs2
  | [], [], _ => rfl
  | (t1, d1) :: xs1, (t2, d2) :: xs2, h => by
      simp only [beqFramesL, Bool.and_eq_true, Nat.beq_eq] at h
      have ht : t1 = t2 := by cases t1 <;> cases t2 <;> first | rfl | nomatch h.1.1
      rw [ht, h.1.2, beqFramesL_eq h.2]

private def beqFramesR : List (TokR × ℕ) → List (TokR × ℕ) → Bool
  | [], [] => true
  | (t1, d1) :: xs1, (t2, d2) :: xs2 =>
      beqTokR t1 t2 && Nat.beq d1 d2 && beqFramesR xs1 xs2
  | _, _ => false

private theorem beqFramesR_eq :
    ∀ {xs1 xs2 : List (TokR × ℕ)}, beqFramesR xs1 xs2 = true → xs1 = xs2
  | [], [], _ => rfl
  | (t1, d1) :: xs1, (t2, d2) :: xs2, h => by
      simp only [beqFramesR, Bool.and_eq_true, Nat.beq_eq] at h
      have ht : t1 = t2 := by cases t1 <;> cases t2 <;> first | rfl | nomatch h.1.1
      rw [ht, h.1.2, beqFramesR_eq h.2]

private def beqOptSys : Option Sys → Option Sys → Bool
  | some a, some b => beqMode a.mode b.mode && beqFramesL a.L b.L && beqFramesR a.R b.R
  | none, none => true
  | _, _ => false

private theorem beqOptSys_eq :
    ∀ {o1 o2 : Option Sys}, beqOptSys o1 o2 = true → o1 = o2
  | none, none, _ => rfl
  | some ⟨m1, rL1, rR1, L1, R1⟩, some ⟨m2, rL2, rR2, L2, R2⟩, h => by
      simp only [beqOptSys, Bool.and_eq_true] at h
      have hm : m1 = m2 := by cases m1 <;> cases m2 <;> first | rfl | nomatch h.1.1
      rw [hm, fin0_eq rL1, fin0_eq rL2, fin0_eq rR1, fin0_eq rR2,
        beqFramesL_eq h.1.2, beqFramesR_eq h.2]

private theorem reach_hop {a b c : Sys} {m n : ℕ}
    (h1 : iterWordMacro stepMacro m a = some b)
    (h2 : beqOptSys (iterFast n b) (some c) = true) :
    iterWordMacro stepMacro (m + n) a = some c := by
  rw [iterWordMacro_add, h1]
  dsimp only [Option.bind]
  rw [← iterFast_eq n b]
  exact beqOptSys_eq h2

def s0 : Sys := mkSys .EL [(.W01, 0)] [(.O1, 0), (.O01, 1), (.O1, 2)]
def s2 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.W001, 0)] [(.O01, 1), (.O1, 2)]
theorem reach_s2 : iterWordMacro stepMacro 2 s0 = some s2 :=
  iterFast_eq 2 s0 ▸ beqOptSys_eq (by decide +kernel)
def s5 : Sys := mkSys .AL0 [(.Z00, 0), (.W01, 0), (.Z00, 0), (.W01, 0)] [(.O1, 0), (.O01, 0),
    (.O1, 2)]
theorem reach_s5 : iterWordMacro stepMacro 5 s0 = some s5 :=
  reach_hop (m := 2) (n := 3) reach_s2 (by decide +kernel)
def s15 : Sys := mkSys .BR [(.Z00, 0), (.D011, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O01, 3),
    (.O1, 0)]
theorem reach_s15 : iterWordMacro stepMacro 15 s0 = some s15 :=
  reach_hop (m := 5) (n := 10) reach_s5 (by decide +kernel)
def s17 : Sys := mkSys .EL [(.D0011, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O1, 0), (.O01, 2),
    (.O1, 2)]
theorem reach_s17 : iterWordMacro stepMacro 17 s0 = some s17 :=
  reach_hop (m := 15) (n := 2) reach_s15 (by decide +kernel)
def s36 : Sys := mkSys .EL [(.W001, 1)] [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 3), (.O1, 4)]
theorem reach_s36 : iterWordMacro stepMacro 36 s0 = some s36 :=
  reach_hop (m := 17) (n := 19) reach_s17 (by decide +kernel)
def s64 : Sys := mkSys .EL [(.W001, 3)] [(.O1, 0), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 3),
    (.O01, 0), (.O1, 4)]
theorem reach_s64 : iterWordMacro stepMacro 64 s0 = some s64 :=
  reach_hop (m := 36) (n := 28) reach_s36 (by decide +kernel)
def s154 : Sys := mkSys .EL [(.W001, 5)] [(.O1, 0), (.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1),
    (.O01, 0), (.O1, 3), (.O01, 3), (.O1, 0)]
theorem reach_s154 : iterWordMacro stepMacro 154 s0 = some s154 :=
  reach_hop (m := 64) (n := 90) reach_s64 (by decide +kernel)
def s155 : Sys := mkSys .EL [] [(.O1, 18), (.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 3), (.O1, 0)]
def s547 : Sys := mkSys .EL [] [(.O1, 27), (.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0), (.O1, 0)]
theorem reach_s547 : iterWordMacro stepMacro 547 s0 = some s547 :=
  reach_hop (m := 154) (n := 393) reach_s154 (by decide +kernel)
def s548 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0)] [(.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2),
        (.O1, 1), (.O01, 0), (.O1, 0)]
def s995 : Sys := mkSys .EL [] [(.O1, 30), (.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 1), (.O01, 3), (.O1, 2)]
theorem reach_s995 : iterWordMacro stepMacro 995 s0 = some s995 :=
  reach_hop (m := 547) (n := 448) reach_s547 (by decide +kernel)
def s996 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
        (.O1, 1), (.O01, 3), (.O1, 2)]
def s1444 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 1)] [(.O01, 2), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2),
        (.O1, 4)]
private theorem reach_s1444 : iterWordMacro stepMacro 1444 s0 = some s1444 :=
  reach_hop (m := 995) (n := 449) reach_s995 (by decide +kernel)
def s1893 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)] [(.O01, 1), (.O1, 5), (.O01, 0), (.O1, 1),
        (.O01, 0), (.O1, 1), (.O01, 5), (.O1, 0)]
theorem reach_s1893 : iterWordMacro stepMacro 1893 s0 = some s1893 :=
  reach_hop (m := 1444) (n := 449) reach_s1444 (by decide +kernel)

def s_fam (d : ℕ) : Sys := mkSys .EL [(.W001, d)] [(.O1, 0), (.O01, d + 4), (.O1, 0)]

private theorem s_fam_arith (d : ℕ) :
    3 ≤ 2 ^ (d + 5) - 1 ∧ (2 ^ (d + 5) - 1) % 4 = 3 ∧
    7 ≤ 2 * d + 11 ∧ (2 * d + 11) % 2 = 1 ∧
    ((2 * (0 + d + 1) + 3 ≤ 2 * d + 11 ∧ 0 < 2 ^ (d + 5) - 1) ∧
      (2 ^ (d + 5) - 1) + 8 * (2 ^ (0 + d + 1)) ≤ 0 + 4 * (2 ^ ((2 * d + 11 - 1) / 2))) := by
  have hp_d : 1 ≤ 2 ^ d := Nat.one_le_pow _ 2 (by decide)
  have h2d5 : 2 ^ (d + 5) = 32 * (2 ^ d) := by
    rw [show d + 5 = 5 + d by omega, Nat.pow_add 2 5 d]
  have h2d1 : 2 ^ (0 + d + 1) = 2 * (2 ^ d) := by
    rw [show 0 + d + 1 = 1 + d by omega, Nat.pow_add 2 1 d]
  have hdiv : (2 * d + 11 - 1) / 2 = d + 5 := by omega
  rw [hdiv, h2d5, h2d1]
  omega

theorem valid_s_fam (d : ℕ) : ValidState (s_fam d) := by
  refine ⟨mrgL_pushW001 d mrgL_nil,
    mrgR_pushO1 0 (mrgR_pushO01 (d + 4) (mrgR_pushO1 0 mrgR_nil)),
    ancL_nz (t := .W001) (by decide) d trivial, ?_⟩
  have hbl : stackBitLen specR [(.O01, d + 4), (.O1, 0)] = 2 * d + 11 := by
    simp only [stackBitLen, frameBitLen, specR, List.length]; omega
  have hcs : compSl [(.O01, d + 4), (.O1, 0)] = 2 ^ (d + 5) - 1 := by
    simp [compSl]
  have hv1 : validSl1 [(.O01, d + 4), (.O1, 0)] = true := by
    simp only [validSl1, validSlTail, hbl, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨Nat.succ_pos _, trivial⟩, by omega⟩
  dsimp [s_fam, validStateBool]
  rw [hv1, hcs, hbl]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases s_fam_arith d with ⟨hc3, hcm4, hb7, hb_odd, hcore1, hcore2⟩
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  have hbad := guard_el_false hc3 hcm4 hb7 hb_odd
  rw [okEl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  apply okEl_all2L_shortcut (0 + d + 1) (2 ^ (d + 5) - 1) (2 * d + 11) [] 2
    hc3 hcm4 hb7 hb_odd rfl
  rw [okAll2Core_iff]
  simp only [kAfterAll2, dropAll2]
  exact ⟨hcore1, hcore2⟩

theorem nd_L : IsNowhereDenseFamily ValidState (fun s => encHalf specL s.regsL s.L) :=
  encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
    specL [.W001, .Z00, .W01, .D011, .D0011] 4
    (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
    (by decide) (fun t => by cases t <;> decide) (by decide)

theorem nd_R : IsNowhereDenseFamily ValidState (fun s => encHalf specR s.regsR s.R) :=
  encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
    specR [.O1, .O01] 2
    (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
    (by decide) (fun t => by cases t <;> decide) (by decide)

theorem step_s154 : stepMacro s154 = some s155 :=
  beqOptSys_eq (by decide +kernel)

theorem step_s547 : stepMacro s547 = some s548 :=
  beqOptSys_eq (by decide +kernel)

theorem step_s995 : stepMacro s995 = some s996 :=
  beqOptSys_eq (by decide +kernel)

theorem step_s_fam (d : ℕ) :
    stepMacro (s_fam d) = some (mkSys .EL [] [(.O1, 3 * d + 3), (.O01, d + 4), (.O1, 0)]) := by
  simp [s_fam, stepMacro, stepMacro1, mkSys]

theorem bitlen_s_fam (d : ℕ) :
    topFrameBitLen specL (s_fam d).L ≤
      totalSystemBitLen specL specR (mkSys .EL [] [(.O1, 3 * d + 3), (.O01, d + 4), (.O1, 0)])
        + 8 := by
  simp [s_fam, mkSys, topFrameBitLen, totalSystemBitLen, stackBitLen, frameBitLen, regsBitLenAux,
    specL, specR]
  omega

theorem valid_s0 : ValidState s0 := by
  refine ⟨mergedRunFrames_cons_fixed rfl mrgL_nil,
    mrgR_pushO1 0 (mrgR_pushO01 1 (mrgR_pushO1 2 mrgR_nil)),
    ancL_nz (t := .W01) (by decide) 0 trivial, ?_⟩
  have hv1 : validSl1 [(.O01, 1), (.O1, 2)] = true := by decide
  have hcs : compSl [(.O01, 1), (.O1, 2)] = 3 := by decide
  have hbl : stackBitLen specR [(.O01, 1), (.O1, 2)] = 7 := by decide
  dsimp [s0, validStateBool]
  rw [hv1, hcs, hbl]
  simp only [Bool.and_eq_true]
  refine ⟨⟨by decide, trivial⟩, ?_⟩
  rw [okEl_w01_unified 0 3 7 0 [] 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
  dsimp [peelZeroL]
  exact okEl_all2L_shortcut 1 3 7 [] 2 (by decide) (by decide) (by decide) (by decide) rfl (by
    decide)

theorem init_reaches_s0_tm : ((init []) [tm]⊢^{80} (evalCfg s0)) :=
  chkLR 80 0 4 [] [] [1] [0, 1, 0, 1, 0, 1, 1, 1, 1] rfl
    (by
      simp only [s0, evalCfg, mkSys, encHalf, encRegs, encRegsAux, specL, specR,
        ← append_assoc_blank]
      rfl)
    (by decide)

end BusyBeaver.M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE
