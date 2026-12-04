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
# Shared Proof Module `Part0` for `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH

def tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 1 => none

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction


inductive WordMode where
  | DL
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
  | .DL => (encHalf specL s.regsL s.L) <{{3}} (encHalf specR s.regsR s.R)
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

def finishA (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  let q := m_ones / 2
  if m_ones % 2 = 1 then
    let R2 := if q = 0 then pushO1 0 R else pushO1 0 (pushO01 (q - 1) R)
    mkSys .DL Lb R2
  else
    let R2 := if q ≤ 1 then pushO1 0 R else pushO1 0 (pushO01 (q - 2) R)
    mkSys .AL0 Lb R2

def stepFromC (m_ones : ℕ) (Lb : List (TokL × ℕ)) : List (TokR × ℕ) → Option Sys
  | [] => some (finishA m_ones Lb [(.O1, 0)])
  | (.O01, d) :: rest => some (finishA m_ones Lb (pushO1 1 (peelO01 d rest)))
  | (.O1, d) :: [] => some (finishA (m_ones + d + 1) Lb [(.O1, 0)])
  | (.O1, d) :: (.O01, d2) :: rest =>
      some (finishA (m_ones + d + 1) Lb (pushO1 1 (peelO01 d2 rest)))
  | (.O1, _) :: (.O1, _) :: _ => none

def stepMacro1 (s : Sys) : Option Sys :=
  match s.mode with
  | .DL =>
      match s.R with
      | (.O1, dR) :: xs =>
          match s.L with
          | [] => some (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs)
          | (.W001, d) :: rest => some (mkSys .DL rest ((.O1, dR + 3 * d + 3) :: xs))
          | (.D0011, _) :: rest => some (mkSys .AL0 rest ((.O1, dR + 3) :: xs))
          | (.D011, _) :: rest => stepFromC 2 rest ((.O1, dR + 1) :: xs)
          | (.W01, _) :: rest =>
              let p1 := peelZeroL rest
              if p1.1 ≠ 0 then none
              else
                let p2 := peelZeroL p1.2
                if p2.1 = 0 then
                  let p3 := peelZeroL p2.2
                  if p3.1 = 0 then some (mkSys .DL p3.2 ((.O1, dR + 5) :: xs))
                  else if p3.1 = 1 then some (mkSys .AL0 p3.2 ((.O1, dR + 5) :: xs))
                  else none
                else if p2.1 = 1 then
                  stepFromC 1 (bumpZeroL p2.2) ((.O1, dR + 3) :: xs)
                else if p2.1 = 2 then
                  stepFromC 1 ((.W01, 0) :: p2.2) ((.O1, dR + 3) :: xs)
                else none
          | (.Z00, _) :: rest =>
              let p := peelZeroL rest
              if p.1 = 0 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: p.2)) xs)
              else if p.1 = 1 then
                some (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: p.2)) xs)
              else none
      | _ => none
  | .BR =>
      match s.R with
      | (.O01, d) :: rest => stepFromC 1 s.L (pushO1 0 (peelO01 d rest))
      | _ => none
  | .AL0 =>
      match s.R with
      | (.O1, _) :: _ =>
          let p := peelZeroL s.L
          stepFromC (p.1 + 2) p.2 s.R
      | _ => none

def iterFastStep1 : ℕ → Sys → Option Sys
  | 0, s => some s
  | k + 1, s =>
      match stepMacro1 s with
      | none => none
      | some s1 =>
          if decide (18 ≤ topFrameBitLen specL s1.L) ||
              decide (18 ≤ topFrameBitLen specR s1.R) then
            some s1
          else
            iterFastStep1 k s1

def stepMacro (s : Sys) : Option Sys :=
  if decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3) then
    match iterFastStep1 16 s with
    | some s16 => some s16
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

private theorem lMeasure_peelZeroL_eq2 :
    ∀ {L : List (TokL × ℕ)}, (peelZeroL L).1 = 2 → lMeasure (peelZeroL L).2 + 3 ≤ lMeasure L
  | [], h => nomatch h
  | (.Z00, _) :: _, h => nomatch h
  | (.W001, _) :: _, h => nomatch h
  | (.D0011, _) :: _, h => nomatch h
  | (.W01, _) :: _, h => nomatch h
  | (.D011, _) :: r, _ => by simp [peelZeroL, lMeasure]; omega

private theorem lMeasure_peelZeroL_le (L : List (TokL × ℕ)) :
    lMeasure (peelZeroL L).2 ≤ lMeasure L := by
  cases L with
  | nil => simp [peelZeroL, lMeasure]
  | cons f r => exact Nat.le_of_lt (lMeasure_peelZeroL_lt (fun h => nomatch h))

private theorem peelZeroL_ne_nil_of_snd_ne_nil {L : List (TokL × ℕ)}
    (h : (peelZeroL L).2 ≠ []) : L ≠ [] := by
  intro hnil; subst hnil; exact h rfl

private theorem peelZeroL_ne_nil_of_fst_ne_zero {L : List (TokL × ℕ)}
    (h : (peelZeroL L).1 ≠ 0) : L ≠ [] := by
  intro hnil; subst hnil; exact h rfl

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

def splitAll2Aux : ℕ → ℕ → List (TokL × ℕ) → ℕ × ℕ × List (TokL × ℕ)
  | k, dr, [] => (k, dr, [])
  | k, dr, (.W001, d0) :: rest => splitAll2Aux (k + d0 + 1) dr rest
  | k, dr, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: rest =>
      splitAll2Aux (k + 2) (dr + 4 * (2 ^ k)) rest
  | k, dr, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: rest =>
      splitAll2Aux (k + d3 + 3) (dr + 12 * (2 ^ k)) rest
  | k, dr, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: rest =>
      splitAll2Aux (k + 2) (dr + 12 * (2 ^ k)) ((.Z00, d4) :: rest)
  | k, dr, [(.Z00, _), (.W001, 0)] =>
      (k + 1, dr + 4 * (2 ^ k), [(.W01, 0)])
  | k, dr, [(.Z00, _), (.Z00, _), (.Z00, _), (.W01, _)] =>
      (k + 2, dr + 12 * (2 ^ k), [(.W01, 0)])
  | k, dr, L => (k, dr, L)

def splitAll2 (k : ℕ) (L : List (TokL × ℕ)) : ℕ × ℕ × List (TokL × ℕ) :=
  splitAll2Aux k 0 L

def okAll2Core (k c b : ℕ) : Bool :=
  decide (2 * k + 3 ≤ b) &&
  decide (0 < c) &&
  decide (c + 4 * (2 ^ k) ≤ 2 * (2 ^ ((b - 1) / 2)))

def okCoreMod2 (k c b : ℕ) : Bool :=
  let P := 2 ^ ((b - 1) / 2)
  let s := 3 * c + 8 * (2 ^ k)
  decide (7 ≤ b) &&
  decide (2 * k + 5 ≤ b) &&
  decide (s < 4 * P) &&
  (decide (2 * P < s) ||
   decide (2 * s < P) ||
   (decide (1 ≤ k) && (decide (c % 16 = 9) || decide (c % 16 = 15))) ||
   (decide (2 ≤ k) &&
     (decide (c % 32 = 27) ||
      (decide (b = 19) &&
        ((decide (k = 2) && decide (c = 299)) ||
         (decide (k = 4) && decide (c = 267)) ||
         (decide (k = 6) && decide (c = 139)))))))

def okCoreMod1 (k c b : ℕ) : Bool :=
  let P := 2 ^ ((b - 1) / 2)
  decide (2 * k + 3 ≤ b) &&
  (decide (8 * (2 ^ k) < c) ||
   (decide (b ≤ 2 * k + 5) && decide (c % 4 = 1) && decide (2 * P < 3 * c) && decide (c < P)))

def okEmptyCore (dR c b : ℕ) : Bool :=
  if dR % 3 = 0 then okAll2Core (dR / 3) c b
  else if dR % 3 = 1 then okCoreMod1 (dR / 3) c b
  else okCoreMod2 (dR / 3) c b

def okAll2Shortcut (k c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  let res := splitAll2 k L
  let kf := res.1
  let dr := res.2.1
  let tail := res.2.2
  if !(decide (dr < c)) then false
  else
    match tail with
    | [] => okAll2Core kf (c - dr) b
    | (.W01, _) :: [] => okCoreMod2 (kf + 1) (c - dr) b
    | (.W01, _) :: g :: gs =>
        decide ((peelZeroL (g :: gs)).1 ≠ 0) && decide (2 * kf + 3 ≤ b)
    | _ => false

def okDlOnes (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0E : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnDl0 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ0 : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | o_fuel + 1, dR, c, b, L =>
      if c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1 then false
      else
        let k := dR / 3
        match L with
        | [] =>
            if okEmptyCore dR c b then true
            else if (c = 1 || c = 3) && decide (2 * k + 3 ≤ b) then
              fnBr c b (pushZerosL (dR + 2) [(.W01, 0)])
            else if decide (5 ≤ c) && decide (2 * k + 3 ≤ b) then
              fnZ0 (c - 4) b (pushZerosL (dR + 1) [(.W01, 0)])
            else false
        | (.W001, d0) :: rest =>
            okDlOnes fnBr fnAl0 fnAl0E fnDl0 fnZ fnZ0 o_fuel (dR + 3 * d0 + 3) c b rest
        | (.D0011, _) :: rest =>
            fnAl0 (dR + 3) false c b rest
        | (.D011, _) :: rest =>
            let m_ones := dR + 4
            let q := m_ones / 2
            let cn := (2 ^ q) * c - 1
            let bn := b + 2 * q
            if m_ones % 2 = 1 then fnDl0 cn bn rest
            else fnAl0E cn bn rest
        | (.W01, _) :: rest =>
            let p1 := peelZeroL rest
            if p1.1 ≠ 0 then true
            else
              let p2 := peelZeroL p1.2
              if p2.1 = 0 then
                let p3 := peelZeroL p2.2
                if p3.1 = 0 then
                  okDlOnes fnBr fnAl0 fnAl0E fnDl0 fnZ fnZ0 o_fuel (dR + 5) c b p3.2
                else if p3.1 = 1 then
                  fnAl0 (dR + 5) false c b p3.2
                else false
              else if p2.1 = 1 || p2.1 = 2 then
                let Lnext := if p2.1 = 1 then bumpZeroL p2.2 else (.W01, 0) :: p2.2
                let m_ones := dR + 5
                let q := m_ones / 2
                let cn := (2 ^ q) * c - 1
                let bn := b + 2 * q
                if m_ones % 2 = 1 then fnDl0 cn bn Lnext
                else fnAl0E cn bn Lnext
              else false
        | (.Z00, d0) :: rest =>
            match rest with
            | [] => false
            | g :: gs =>
                if dR % 3 = 0 && okAll2Shortcut k c b ((.Z00, d0) :: g :: gs) then true
                else if c = 1 || c = 3 then
                  if decide (2 * k + 3 ≤ b) then
                    let p := peelZeroL (g :: gs)
                    if p.1 = 0 then
                      fnBr c b (pushZerosL (dR + 2) ((.W01, 0) :: p.2))
                    else if p.1 = 1 then
                      fnBr c b (pushZerosL (dR + 2) ((.D011, 0) :: p.2))
                    else false
                  else false
                else if decide (5 ≤ c) && decide (2 * k + 3 ≤ b) then
                  let p := peelZeroL (g :: gs)
                  if p.1 = 0 then
                    fnZ (c - 4) b (pushZerosL (dR + 1) ((.W01, 0) :: p.2))
                  else if p.1 = 1 then
                    fnZ (c - 4) b (pushZerosL (dR + 1) ((.D011, 0) :: p.2))
                  else false
                else false

def okDlC (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0E : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnDl0 : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool
  | 0, _, _, _, _ => false
  | c_fuel + 1, dR, c, b, L =>
      okDlOnes fnBr fnAl0 fnAl0E fnDl0
        (fun c' b' L' => okDlC fnBr fnAl0 fnAl0E fnDl0 c_fuel 0 c' b' L')
        (fun c' b' L' =>
          okDlC fnBr (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
            c_fuel 0 c' b' L')
        (onesL L + 1) dR c b L

def okDlNil (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (dR c b : ℕ) : Bool :=
  okDlC fnBr (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (c / 4 + 1) dR c b []

def okStepTriple (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ℕ → (ℕ → ℕ → ℕ → List (TokL × ℕ) → Bool) ×
        (ℕ → ℕ → List (TokL × ℕ) → Bool) ×
        (ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
  | 0 => (fun _ _ _ _ => false, fun _ _ _ => false, fun _ _ _ _ _ => false)
  | af + 1 =>
      let prev := okStepTriple fnBr af
      let fDl := fun dR c b L =>
        okDlC fnBr prev.2.2 prev.2.1 (fun c' b' L' => prev.1 0 c' b' L') (c / 4 + 1) dR c b L
      let fAl0E := fun c_al b_al L =>
        if c_al < 1 || c_al % 2 ≠ 1 || b_al < 5 || b_al % 2 ≠ 1 then false
        else
          let p := peelZeroL L
          if c_al = 1 then
            let M := (b_al - 1) / 2
            let c1 := (2 ^ (M + 1)) - 1
            let b1 := b_al + 2
            if p.1 = 0 then
              match L with
              | [] => okDlNil fnBr 0 (c1 - 2) b1
              | _ :: _ => prev.2.1 c1 b1 p.2
            else if p.1 = 1 then
              prev.1 0 c1 b1 p.2
            else if p.1 = 2 then
              let c2 := (2 ^ (M + 2)) - 1
              let b2 := b_al + 4
              match p.2 with
              | [] => okDlNil fnBr 0 (c2 - 2) b2
              | g :: gs => prev.2.1 c2 b2 (g :: gs)
            else false
          else
            if p.1 = 0 then
              match L with
              | [] => okDlNil fnBr 0 (c_al - 2) b_al
              | _ :: _ => prev.1 0 (c_al - 2) b_al p.2
            else if p.1 = 1 then
              let c1 := 2 * c_al - 3
              let b1 := b_al + 2
              match p.2 with
              | [] => okDlNil fnBr 0 (c1 - 2) b1
              | g :: gs => prev.2.1 c1 b1 (g :: gs)
            else if p.1 = 2 then
              prev.1 0 (2 * c_al - 3) (b_al + 2) p.2
            else false
      let fAl0 := fun dR xs_empty c_xs b_xs L =>
        if xs_empty then
          if dR % 2 ≠ 1 || dR + 2 < 5 then false
          else fAl0E 1 (dR + 2) L
        else if dR % 2 = 0 then
          if c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1 then false
          else fAl0E ((2 ^ (dR / 2 + 1)) * c_xs + 1) (b_xs + dR + 2) L
        else
          if c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1 then false
          else
            let p := peelZeroL L
            let m_ones := dR + p.1 + 3
            let q := m_ones / 2
            let cn := (2 ^ q) * c_xs - 1
            let bn := b_xs + 2 * q
            if m_ones % 2 = 1 then
              prev.1 0 cn bn p.2
            else
              match p.2 with
              | [] => okDlNil fnBr 0 (cn - 2) bn
              | g :: gs => prev.2.1 cn bn (g :: gs)
      (fDl, fAl0E, fAl0)

def okDlFuel (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af dR c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  (okStepTriple fnBr af).1 dR c b L

def okAl0EFuel (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af c_al b_al : ℕ)
    (L : List (TokL × ℕ)) : Bool :=
  (okStepTriple fnBr af).2.1 c_al b_al L

def okAl0FuelFrom (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af dR : ℕ) (xs_empty : Bool)
    (c_xs b_xs : ℕ) (L : List (TokL × ℕ)) : Bool :=
  (okStepTriple fnBr af).2.2 dR xs_empty c_xs b_xs L

private theorem okDlFuel_succ (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af dR c b : ℕ)
    (L : List (TokL × ℕ)) :
    okDlFuel fnBr (af + 1) dR c b L =
      okDlC fnBr (okAl0FuelFrom fnBr af) (okAl0EFuel fnBr af)
        (fun c' b' L' => okDlFuel fnBr af 0 c' b' L') (c / 4 + 1) dR c b L := rfl

private theorem okAl0EFuel_succ (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af c_al b_al : ℕ)
    (L : List (TokL × ℕ)) :
    okAl0EFuel fnBr (af + 1) c_al b_al L =
      if c_al < 1 || c_al % 2 ≠ 1 || b_al < 5 || b_al % 2 ≠ 1 then false
      else
        let p := peelZeroL L
        if c_al = 1 then
          let M := (b_al - 1) / 2
          let c1 := (2 ^ (M + 1)) - 1
          let b1 := b_al + 2
          if p.1 = 0 then
            match L with
            | [] => okDlNil fnBr 0 (c1 - 2) b1
            | _ :: _ => okAl0EFuel fnBr af c1 b1 p.2
          else if p.1 = 1 then
            okDlFuel fnBr af 0 c1 b1 p.2
          else if p.1 = 2 then
            let c2 := (2 ^ (M + 2)) - 1
            let b2 := b_al + 4
            match p.2 with
            | [] => okDlNil fnBr 0 (c2 - 2) b2
            | g :: gs => okAl0EFuel fnBr af c2 b2 (g :: gs)
          else false
        else
          if p.1 = 0 then
            match L with
            | [] => okDlNil fnBr 0 (c_al - 2) b_al
            | _ :: _ => okDlFuel fnBr af 0 (c_al - 2) b_al p.2
          else if p.1 = 1 then
            let c1 := 2 * c_al - 3
            let b1 := b_al + 2
            match p.2 with
            | [] => okDlNil fnBr 0 (c1 - 2) b1
            | g :: gs => okAl0EFuel fnBr af c1 b1 (g :: gs)
          else if p.1 = 2 then
            okDlFuel fnBr af 0 (2 * c_al - 3) (b_al + 2) p.2
          else false := rfl

private theorem okAl0FuelFrom_succ (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (af dR : ℕ)
    (xs_empty : Bool) (c_xs b_xs : ℕ) (L : List (TokL × ℕ)) :
    okAl0FuelFrom fnBr (af + 1) dR xs_empty c_xs b_xs L =
      if xs_empty then
        if dR % 2 ≠ 1 || dR + 2 < 5 then false
        else okAl0EFuel fnBr (af + 1) 1 (dR + 2) L
      else if dR % 2 = 0 then
        if c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1 then false
        else okAl0EFuel fnBr (af + 1) ((2 ^ (dR / 2 + 1)) * c_xs + 1) (b_xs + dR + 2) L
      else
        if c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1 then false
        else
          let p := peelZeroL L
          let m_ones := dR + p.1 + 3
          let q := m_ones / 2
          let cn := (2 ^ q) * c_xs - 1
          let bn := b_xs + 2 * q
          if m_ones % 2 = 1 then
            okDlFuel fnBr af 0 cn bn p.2
          else
            match p.2 with
            | [] => okDlNil fnBr 0 (cn - 2) bn
            | g :: gs => okAl0EFuel fnBr af cn bn (g :: gs) := rfl

def okDlAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (dR c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okDlFuel fnBr (dR + lMeasure L + 1) dR c b L

def okAl0EAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (c_al b_al : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okAl0EFuel fnBr (lMeasure L + 1) c_al b_al L

def okAl0Ar (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (dR : ℕ) (xs_empty : Bool)
    (c_xs b_xs : ℕ) (L : List (TokL × ℕ)) : Bool :=
  okAl0FuelFrom fnBr (dR + lMeasure L + 1) dR xs_empty c_xs b_xs L

def okBrAr (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) (c b : ℕ) (L : List (TokL × ℕ)) : Bool :=
  if c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1 then false
  else if c = 1 then
    let M := (b - 1) / 2
    okDlAr fnBr 0 ((2 ^ M) - 1) b L
  else
    okAl0EAr fnBr (c - 2) b L

def fnBrOfAr : ℕ → (ℕ → ℕ → List (TokL × ℕ) → Bool)
  | 0 => fun _ _ _ => false
  | ar + 1 => okBrAr (fnBrOfAr ar)

def okBr (c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okBrAr (fnBrOfAr ar) c b L

def okAl0E (c_al b_al : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okAl0EAr (fnBrOfAr ar) c_al b_al L

def okAl0 (dR : ℕ) (xs_empty : Bool) (c_xs b_xs : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okAl0Ar (fnBrOfAr ar) dR xs_empty c_xs b_xs L

def okDl (dR c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) : Bool :=
  okDlAr (fnBrOfAr ar) dR c b L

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
      validSlTail (f1 :: rest) && decide (3 ≤ stackBitLen specR ((.O01, d0) :: f1 :: rest))
  | _ => false

def validSl1 : List (TokR × ℕ) → Bool
  | (.O01, d0) :: f1 :: rest =>
      validSlTail (f1 :: rest) && decide (5 ≤ stackBitLen specR ((.O01, d0) :: f1 :: rest))
  | _ => false

def validStateBool (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  match m with
  | .DL =>
      match R with
      | (.O1, dR) :: xs =>
          validSl1 xs && okDl dR (compSl xs) (stackBitLen specR xs) L 3
      | _ => false
  | .BR => validSl1 R && okBr (compSl R) (stackBitLen specR R) L 3
  | .AL0 =>
      match R with
      | [(.O1, dR)] => okAl0 dR true 0 0 L 3
      | (.O1, dR) :: f1 :: rest =>
          validSl0 (f1 :: rest) &&
            okAl0 dR false (compSl (f1 :: rest)) (stackBitLen specR (f1 :: rest)) L 3
      | _ => false

def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  AnchoredFrames specL s.L ∧ validStateBool s.mode s.L s.R = true

-- Fuel independence, unfolding, and monotonicity lemmas

private theorem okDlOnes_nil_indep
    (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0_1 fnAl0_2 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0E_1 fnAl0E_2 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnDl0_1 fnDl0_2 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ_1 fnZ_2 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ0_1 fnZ0_2 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (o1 o2 dR c b : ℕ) (ho1 : 1 ≤ o1) (ho2 : 1 ≤ o2)
    (hZ0 : ∀ c' b' L', c' + 4 ≤ c → fnZ0_1 c' b' L' = fnZ0_2 c' b' L') :
    okDlOnes fnBr fnAl0_1 fnAl0E_1 fnDl0_1 fnZ_1 fnZ0_1 o1 dR c b [] =
      okDlOnes fnBr fnAl0_2 fnAl0E_2 fnDl0_2 fnZ_2 fnZ0_2 o2 dR c b [] := by
  cases o1 with
  | zero => omega
  | succ o1' =>
    cases o2 with
    | zero => omega
    | succ o2' =>
      dsimp only [okDlOnes]
      by_cases hbad : (c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1) = true
      · rw [ite_eq_left hbad, ite_eq_left hbad]
      · rw [ite_eq_right hbad, ite_eq_right hbad]
        by_cases hcore : okEmptyCore dR c b = true
        · rw [ite_eq_left hcore, ite_eq_left hcore]
        · rw [ite_eq_right hcore, ite_eq_right hcore]
          by_cases hc13 : ((c = 1 || c = 3) && decide (2 * (dR / 3) + 3 ≤ b)) = true
          · rw [ite_eq_left hc13, ite_eq_left hc13]
          · rw [ite_eq_right hc13, ite_eq_right hc13]
            by_cases hc5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
            · rw [ite_eq_left hc5, ite_eq_left hc5]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
              exact hZ0 (c - 4) b _ (by omega)
            · rw [ite_eq_right hc5, ite_eq_right hc5]

private theorem okDlOnes_congr_indep
    (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0_1 fnAl0_2 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0E_1 fnAl0E_2 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnDl0_1 fnDl0_2 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ_1 fnZ_2 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnZ0_1 fnZ0_2 : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ∀ (o1 o2 dR c b : ℕ) (L : List (TokL × ℕ)),
      onesL L < o1 → onesL L < o2 →
      (∀ dR' e' c' b' L', dR' + lMeasure L' < dR + lMeasure L →
        fnAl0_1 dR' e' c' b' L' = fnAl0_2 dR' e' c' b' L') →
      (∀ c' b' L', lMeasure L' < dR + lMeasure L →
        fnAl0E_1 c' b' L' = fnAl0E_2 c' b' L') →
      (∀ c' b' L', lMeasure L' < dR + lMeasure L →
        fnDl0_1 c' b' L' = fnDl0_2 c' b' L') →
      (∀ c' b' L', c' + 4 ≤ c → lMeasure L' ≤ dR + lMeasure L →
        fnZ_1 c' b' L' = fnZ_2 c' b' L') →
      (∀ c' b' L', c' + 4 ≤ c → fnZ0_1 c' b' L' = fnZ0_2 c' b' L') →
      okDlOnes fnBr fnAl0_1 fnAl0E_1 fnDl0_1 fnZ_1 fnZ0_1 o1 dR c b L =
        okDlOnes fnBr fnAl0_2 fnAl0E_2 fnDl0_2 fnZ_2 fnZ0_2 o2 dR c b L
  | 0, _, _, _, _, _, ho1, _, _, _, _, _, _ => absurd ho1 (by omega)
  | _ + 1, 0, _, _, _, _, _, ho2, _, _, _, _, _ => absurd ho2 (by omega)
  | o1 + 1, o2 + 1, dR, c, b, L, ho1, ho2, hAl0, hAl0E, hDl0, hZ, hZ0 => by
      dsimp only [okDlOnes]
      by_cases hbad : (c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1) = true
      · rw [ite_eq_left hbad, ite_eq_left hbad]
      · rw [ite_eq_right hbad, ite_eq_right hbad]
        cases L with
        | nil =>
            dsimp only
            by_cases hcore : okEmptyCore dR c b = true
            · rw [ite_eq_left hcore, ite_eq_left hcore]
            · rw [ite_eq_right hcore, ite_eq_right hcore]
              by_cases hc13 : ((c = 1 || c = 3) && decide (2 * (dR / 3) + 3 ≤ b)) = true
              · rw [ite_eq_left hc13, ite_eq_left hc13]
              · rw [ite_eq_right hc13, ite_eq_right hc13]
                by_cases hc5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
                · rw [ite_eq_left hc5, ite_eq_left hc5]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
                  exact hZ0 (c - 4) b _ (by omega)
                · rw [ite_eq_right hc5, ite_eq_right hc5]
        | cons f rest =>
            rcases f with ⟨t, d0⟩
            cases t with
            | W001 =>
                dsimp only
                have hl : dR + 3 * d0 + 3 + lMeasure rest =
                    dR + lMeasure ((.W001, d0) :: rest) := by simp [lMeasure]; omega
                exact okDlOnes_congr_indep fnBr fnAl0_1 fnAl0_2 fnAl0E_1 fnAl0E_2
                  fnDl0_1 fnDl0_2 fnZ_1 fnZ_2 fnZ0_1 fnZ0_2
                  o1 o2 (dR + 3 * d0 + 3) c b rest
                  (by simp [onesL] at ho1; omega)
                  (by simp [onesL] at ho2; omega)
                  (fun dR' e' c' b' L' hlt => hAl0 dR' e' c' b' L' (by omega))
                  (fun c' b' L' hlt => hAl0E c' b' L' (by omega))
                  (fun c' b' L' hlt => hDl0 c' b' L' (by omega))
                  (fun c' b' L' hc' hle => hZ c' b' L' hc' (by omega))
                  hZ0
            | D0011 =>
                dsimp only
                exact hAl0 (dR + 3) false c b rest (by simp [lMeasure]; omega)
            | D011 =>
                dsimp only
                by_cases hodd : (dR + 4) % 2 = 1
                · rw [ite_eq_left hodd, ite_eq_left hodd]
                  exact hDl0 _ _ rest (by simp [lMeasure]; omega)
                · rw [ite_eq_right hodd, ite_eq_right hodd]
                  exact hAl0E _ _ rest (by simp [lMeasure]; omega)
            | W01 =>
                dsimp only
                by_cases hp1 : (peelZeroL rest).1 ≠ 0
                · rw [ite_eq_left hp1, ite_eq_left hp1]
                · rw [ite_eq_right hp1, ite_eq_right hp1]
                  have hp1_0 : (peelZeroL rest).1 = 0 := by omega
                  by_cases hp2 : (peelZeroL (peelZeroL rest).2).1 = 0
                  · rw [ite_eq_left hp2, ite_eq_left hp2]
                    by_cases hp3 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 0
                    · rw [ite_eq_left hp3, ite_eq_left hp3]
                      set L3 := (peelZeroL (peelZeroL (peelZeroL rest).2).2).2
                      have hones3 : onesL L3 = onesL rest := by
                        dsimp only [L3]
                        rw [onesL_peelZeroL_eq0 hp3, onesL_peelZeroL_eq0 hp2,
                          onesL_peelZeroL_eq0 hp1_0]
                      cases hL3 : L3 with
                      | nil =>
                          exact okDlOnes_nil_indep fnBr fnAl0_1 fnAl0_2 fnAl0E_1 fnAl0E_2
                            fnDl0_1 fnDl0_2 fnZ_1 fnZ_2 fnZ0_1 fnZ0_2
                            o1 o2 (dR + 5) c b
                            (by simp [onesL] at ho1; omega)
                            (by simp [onesL] at ho2; omega)
                            hZ0
                      | cons g3 gs3 =>
                          have hne2 : (peelZeroL (peelZeroL rest).2).2 ≠ [] :=
                            peelZeroL_ne_nil_of_snd_ne_nil (by
                              rw [show (peelZeroL _).2 = L3 from rfl, hL3]; intro h; nomatch h)
                          have hne1 : (peelZeroL rest).2 ≠ [] :=
                            peelZeroL_ne_nil_of_snd_ne_nil hne2
                          have hne0 : rest ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne1
                          have hlt3 := lMeasure_peelZeroL_lt hne2
                          have hlt2 := lMeasure_peelZeroL_lt hne1
                          have hlt1 := lMeasure_peelZeroL_lt hne0
                          have hl3 : (dR + 5) + lMeasure (g3 :: gs3) ≤ dR
                            + lMeasure ((.W01, d0) :: rest) := by
                            rw [← hL3]; dsimp only [L3]; simp [lMeasure]; omega
                          exact okDlOnes_congr_indep fnBr fnAl0_1 fnAl0_2 fnAl0E_1 fnAl0E_2
                            fnDl0_1 fnDl0_2 fnZ_1 fnZ_2 fnZ0_1 fnZ0_2
                            o1 o2 (dR + 5) c b (g3 :: gs3)
                            (by rw [← hL3, hones3]; simp [onesL] at ho1; omega)
                            (by rw [← hL3, hones3]; simp [onesL] at ho2; omega)
                            (fun dR' e' c' b' L' hlt => hAl0 dR' e' c' b' L' (by omega))
                            (fun c' b' L' hlt => hAl0E c' b' L' (by omega))
                            (fun c' b' L' hlt => hDl0 c' b' L' (by omega))
                            (fun c' b' L' hc' hle => hZ c' b' L' hc' (by omega))
                            hZ0
                    · rw [ite_eq_right hp3, ite_eq_right hp3]
                      by_cases hp31 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 1
                      · rw [ite_eq_left hp31, ite_eq_left hp31]
                        have hne2 : (peelZeroL (peelZeroL rest).2).2 ≠ [] :=
                          peelZeroL_ne_nil_of_fst_ne_zero (by omega)
                        have hne1 : (peelZeroL rest).2 ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne2
                        have hne0 : rest ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne1
                        have hlt3 := lMeasure_peelZeroL_eq1 hp31
                        have hlt2 := lMeasure_peelZeroL_lt hne1
                        have hlt1 := lMeasure_peelZeroL_lt hne0
                        exact hAl0 (dR + 5) false c b _ (by simp [lMeasure]; omega)
                      · rw [ite_eq_right hp31, ite_eq_right hp31]
                  · rw [ite_eq_right hp2, ite_eq_right hp2]
                    by_cases hp212 : ((peelZeroL (peelZeroL rest).2).1 = 1 ||
                        (peelZeroL (peelZeroL rest).2).1 = 2) = true
                    · rw [ite_eq_left hp212, ite_eq_left hp212]
                      have hne1 : (peelZeroL rest).2 ≠ [] :=
                        peelZeroL_ne_nil_of_fst_ne_zero hp2
                      have hne0 : rest ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne1
                      have hlt1 := lMeasure_peelZeroL_lt hne0
                      have hLnext : lMeasure (if (peelZeroL (peelZeroL rest).2).1 = 1
                          then bumpZeroL (peelZeroL (peelZeroL rest).2).2
                          else (.W01, 0) :: (peelZeroL (peelZeroL rest).2).2) <
                          dR + lMeasure ((.W01, d0) :: rest) := by
                        simp only [Bool.or_eq_true, decide_eq_true_eq] at hp212
                        rcases hp212 with h1 | h2
                        · rw [ite_eq_left h1]
                          have hbm := lMeasure_bumpZeroL_le (peelZeroL (peelZeroL rest).2).2
                          have heq1 := lMeasure_peelZeroL_eq1 h1
                          simp [lMeasure]; omega
                        · rw [ite_eq_right (by omega)]
                          have heq2 := lMeasure_peelZeroL_eq2 h2
                          simp [lMeasure]; omega
                      by_cases hodd : (dR + 5) % 2 = 1
                      · rw [ite_eq_left hodd, ite_eq_left hodd]
                        exact hDl0 _ _ _ hLnext
                      · rw [ite_eq_right hodd, ite_eq_right hodd]
                        exact hAl0E _ _ _ hLnext
                    · rw [ite_eq_right hp212, ite_eq_right hp212]
            | Z00 =>
                cases rest with
                | nil => rfl
                | cons g gs =>
                    dsimp only
                    by_cases hsh : (dR % 3 = 0 && okAll2Shortcut (dR / 3) c b
                      ((.Z00, d0) :: g :: gs)) = true
                    · rw [ite_eq_left hsh, ite_eq_left hsh]
                    · rw [ite_eq_right hsh, ite_eq_right hsh]
                      by_cases hc13 : (c = 1 || c = 3 : Bool) = true
                      · rw [ite_eq_left hc13, ite_eq_left hc13]
                      · rw [ite_eq_right hc13, ite_eq_right hc13]
                        by_cases hc5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
                        · rw [ite_eq_left hc5, ite_eq_left hc5]
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
                          by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
                          · rw [ite_eq_left hp0, ite_eq_left hp0]
                            have hp_lt := lMeasure_peelZeroL_lt (L := g :: gs) (fun hc =>
                              nomatch hc)
                            have hpush := lMeasure_pushZerosL_le (dR + 1)
                              ((.W01, 0) :: (peelZeroL (g :: gs)).2)
                            exact hZ (c - 4) b _ (by omega) (by simp [lMeasure] at hpush ⊢; omega)
                          · rw [ite_eq_right hp0, ite_eq_right hp0]
                            by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
                            · rw [ite_eq_left hp1, ite_eq_left hp1]
                              have hp_eq1 := lMeasure_peelZeroL_eq1 hp1
                              have hpush := lMeasure_pushZerosL_le (dR + 1)
                                ((.D011, 0) :: (peelZeroL (g :: gs)).2)
                              exact hZ (c - 4) b _ (by omega) (by simp [lMeasure] at hpush ⊢; omega)
                            · rw [ite_eq_right hp1, ite_eq_right hp1]
                        · rw [ite_eq_right hc5, ite_eq_right hc5]

private theorem okDlC_congr_indep
    (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0_1 fnAl0_2 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnAl0E_1 fnAl0E_2 : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (fnDl0_1 fnDl0_2 : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ∀ (cf1 cf2 dR c b : ℕ) (L : List (TokL × ℕ)),
      c / 4 < cf1 → c / 4 < cf2 →
      (∀ dR' e' c' b' L', dR' + lMeasure L' < dR + lMeasure L →
        fnAl0_1 dR' e' c' b' L' = fnAl0_2 dR' e' c' b' L') →
      (∀ c' b' L', lMeasure L' < dR + lMeasure L →
        fnAl0E_1 c' b' L' = fnAl0E_2 c' b' L') →
      (∀ c' b' L', lMeasure L' < dR + lMeasure L →
        fnDl0_1 c' b' L' = fnDl0_2 c' b' L') →
      okDlC fnBr fnAl0_1 fnAl0E_1 fnDl0_1 cf1 dR c b L =
        okDlC fnBr fnAl0_2 fnAl0E_2 fnDl0_2 cf2 dR c b L
  | 0, _, _, _, _, _, hcf1, _, _, _, _ => absurd hcf1 (by omega)
  | _ + 1, 0, _, _, _, _, _, hcf2, _, _, _ => absurd hcf2 (by omega)
  | cf1 + 1, cf2 + 1, dR, c, b, L, hcf1, hcf2, hAl0, hAl0E, hDl0 => by
      dsimp only [okDlC]
      exact okDlOnes_congr_indep fnBr fnAl0_1 fnAl0_2 fnAl0E_1 fnAl0E_2
        fnDl0_1 fnDl0_2 _ _ _ _
        (onesL L + 1) (onesL L + 1) dR c b L (by omega) (by omega) hAl0 hAl0E hDl0
        (fun c' b' L' hc' hle =>
          okDlC_congr_indep fnBr fnAl0_1 fnAl0_2 fnAl0E_1 fnAl0E_2 fnDl0_1 fnDl0_2
            cf1 cf2 0 c' b' L' (by omega) (by omega)
            (fun dR'' e'' c'' b'' L'' hlt => hAl0 dR'' e'' c'' b'' L'' (by omega))
            (fun c'' b'' L'' hlt => hAl0E c'' b'' L'' (by omega))
            (fun c'' b'' L'' hlt => hDl0 c'' b'' L'' (by omega)))
        (fun c' b' L' hc' =>
          okDlC_congr_indep fnBr
            (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
            (fun _ _ _ => false) (fun _ _ _ => false)
            (fun _ _ _ => false) (fun _ _ _ => false)
            cf1 cf2 0 c' b' L' (by omega) (by omega)
            (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl))

private theorem okDlNil_eq_okDlFuel (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    (af dR c b : ℕ) (haf : 1 ≤ af) :
    okDlNil fnBr dR c b = okDlFuel fnBr af dR c b [] := by
  cases af with
  | zero => omega
  | succ af' =>
      dsimp only [okDlNil]
      rw [okDlFuel_succ, okDlC, okDlC]
      exact okDlOnes_nil_indep fnBr _ _ _ _ _ _ _ _ _ _
        (onesL [] + 1) (onesL [] + 1) dR c b (by omega) (by omega)
        (fun _ _ _ _ => rfl)

private theorem okStepFuel_indep
    (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool) :
    ∀ (af1 af2 : ℕ),
      (∀ dR c b L, dR + lMeasure L < af1 → dR + lMeasure L < af2 →
        okDlFuel fnBr af1 dR c b L = okDlFuel fnBr af2 dR c b L) ∧
      (∀ c b L, lMeasure L < af1 → lMeasure L < af2 →
        okAl0EFuel fnBr af1 c b L = okAl0EFuel fnBr af2 c b L) ∧
      (∀ dR e c b L, dR + lMeasure L < af1 → dR + lMeasure L < af2 →
        okAl0FuelFrom fnBr af1 dR e c b L = okAl0FuelFrom fnBr af2 dR e c b L)
  | 0, _ => ⟨fun _ _ _ _ h _ => absurd h (by omega),
             fun _ _ _ h _ => absurd h (by omega),
             fun _ _ _ _ _ h _ => absurd h (by omega)⟩
  | _ + 1, 0 => ⟨fun _ _ _ _ _ h => absurd h (by omega),
                 fun _ _ _ _ h => absurd h (by omega),
                 fun _ _ _ _ _ _ h => absurd h (by omega)⟩
  | af1 + 1, af2 + 1 => by
      rcases okStepFuel_indep fnBr af1 af2 with ⟨ihD, ihE, ihF⟩
      have hD : ∀ dR c b L, dR + lMeasure L < af1 + 1 → dR + lMeasure L < af2 + 1 →
          okDlFuel fnBr (af1 + 1) dR c b L = okDlFuel fnBr (af2 + 1) dR c b L := by
        intro dR c b L h1 h2
        rw [okDlFuel_succ, okDlFuel_succ]
        exact okDlC_congr_indep fnBr _ _ _ _ _ _ _ _ dR c b L (by omega) (by omega)
          (fun dR' e' c' b' L' hlt => ihF dR' e' c' b' L' (by omega) (by omega))
          (fun c' b' L' hlt => ihE c' b' L' (by omega) (by omega))
          (fun c' b' L' hlt => ihD 0 c' b' L' (by omega) (by omega))
      have hE : ∀ c b L, lMeasure L < af1 + 1 → lMeasure L < af2 + 1 →
          okAl0EFuel fnBr (af1 + 1) c b L = okAl0EFuel fnBr (af2 + 1) c b L := by
        intro c b L h1 h2
        rw [okAl0EFuel_succ, okAl0EFuel_succ]
        by_cases hbad : (c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1) = true
        · rw [ite_eq_left hbad, ite_eq_left hbad]
        · rw [ite_eq_right hbad, ite_eq_right hbad]
          have hE_cons : ∀ c' b' f r, L = f :: r →
              okAl0EFuel fnBr af1 c' b' (peelZeroL (f :: r)).2 =
              okAl0EFuel fnBr af2 c' b' (peelZeroL (f :: r)).2 := by
            intro c' b' f r hL; subst hL
            have hlt := lMeasure_peelZeroL_lt (L := f :: r) (fun h => nomatch h)
            exact ihE c' b' _ (by omega) (by omega)
          have hD_lt : ∀ c' b', L ≠ [] →
              okDlFuel fnBr af1 0 c' b' (peelZeroL L).2 =
              okDlFuel fnBr af2 0 c' b' (peelZeroL L).2 := by
            intro c' b' hne
            have hlt := lMeasure_peelZeroL_lt hne
            exact ihD 0 c' b' _ (by omega) (by omega)
          have hE_lt : ∀ c' b', L ≠ [] →
              okAl0EFuel fnBr af1 c' b' (peelZeroL L).2 =
              okAl0EFuel fnBr af2 c' b' (peelZeroL L).2 := by
            intro c' b' hne
            have hlt := lMeasure_peelZeroL_lt hne
            exact ihE c' b' _ (by omega) (by omega)
          by_cases hc1 : c = 1
          · rw [ite_eq_left hc1, ite_eq_left hc1]
            by_cases hp0 : (peelZeroL L).1 = 0
            · rw [ite_eq_left hp0, ite_eq_left hp0]
              cases hL : L with
              | nil => rfl
              | cons f r => dsimp only; exact hE_cons _ _ f r hL
            · rw [ite_eq_right hp0, ite_eq_right hp0]
              have hne := peelZeroL_ne_nil_of_fst_ne_zero hp0
              by_cases hp1 : (peelZeroL L).1 = 1
              · rw [ite_eq_left hp1, ite_eq_left hp1]; exact hD_lt _ _ hne
              · rw [ite_eq_right hp1, ite_eq_right hp1]
                by_cases hp2 : (peelZeroL L).1 = 2
                · rw [ite_eq_left hp2, ite_eq_left hp2]
                  cases hp2L : (peelZeroL L).2 with
                  | nil => rfl
                  | cons g gs =>
                      dsimp only; rw [← hp2L]; exact hE_lt _ _ hne
                · rw [ite_eq_right hp2, ite_eq_right hp2]
          · rw [ite_eq_right hc1, ite_eq_right hc1]
            by_cases hp0 : (peelZeroL L).1 = 0
            · rw [ite_eq_left hp0, ite_eq_left hp0]
              cases hL : L with
              | nil => rfl
              | cons f r =>
                  dsimp only; rw [← hL]
                  exact hD_lt _ _ (by rw [hL]; intro h; nomatch h)
            · rw [ite_eq_right hp0, ite_eq_right hp0]
              have hne := peelZeroL_ne_nil_of_fst_ne_zero hp0
              by_cases hp1 : (peelZeroL L).1 = 1
              · rw [ite_eq_left hp1, ite_eq_left hp1]
                cases hp2L : (peelZeroL L).2 with
                | nil => rfl
                | cons g gs =>
                    dsimp only; rw [← hp2L]; exact hE_lt _ _ hne
              · rw [ite_eq_right hp1, ite_eq_right hp1]
                by_cases hp2 : (peelZeroL L).1 = 2
                · rw [ite_eq_left hp2, ite_eq_left hp2]; exact hD_lt _ _ hne
                · rw [ite_eq_right hp2, ite_eq_right hp2]
      have hF : ∀ dR e c b L, dR + lMeasure L < af1 + 1 → dR + lMeasure L < af2 + 1 →
          okAl0FuelFrom fnBr (af1 + 1) dR e c b L = okAl0FuelFrom fnBr (af2 + 1) dR e c b L := by
        intro dR e c b L h1 h2
        rw [okAl0FuelFrom_succ, okAl0FuelFrom_succ]
        cases e with
        | true =>
            simp only [ite_true]
            by_cases hb : (dR % 2 ≠ 1 || dR + 2 < 5) = true
            · rw [ite_eq_left hb, ite_eq_left hb]
            · rw [ite_eq_right hb, ite_eq_right hb]; exact hE _ _ L (by omega) (by omega)
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            by_cases hev : dR % 2 = 0
            · rw [ite_eq_left hev, ite_eq_left hev]
              by_cases hb : (c < 1 || c % 2 ≠ 1 || b < 3 || b % 2 ≠ 1) = true
              · rw [ite_eq_left hb, ite_eq_left hb]
              · rw [ite_eq_right hb, ite_eq_right hb]; exact hE _ _ L (by omega) (by omega)
            · rw [ite_eq_right hev, ite_eq_right hev]
              by_cases hb : (c < 1 || c % 2 ≠ 1 || b < 3 || b % 2 ≠ 1) = true
              · rw [ite_eq_left hb, ite_eq_left hb]
              · rw [ite_eq_right hb, ite_eq_right hb]
                have hdR1 : 1 ≤ dR := by omega
                have hp_le := lMeasure_peelZeroL_le L
                by_cases hodd : (dR + (peelZeroL L).1 + 3) % 2 = 1
                · rw [ite_eq_left hodd, ite_eq_left hodd]
                  exact ihD 0 _ _ _ (by omega) (by omega)
                · rw [ite_eq_right hodd, ite_eq_right hodd]
                  cases hp2L : (peelZeroL L).2 with
                  | nil => rfl
                  | cons g gs =>
                      dsimp only; rw [← hp2L]
                      exact ihE _ _ _ (by omega) (by omega)
      exact ⟨hD, hE, hF⟩

private theorem okDlFuel_indep (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    {af1 af2 dR c b : ℕ} {L : List (TokL × ℕ)}
    (h1 : dR + lMeasure L < af1) (h2 : dR + lMeasure L < af2) :
    okDlFuel fnBr af1 dR c b L = okDlFuel fnBr af2 dR c b L :=
  (okStepFuel_indep fnBr af1 af2).1 dR c b L h1 h2

private theorem okAl0EFuel_indep (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    {af1 af2 c b : ℕ} {L : List (TokL × ℕ)}
    (h1 : lMeasure L < af1) (h2 : lMeasure L < af2) :
    okAl0EFuel fnBr af1 c b L = okAl0EFuel fnBr af2 c b L :=
  (okStepFuel_indep fnBr af1 af2).2.1 c b L h1 h2

private theorem okAl0FuelFrom_indep (fnBr : ℕ → ℕ → List (TokL × ℕ) → Bool)
    {af1 af2 dR : ℕ} {e : Bool} {c b : ℕ} {L : List (TokL × ℕ)}
    (h1 : dR + lMeasure L < af1) (h2 : dR + lMeasure L < af2) :
    okAl0FuelFrom fnBr af1 dR e c b L = okAl0FuelFrom fnBr af2 dR e c b L :=
  (okStepFuel_indep fnBr af1 af2).2.2 dR e c b L h1 h2

private theorem okBr_eq (c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) :
    okBr c b L ar =
      if c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1 then false
      else if c = 1 then
        let M := (b - 1) / 2
        okDl 0 ((2 ^ M) - 1) b L ar
      else
        okAl0E (c - 2) b L ar := rfl

private theorem okAl0E_eq (c_al b_al : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) :
    okAl0E c_al b_al L ar =
      if c_al < 1 || c_al % 2 ≠ 1 || b_al < 5 || b_al % 2 ≠ 1 then false
      else
        let p := peelZeroL L
        if c_al = 1 then
          let M := (b_al - 1) / 2
          let c1 := (2 ^ (M + 1)) - 1
          let b1 := b_al + 2
          if p.1 = 0 then
            match L with
            | [] => okDl 0 (c1 - 2) b1 [] ar
            | _ :: _ => okAl0E c1 b1 p.2 ar
          else if p.1 = 1 then
            okDl 0 c1 b1 p.2 ar
          else if p.1 = 2 then
            let c2 := (2 ^ (M + 2)) - 1
            let b2 := b_al + 4
            match p.2 with
            | [] => okDl 0 (c2 - 2) b2 [] ar
            | g :: gs => okAl0E c2 b2 (g :: gs) ar
          else false
        else
          if p.1 = 0 then
            okDl 0 (c_al - 2) b_al p.2 ar
          else if p.1 = 1 then
            let c1 := 2 * c_al - 3
            let b1 := b_al + 2
            match p.2 with
            | [] => okDl 0 (c1 - 2) b1 [] ar
            | g :: gs => okAl0E c1 b1 (g :: gs) ar
          else if p.1 = 2 then
            okDl 0 (2 * c_al - 3) (b_al + 2) p.2 ar
          else false := by
  conv_lhs => unfold okAl0E okAl0EAr; rw [okAl0EFuel_succ]
  by_cases hbad : (c_al < 1 || c_al % 2 ≠ 1 || b_al < 5 || b_al % 2 ≠ 1) = true
  · rw [ite_eq_left hbad, ite_eq_left hbad]
  · rw [ite_eq_right hbad, ite_eq_right hbad]
    have hnil : ∀ c' b', okDlNil (fnBrOfAr ar) 0 c' b' = okDl 0 c' b' [] ar :=
      fun c' b' => okDlNil_eq_okDlFuel (fnBrOfAr ar) 1 0 c' b' (by omega)
    have hE_lt : ∀ c' b', L ≠ [] →
        okAl0EFuel (fnBrOfAr ar) (lMeasure L) c' b' (peelZeroL L).2 =
        okAl0E c' b' (peelZeroL L).2 ar := by
      intro c' b' hne
      have hlt := lMeasure_peelZeroL_lt hne
      exact okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by omega)
    have hD_lt : ∀ c' b', L ≠ [] →
        okDlFuel (fnBrOfAr ar) (lMeasure L) 0 c' b' (peelZeroL L).2 =
        okDl 0 c' b' (peelZeroL L).2 ar := by
      intro c' b' hne
      have hlt := lMeasure_peelZeroL_lt hne
      exact okDlFuel_indep (fnBrOfAr ar) (by omega) (by omega)
    by_cases hc1 : c_al = 1
    · rw [ite_eq_left hc1, ite_eq_left hc1]
      by_cases hp0 : (peelZeroL L).1 = 0
      · rw [ite_eq_left hp0, ite_eq_left hp0]
        cases hL : L with
        | nil => dsimp only; exact hnil _ _
        | cons f r =>
            dsimp only; rw [← hL]
            exact hE_lt _ _ (by rw [hL]; intro h; nomatch h)
      · rw [ite_eq_right hp0, ite_eq_right hp0]
        have hne := peelZeroL_ne_nil_of_fst_ne_zero hp0
        by_cases hp1 : (peelZeroL L).1 = 1
        · rw [ite_eq_left hp1, ite_eq_left hp1]; exact hD_lt _ _ hne
        · rw [ite_eq_right hp1, ite_eq_right hp1]
          by_cases hp2 : (peelZeroL L).1 = 2
          · rw [ite_eq_left hp2, ite_eq_left hp2]
            cases hp2L : (peelZeroL L).2 with
            | nil => dsimp only; exact hnil _ _
            | cons g gs => dsimp only; rw [← hp2L]; exact hE_lt _ _ hne
          · rw [ite_eq_right hp2, ite_eq_right hp2]
    · rw [ite_eq_right hc1, ite_eq_right hc1]
      by_cases hp0 : (peelZeroL L).1 = 0
      · rw [ite_eq_left hp0, ite_eq_left hp0]
        cases hL : L with
        | nil => dsimp only [peelZeroL]; exact hnil _ _
        | cons f r =>
            dsimp only; rw [← hL]
            exact hD_lt _ _ (by rw [hL]; intro h; nomatch h)
      · rw [ite_eq_right hp0, ite_eq_right hp0]
        have hne := peelZeroL_ne_nil_of_fst_ne_zero hp0
        by_cases hp1 : (peelZeroL L).1 = 1
        · rw [ite_eq_left hp1, ite_eq_left hp1]
          cases hp2L : (peelZeroL L).2 with
          | nil => dsimp only; exact hnil _ _
          | cons g gs => dsimp only; rw [← hp2L]; exact hE_lt _ _ hne
        · rw [ite_eq_right hp1, ite_eq_right hp1]
          by_cases hp2 : (peelZeroL L).1 = 2
          · rw [ite_eq_left hp2, ite_eq_left hp2]; exact hD_lt _ _ hne
          · rw [ite_eq_right hp2, ite_eq_right hp2]

private theorem okAl0E_nil_of_gt1 {c_al b_al ar : ℕ}
    (hc3 : 3 ≤ c_al) (hcodd : c_al % 2 = 1) (hb5 : 5 ≤ b_al) (hbodd : b_al % 2 = 1) :
    okAl0E c_al b_al [] ar = okDl 0 (c_al - 2) b_al [] ar := by
  rw [okAl0E_eq]
  have hbad : (c_al < 1 || c_al % 2 ≠ 1 || b_al < 5 || b_al % 2 ≠ 1) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
  simp [peelZeroL]

private theorem okAl0_eq (dR : ℕ) (xs_empty : Bool) (c_xs b_xs : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) :
    okAl0 dR xs_empty c_xs b_xs L ar =
      if xs_empty then
        if dR % 2 ≠ 1 || dR + 2 < 5 then false
        else okAl0E 1 (dR + 2) L ar
      else if dR % 2 = 0 then
        if c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1 then false
        else okAl0E ((2 ^ (dR / 2 + 1)) * c_xs + 1) (b_xs + dR + 2) L ar
      else
        if c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1 then false
        else
          let p := peelZeroL L
          let m_ones := dR + p.1 + 3
          let q := m_ones / 2
          let cn := (2 ^ q) * c_xs - 1
          let bn := b_xs + 2 * q
          if m_ones % 2 = 1 then
            okDl 0 cn bn p.2 ar
          else
            okAl0E cn bn p.2 ar := by
  conv_lhs => unfold okAl0 okAl0Ar; rw [okAl0FuelFrom_succ]
  cases xs_empty with
  | true =>
      simp only [ite_true]
      by_cases hb : (dR % 2 ≠ 1 || dR + 2 < 5) = true
      · rw [ite_eq_left hb, ite_eq_left hb]
      · rw [ite_eq_right hb, ite_eq_right hb]
        exact okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by omega)
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases hev : dR % 2 = 0
      · rw [ite_eq_left hev, ite_eq_left hev]
        by_cases hb : (c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1) = true
        · rw [ite_eq_left hb, ite_eq_left hb]
        · rw [ite_eq_right hb, ite_eq_right hb]
          exact okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by omega)
      · rw [ite_eq_right hev, ite_eq_right hev]
        by_cases hb : (c_xs < 1 || c_xs % 2 ≠ 1 || b_xs < 3 || b_xs % 2 ≠ 1) = true
        · rw [ite_eq_left hb, ite_eq_left hb]
        · rw [ite_eq_right hb, ite_eq_right hb]
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb
          have hdR1 : 1 ≤ dR := by omega
          have hp_le := lMeasure_peelZeroL_le L
          by_cases hodd : (dR + (peelZeroL L).1 + 3) % 2 = 1
          · rw [ite_eq_left hodd, ite_eq_left hodd]
            exact okDlFuel_indep (fnBrOfAr ar) (by omega) (by omega)
          · rw [ite_eq_right hodd, ite_eq_right hodd]
            cases hp2L : (peelZeroL L).2 with
            | nil =>
                dsimp only
                rw [okDlNil_eq_okDlFuel (fnBrOfAr ar) 1 0 _ _ (by omega)]
                set q := (dR + (peelZeroL L).1 + 3) / 2
                have hq2 : 2 ≤ q := by omega
                have h2q : 4 ≤ 2 ^ q := by
                  calc 4 = 2 ^ 2 := rfl
                    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq2
                have hcn3 : 3 ≤ (2 ^ q) * c_xs - 1 := by
                  have := Nat.mul_le_mul h2q (show 1 ≤ c_xs by omega)
                  omega
                have hcn_odd : ((2 ^ q) * c_xs - 1) % 2 = 1 := by
                  have h2 : 2 ^ q = 2 * 2 ^ (q - 1) := by
                    conv_lhs => rw [show q = (q - 1) + 1 by omega]
                    rw [Nat.pow_succ']
                  rw [h2, Nat.mul_assoc]
                  have hpos : 1 ≤ 2 ^ (q - 1) * c_xs :=
                    Nat.mul_le_mul (Nat.one_le_pow _ 2 (by decide)) (show 1 ≤ c_xs by omega)
                  omega
                exact (okAl0E_nil_of_gt1 hcn3 hcn_odd (by omega) (by omega)).symm
            | cons g gs =>
                dsimp only; rw [← hp2L]
                exact okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by omega)

private theorem okDl_eq (dR c b : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) :
    okDl dR c b L ar =
      if c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1 then false
      else
        let k := dR / 3
        match L with
        | [] =>
            if okEmptyCore dR c b then true
            else if 1 ≤ ar && (c = 1 || c = 3) && decide (2 * k + 3 ≤ b) then
              okBr c b (pushZerosL (dR + 2) [(.W01, 0)]) (ar - 1)
            else if decide (5 ≤ c) && decide (2 * k + 3 ≤ b) then
              okDlC (fnBrOfAr ar) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
                (fun _ _ _ => false) ((c - 4) / 4 + 1) 0 (c - 4) b
                (pushZerosL (dR + 1) [(.W01, 0)])
            else false
        | (.W001, d0) :: rest =>
            okDl (dR + 3 * d0 + 3) c b rest ar
        | (.D0011, _) :: rest =>
            okAl0 (dR + 3) false c b rest ar
        | (.D011, _) :: rest =>
            let m_ones := dR + 4
            let q := m_ones / 2
            let cn := (2 ^ q) * c - 1
            let bn := b + 2 * q
            if m_ones % 2 = 1 then okDl 0 cn bn rest ar
            else okAl0E cn bn rest ar
        | (.W01, _) :: rest =>
            let p1 := peelZeroL rest
            if p1.1 ≠ 0 then true
            else
              let p2 := peelZeroL p1.2
              if p2.1 = 0 then
                let p3 := peelZeroL p2.2
                if p3.1 = 0 then okDl (dR + 5) c b p3.2 ar
                else if p3.1 = 1 then okAl0 (dR + 5) false c b p3.2 ar
                else false
              else if p2.1 = 1 || p2.1 = 2 then
                let Lnext := if p2.1 = 1 then bumpZeroL p2.2 else (.W01, 0) :: p2.2
                let m_ones := dR + 5
                let q := m_ones / 2
                let cn := (2 ^ q) * c - 1
                let bn := b + 2 * q
                if m_ones % 2 = 1 then okDl 0 cn bn Lnext ar
                else okAl0E cn bn Lnext ar
              else false
        | (.Z00, d0) :: rest =>
            match rest with
            | [] => false
            | g :: gs =>
                if dR % 3 = 0 && okAll2Shortcut k c b ((.Z00, d0) :: g :: gs) then true
                else if c = 1 || c = 3 then
                  if 1 ≤ ar && decide (2 * k + 3 ≤ b) then
                    let p := peelZeroL (g :: gs)
                    if p.1 = 0 then
                      okBr c b (pushZerosL (dR + 2) ((.W01, 0) :: p.2)) (ar - 1)
                    else if p.1 = 1 then
                      okBr c b (pushZerosL (dR + 2) ((.D011, 0) :: p.2)) (ar - 1)
                    else false
                  else false
                else if decide (5 ≤ c) && decide (2 * k + 3 ≤ b) then
                  let p := peelZeroL (g :: gs)
                  if p.1 = 0 then
                    okDl 0 (c - 4) b (pushZerosL (dR + 1) ((.W01, 0) :: p.2)) ar
                  else if p.1 = 1 then
                    okDl 0 (c - 4) b (pushZerosL (dR + 1) ((.D011, 0) :: p.2)) ar
                  else false
                else false := by
  conv_lhs => unfold okDl okDlAr; rw [okDlFuel_succ, okDlC, okDlOnes]
  by_cases hbad : (c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1) = true
  · rw [ite_eq_left hbad, ite_eq_left hbad]
  · rw [ite_eq_right hbad, ite_eq_right hbad]
    cases L with
    | nil =>
        dsimp only
        by_cases hcore : okEmptyCore dR c b = true
        · rw [ite_eq_left hcore, ite_eq_left hcore]
        · rw [ite_eq_right hcore, ite_eq_right hcore]
          by_cases hc13 : ((c = 1 || c = 3) && decide (2 * (dR / 3) + 3 ≤ b)) = true
          · rw [ite_eq_left hc13]
            cases ar with
            | zero =>
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc13
                have h5 : ¬(5 ≤ c) := by omega
                simp [fnBrOfAr, h5]
            | succ ar' =>
                have hcond : (decide (1 ≤ ar' + 1) && (c = 1 || c = 3)
                  && decide (2 * (dR / 3) + 3 ≤ b)) = true := by
                  simp only [Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq] at hc13 ⊢
                  exact ⟨by omega, hc13⟩
                rw [ite_eq_left hcond]; rfl
          · rw [ite_eq_right hc13]
            have hcond : (decide (1 ≤ ar) && (c = 1 || c = 3) && decide (2 * (dR / 3) + 3 ≤ b))
              = false := by
              rw [Bool.and_assoc, Bool.eq_false_iff.mpr hc13, Bool.and_false]
            rw [ite_eq_right (Bool.eq_false_iff.mp hcond)]
            by_cases hc5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
            · rw [ite_eq_left hc5, ite_eq_left hc5]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
              exact okDlC_congr_indep (fnBrOfAr ar)
                (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
                (fun _ _ _ => false) (fun _ _ _ => false)
                (fun _ _ _ => false) (fun _ _ _ => false)
                (c / 4) ((c - 4) / 4 + 1) 0 (c - 4) b _ (by omega) (by omega)
                (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
            · rw [ite_eq_right hc5, ite_eq_right hc5]
    | cons f rest =>
        rcases f with ⟨t, d0⟩
        cases t with
        | W001 =>
            dsimp only
            conv_rhs => unfold okDl okDlAr; rw [okDlFuel_succ, okDlC]
            have hl : dR + 3 * d0 + 3 + lMeasure rest = dR + lMeasure ((.W001, d0) :: rest) := by
              simp [lMeasure]; omega
            rw [hl]
            exact okDlOnes_congr_indep (fnBrOfAr ar) _ _ _ _ _ _ _ _ _ _
              (onesL ((.W001, d0) :: rest)) (onesL rest + 1) (dR + 3 * d0 + 3) c b rest
              (by simp [onesL]) (by omega)
              (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
              (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        | D0011 =>
            dsimp only
            exact okAl0FuelFrom_indep (fnBrOfAr ar) (by simp [lMeasure]; omega) (by omega)
        | D011 =>
            dsimp only
            by_cases hodd : (dR + 4) % 2 = 1
            · rw [ite_eq_left hodd, ite_eq_left hodd]
              exact okDlFuel_indep (fnBrOfAr ar) (by simp [lMeasure]; omega) (by omega)
            · rw [ite_eq_right hodd, ite_eq_right hodd]
              exact okAl0EFuel_indep (fnBrOfAr ar) (by simp [lMeasure]; omega) (by omega)
        | W01 =>
            dsimp only
            by_cases hp1 : (peelZeroL rest).1 ≠ 0
            · rw [ite_eq_left hp1, ite_eq_left hp1]
            · rw [ite_eq_right hp1, ite_eq_right hp1]
              have hp1_0 : (peelZeroL rest).1 = 0 := by omega
              by_cases hp2 : (peelZeroL (peelZeroL rest).2).1 = 0
              · rw [ite_eq_left hp2, ite_eq_left hp2]
                by_cases hp3 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 0
                · rw [ite_eq_left hp3, ite_eq_left hp3]
                  set L3 := (peelZeroL (peelZeroL (peelZeroL rest).2).2).2
                  have hones3 : onesL L3 = onesL rest := by
                    dsimp only [L3]
                    rw [onesL_peelZeroL_eq0 hp3, onesL_peelZeroL_eq0 hp2, onesL_peelZeroL_eq0 hp1_0]
                  conv_rhs => unfold okDl okDlAr; rw [okDlFuel_succ, okDlC]
                  cases hL3 : L3 with
                  | nil =>
                      exact okDlOnes_nil_indep (fnBrOfAr ar) _ _ _ _ _ _ _ _ _ _
                        (onesL ((.W01, d0) :: rest)) 1 (dR + 5) c b
                        (by simp [onesL]) (by decide)
                        (fun _ _ _ _ => rfl)
                  | cons g3 gs3 =>
                      have hne2 : (peelZeroL (peelZeroL rest).2).2 ≠ [] :=
                        peelZeroL_ne_nil_of_snd_ne_nil (by
                          rw [show (peelZeroL _).2 = L3 from rfl, hL3]; intro h; nomatch h)
                      have hne1 : (peelZeroL rest).2 ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne2
                      have hne0 : rest ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne1
                      have hlt3 := lMeasure_peelZeroL_lt hne2
                      have hlt2 := lMeasure_peelZeroL_lt hne1
                      have hlt1 := lMeasure_peelZeroL_lt hne0
                      have hl3 : (dR + 5) + lMeasure (g3 :: gs3) ≤ dR
                        + lMeasure ((.W01, d0) :: rest) := by
                        rw [← hL3]; dsimp only [L3]; simp [lMeasure]; omega
                      exact okDlOnes_congr_indep (fnBrOfAr ar) _ _ _ _ _ _ _ _ _ _
                        (onesL ((.W01, d0) :: rest)) (onesL (g3 :: gs3) + 1) (dR + 5) c b
                          (g3 :: gs3)
                        (by rw [← hL3, hones3]; simp [onesL]) (by omega)
                        (fun dR' e' c' b' L' hlt => okAl0FuelFrom_indep (fnBrOfAr ar) (by omega) (by
                          omega))
                        (fun c' b' L' hlt => okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by omega))
                        (fun c' b' L' hlt => okDlFuel_indep (fnBrOfAr ar) (by omega) (by omega))
                        (fun c' b' L' hc' hle =>
                          okDlC_congr_indep (fnBrOfAr ar) _ _ _ _ _ _ (c / 4) (c / 4) 0 c' b' L'
                            (by omega) (by omega)
                            (fun dR'' e'' c'' b'' L'' hlt => okAl0FuelFrom_indep (fnBrOfAr ar) (by
                              omega) (by omega))
                            (fun c'' b'' L'' hlt => okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by
                              omega))
                            (fun c'' b'' L'' hlt => okDlFuel_indep (fnBrOfAr ar) (by omega) (by
                              omega)))
                        (fun _ _ _ _ => rfl)
                · rw [ite_eq_right hp3, ite_eq_right hp3]
                  by_cases hp31 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 1
                  · rw [ite_eq_left hp31, ite_eq_left hp31]
                    have hne2 : (peelZeroL (peelZeroL rest).2).2 ≠ [] :=
                      peelZeroL_ne_nil_of_fst_ne_zero (by omega)
                    have hne1 : (peelZeroL rest).2 ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne2
                    have hne0 : rest ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne1
                    have hlt3 := lMeasure_peelZeroL_eq1 hp31
                    have hlt2 := lMeasure_peelZeroL_lt hne1
                    have hlt1 := lMeasure_peelZeroL_lt hne0
                    exact okAl0FuelFrom_indep (fnBrOfAr ar) (by simp [lMeasure]; omega) (by omega)
                  · rw [ite_eq_right hp31, ite_eq_right hp31]
              · rw [ite_eq_right hp2, ite_eq_right hp2]
                by_cases hp212 : ((peelZeroL (peelZeroL rest).2).1 = 1 ||
                    (peelZeroL (peelZeroL rest).2).1 = 2) = true
                · rw [ite_eq_left hp212, ite_eq_left hp212]
                  have hne1 : (peelZeroL rest).2 ≠ [] := peelZeroL_ne_nil_of_fst_ne_zero hp2
                  have hne0 : rest ≠ [] := peelZeroL_ne_nil_of_snd_ne_nil hne1
                  have hlt1 := lMeasure_peelZeroL_lt hne0
                  have hLnext : lMeasure (if (peelZeroL (peelZeroL rest).2).1 = 1
                      then bumpZeroL (peelZeroL (peelZeroL rest).2).2
                      else (.W01, 0) :: (peelZeroL (peelZeroL rest).2).2) <
                      dR + lMeasure ((.W01, d0) :: rest) := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp212
                    rcases hp212 with h1 | h2
                    · rw [ite_eq_left h1]
                      have hbm := lMeasure_bumpZeroL_le (peelZeroL (peelZeroL rest).2).2
                      have heq1 := lMeasure_peelZeroL_eq1 h1
                      simp [lMeasure]; omega
                    · rw [ite_eq_right (by omega)]
                      have heq2 := lMeasure_peelZeroL_eq2 h2
                      simp [lMeasure]; omega
                  by_cases hodd : (dR + 5) % 2 = 1
                  · rw [ite_eq_left hodd, ite_eq_left hodd]
                    exact okDlFuel_indep (fnBrOfAr ar) (by omega) (by omega)
                  · rw [ite_eq_right hodd, ite_eq_right hodd]
                    exact okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by omega)
                · rw [ite_eq_right hp212, ite_eq_right hp212]
        | Z00 =>
            cases rest with
            | nil => rfl
            | cons g gs =>
                dsimp only
                by_cases hsh : (dR % 3 = 0 && okAll2Shortcut (dR / 3) c b ((.Z00, d0) :: g :: gs))
                  = true
                · rw [ite_eq_left hsh, ite_eq_left hsh]
                · rw [ite_eq_right hsh, ite_eq_right hsh]
                  by_cases hc13 : (c = 1 || c = 3 : Bool) = true
                  · rw [ite_eq_left hc13, ite_eq_left hc13]
                    cases ar <;> simp [fnBrOfAr, okBr]
                  · rw [ite_eq_right hc13, ite_eq_right hc13]
                    by_cases hc5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
                    · rw [ite_eq_left hc5, ite_eq_left hc5]
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
                      by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
                      · rw [ite_eq_left hp0, ite_eq_left hp0]
                        have hp_lt := lMeasure_peelZeroL_lt (L := g :: gs) (fun hc => nomatch hc)
                        have hpush := lMeasure_pushZerosL_le (dR + 1)
                          ((.W01, 0) :: (peelZeroL (g :: gs)).2)
                        have hle : lMeasure (pushZerosL (dR + 1) ((.W01, 0)
                          :: (peelZeroL (g :: gs)).2)) ≤
                            dR + lMeasure ((.Z00, d0) :: g :: gs) := by
                          simp [lMeasure] at hpush ⊢; omega
                        conv_rhs => unfold okDl okDlAr; rw [okDlFuel_succ]
                        exact okDlC_congr_indep (fnBrOfAr ar) _ _ _ _ _ _
                          (c / 4) ((c - 4) / 4 + 1) 0 (c - 4) b _ (by omega) (by omega)
                          (fun dR'' e'' c'' b'' L'' hlt => okAl0FuelFrom_indep (fnBrOfAr ar) (by
                            omega) (by omega))
                          (fun c'' b'' L'' hlt => okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by
                            omega))
                          (fun c'' b'' L'' hlt => okDlFuel_indep (fnBrOfAr ar) (by omega) (by
                            omega))
                      · rw [ite_eq_right hp0, ite_eq_right hp0]
                        by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
                        · rw [ite_eq_left hp1, ite_eq_left hp1]
                          have hp_eq1 := lMeasure_peelZeroL_eq1 hp1
                          have hpush := lMeasure_pushZerosL_le (dR + 1)
                            ((.D011, 0) :: (peelZeroL (g :: gs)).2)
                          have hle : lMeasure (pushZerosL (dR + 1)
                            ((.D011, 0) :: (peelZeroL (g :: gs)).2)) ≤
                              dR + lMeasure ((.Z00, d0) :: g :: gs) := by
                            simp [lMeasure] at hpush ⊢; omega
                          conv_rhs => unfold okDl okDlAr; rw [okDlFuel_succ]
                          exact okDlC_congr_indep (fnBrOfAr ar) _ _ _ _ _ _
                            (c / 4) ((c - 4) / 4 + 1) 0 (c - 4) b _ (by omega) (by omega)
                            (fun dR'' e'' c'' b'' L'' hlt => okAl0FuelFrom_indep (fnBrOfAr ar) (by
                              omega) (by omega))
                            (fun c'' b'' L'' hlt => okAl0EFuel_indep (fnBrOfAr ar) (by omega) (by
                              omega))
                            (fun c'' b'' L'' hlt => okDlFuel_indep (fnBrOfAr ar) (by omega) (by
                              omega))
                        · rw [ite_eq_right hp1, ite_eq_right hp1]
                    · rw [ite_eq_right hc5, ite_eq_right hc5]

private theorem okDlOnes_mono
    {fnBr1 fnBr2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fnAl0_1 fnAl0_2 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fnAl0E_1 fnAl0E_2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fnDl0_1 fnDl0_2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fnZ_1 fnZ_2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fnZ0_1 fnZ0_2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    (hBr : ∀ c b L, fnBr1 c b L = true → fnBr2 c b L = true)
    (hAl0 : ∀ dR e c b L, fnAl0_1 dR e c b L = true → fnAl0_2 dR e c b L = true)
    (hAl0E : ∀ c b L, fnAl0E_1 c b L = true → fnAl0E_2 c b L = true)
    (hDl0 : ∀ c b L, fnDl0_1 c b L = true → fnDl0_2 c b L = true)
    (hZ : ∀ c b L, fnZ_1 c b L = true → fnZ_2 c b L = true)
    (hZ0 : ∀ c b L, fnZ0_1 c b L = true → fnZ0_2 c b L = true) :
    ∀ (o dR c b : ℕ) (L : List (TokL × ℕ)),
      okDlOnes fnBr1 fnAl0_1 fnAl0E_1 fnDl0_1 fnZ_1 fnZ0_1 o dR c b L = true →
      okDlOnes fnBr2 fnAl0_2 fnAl0E_2 fnDl0_2 fnZ_2 fnZ0_2 o dR c b L = true
  | 0, _, _, _, _, h => nomatch h
  | o + 1, dR, c, b, L, h => by
      dsimp only [okDlOnes] at h ⊢
      by_cases hbad : (c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1) = true
      · rw [ite_eq_left hbad] at h; nomatch h
      · rw [ite_eq_right hbad] at h ⊢
        cases L with
        | nil =>
            dsimp only at h ⊢
            by_cases hcore : okEmptyCore dR c b = true
            · rw [ite_eq_left hcore]
            · rw [ite_eq_right hcore] at h ⊢
              by_cases hc13 : ((c = 1 || c = 3) && decide (2 * (dR / 3) + 3 ≤ b)) = true
              · rw [ite_eq_left hc13] at h ⊢; exact hBr _ _ _ h
              · rw [ite_eq_right hc13] at h ⊢
                by_cases hc5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
                · rw [ite_eq_left hc5] at h ⊢; exact hZ0 _ _ _ h
                · rw [ite_eq_right hc5] at h; nomatch h
        | cons f rest =>
            rcases f with ⟨t, d0⟩
            cases t with
            | W001 => exact okDlOnes_mono hBr hAl0 hAl0E hDl0 hZ hZ0 o _ c b rest h
            | D0011 => exact hAl0 _ _ _ _ _ h
            | D011 =>
                dsimp only at h ⊢
                by_cases hodd : (dR + 4) % 2 = 1
                · rw [ite_eq_left hodd] at h ⊢; exact hDl0 _ _ _ h
                · rw [ite_eq_right hodd] at h ⊢; exact hAl0E _ _ _ h
            | W01 =>
                dsimp only at h ⊢
                by_cases hp1 : (peelZeroL rest).1 ≠ 0
                · rw [ite_eq_left hp1]
                · rw [ite_eq_right hp1] at h ⊢
                  by_cases hp2 : (peelZeroL (peelZeroL rest).2).1 = 0
                  · rw [ite_eq_left hp2] at h ⊢
                    by_cases hp3 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 0
                    · rw [ite_eq_left hp3] at h ⊢
                      exact okDlOnes_mono hBr hAl0 hAl0E hDl0 hZ hZ0 o _ c b _ h
                    · rw [ite_eq_right hp3] at h ⊢
                      by_cases hp31 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 1
                      · rw [ite_eq_left hp31] at h ⊢; exact hAl0 _ _ _ _ _ h
                      · rw [ite_eq_right hp31] at h; nomatch h
                  · rw [ite_eq_right hp2] at h ⊢
                    by_cases hp212 : ((peelZeroL (peelZeroL rest).2).1 = 1 ||
                        (peelZeroL (peelZeroL rest).2).1 = 2) = true
                    · rw [ite_eq_left hp212] at h ⊢
                      by_cases hodd : (dR + 5) % 2 = 1
                      · rw [ite_eq_left hodd] at h ⊢; exact hDl0 _ _ _ h
                      · rw [ite_eq_right hodd] at h ⊢; exact hAl0E _ _ _ h
                    · rw [ite_eq_right hp212] at h; nomatch h
            | Z00 =>
                cases rest with
                | nil => exact h
                | cons g gs =>
                    dsimp only at h ⊢
                    by_cases hsh : (dR % 3 = 0 && okAll2Shortcut (dR / 3) c b
                      ((.Z00, d0) :: g :: gs)) = true
                    · rw [ite_eq_left hsh]
                    · rw [ite_eq_right hsh] at h ⊢
                      by_cases hc13 : (c = 1 || c = 3 : Bool) = true
                      · rw [ite_eq_left hc13] at h ⊢
                        by_cases hb : decide (2 * (dR / 3) + 3 ≤ b) = true
                        · rw [ite_eq_left hb] at h ⊢
                          by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
                          · rw [ite_eq_left hp0] at h ⊢; exact hBr _ _ _ h
                          · rw [ite_eq_right hp0] at h ⊢
                            by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
                            · rw [ite_eq_left hp1] at h ⊢; exact hBr _ _ _ h
                            · rw [ite_eq_right hp1] at h; nomatch h
                        · rw [ite_eq_right hb] at h; nomatch h
                      · rw [ite_eq_right hc13] at h ⊢
                        by_cases hc5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
                        · rw [ite_eq_left hc5] at h ⊢
                          by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
                          · rw [ite_eq_left hp0] at h ⊢; exact hZ _ _ _ h
                          · rw [ite_eq_right hp0] at h ⊢
                            by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
                            · rw [ite_eq_left hp1] at h ⊢; exact hZ _ _ _ h
                            · rw [ite_eq_right hp1] at h; nomatch h
                        · rw [ite_eq_right hc5] at h; nomatch h

private theorem okDlC_mono
    {fnBr1 fnBr2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fnAl0_1 fnAl0_2 : ℕ → Bool → ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fnAl0E_1 fnAl0E_2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    {fnDl0_1 fnDl0_2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    (hBr : ∀ c b L, fnBr1 c b L = true → fnBr2 c b L = true)
    (hAl0 : ∀ dR e c b L, fnAl0_1 dR e c b L = true → fnAl0_2 dR e c b L = true)
    (hAl0E : ∀ c b L, fnAl0E_1 c b L = true → fnAl0E_2 c b L = true)
    (hDl0 : ∀ c b L, fnDl0_1 c b L = true → fnDl0_2 c b L = true) :
    ∀ (cf dR c b : ℕ) (L : List (TokL × ℕ)),
      okDlC fnBr1 fnAl0_1 fnAl0E_1 fnDl0_1 cf dR c b L = true →
      okDlC fnBr2 fnAl0_2 fnAl0E_2 fnDl0_2 cf dR c b L = true
  | 0, _, _, _, _, h => nomatch h
  | cf + 1, dR, c, b, L, h =>
      okDlOnes_mono hBr hAl0 hAl0E hDl0
        (fun c' b' L' h' => okDlC_mono hBr hAl0 hAl0E hDl0 cf 0 c' b' L' h')
        (fun c' b' L' h' =>
          okDlC_mono (fnAl0_1 := fun _ _ _ _ _ => false) (fnAl0_2 := fun _ _ _ _ _ => false)
            (fnAl0E_1 := fun _ _ _ => false) (fnAl0E_2 := fun _ _ _ => false)
            (fnDl0_1 := fun _ _ _ => false) (fnDl0_2 := fun _ _ _ => false)
            hBr (fun _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) cf 0 c' b' L' h')
        (onesL L + 1) dR c b L h

private theorem okStepFuel_mono_fnBr
    {fnBr1 fnBr2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    (hBr : ∀ c b L, fnBr1 c b L = true → fnBr2 c b L = true) :
    ∀ (af : ℕ),
      (∀ dR c b L, okDlFuel fnBr1 af dR c b L = true → okDlFuel fnBr2 af dR c b L = true) ∧
      (∀ c b L, okAl0EFuel fnBr1 af c b L = true → okAl0EFuel fnBr2 af c b L = true) ∧
      (∀ dR e c b L, okAl0FuelFrom fnBr1 af dR e c b L = true →
        okAl0FuelFrom fnBr2 af dR e c b L = true)
  | 0 =>
      ⟨(fun _ _ _ _ h => nomatch h),
       (fun _ _ _ h => nomatch h),
       (fun _ _ _ _ _ h => nomatch h)⟩
  | af + 1 => by
      rcases okStepFuel_mono_fnBr hBr af with ⟨ihD, ihE, ihF⟩
      have hD : ∀ dR c b L, okDlFuel fnBr1 (af + 1) dR c b L = true →
          okDlFuel fnBr2 (af + 1) dR c b L = true := by
        intro dR c b L h
        rw [okDlFuel_succ] at h ⊢
        exact okDlC_mono hBr ihF ihE (fun c' b' L' => ihD 0 c' b' L') (c / 4 + 1) dR c b L h
      have hNil : ∀ dR c b, okDlNil fnBr1 dR c b = true → okDlNil fnBr2 dR c b = true := by
        intro dR c b h
        dsimp only [okDlNil] at h ⊢
        exact okDlC_mono (fnAl0_1 := fun _ _ _ _ _ => false) (fnAl0_2 := fun _ _ _ _ _ => false)
          (fnAl0E_1 := fun _ _ _ => false) (fnAl0E_2 := fun _ _ _ => false)
          (fnDl0_1 := fun _ _ _ => false) (fnDl0_2 := fun _ _ _ => false)
          hBr (fun _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (c / 4 + 1) dR c b [] h
      have hE : ∀ c b L, okAl0EFuel fnBr1 (af + 1) c b L = true →
          okAl0EFuel fnBr2 (af + 1) c b L = true := by
        intro c b L h
        rw [okAl0EFuel_succ] at h ⊢
        by_cases hbad : (c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1) = true
        · rw [ite_eq_left hbad] at h; nomatch h
        · rw [ite_eq_right hbad] at h ⊢
          by_cases hc1 : c = 1
          · rw [ite_eq_left hc1] at h ⊢
            by_cases hp0 : (peelZeroL L).1 = 0
            · rw [ite_eq_left hp0] at h ⊢
              cases L with
              | nil => exact hNil _ _ _ h
              | cons f r => exact ihE _ _ _ h
            · rw [ite_eq_right hp0] at h ⊢
              by_cases hp1 : (peelZeroL L).1 = 1
              · rw [ite_eq_left hp1] at h ⊢; exact ihD _ _ _ _ h
              · rw [ite_eq_right hp1] at h ⊢
                by_cases hp2 : (peelZeroL L).1 = 2
                · rw [ite_eq_left hp2] at h ⊢
                  cases hp2L : (peelZeroL L).2 with
                  | nil => rw [hp2L] at h; exact hNil _ _ _ h
                  | cons g gs => rw [hp2L] at h; exact ihE _ _ _ h
                · rw [ite_eq_right hp2] at h; nomatch h
          · rw [ite_eq_right hc1] at h ⊢
            by_cases hp0 : (peelZeroL L).1 = 0
            · rw [ite_eq_left hp0] at h ⊢
              cases L with
              | nil => exact hNil _ _ _ h
              | cons f r => exact ihD _ _ _ _ h
            · rw [ite_eq_right hp0] at h ⊢
              by_cases hp1 : (peelZeroL L).1 = 1
              · rw [ite_eq_left hp1] at h ⊢
                cases hp2L : (peelZeroL L).2 with
                | nil => rw [hp2L] at h; exact hNil _ _ _ h
                | cons g gs => rw [hp2L] at h; exact ihE _ _ _ h
              · rw [ite_eq_right hp1] at h ⊢
                by_cases hp2 : (peelZeroL L).1 = 2
                · rw [ite_eq_left hp2] at h ⊢; exact ihD _ _ _ _ h
                · rw [ite_eq_right hp2] at h; nomatch h
      have hF : ∀ dR e c b L, okAl0FuelFrom fnBr1 (af + 1) dR e c b L = true →
          okAl0FuelFrom fnBr2 (af + 1) dR e c b L = true := by
        intro dR e c b L h
        rw [okAl0FuelFrom_succ] at h ⊢
        cases e with
        | true =>
            simp only [ite_true] at h ⊢
            by_cases hb : (dR % 2 ≠ 1 || dR + 2 < 5) = true
            · rw [ite_eq_left hb] at h; nomatch h
            · rw [ite_eq_right hb] at h ⊢; exact hE _ _ _ h
        | false =>
            simp only [Bool.false_eq_true, ite_false] at h ⊢
            by_cases hev : dR % 2 = 0
            · rw [ite_eq_left hev] at h ⊢
              by_cases hb : (c < 1 || c % 2 ≠ 1 || b < 3 || b % 2 ≠ 1) = true
              · rw [ite_eq_left hb] at h; nomatch h
              · rw [ite_eq_right hb] at h ⊢; exact hE _ _ _ h
            · rw [ite_eq_right hev] at h ⊢
              by_cases hb : (c < 1 || c % 2 ≠ 1 || b < 3 || b % 2 ≠ 1) = true
              · rw [ite_eq_left hb] at h; nomatch h
              · rw [ite_eq_right hb] at h ⊢
                by_cases hodd : (dR + (peelZeroL L).1 + 3) % 2 = 1
                · rw [ite_eq_left hodd] at h ⊢; exact ihD _ _ _ _ h
                · rw [ite_eq_right hodd] at h ⊢
                  cases hp2L : (peelZeroL L).2 with
                  | nil => rw [hp2L] at h; exact hNil _ _ _ h
                  | cons g gs => rw [hp2L] at h; exact ihE _ _ _ h
      exact ⟨hD, hE, hF⟩

private theorem okBrAr_mono {fnBr1 fnBr2 : ℕ → ℕ → List (TokL × ℕ) → Bool}
    (hBr : ∀ c b L, fnBr1 c b L = true → fnBr2 c b L = true)
    (c b : ℕ) (L : List (TokL × ℕ)) :
    okBrAr fnBr1 c b L = true → okBrAr fnBr2 c b L = true := by
  intro h
  dsimp only [okBrAr, okDlAr, okAl0EAr] at h ⊢
  by_cases hbad : (c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1) = true
  · rw [ite_eq_left hbad] at h; nomatch h
  · rw [ite_eq_right hbad] at h ⊢
    by_cases hc1 : c = 1
    · rw [ite_eq_left hc1] at h ⊢
      exact (okStepFuel_mono_fnBr hBr _).1 _ _ _ _ h
    · rw [ite_eq_right hc1] at h ⊢
      exact (okStepFuel_mono_fnBr hBr _).2.1 _ _ _ h

private theorem fnBrOfAr_step :
    ∀ (ar c b : ℕ) (L : List (TokL × ℕ)),
      fnBrOfAr ar c b L = true → fnBrOfAr (ar + 1) c b L = true
  | 0, _, _, _, h => nomatch h
  | ar + 1, c, b, L, h => okBrAr_mono (fnBrOfAr_step ar) c b L h

private theorem fnBrOfAr_mono {ar1 ar2 : ℕ} (hle : ar1 ≤ ar2) (c b : ℕ) (L : List (TokL × ℕ)) :
    fnBrOfAr ar1 c b L = true → fnBrOfAr ar2 c b L = true := by
  induction hle with
  | refl => exact id
  | step _ ih => exact fun h => fnBrOfAr_step _ c b L (ih h)

private theorem okBr_mono {ar1 ar2 : ℕ} (hle : ar1 ≤ ar2) {c b : ℕ} {L : List (TokL × ℕ)} :
    okBr c b L ar1 = true → okBr c b L ar2 = true :=
  okBrAr_mono (fnBrOfAr_mono hle) c b L

private theorem okDlC_false_le_okDl {ar c b : ℕ} {L : List (TokL × ℕ)}
    (h : okDlC (fnBrOfAr ar) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) (c / 4 + 1) 0 c b L = true) :
    okDl 0 c b L ar = true := by
  unfold okDl okDlAr; rw [okDlFuel_succ]
  exact okDlC_mono (fnAl0_1 := fun _ _ _ _ _ => false) (fnAl0E_1 := fun _ _ _ => false)
    (fnDl0_1 := fun _ _ _ => false)
    (fun _ _ _ => id) (fun _ _ _ _ _ h => nomatch h)
    (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (c / 4 + 1) 0 c b L h

-- ============================================================================
-- 3. Encoding Lemmas & Raw TM Step Soundness
-- ============================================================================

theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

private theorem evalCfg_mk_dl (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.DL, rL, rR, L, R⟩ = (eL L) <{{3}} (eR R) := by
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

private theorem step1_LR {q q' : Fin 6} {a w : Fin 2}
    (h : tm q a = some (some q', Stmt.write w Dir.right))
    (l r : ListBlank (Fin 2)) :
    (([a] +> l) <{{q}} r) [tm]⊢^{1} (([w] +> l) {{q'}}> r) :=
  step_headLeft_right h l r

private theorem pow_one_snoc (w : List (Fin 2)) (k : ℕ) (r : ListBlank (Fin 2)) :
    (w ^ k) +> (w +> r) = (w ^ (k + 1)) +> r := by
  rw [← append_assoc_blank, list_pow_append_one]

private theorem pow_add_blank (w : List (Fin 2)) (a b : ℕ) (r : ListBlank (Fin 2)) :
    (w ^ a) +> ((w ^ b) +> r) = (w ^ (a + b)) +> r := by
  rw [← append_assoc_blank, ← list_pow_split]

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

private theorem eR_peelO01 :
    ∀ (d : ℕ) (r : List (TokR × ℕ)), [0, 1] +> eR (peelO01 d r) = eR ((.O01, d) :: r)
  | 0, r => by simp [peelO01, eR, specR]
  | d + 1, r => by simp only [peelO01, eR_O01]; rfl

private theorem eR_O1_add1 (dR : ℕ) (xs : List (TokR × ℕ)) :
    ([1] : List (Fin 2)) +> eR ((.O1, dR) :: xs) = eR ((.O1, dR + 1) :: xs) := by
  rw [eR_O1, eR_O1]
  change ([1] : List (Fin 2)) ^ 1 +> _ = _
  rw [pow_add_blank [1] 1 (dR + 1) (eR xs), show 1 + (dR + 1) = dR + 1 + 1 by omega]

private theorem eR_O1_add3 (dR : ℕ) (xs : List (TokR × ℕ)) :
    ([1, 1, 1] : List (Fin 2)) +> eR ((.O1, dR) :: xs) = eR ((.O1, dR + 3) :: xs) := by
  rw [eR_O1, eR_O1, show ([1, 1, 1] : List (Fin 2)) = ([1] : List (Fin 2)) ^ 3 from rfl,
    pow_add_blank [1] 3 (dR + 1) (eR xs), show 3 + (dR + 1) = dR + 3 + 1 by omega]

private theorem eR_O1_add5 (dR : ℕ) (xs : List (TokR × ℕ)) :
    ([1, 1, 1, 1, 1] : List (Fin 2)) +> eR ((.O1, dR) :: xs) = eR ((.O1, dR + 5) :: xs) := by
  rw [eR_O1, eR_O1, show ([1, 1, 1, 1, 1] : List (Fin 2)) = ([1] : List (Fin 2)) ^ 5 from rfl,
    pow_add_blank [1] 5 (dR + 1) (eR xs), show 5 + (dR + 1) = dR + 5 + 1 by omega]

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
        step1_RR rfl l _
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

theorem walkPairsA :
    ∀ (q : ℕ) (l r : ListBlank (Fin 2)),
      ((([1] : List (Fin 2)) ^ (2 * q) +> l) <{{0}} r) [tm]⊢^{2 * q}
        (l <{{0}} (([0, 1] : List (Fin 2)) ^ q +> r))
  | 0, l, r => rfl
  | q + 1, l, r => by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      set l' := ([1] : List (Fin 2)) ^ (2 * q) +> l
      have s1 : (([1] +> ([1] +> l')) <{{0}} r) [tm]⊢^{1}
          (([1] +> l') <{{3}} ([1] +> r)) :=
        step1_LL rfl ([1] +> l') r
      have s2 : (([1] +> l') <{{3}} ([1] +> r)) [tm]⊢^{1}
          (l' <{{0}} ([0, 1] +> r)) :=
        step1_LL rfl l' ([1] +> r)
      have h1 : (([1, 1] +> l') <{{0}} r) [tm]⊢^{2}
          (l' <{{0}} ([0, 1] +> r)) :=
        multiStep_trans s1 s2
      have h2 := walkPairsA q l ([0, 1] +> r)
      rw [pow_one_snoc [0, 1] q r] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 2 + 2 * q = (2 * q + 1) + 1 by omega] at h12

theorem sweepDlW001 :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      ((([0, 0, 1] : List (Fin 2)) ^ k +> l) <{{3}} r) [tm]⊢^{3 * k}
        (l <{{3}} (([1] : List (Fin 2)) ^ (3 * k) +> r))
  | 0, l, r => rfl
  | k + 1, l, r => by
      set l' := ([0, 0, 1] : List (Fin 2)) ^ k +> l
      have s1 : (([0] +> ([0, 1] +> l')) <{{3}} r) [tm]⊢^{1}
          (([0, 1] +> l') <{{2}} ([1] +> r)) :=
        step1_LL rfl ([0, 1] +> l') r
      have s2 : (([0] +> ([1] +> l')) <{{2}} ([1] +> r)) [tm]⊢^{1}
          (([1] +> l') <{{0}} ([1, 1] +> r)) :=
        step1_LL rfl ([1] +> l') ([1] +> r)
      have s3 : (([1] +> l') <{{0}} ([1, 1] +> r)) [tm]⊢^{1}
          (l' <{{3}} ([1, 1, 1] +> r)) :=
        step1_LL rfl l' ([1, 1] +> r)
      have h1 : (([0, 0, 1] +> l') <{{3}} r) [tm]⊢^{3}
          (l' <{{3}} (([1] : List (Fin 2)) ^ 3 +> r)) :=
        multiStep_trans (multiStep_trans s1 s2) s3
      have h2 := sweepDlW001 k l (([1] : List (Fin 2)) ^ 3 +> r)
      rw [← append_assoc_blank, ← list_pow_add, show 3 * k + 3 = 3 * (k + 1) by omega] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 3 + 3 * k = 3 * (k + 1) by omega] at h12

private theorem finishA_raw (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hm : 1 ≤ m_ones) :
    ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) <{{0}} eR R)
      [tm]⊢^{m_ones} evalCfg (finishA m_ones Lb R) := by
  dsimp only [finishA]
  set q := m_ones / 2
  by_cases hodd : m_ones % 2 = 1
  · rw [ite_eq_left hodd, evalCfg_mk_dl]
    have hm_eq : m_ones = 2 * q + 1 := by omega
    have hsplit : (([1] : List (Fin 2)) ^ m_ones) +> eL Lb =
        (([1] : List (Fin 2)) ^ (2 * q)) +> ([1] +> eL Lb) := by
      conv_lhs => rw [hm_eq]
      rw [← pow_one_snoc [1] (2 * q) (eL Lb)]
    rw [hsplit]
    have h1 := walkPairsA q ([1] +> eL Lb) (eR R)
    have h2 : (([1] +> eL Lb) <{{0}} (([0, 1] : List (Fin 2)) ^ q +> eR R))
        [tm]⊢^{1} ((eL Lb) <{{3}} ([1] +> (([0, 1] : List (Fin 2)) ^ q +> eR R))) :=
      step1_LL rfl (eL Lb) _
    have h12 := multiStep_trans h1 h2
    have hR2 : eR (if q = 0 then pushO1 0 R else pushO1 0 (pushO01 (q - 1) R)) =
        [1] +> (([0, 1] : List (Fin 2)) ^ q +> eR R) := by
      by_cases hq0 : q = 0
      · rw [ite_eq_left hq0, hq0, eR_pushO1 0]; rfl
      · rw [ite_eq_right hq0, eR_pushO1 0, eR_pushO01 (q - 1), show q - 1 + 1 = q by omega]; rfl
    rw [hR2]; rwa [← hm_eq] at h12
  · rw [ite_eq_right hodd, evalCfg_mk_al0]
    have hq1 : 1 ≤ q := by omega
    have hm_eq : m_ones = 2 * (q - 1) + 2 := by omega
    have hsplit : (([1] : List (Fin 2)) ^ m_ones) +> eL Lb =
        (([1] : List (Fin 2)) ^ (2 * (q - 1))) +> ([1, 1] +> eL Lb) := by
      conv_lhs => rw [hm_eq]
      rw [← pow_add_blank [1] (2 * (q - 1)) 2 (eL Lb)]; rfl
    rw [hsplit]
    have h1 := walkPairsA (q - 1) ([1, 1] +> eL Lb) (eR R)
    set r1 := ([0, 1] : List (Fin 2)) ^ (q - 1) +> eR R
    have s1 : (([1] +> ([1] +> eL Lb)) <{{0}} r1) [tm]⊢^{1}
        (([1] +> eL Lb) <{{3}} ([1] +> r1)) :=
      step1_LL rfl ([1] +> eL Lb) r1
    have s2 : (([1] +> eL Lb) <{{3}} ([1] +> r1)) [tm]⊢^{1}
        ((eL Lb) <{{0}} ([0] +> ([1] +> r1))) :=
      step1_LL rfl (eL Lb) ([1] +> r1)
    have h12 := multiStep_trans h1 (multiStep_trans s1 s2)
    have hR2 : eR (if q ≤ 1 then pushO1 0 R else pushO1 0 (pushO01 (q - 2) R)) =
        [1] +> r1 := by
      dsimp only [r1]
      by_cases hqle : q ≤ 1
      · have hq_eq : q = 1 := by omega
        rw [ite_eq_left hqle, hq_eq, eR_pushO1 0]; rfl
      · rw [ite_eq_right hqle, eR_pushO1 0, eR_pushO01 (q - 2), show q - 2 + 1 = q - 1 by
          omega]; rfl
    rw [hR2]; rwa [← hm_eq] at h12

private theorem stepFromC_raw (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ))
    {s' : Sys} (hm : 1 ≤ m_ones) (hs : stepFromC m_ones Lb R = some s') :
    ∃ n, m_ones + 1 ≤ n ∧ ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) {{2}}> eR R)
      [tm]⊢^{n} evalCfg s' := by
  cases R with
  | nil =>
      dsimp only [stepFromC] at hs; injection hs with heq; subst heq
      have h0 : eR [] = [0] +> (default : ListBlank (Fin 2)) :=
        ListBlank.cons_zero_default.symm
      have s1 : ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) {{2}}> eR []) [tm]⊢^{1}
          ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) <{{0}} eR [(.O1, 0)]) := by
        rw [h0]
        exact step1_RL rfl _ default
      exact ⟨1 + m_ones, by omega, multiStep_trans s1 (finishA_raw m_ones Lb [(.O1, 0)] hm)⟩
  | cons f0 rest =>
      rcases f0 with ⟨t0, d⟩
      cases t0 with
      | O01 =>
          dsimp only [stepFromC] at hs; injection hs with heq; subst heq
          have s1 : ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) {{2}}> eR ((.O01, d) :: rest))
              [tm]⊢^{1}
              ((([1] : List (Fin 2)) ^ m_ones +> eL Lb) <{{0}} eR (pushO1 1 (peelO01 d rest))) := by
            rw [← eR_peelO01 d rest, eR_pushO1 1]
            exact step1_RL rfl _ ([1] +> eR (peelO01 d rest))
          exact ⟨1 + m_ones, by omega,
            multiStep_trans s1 (finishA_raw m_ones Lb (pushO1 1 (peelO01 d rest)) hm)⟩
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
              have s1 : ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) {{2}}> eR []) [tm]⊢^{1}
                  ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) <{{0}} eR [(.O1, 0)]) := by
                rw [h0]
                exact step1_RL rfl _ default
              exact ⟨5 * (d + 1) + 1 + (m_ones + d + 1), by omega,
                multiStep_trans (multiStep_trans hw s1)
                  (finishA_raw (m_ones + d + 1) Lb [(.O1, 0)] (by omega))⟩
          | cons f2 r2 =>
              rcases f2 with ⟨t2, d2⟩
              cases t2 with
              | O1 => nomatch hs
              | O01 =>
                  dsimp only [stepFromC] at hs; injection hs with heq; subst heq
                  have s1 : ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) {{2}}>
                      eR ((.O01, d2) :: r2))
                      [tm]⊢^{1}
                      ((([1] : List (Fin 2)) ^ (m_ones + d + 1) +> eL Lb) <{{0}}
                        eR (pushO1 1 (peelO01 d2 r2))) := by
                    rw [← eR_peelO01 d2 r2, eR_pushO1 1]
                    exact step1_RL rfl _ ([1] +> eR (peelO01 d2 r2))
                  exact ⟨5 * (d + 1) + 1 + (m_ones + d + 1), by omega,
                    multiStep_trans (multiStep_trans hw s1)
                      (finishA_raw (m_ones + d + 1) Lb (pushO1 1 (peelO01 d2 r2)) (by omega))⟩

private theorem bounceDl3Zeros_raw (l_sub : ListBlank (Fin 2)) (dR : ℕ) (xs : List (TokR × ℕ)) :
    (([0, 0, 0] +> l_sub) <{{3}} eR ((.O1, dR) :: xs))
      [tm]⊢^{dR + 6}
    ((((([0] : List (Fin 2)) ^ (dR + 2)) +> ([0, 1] +> l_sub))) {{1}}> eR xs) := by
  rw [eR_O1]
  set r0 := (([1] : List (Fin 2)) ^ (dR + 1)) +> eR xs
  have s1 : (([0] +> ([0, 0] +> l_sub)) <{{3}} r0) [tm]⊢^{1}
      (([0, 0] +> l_sub) <{{2}} ([1] +> r0)) :=
    step1_LL rfl ([0, 0] +> l_sub) r0
  have s2 : (([0] +> ([0] +> l_sub)) <{{2}} ([1] +> r0)) [tm]⊢^{1}
      (([0] +> l_sub) <{{0}} ([1, 1] +> r0)) :=
    step1_LL rfl ([0] +> l_sub) ([1] +> r0)
  have s3 : (([0] +> l_sub) <{{0}} ([1, 1] +> r0)) [tm]⊢^{1}
      (([1] +> l_sub) {{1}}> ([1, 1] +> r0)) :=
    step1_LR rfl l_sub ([1, 1] +> r0)
  have h123 : (([0, 0, 0] +> l_sub) <{{3}} r0) [tm]⊢^{3}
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

private theorem stepDl_nil_raw (dR : ℕ) (xs : List (TokR × ℕ)) :
    (evalCfg (mkSys .DL [] ((.O1, dR) :: xs)))
      [tm]⊢^{dR + 6}
    evalCfg (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs) := by
  rw [evalCfg_mk_dl, evalCfg_mk_br, eL_pushZerosL, eL_f (t := .W01)]
  have h0 : eL [] = [0, 0, 0] +> (default : ListBlank (Fin 2)) := by
    have hz : ([0] : List (Fin 2)) +> (default : ListBlank (Fin 2)) = default :=
      ListBlank.cons_zero_default
    change (default : ListBlank (Fin 2)) = [0] +> ([0] +> ([0] +> default))
    rw [hz, hz, hz]
  conv_lhs => rw [h0]
  exact bounceDl3Zeros_raw (eL []) dR xs

private theorem stepDl_W001_raw (d : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) :
    (evalCfg (mkSys .DL ((.W001, d) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{3 * (d + 1)}
    evalCfg (mkSys .DL rest ((.O1, dR + 3 * d + 3) :: xs)) := by
  rw [evalCfg_mk_dl, evalCfg_mk_dl, eL_W001, eR_O1, eR_O1]
  have hw := sweepDlW001 (d + 1) (eL rest) ((([1] : List (Fin 2)) ^ (dR + 1)) +> eR xs)
  rwa [← append_assoc_blank, ← list_pow_add,
    show 3 * (d + 1) + (dR + 1) = dR + 3 * d + 3 + 1 by omega] at hw

private theorem stepDl_D0011_raw (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) :
    (evalCfg (mkSys .DL ((.D0011, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{4}
    evalCfg (mkSys .AL0 rest ((.O1, dR + 3) :: xs)) := by
  rw [evalCfg_mk_dl, evalCfg_mk_al0, eL_f (t := .D0011)]
  set l := eL rest
  set r0 := eR ((.O1, dR) :: xs)
  have s1 := step1_LL (q := 3) (q' := 2) (a := 0) (w := 1) rfl ([0, 1, 1] +> l) r0
  have s2 := step1_LL (q := 2) (q' := 0) (a := 0) (w := 1) rfl ([1, 1] +> l) ([1] +> r0)
  have s3 := step1_LL (q := 0) (q' := 3) (a := 1) (w := 1) rfl ([1] +> l) ([1, 1] +> r0)
  have s4 := step1_LL (q := 3) (q' := 0) (a := 1) (w := 0) rfl l ([1, 1, 1] +> r0)
  have h4 := multiStep_trans (multiStep_trans (multiStep_trans s1 s2) s3) s4
  rwa [eR_O1_add3 dR xs] at h4

private theorem stepDl_D011_raw (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ))
    {s' : Sys} (hs : stepFromC 2 rest ((.O1, dR + 1) :: xs) = some s') :
    ∃ n, 9 ≤ n ∧ (evalCfg (mkSys .DL ((.D011, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{n} evalCfg s' := by
  rw [evalCfg_mk_dl, eL_f (t := .D011)]
  set l := eL rest
  set r0 := eR ((.O1, dR) :: xs)
  have s1 := step1_LL (q := 3) (q' := 2) (a := 0) (w := 1) rfl ([1, 1] +> l) r0
  have s2 := step1_LL (q := 2) (q' := 4) (a := 1) (w := 1) rfl ([1] +> l) ([1] +> r0)
  have s3 := step1_LR (q := 4) (q' := 3) (a := 1) (w := 0) rfl l ([1, 1] +> r0)
  have s4 := step1_RL (q := 3) (q' := 0) (a := 1) (w := 0) rfl ([0] +> l) ([1] +> r0)
  have s5 := step1_LR (q := 0) (q' := 1) (a := 0) (w := 1) rfl l ([0, 1] +> r0)
  have s6 := step1_RR (q := 1) (q' := 2) (a := 0) (w := 1) rfl ([1] +> l) ([1] +> r0)
  have h6 : (([0, 1, 1] +> l) <{{3}} r0) [tm]⊢^{6}
      ((([1] : List (Fin 2)) ^ 2 +> l) {{2}}> eR ((.O1, dR + 1) :: xs)) := by
    have h := multiStep_trans (multiStep_trans (multiStep_trans
      (multiStep_trans (multiStep_trans s1 s2) s3) s4) s5) s6
    rwa [eR_O1_add1 dR xs] at h
  rcases stepFromC_raw 2 rest ((.O1, dR + 1) :: xs) (by decide) hs with ⟨nc, hnc, hrc⟩
  exact ⟨6 + nc, by omega, multiStep_trans h6 hrc⟩

private theorem stepDl_W01_prefix3 (l1 r0 : ListBlank (Fin 2)) :
    (([0, 1, 0] +> l1) <{{3}} r0) [tm]⊢^{3} (l1 <{{5}} ([1, 1, 1] +> r0)) := by
  have s1 := step1_LL (q := 3) (q' := 2) (a := 0) (w := 1) rfl ([1, 0] +> l1) r0
  have s2 := step1_LL (q := 2) (q' := 4) (a := 1) (w := 1) rfl ([0] +> l1) ([1] +> r0)
  have s3 := step1_LL (q := 4) (q' := 5) (a := 0) (w := 1) rfl l1 ([1, 1] +> r0)
  exact multiStep_trans (multiStep_trans s1 s2) s3

private theorem stepDl_W01_halts (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ))
    (hp1 : (peelZeroL rest).1 ≠ 0) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧
      ((evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{n_h} cfg_h) ∧
      (step tm cfg_h).isNone := by
  have h1 : 1 ≤ (peelZeroL rest).1 := by omega
  rcases Nat.exists_eq_add_of_le h1 with ⟨k, hk⟩
  set l_sub := (([1] : List (Fin 2)) ^ k) +> eL (peelZeroL rest).2
  set r0 := eR ((.O1, dR) :: xs)
  refine ⟨3, ([1] +> l_sub) <{{5}} ([1, 1, 1] +> r0), by omega, by omega, ?_,
    by simp [step, tm]⟩
  rw [evalCfg_mk_dl, eL_f (t := .W01), eL_peelZeroL rest, hk,
    ← pow_add_blank [1] 1 k (eL (peelZeroL rest).2)]
  exact stepDl_W01_prefix3 ([1] +> l_sub) r0

private theorem stepDl_W01_ex2_0_ex3_0_raw (d0 : ℕ) (rest : List (TokL × ℕ))
    (dR : ℕ) (xs : List (TokR × ℕ))
    (hp1 : (peelZeroL rest).1 = 0)
    (hp2 : (peelZeroL (peelZeroL rest).2).1 = 0)
    (hp3 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 0) :
    (evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{7}
    evalCfg (mkSys .DL (peelZeroL (peelZeroL (peelZeroL rest).2).2).2 ((.O1, dR + 5) :: xs)) := by
  rw [evalCfg_mk_dl, evalCfg_mk_dl, eL_f (t := .W01), eL_peelZeroL rest, hp1,
    eL_peelZeroL (peelZeroL rest).2, hp2,
    eL_peelZeroL (peelZeroL (peelZeroL rest).2).2, hp3]
  set l3 := eL (peelZeroL (peelZeroL (peelZeroL rest).2).2).2
  set r0 := eR ((.O1, dR) :: xs)
  have h3 := stepDl_W01_prefix3 ([0, 0] +> l3) r0
  have s4 := step1_LL (q := 5) (q' := 1) (a := 0) (w := 0) rfl ([0] +> l3) ([1, 1, 1] +> r0)
  have s5 := step1_LR (q := 1) (q' := 2) (a := 0) (w := 1) rfl l3 ([0, 1, 1, 1] +> r0)
  have s6 := step1_RL (q := 2) (q' := 0) (a := 0) (w := 1) rfl ([1] +> l3) ([1, 1, 1] +> r0)
  have s7 := step1_LL (q := 0) (q' := 3) (a := 1) (w := 1) rfl l3 ([1, 1, 1, 1] +> r0)
  have h7 := multiStep_trans (multiStep_trans (multiStep_trans (multiStep_trans h3 s4) s5) s6) s7
  change _ [tm]⊢^{7} l3 <{{3}} ([1, 1, 1, 1, 1] +> r0) at h7
  rwa [eR_O1_add5 dR xs] at h7

private theorem stepDl_W01_ex2_0_ex3_1_raw (d0 : ℕ) (rest : List (TokL × ℕ))
    (dR : ℕ) (xs : List (TokR × ℕ))
    (hp1 : (peelZeroL rest).1 = 0)
    (hp2 : (peelZeroL (peelZeroL rest).2).1 = 0)
    (hp3 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 1) :
    (evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{8}
    evalCfg (mkSys .AL0 (peelZeroL (peelZeroL (peelZeroL rest).2).2).2 ((.O1, dR + 5) :: xs)) := by
  rw [evalCfg_mk_dl, evalCfg_mk_al0, eL_f (t := .W01), eL_peelZeroL rest, hp1,
    eL_peelZeroL (peelZeroL rest).2, hp2,
    eL_peelZeroL (peelZeroL (peelZeroL rest).2).2, hp3]
  set l3 := eL (peelZeroL (peelZeroL (peelZeroL rest).2).2).2
  set r0 := eR ((.O1, dR) :: xs)
  have h3 := stepDl_W01_prefix3 ([0, 0, 1] +> l3) r0
  have s4 := step1_LL (q := 5) (q' := 1) (a := 0) (w := 0) rfl ([0, 1] +> l3) ([1, 1, 1] +> r0)
  have s5 := step1_LR (q := 1) (q' := 2) (a := 0) (w := 1) rfl ([1] +> l3) ([0, 1, 1, 1] +> r0)
  have s6 := step1_RL (q := 2) (q' := 0) (a := 0) (w := 1) rfl ([1, 1] +> l3) ([1, 1, 1] +> r0)
  have s7 := step1_LL (q := 0) (q' := 3) (a := 1) (w := 1) rfl ([1] +> l3) ([1, 1, 1, 1] +> r0)
  have s8 := step1_LL (q := 3) (q' := 0) (a := 1) (w := 0) rfl l3 ([1, 1, 1, 1, 1] +> r0)
  have h8 := multiStep_trans (multiStep_trans (multiStep_trans
    (multiStep_trans (multiStep_trans h3 s4) s5) s6) s7) s8
  rwa [eR_O1_add5 dR xs] at h8

private theorem stepDl_W01_ex2_1_raw (d0 : ℕ) (rest : List (TokL × ℕ))
    (dR : ℕ) (xs : List (TokR × ℕ))
    (hp1 : (peelZeroL rest).1 = 0)
    (hp2 : (peelZeroL (peelZeroL rest).2).1 = 1)
    {s' : Sys}
    (hs : stepFromC 1 (bumpZeroL (peelZeroL (peelZeroL rest).2).2) ((.O1, dR + 3) :: xs)
      = some s') :
    ∃ n, 8 ≤ n ∧ (evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{n} evalCfg s' := by
  rw [evalCfg_mk_dl, eL_f (t := .W01), eL_peelZeroL rest, hp1,
    eL_peelZeroL (peelZeroL rest).2, hp2]
  set l2 := eL (peelZeroL (peelZeroL rest).2).2
  set r0 := eR ((.O1, dR) :: xs)
  have h3 := stepDl_W01_prefix3 ([0, 1] +> l2) r0
  have s4 := step1_LL (q := 5) (q' := 1) (a := 0) (w := 0) rfl ([1] +> l2) ([1, 1, 1] +> r0)
  have s5 := step1_LR (q := 1) (q' := 1) (a := 1) (w := 0) rfl l2 ([0, 1, 1, 1] +> r0)
  have s6 := step1_RR (q := 1) (q' := 2) (a := 0) (w := 1) rfl ([0] +> l2) ([1, 1, 1] +> r0)
  have h6 : (([0, 1, 0, 0, 1] +> l2) <{{3}} r0) [tm]⊢^{6}
      ((([1] : List (Fin 2)) ^ 1 +> eL (bumpZeroL (peelZeroL (peelZeroL rest).2).2)) {{2}}>
        eR ((.O1, dR + 3) :: xs)) := by
    have h := multiStep_trans (multiStep_trans (multiStep_trans h3 s4) s5) s6
    rwa [← eL_bumpZeroL, eR_O1_add3 dR xs] at h
  rcases stepFromC_raw 1 _ ((.O1, dR + 3) :: xs) (by decide) hs with ⟨nc, hnc, hrc⟩
  exact ⟨6 + nc, by omega, multiStep_trans h6 hrc⟩

private theorem stepDl_W01_ex2_2_raw (d0 : ℕ) (rest : List (TokL × ℕ))
    (dR : ℕ) (xs : List (TokR × ℕ))
    (hp1 : (peelZeroL rest).1 = 0)
    (hp2 : (peelZeroL (peelZeroL rest).2).1 = 2)
    {s' : Sys}
    (hs : stepFromC 1 ((.W01, 0) :: (peelZeroL (peelZeroL rest).2).2) ((.O1, dR + 3) :: xs)
      = some s') :
    ∃ n, 8 ≤ n ∧ (evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{n} evalCfg s' := by
  rw [evalCfg_mk_dl, eL_f (t := .W01), eL_peelZeroL rest, hp1,
    eL_peelZeroL (peelZeroL rest).2, hp2]
  set l2 := eL (peelZeroL (peelZeroL rest).2).2
  set r0 := eR ((.O1, dR) :: xs)
  have h3 := stepDl_W01_prefix3 ([0, 1, 1] +> l2) r0
  have s4 := step1_LL (q := 5) (q' := 1) (a := 0) (w := 0) rfl ([1, 1] +> l2) ([1, 1, 1] +> r0)
  have s5 := step1_LR (q := 1) (q' := 1) (a := 1) (w := 0) rfl ([1] +> l2) ([0, 1, 1, 1] +> r0)
  have s6 := step1_RR (q := 1) (q' := 2) (a := 0) (w := 1) rfl ([0, 1] +> l2) ([1, 1, 1] +> r0)
  have h6 : (([0, 1, 0, 0, 1, 1] +> l2) <{{3}} r0) [tm]⊢^{6}
      ((([1] : List (Fin 2)) ^ 1 +> eL ((.W01, 0) :: (peelZeroL (peelZeroL rest).2).2)) {{2}}>
        eR ((.O1, dR + 3) :: xs)) := by
    have h := multiStep_trans (multiStep_trans (multiStep_trans h3 s4) s5) s6
    rw [eR_O1_add3 dR xs] at h
    rw [eL_f (t := .W01)]
    exact h
  rcases stepFromC_raw 1 _ ((.O1, dR + 3) :: xs) (by decide) hs with ⟨nc, hnc, hrc⟩
  exact ⟨6 + nc, by omega, multiStep_trans h6 hrc⟩

private theorem stepDl_Z00_ex0_raw (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ))
    (hex : (peelZeroL rest).1 = 0) :
    (evalCfg (mkSys .DL ((.Z00, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{dR + 6}
    evalCfg (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: (peelZeroL rest).2)) xs) := by
  rw [evalCfg_mk_dl, evalCfg_mk_br, eL_f (t := .Z00), eL_peelZeroL rest, hex,
    eL_pushZerosL, eL_f (t := .W01)]
  exact bounceDl3Zeros_raw (eL (peelZeroL rest).2) dR xs

private theorem stepDl_Z00_ex1_raw (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ))
    (hex : (peelZeroL rest).1 = 1) :
    (evalCfg (mkSys .DL ((.Z00, d0) :: rest) ((.O1, dR) :: xs)))
      [tm]⊢^{dR + 6}
    evalCfg (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: (peelZeroL rest).2)) xs) := by
  rw [evalCfg_mk_dl, evalCfg_mk_br, eL_f (t := .Z00), eL_peelZeroL rest, hex,
    eL_pushZerosL, eL_f (t := .D011)]
  exact bounceDl3Zeros_raw ([1] +> eL (peelZeroL rest).2) dR xs

private theorem stepBr_raw (L : List (TokL × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) {s' : Sys}
    (hs : stepFromC 1 L (pushO1 0 (peelO01 d rest)) = some s') :
    ∃ n, 3 ≤ n ∧ (evalCfg (mkSys .BR L ((.O01, d) :: rest))) [tm]⊢^{n} evalCfg s' := by
  rw [evalCfg_mk_br, ← eR_peelO01 d rest]
  rcases stepFromC_raw 1 L (pushO1 0 (peelO01 d rest)) (by decide) hs with ⟨nc, hnc, hrc⟩
  rw [eR_pushO1 0] at hrc
  have s1 : ((eL L) {{1}}> ([0, 1] +> eR (peelO01 d rest))) [tm]⊢^{1}
      ((([1] : List (Fin 2)) ^ 1 +> eL L) {{2}}> ([1] +> eR (peelO01 d rest))) :=
    step1_RR rfl (eL L) ([1] +> eR (peelO01 d rest))
  exact ⟨1 + nc, by omega, multiStep_trans s1 hrc⟩

private theorem stepAl0_raw (L : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) {s' : Sys}
    (hs : stepFromC ((peelZeroL L).1 + 2) (peelZeroL L).2 ((.O1, dR) :: xs) = some s') :
    ∃ n, 5 ≤ n ∧ (evalCfg (mkSys .AL0 L ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s' := by
  rw [evalCfg_mk_al0, eL_peelZeroL L]
  set ex := (peelZeroL L).1
  set Ls := (peelZeroL L).2
  set l_rem := (([1] : List (Fin 2)) ^ ex) +> eL Ls
  set r0 := eR ((.O1, dR) :: xs)
  rcases stepFromC_raw (ex + 2) Ls ((.O1, dR) :: xs) (by omega) hs with ⟨nc, hnc, hrc⟩
  have s1 : (([0] +> l_rem) <{{0}} ([0] +> r0)) [tm]⊢^{1}
      (([1] +> l_rem) {{1}}> ([0] +> r0)) :=
    step1_LR rfl l_rem ([0] +> r0)
  have s2 : (([1] +> l_rem) {{1}}> ([0] +> r0)) [tm]⊢^{1}
      ((([1] : List (Fin 2)) ^ (ex + 2) +> eL Ls) {{2}}> r0) := by
    rw [show ex + 2 = 2 + ex by omega, list_pow_split, append_assoc_blank]
    exact step1_RR rfl ([1] +> l_rem) r0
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

private theorem mrgR_peelO01 (d : ℕ) {r : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.O01, d) :: r)) : MergedRunFrames specR (peelO01 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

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

private theorem guard_dl_false {c b : ℕ}
    (hc1 : 1 ≤ c) (hco : c % 2 = 1) (hb5 : 5 ≤ b) (hbo : b % 2 = 1) :
    (c < 1 || c % 2 ≠ 1 || b < 5 || b % 2 ≠ 1) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

private theorem guard_al0_false {c b : ℕ}
    (hc1 : 1 ≤ c) (hco : c % 2 = 1) (hb3 : 3 ≤ b) (hbo : b % 2 = 1) :
    (c < 1 || c % 2 ≠ 1 || b < 3 || b % 2 ≠ 1) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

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
    clear hd hb2 hk hexp h1 hev hc2_le; omega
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
    clear _hb2_pos hb2 hc2_le h1 hexp hA h2u d c2 b2; omega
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
    stackBitLen specR xs % 2 = 1 ∧ 3 ≤ stackBitLen specR xs ∧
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

private theorem validSl1_props {xs : List (TokR × ℕ)}
    (hm : MergedRunFrames specR xs) (hv : validSl1 xs = true) :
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
              simp only [validSl1, Bool.and_eq_true, decide_eq_true_eq] at hv
              rcases validSlTail_props hm hv.1 with ⟨hb, _, _, ho01⟩
              rcases ho01 d1 (f2 :: r2) rfl with ⟨hodd, hpos, hlt⟩
              exact ⟨hb, hv.2, hodd, hpos, hlt⟩

private theorem validSl1_to_validSl0 {xs : List (TokR × ℕ)} (hv : validSl1 xs = true) :
    validSl0 xs = true := by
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
              simp only [validSl1, validSl0, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
              exact ⟨hv.1, by omega⟩

private theorem pushO1_1_peelO01_props {d2 : ℕ} {r2 : List (TokR × ℕ)}
    (hm : MergedRunFrames specR ((.O01, d2) :: r2))
    (hvt : validSlTail r2 = true) :
    ∃ d_p r_p,
      pushO1 1 (peelO01 d2 r2) = (.O1, d_p) :: r_p ∧
      MergedRunFrames specR ((.O1, d_p) :: r_p) ∧
      validSlTail ((.O1, d_p) :: r_p) = true ∧
      stackBitLen specR ((.O1, d_p) :: r_p) = stackBitLen specR ((.O01, d2) :: r2) ∧
      compSl ((.O1, d_p) :: r_p) + 1 = compSl ((.O01, d2) :: r2) := by
  cases r2 with
  | nil => nomatch hvt
  | cons f3 r3 =>
      have hf3 : ∃ d3, f3 = (.O1, d3) := by
        rcases f3 with ⟨t3, d3⟩
        cases t3 with
        | O01 => exact False.elim (hm.2.1 (by decide) rfl)
        | O1 => exact ⟨d3, rfl⟩
      rcases hf3 with ⟨d3, rfl⟩
      have hm_p1 : MergedRunFrames specR (pushO1 1 (peelO01 d2 ((.O1, d3) :: r3))) :=
        mrgR_pushO1 1 (mrgR_peelO01 d2 hm)
      cases d2 with
      | zero =>
          have hp_eq : pushO1 1 (peelO01 0 ((.O1, d3) :: r3)) = (.O1, d3 + 2) :: r3 := by
            simp [peelO01, pushO1, pushRun]
          rw [hp_eq] at hm_p1
          have hvt' : validSlTail ((.O1, d3 + 2) :: r3) = true := by
            cases r3 with
            | nil =>
                simp only [validSlTail, decide_eq_true_eq] at hvt ⊢; omega
            | cons f4 r4 =>
                simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt ⊢
                exact ⟨by omega, hvt.2⟩
          have hbl : stackBitLen specR ((.O1, d3 + 2) :: r3) =
              stackBitLen specR ((.O01, 0) :: (.O1, d3) :: r3) := by
            simp only [bitLenR_O1, bitLenR_O01]; omega
          have hcs : compSl ((.O1, d3 + 2) :: r3) + 1 =
              compSl ((.O01, 0) :: (.O1, d3) :: r3) := by
            cases r3 with
            | nil => rfl
            | cons f4 r4 =>
                simp only [compSl]
                have hexp : (d3 + 2 + 1) / 2 = 1 + (d3 + 1) / 2 := by omega
                rw [hexp, Nat.pow_add 2 1 ((d3 + 1) / 2)]
                have h2 : (2 ^ 1 * 2 ^ ((d3 + 1) / 2)) * compSl (f4 :: r4) =
                    2 * ((2 ^ ((d3 + 1) / 2)) * compSl (f4 :: r4)) := by
                  simp only [Nat.pow_one]; ac_rfl
                rw [h2]
                generalize (2 ^ ((d3 + 1) / 2)) * compSl (f4 :: r4) = X
                omega
          exact ⟨d3 + 2, r3, hp_eq, hm_p1, hvt', hbl, hcs⟩
      | succ k =>
          have hp_eq : pushO1 1 (peelO01 (k + 1) ((.O1, d3) :: r3)) =
              (.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3 := rfl
          rw [hp_eq] at hm_p1
          have hvt' : validSlTail ((.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) = true := by
            simp [validSlTail, hvt]
          have hbl : stackBitLen specR ((.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) =
              stackBitLen specR ((.O01, k + 1) :: (.O1, d3) :: r3) := by
            simp only [bitLenR_O1, bitLenR_O01]; omega
          have hcs : compSl ((.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) + 1 =
              compSl ((.O01, k + 1) :: (.O1, d3) :: r3) := by
            simp only [compSl]
            have hp : 1 ≤ 2 ^ (k + 1) := pow2_pos_le (k + 1)
            have hP : 1 ≤ (2 ^ (k + 1)) * (compSl ((.O1, d3) :: r3) + 1) :=
              Nat.le_trans hp (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
            rw [show k + 1 + 1 = 1 + (k + 1) by omega, Nat.pow_add 2 1 (k + 1)]
            have h2 : (2 ^ 1 * 2 ^ (k + 1)) * (compSl ((.O1, d3) :: r3) + 1) =
                2 * ((2 ^ (k + 1)) * (compSl ((.O1, d3) :: r3) + 1)) := by
              simp only [Nat.pow_one]; ac_rfl
            rw [h2]
            generalize (2 ^ (k + 1)) * (compSl ((.O1, d3) :: r3) + 1) = P at hP ⊢
            omega
          exact ⟨1, (.O01, k) :: (.O1, d3) :: r3, hp_eq, hm_p1, hvt', hbl, hcs⟩

private theorem finishA_afterC_props {cur_m : ℕ} (hm3 : 3 ≤ cur_m) (Lb : List (TokL × ℕ))
    {d2 : ℕ} {r2 : List (TokR × ℕ)}
    (hm : MergedRunFrames specR ((.O01, d2) :: r2))
    (hv0 : validSl0 ((.O01, d2) :: r2) = true) :
    let X := (.O01, d2) :: r2
    let cX := compSl X
    let bX := stackBitLen specR X
    let q := cur_m / 2
    ∃ xs_o,
      finishA cur_m Lb (pushO1 1 (peelO01 d2 r2)) =
        mkSys (if cur_m % 2 = 1 then .DL else .AL0) Lb ((.O1, 0) :: xs_o) ∧
      MergedRunFrames specR ((.O1, 0) :: xs_o) ∧
      MergedRunFrames specR xs_o ∧
      (cur_m % 2 = 1 →
        validSl1 xs_o = true ∧
        compSl xs_o = (2 ^ q) * cX - 1 ∧
        stackBitLen specR xs_o = bX + 2 * q) ∧
      (cur_m % 2 = 0 →
        validSl0 xs_o = true ∧
        2 * compSl xs_o + 1 = (2 ^ q) * cX - 1 ∧
        stackBitLen specR xs_o + 2 = bX + 2 * q) := by
  dsimp only
  have hvt : validSlTail r2 = true := by
    cases r2 with
    | nil => nomatch hv0
    | cons _ _ => exact (Bool.and_eq_true _ _ ▸ hv0).1
  rcases validSl0_props hm hv0 with ⟨_, hb3, _, hc1, _⟩
  rcases pushO1_1_peelO01_props hm hvt with ⟨d_p, r_p, hp_eq, hm_p, hvt_p, hbl_p, hcs_p⟩
  dsimp only [finishA]
  rw [hp_eq]
  set q := cur_m / 2
  by_cases hodd : cur_m % 2 = 1
  · rw [ite_eq_left hodd, ite_eq_left hodd]
    have hq1 : 1 ≤ q := by omega
    have hq_ne0 : q ≠ 0 := by omega
    rw [ite_eq_right hq_ne0]
    have hp_o01 : pushO01 (q - 1) ((.O1, d_p) :: r_p) = (.O01, q - 1) :: (.O1, d_p) :: r_p := rfl
    have hp_o1 : pushO1 0 ((.O01, q - 1) :: (.O1, d_p) :: r_p) =
        (.O1, 0) :: (.O01, q - 1) :: (.O1, d_p) :: r_p := rfl
    rw [hp_o01, hp_o1]
    set xs_o := (.O01, q - 1) :: (.O1, d_p) :: r_p
    have hm_xs : MergedRunFrames specR xs_o := mrgR_pushO01 (q - 1) hm_p
    have hm_full : MergedRunFrames specR ((.O1, 0) :: xs_o) := mrgR_pushO1 0 hm_xs
    have hbl_o : stackBitLen specR xs_o = stackBitLen specR ((.O01, d2) :: r2) + 2 * q := by
      dsimp only [xs_o]; rw [bitLenR_O01, hbl_p]; omega
    have hcs_o : compSl xs_o = (2 ^ q) * compSl ((.O01, d2) :: r2) - 1 := by
      change 2 ^ (q - 1 + 1) * (compSl ((.O1, d_p) :: r_p) + 1) - 1 = _
      rw [show q - 1 + 1 = q by omega, hcs_p]
    have hv1_o : validSl1 xs_o = true := by
      dsimp only [xs_o, validSl1]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hvt_p, by
        rw [show stackBitLen specR ((.O01, q - 1) :: (.O1, d_p) :: r_p)
          = stackBitLen specR xs_o from rfl, hbl_o];
        omega⟩
    exact ⟨xs_o, rfl, hm_full, hm_xs, fun _ => ⟨hv1_o, hcs_o, hbl_o⟩, fun h => by omega⟩
  · rw [ite_eq_right hodd, ite_eq_right hodd]
    have hq2 : 2 ≤ q := by omega
    have hq_not_le : ¬ (q ≤ 1) := by omega
    rw [ite_eq_right hq_not_le]
    have hp_o01 : pushO01 (q - 2) ((.O1, d_p) :: r_p) = (.O01, q - 2) :: (.O1, d_p) :: r_p := rfl
    have hp_o1 : pushO1 0 ((.O01, q - 2) :: (.O1, d_p) :: r_p) =
        (.O1, 0) :: (.O01, q - 2) :: (.O1, d_p) :: r_p := rfl
    rw [hp_o01, hp_o1]
    set xs_o := (.O01, q - 2) :: (.O1, d_p) :: r_p
    have hm_xs : MergedRunFrames specR xs_o := mrgR_pushO01 (q - 2) hm_p
    have hm_full : MergedRunFrames specR ((.O1, 0) :: xs_o) := mrgR_pushO1 0 hm_xs
    have hbl_o : stackBitLen specR xs_o + 2 = stackBitLen specR ((.O01, d2) :: r2) + 2 * q := by
      dsimp only [xs_o]; rw [bitLenR_O01, hbl_p]; omega
    have hcs_o : 2 * compSl xs_o + 1 = (2 ^ q) * compSl ((.O01, d2) :: r2) - 1 := by
      change 2 * (2 ^ (q - 2 + 1) * (compSl ((.O1, d_p) :: r_p) + 1) - 1) + 1 = _
      rw [show q - 2 + 1 = q - 1 by omega, hcs_p]
      have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        rw [Nat.pow_succ']
      rw [hpow, Nat.mul_assoc]
      have hp1 : 1 ≤ 2 ^ (q - 1) * compSl ((.O01, d2) :: r2) :=
        Nat.mul_le_mul (pow2_pos_le _) hc1
      generalize 2 ^ (q - 1) * compSl ((.O01, d2) :: r2) = P at hp1 ⊢
      omega
    have hv0_o : validSl0 xs_o = true := by
      dsimp only [xs_o, validSl0]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hvt_p, by
        rw [show stackBitLen specR ((.O01, q - 2) :: (.O1, d_p) :: r_p)
          = stackBitLen specR xs_o from rfl];
        omega⟩
    exact ⟨xs_o, rfl, hm_full, hm_xs, fun h => by omega, fun _ => ⟨hv0_o, hcs_o, hbl_o⟩⟩

private theorem okAl0_zero_eq_okAl0E {c_xs b_xs ar : ℕ} {L : List (TokL × ℕ)}
    (hc1 : 1 ≤ c_xs) (hco : c_xs % 2 = 1) (hb3 : 3 ≤ b_xs) (hbo : b_xs % 2 = 1) :
    okAl0 0 false c_xs b_xs L ar = okAl0E (2 * c_xs + 1) (b_xs + 2) L ar := by
  rw [okAl0_eq]
  simp only [Bool.false_eq_true, ite_false, Nat.zero_mod, ite_true]
  rw [ite_eq_right (Bool.eq_false_iff.mp (guard_al0_false hc1 hco hb3 hbo))]
  simp only [Nat.zero_div, Nat.zero_add, Nat.pow_one, Nat.add_zero]

private theorem stepBr_alg {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hmR : MergedRunFrames specR R) (hvR : validSl1 R = true)
    (hok : okBr (compSl R) (stackBitLen specR R) L 3 = true) :
    ∃ md_o R_o,
      stepMacro1 (mkSys .BR L R) = some (mkSys md_o L R_o) ∧
      MergedRunFrames specR R_o ∧
      validStateBool md_o L R_o = true ∧
      ¬ PopsTop R R_o := by
  rcases validSl1_props hmR hvR with ⟨hb_odd, hb5, hc_odd, hc1, _⟩
  rw [okBr_eq, ite_eq_right (Bool.eq_false_iff.mp (guard_dl_false hc1 hc_odd hb5 hb_odd))] at hok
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
              have hvt := hvR_in.1
              subst hR
              have hf1 : ∃ d1, f1 = (.O1, d1) := by
                rcases f1 with ⟨t1, d1⟩
                cases t1 with
                | O01 => exact False.elim (hmR.2.1 (by decide) rfl)
                | O1 => exact ⟨d1, rfl⟩
              rcases hf1 with ⟨d1, rfl⟩
              cases d0 with
              | zero =>
                  cases r2 with
                  | nil =>
                      simp only [validSlTail, decide_eq_true_eq] at hvt
                      have hc_eq1 : compSl [(.O01, 0), (.O1, d1)] = 1 := rfl
                      have hb_eq : stackBitLen specR [(.O01, 0), (.O1, d1)] = d1 + 3 := by
                        rw [bitLenR_O01, bitLenR_O1]; simp [stackBitLen]; omega
                      rw [hc_eq1, ite_eq_left rfl] at hok
                      set q := (d1 + 3) / 2
                      have hq_eq : q = (stackBitLen specR [(.O01, 0), (.O1, d1)] - 1) / 2 := by
                        rw [hb_eq]; omega
                      have hq2 : 2 ≤ q := by omega
                      have hodd : (d1 + 3) % 2 = 1 := by omega
                      have hsm : stepMacro1 (mkSys .BR L [(.O01, 0), (.O1, d1)]) =
                          some (mkSys .DL L [(.O1, 0), (.O01, q - 1), (.O1, 0)]) := by
                        dsimp only [stepMacro1, peelO01, pushO1, pushRun]
                        simp only [ite_true]
                        dsimp only [stepFromC, finishA]
                        rw [show 1 + (d1 + 0 + 1) + 1 = d1 + 3 by omega, ite_eq_left hodd,
                          ite_eq_right (by omega : q ≠ 0)]
                        rfl
                      set xs_o : List (TokR × ℕ) := [(.O01, q - 1), (.O1, 0)]
                      have hm_xs : MergedRunFrames specR xs_o :=
                        mrgR_pushO01 (q - 1) (mrgR_pushO1 0 mrgR_nil)
                      have hm_full : MergedRunFrames specR ((.O1, 0) :: xs_o) :=
                        mrgR_pushO1 0 hm_xs
                      have hbl_xs : stackBitLen specR xs_o = stackBitLen specR [(.O01, 0),
                        (.O1, d1)] := by
                        dsimp only [xs_o]; rw [bitLenR_O01, bitLenR_O1, hb_eq]
                        simp [stackBitLen]; omega
                      have hcs_xs : compSl xs_o = (2 ^ ((stackBitLen specR [(.O01, 0),
                        (.O1, d1)] - 1) / 2)) - 1 := by
                        dsimp only [xs_o, compSl]
                        rw [show q - 1 + 1 = q by omega, ← hq_eq, Nat.zero_add, Nat.mul_one]
                      have hv1_xs : validSl1 xs_o = true := by
                        dsimp only [xs_o, validSl1, validSlTail]
                        simp only [Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨trivial, by
                          rw [show stackBitLen specR [(.O01, q - 1), (.O1, 0)]
                            = stackBitLen specR xs_o from rfl, hbl_xs];
                          exact hb5⟩
                      refine ⟨.DL, (.O1, 0) :: xs_o, hsm, hm_full, ?_, ?_⟩
                      · dsimp only [validStateBool]
                        rw [hv1_xs, Bool.true_and, hcs_xs, hbl_xs]; exact hok
                      · rintro ⟨_, heq⟩
                        have hl := congrArg List.length heq; simp [xs_o] at hl
                  | cons f2 r3 =>
                      simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt
                      rcases hvt with ⟨hd1_odd, hvt2⟩
                      have hm2 := mergedRunFrames_tail (mergedRunFrames_tail hmR)
                      have hf2 : ∃ d2, f2 = (.O01, d2) := by
                        rcases f2 with ⟨t2, d2⟩
                        cases t2 with
                        | O1 => exact False.elim ((mergedRunFrames_tail hmR).2.1 (by decide) rfl)
                        | O01 => exact ⟨d2, rfl⟩
                      rcases hf2 with ⟨d2, rfl⟩
                      have hv0_2 : validSl0 ((.O01, d2) :: r3) = true := by
                        cases r3 with
                        | nil => nomatch hvt2
                        | cons f3 r4 =>
                            simp only [validSl0, Bool.and_eq_true, decide_eq_true_eq]
                            rcases validSlTail_props hm2 hvt2 with ⟨_, _, _, _⟩
                            have hb_r : 1 ≤ stackBitLen specR (f3 :: r4) :=
                              (validSlTail_props (mergedRunFrames_tail hm2) hvt2).2.1
                            exact ⟨hvt2, by rw [bitLenR_O01]; omega⟩
                      rcases validSl0_props hm2 hv0_2 with ⟨_, _, _, hc2_pos, _⟩
                      have hm3 : 3 ≤ d1 + 3 := by omega
                      have hev_m : (d1 + 3) % 2 = 0 := by omega
                      rcases finishA_afterC_props hm3 L hm2 hv0_2 with
                        ⟨xs_o, hfin, hm_full, hm_xs, _, hev_props⟩
                      rw [ite_eq_right (by omega : ¬ (d1 + 3) % 2 = 1)] at hfin
                      rcases hev_props hev_m with ⟨hv0_o, hcs_o, hbl_o⟩
                      rcases validSl0_props hm_xs hv0_o with ⟨hbo_odd, hbo_3, hco_odd, hco_1, _⟩
                      have hsm : stepMacro1 (mkSys .BR L ((.O01, 0) :: (.O1, d1) :: (.O01, d2)
                        :: r3)) =
                          some (mkSys .AL0 L ((.O1, 0) :: xs_o)) := by
                        change stepFromC 1 L ((.O1, d1 + 1) :: (.O01, d2) :: r3) = _
                        dsimp only [stepFromC]
                        rw [show 1 + (d1 + 1) + 1 = d1 + 3 by omega, hfin]
                      have hc_eq : compSl ((.O01, 0) :: (.O1, d1) :: (.O01, d2) :: r3) =
                          2 ^ ((d1 + 3) / 2) * compSl ((.O01, d2) :: r3) + 1 := by
                        change 2 ^ (0 + 1) * (2 ^ ((d1 + 1) / 2) * compSl ((.O01, d2) :: r3)
                          + 1) - 1 = _
                        have hexp : (d1 + 3) / 2 = 1 + (d1 + 1) / 2 := by omega
                        rw [hexp, Nat.pow_add 2 1 ((d1 + 1) / 2)]
                        have h2 : (2 ^ 1 * 2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r3) =
                            2 * ((2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r3)) := by
                          simp only [Nat.pow_one]; ac_rfl
                        rw [h2]; change 2 * _ - 1 = _; omega
                      have hc_ne1 : compSl ((.O01, 0) :: (.O1, d1) :: (.O01, d2) :: r3) ≠ 1 := by
                        have hpow : 1 ≤ 2 ^ ((d1 + 3) / 2) * compSl ((.O01, d2) :: r3) :=
                          Nat.mul_le_mul (pow2_pos_le _) hc2_pos
                        omega
                      rw [ite_eq_right hc_ne1] at hok
                      have hc_sub2 : compSl ((.O01, 0) :: (.O1, d1) :: (.O01, d2) :: r3) - 2 =
                          2 * compSl xs_o + 1 := by omega
                      have hb_eq : stackBitLen specR ((.O01, 0) :: (.O1, d1) :: (.O01, d2) :: r3) =
                          stackBitLen specR xs_o + 2 := by
                        rw [hbl_o, bitLenR_O01, bitLenR_O1]; omega
                      refine ⟨.AL0, (.O1, 0) :: xs_o, hsm, hm_full, ?_, ?_⟩
                      · cases hxs : xs_o with
                        | nil => rw [hxs] at hv0_o; nomatch hv0_o
                        | cons f_o r_o =>
                            dsimp only [validStateBool]
                            rw [← hxs, hv0_o, Bool.true_and,
                              okAl0_zero_eq_okAl0E hco_1 hco_odd hbo_3 hbo_odd,
                              ← hc_sub2, ← hb_eq]
                            exact hok
                      · rintro ⟨_, heq⟩
                        injection heq with _ htail
                        injection htail with h_o1 _
                        injection h_o1 with _ hd1_z
                        subst hd1_z; omega
              | succ k =>
                  have hm_peel : MergedRunFrames specR ((.O01, k) :: (.O1, d1) :: r2) :=
                    mrgR_peelO01 (k + 1) hmR
                  have hsm0 : stepMacro1 (mkSys .BR L ((.O01, k + 1) :: (.O1, d1) :: r2)) =
                      some (mkSys .AL0 L (pushO1 0 (pushO1 1 (peelO01 k ((.O1, d1) :: r2))))) := by
                    change stepFromC 1 L ((.O1, 0) :: (.O01, k) :: (.O1, d1) :: r2) = _
                    rfl
                  cases k with
                  | zero =>
                      have hpush_eq : pushO1 0 (pushO1 1 (peelO01 0 ((.O1, d1) :: r2))) =
                          (.O1, d1 + 3) :: r2 := by
                        simp [peelO01, pushO1, pushRun]
                      rw [hpush_eq] at hsm0
                      have hm_out : MergedRunFrames specR ((.O1, d1 + 3) :: r2) := by
                        rw [← hpush_eq];
                        exact mrgR_pushO1 0 (mrgR_pushO1 1 (mrgR_peelO01 0 hm_peel))
                      cases r2 with
                      | nil =>
                          simp only [validSlTail, decide_eq_true_eq] at hvt
                          have hc_eq3 : compSl [(.O01, 1), (.O1, d1)] = 3 := rfl
                          have hb_eq : stackBitLen specR [(.O01, 1), (.O1, d1)] = d1 + 5 := by
                            rw [bitLenR_O01, bitLenR_O1]; simp [stackBitLen]; omega
                          rw [hc_eq3, ite_eq_right (by decide : (3 : ℕ) ≠ 1), hb_eq] at hok
                          refine ⟨.AL0, [(.O1, d1 + 3)], hsm0, hm_out, ?_, ?_⟩
                          · dsimp only [validStateBool]
                            rw [okAl0_eq]
                            simp only [ite_true]
                            have hbad_d : (decide ((d1 + 3) % 2 ≠ 1) || decide (d1 + 3 + 2 < 5))
                              = false := by
                              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
                            rw [ite_eq_right (Bool.eq_false_iff.mp hbad_d),
                              show d1 + 3 + 2 = d1 + 5 by omega]
                            exact hok
                          · rintro ⟨_, heq⟩
                            injection heq with _ htail
                            injection htail with h_o1 _
                            injection h_o1 with _ hd1_eq; omega
                      | cons f2 r3 =>
                          simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt
                          rcases hvt with ⟨hd1_odd, hvt2⟩
                          have hm2 := mergedRunFrames_tail (mergedRunFrames_tail hmR)
                          have hf2 : ∃ d2, f2 = (.O01, d2) := by
                            rcases f2 with ⟨t2, d2⟩
                            cases t2 with
                            | O1 =>
                                exact False.elim ((mergedRunFrames_tail hmR).2.1 (by decide) rfl)
                            | O01 => exact ⟨d2, rfl⟩
                          rcases hf2 with ⟨d2, rfl⟩
                          have hv0_2 : validSl0 ((.O01, d2) :: r3) = true := by
                            cases r3 with
                            | nil => nomatch hvt2
                            | cons f3 r4 =>
                                simp only [validSl0, Bool.and_eq_true, decide_eq_true_eq]
                                have hb_r : 1 ≤ stackBitLen specR (f3 :: r4) :=
                                  (validSlTail_props (mergedRunFrames_tail hm2) hvt2).2.1
                                exact ⟨hvt2, by rw [bitLenR_O01]; omega⟩
                          rcases validSl0_props hm2 hv0_2 with ⟨hb2_odd, hb2_3, hc2_odd, hc2_1, _⟩
                          have hc_eq : compSl ((.O01, 1) :: (.O1, d1) :: (.O01, d2) :: r3) =
                              2 ^ ((d1 + 3) / 2 + 1) * compSl ((.O01, d2) :: r3) + 3 := by
                            change 2 ^ (1 + 1) * (2 ^ ((d1 + 1) / 2) * compSl ((.O01, d2) :: r3)
                              + 1) - 1 = _
                            have hexp : (d1 + 3) / 2 + 1 = 2 + (d1 + 1) / 2 := by omega
                            rw [hexp, Nat.pow_add 2 2 ((d1 + 1) / 2)]
                            have h4 : (2 ^ 2 * 2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r3) =
                                4 * ((2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r3)) := by
                              simp only [show (2 : ℕ) ^ 2 = 4 from rfl]; ac_rfl
                            rw [h4]; change 4 * _ - 1 = _; omega
                          have hc_ne1 : compSl ((.O01, 1) :: (.O1, d1) :: (.O01, d2) :: r3)
                            ≠ 1 := by omega
                          rw [ite_eq_right hc_ne1] at hok
                          have hb_eq : stackBitLen specR ((.O01, 1) :: (.O1, d1) :: (.O01, d2)
                            :: r3) =
                              stackBitLen specR ((.O01, d2) :: r3) + (d1 + 3) + 2 := by
                            rw [bitLenR_O01, bitLenR_O1]; omega
                          refine ⟨.AL0, (.O1, d1 + 3) :: (.O01, d2) :: r3, hsm0, hm_out, ?_, ?_⟩
                          · dsimp only [validStateBool]
                            rw [hv0_2, Bool.true_and, okAl0_eq]
                            simp only [Bool.false_eq_true, ite_false]
                            rw [ite_eq_left (by omega : (d1 + 3) % 2 = 0),
                              ite_eq_right (Bool.eq_false_iff.mp (guard_al0_false hc2_1 hc2_odd
                                hb2_3 hb2_odd)),
                              ← hb_eq, show 2 ^ ((d1 + 3) / 2 + 1) * compSl ((.O01, d2) :: r3) + 1 =
                                compSl ((.O01, 1) :: (.O1, d1) :: (.O01, d2) :: r3) - 2 by omega]
                            exact hok
                          · rintro ⟨_, heq⟩
                            injection heq with _ htail
                            injection htail with h_o1 _
                            injection h_o1 with _ hd1_eq; omega
                  | succ k' =>
                      have hpush_eq : pushO1 0 (pushO1 1 (peelO01 (k' + 1) ((.O1, d1) :: r2))) =
                          (.O1, 2) :: (.O01, k') :: (.O1, d1) :: r2 := rfl
                      rw [hpush_eq] at hsm0
                      set xs_o : List (TokR × ℕ) := (.O01, k') :: (.O1, d1) :: r2
                      have hm_xs : MergedRunFrames specR xs_o := mrgR_peelO01 (k' + 1) hm_peel
                      have hm_out : MergedRunFrames specR ((.O1, 2) :: xs_o) := mrgR_pushO1 2 hm_xs
                      have hv0_xs : validSl0 xs_o = true := by
                        dsimp only [xs_o, validSl0]
                        simp only [Bool.and_eq_true, decide_eq_true_eq]
                        have hb_r : 1 ≤ stackBitLen specR ((.O1, d1) :: r2) :=
                          (validSlTail_props (mergedRunFrames_tail hmR) hvt).2.1
                        exact ⟨hvt, by rw [bitLenR_O01]; omega⟩
                      rcases validSl0_props hm_xs hv0_xs with ⟨hb_xs_odd, hb_xs_3, hc_xs_odd,
                        hc_xs_1, _⟩
                      have hc_eq : compSl ((.O01, k' + 2) :: (.O1, d1) :: r2) =
                          4 * compSl xs_o + 3 := by
                        dsimp only [xs_o, compSl]
                        have hp1 : 1 ≤ 2 ^ (k' + 1) * (compSl ((.O1, d1) :: r2) + 1) :=
                          Nat.mul_le_mul (pow2_pos_le _) (Nat.succ_pos _)
                        rw [show k' + 2 + 1 = 2 + (k' + 1) by omega, Nat.pow_add 2 2 (k' + 1)]
                        have h4 : (2 ^ 2 * 2 ^ (k' + 1)) * (compSl ((.O1, d1) :: r2) + 1) =
                            4 * (2 ^ (k' + 1) * (compSl ((.O1, d1) :: r2) + 1)) := by
                          simp only [show (2 : ℕ) ^ 2 = 4 from rfl]; ac_rfl
                        rw [h4]
                        generalize 2 ^ (k' + 1) * (compSl ((.O1, d1) :: r2) + 1) = P at hp1 ⊢
                        omega
                      have hc_ne1 : compSl ((.O01, k' + 2) :: (.O1, d1) :: r2) ≠ 1 := by omega
                      rw [ite_eq_right hc_ne1] at hok
                      have hb_eq : stackBitLen specR ((.O01, k' + 2) :: (.O1, d1) :: r2) =
                          stackBitLen specR xs_o + 2 + 2 := by
                        dsimp only [xs_o]; simp only [bitLenR_O01]; omega
                      refine ⟨.AL0, (.O1, 2) :: xs_o, hsm0, hm_out, ?_, ?_⟩
                      · change (validSl0 xs_o && okAl0 2 false (compSl xs_o)
                          (stackBitLen specR xs_o) L 3) = true
                        rw [hv0_xs, Bool.true_and, okAl0_eq]
                        simp only [Bool.false_eq_true, ite_false, ite_true]
                        rw [ite_eq_right (Bool.eq_false_iff.mp (guard_al0_false hc_xs_1 hc_xs_odd
                          hb_xs_3 hb_xs_odd)),
                          ← hb_eq, show 2 ^ (2 / 2 + 1) * compSl xs_o + 1 =
                            compSl ((.O01, k' + 2) :: (.O1, d1) :: r2) - 2 by
                              change 4 * compSl xs_o + 1 = _; omega]
                        exact hok
                      · rintro ⟨_, heq⟩
                        have hl := congrArg List.length heq; simp [xs_o] at hl

private theorem stepAl0_alg {L : List (TokL × ℕ)} {dR : ℕ} {xs : List (TokR × ℕ)}
    (hmR : MergedRunFrames specR ((.O1, dR) :: xs))
    (hvb : validStateBool .AL0 L ((.O1, dR) :: xs) = true) :
    ∃ md_o R_o,
      stepMacro1 (mkSys .AL0 L ((.O1, dR) :: xs)) = some (mkSys md_o (peelZeroL L).2 R_o) ∧
      MergedRunFrames specR R_o ∧
      validStateBool md_o (peelZeroL L).2 R_o = true ∧
      stackBitLen specR ((.O1, dR) :: xs) ≤ stackBitLen specR R_o := by
  set ex := (peelZeroL L).1
  set Ls := (peelZeroL L).2
  have hex_le2 : ex = 0 ∨ ex = 1 ∨ ex = 2 := by
    dsimp only [ex]
    cases L with
    | nil => left; rfl
    | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [peelZeroL]
  cases xs with
  | nil =>
      dsimp only [validStateBool] at hvb
      rw [okAl0_eq] at hvb
      simp only [ite_true] at hvb
      by_cases hbad : (dR % 2 ≠ 1 || dR + 2 < 5) = true
      · rw [ite_eq_left hbad] at hvb; nomatch hvb
      · rw [ite_eq_right hbad] at hvb
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
        have hdR_odd : dR % 2 = 1 := by omega
        have hdR3 : 3 ≤ dR := by omega
        rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp (guard_dl_false (by decide) rfl (by
          omega) (by omega))),
          ite_eq_left rfl] at hvb
        set M := (dR + 2 - 1) / 2
        have hM2 : 2 ≤ M := by omega
        have hdR_eq : dR = 2 * M - 1 := by omega
        have hsm0 : stepMacro1 (mkSys .AL0 L [(.O1, dR)]) =
            some (finishA (ex + dR + 3) Ls [(.O1, 0)]) := by
          dsimp only [stepMacro1, stepFromC]
          rw [show ex + 2 + dR + 1 = ex + dR + 3 by omega]
        rcases hex_le2 with h0 | h1 | h2
        · rw [ite_eq_left h0] at hvb
          have hm_eq : ex + dR + 3 = 2 * (M + 1) := by omega
          have hfin : finishA (ex + dR + 3) Ls [(.O1, 0)] =
              mkSys .AL0 Ls [(.O1, 0), (.O01, M - 1), (.O1, 0)] := by
            dsimp only [finishA]
            rw [hm_eq, ite_eq_right (by omega), show 2 * (M + 1) / 2 = M + 1 by omega,
              ite_eq_right (by omega), show M + 1 - 2 = M - 1 by omega]; rfl
          rw [hfin] at hsm0
          set xs_o : List (TokR × ℕ) := [(.O01, M - 1), (.O1, 0)]
          have hm_xs : MergedRunFrames specR xs_o := mrgR_pushO01 (M - 1) (mrgR_pushO1 0 mrgR_nil)
          have hm_out : MergedRunFrames specR ((.O1, 0) :: xs_o) := mrgR_pushO1 0 hm_xs
          have hbl_xs : stackBitLen specR xs_o = dR + 2 := by
            dsimp only [xs_o]; rw [bitLenR_O01, bitLenR_O1]; simp [stackBitLen]; omega
          have hcs_xs : compSl xs_o = 2 ^ M - 1 := by
            dsimp only [xs_o, compSl]; rw [show M - 1 + 1 = M by omega, Nat.zero_add, Nat.mul_one]
          have h2M : 2 ≤ 2 ^ M := calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
          have hco_1 : 1 ≤ compSl xs_o := by omega
          have hco_odd : compSl xs_o % 2 = 1 := by
            rw [hcs_xs, show M = (M - 1) + 1 by omega, Nat.pow_succ']
            have := pow2_pos_le (M - 1); omega
          have hv0_xs : validSl0 xs_o = true := by
            dsimp only [xs_o, validSl0, validSlTail]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨trivial, by
              rw [show stackBitLen specR [(.O01, M - 1), (.O1, 0)]
                = stackBitLen specR xs_o from rfl, hbl_xs];
              omega⟩
          have h2c : 2 * compSl xs_o + 1 = 2 ^ (M + 1) - 1 := by
            rw [hcs_xs, Nat.pow_succ' (n := M)]; omega
          refine ⟨.AL0, (.O1, 0) :: xs_o, hsm0, hm_out, ?_, by
            rw [bitLenR_O1, bitLenR_O1, hbl_xs]; simp [stackBitLen]; omega⟩
          change (validSl0 xs_o && okAl0 0 false (compSl xs_o) (stackBitLen specR xs_o) Ls 3) = true
          rw [hv0_xs, Bool.true_and, okAl0_zero_eq_okAl0E hco_1 hco_odd (by omega) (by omega),
            h2c, hbl_xs, show dR + 2 + 2 = dR + 4 by omega]
          cases hL : L with
          | nil =>
              rw [hL] at hvb
              have hLs_nil : Ls = [] := by dsimp only [Ls]; rw [hL]; rfl
              rw [hLs_nil]
              have h3 : 3 ≤ 2 ^ (M + 1) - 1 := by rw [Nat.pow_succ' (n := M)]; omega
              have hodd2 : (2 ^ (M + 1) - 1) % 2 = 1 := by
                rw [Nat.pow_succ' (n := M)]; omega
              rw [okAl0E_nil_of_gt1 h3 hodd2 (by omega) (by omega)]
              exact hvb
          | cons f r =>
              rw [hL] at hvb
              dsimp only [Ls]; rw [hL]
              rwa [show dR + 2 + 2 = dR + 4 by omega] at hvb
        · rw [ite_eq_right (by omega), ite_eq_left h1] at hvb
          have hm_eq : ex + dR + 3 = 2 * (M + 1) + 1 := by omega
          have hfin : finishA (ex + dR + 3) Ls [(.O1, 0)] =
              mkSys .DL Ls [(.O1, 0), (.O01, M), (.O1, 0)] := by
            dsimp only [finishA]
            rw [hm_eq, ite_eq_left (by omega), show (2 * (M + 1) + 1) / 2 = M + 1 by omega,
              ite_eq_right (by omega), show M + 1 - 1 = M by omega]; rfl
          rw [hfin] at hsm0
          set xs_o : List (TokR × ℕ) := [(.O01, M), (.O1, 0)]
          have hm_xs : MergedRunFrames specR xs_o := mrgR_pushO01 M (mrgR_pushO1 0 mrgR_nil)
          have hm_out : MergedRunFrames specR ((.O1, 0) :: xs_o) := mrgR_pushO1 0 hm_xs
          have hbl_xs : stackBitLen specR xs_o = dR + 4 := by
            dsimp only [xs_o]; rw [bitLenR_O01, bitLenR_O1]; simp [stackBitLen]; omega
          have hcs_xs : compSl xs_o = 2 ^ (M + 1) - 1 := by
            dsimp only [xs_o, compSl]; rw [Nat.zero_add, Nat.mul_one]
          have hv1_xs : validSl1 xs_o = true := by
            dsimp only [xs_o, validSl1, validSlTail]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨trivial, by
              rw [show stackBitLen specR [(.O01, M), (.O1, 0)] = stackBitLen specR xs_o from rfl,
                hbl_xs];
              omega⟩
          refine ⟨.DL, (.O1, 0) :: xs_o, hsm0, hm_out, ?_, by
            rw [bitLenR_O1, bitLenR_O1, hbl_xs]; simp [stackBitLen]; omega⟩
          dsimp only [validStateBool]
          rw [hv1_xs, Bool.true_and, hcs_xs, hbl_xs]; exact hvb
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2] at hvb
          have hm_eq : ex + dR + 3 = 2 * (M + 2) := by omega
          have hfin : finishA (ex + dR + 3) Ls [(.O1, 0)] =
              mkSys .AL0 Ls [(.O1, 0), (.O01, M), (.O1, 0)] := by
            dsimp only [finishA]
            rw [hm_eq, ite_eq_right (by omega), show 2 * (M + 2) / 2 = M + 2 by omega,
              ite_eq_right (by omega), show M + 2 - 2 = M by omega]; rfl
          rw [hfin] at hsm0
          set xs_o : List (TokR × ℕ) := [(.O01, M), (.O1, 0)]
          have hm_xs : MergedRunFrames specR xs_o := mrgR_pushO01 M (mrgR_pushO1 0 mrgR_nil)
          have hm_out : MergedRunFrames specR ((.O1, 0) :: xs_o) := mrgR_pushO1 0 hm_xs
          have hbl_xs : stackBitLen specR xs_o = dR + 4 := by
            dsimp only [xs_o]; rw [bitLenR_O01, bitLenR_O1]; simp [stackBitLen]; omega
          have hcs_xs : compSl xs_o = 2 ^ (M + 1) - 1 := by
            dsimp only [xs_o, compSl]; rw [Nat.zero_add, Nat.mul_one]
          have h2M1 : 4 ≤ 2 ^ (M + 1) := calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hco_1 : 1 ≤ compSl xs_o := by omega
          have hco_odd : compSl xs_o % 2 = 1 := by
            rw [hcs_xs, Nat.pow_succ' (n := M)]; have := pow2_pos_le M; omega
          have hv0_xs : validSl0 xs_o = true := by
            dsimp only [xs_o, validSl0, validSlTail]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨trivial, by
              rw [show stackBitLen specR [(.O01, M), (.O1, 0)] = stackBitLen specR xs_o from rfl,
                hbl_xs];
              omega⟩
          have h2c : 2 * compSl xs_o + 1 = 2 ^ (M + 2) - 1 := by
            rw [hcs_xs, Nat.pow_succ' (n := M + 1)]; omega
          refine ⟨.AL0, (.O1, 0) :: xs_o, hsm0, hm_out, ?_, by
            rw [bitLenR_O1, bitLenR_O1, hbl_xs]; simp [stackBitLen]; omega⟩
          change (validSl0 xs_o && okAl0 0 false (compSl xs_o) (stackBitLen specR xs_o) Ls 3) = true
          rw [hv0_xs, Bool.true_and, okAl0_zero_eq_okAl0E hco_1 hco_odd (by omega) (by omega),
            h2c, hbl_xs, show dR + 4 + 2 = dR + 6 by omega]
          cases hLs : Ls with
          | nil =>
              dsimp only [Ls] at hLs; rw [hLs] at hvb
              have h3 : 3 ≤ 2 ^ (M + 2) - 1 := by rw [Nat.pow_succ' (n := M + 1)]; omega
              have hodd2 : (2 ^ (M + 2) - 1) % 2 = 1 := by rw [Nat.pow_succ' (n := M + 1)]; omega
              rw [okAl0E_nil_of_gt1 h3 hodd2 (by omega) (by omega)]
              rwa [show dR + 2 + 4 = dR + 6 by omega] at hvb
          | cons g gs =>
              dsimp only [Ls] at hLs; rw [hLs] at hvb
              rwa [show dR + 2 + 4 = dR + 6 by omega] at hvb
  | cons f1 r1 =>
      dsimp only [validStateBool] at hvb
      simp only [Bool.and_eq_true] at hvb
      rcases hvb with ⟨hv0_xs, hok⟩
      have hm_xs : MergedRunFrames specR (f1 :: r1) := mergedRunFrames_tail hmR
      have hf1 : ∃ d2, f1 = (.O01, d2) := by
        rcases f1 with ⟨t1, d2⟩
        cases t1 with
        | O1 => nomatch hv0_xs
        | O01 => exact ⟨d2, rfl⟩
      rcases hf1 with ⟨d2, rfl⟩
      rcases validSl0_props hm_xs hv0_xs with ⟨hb_xs_odd, hb_xs_3, hc_xs_odd, hc_xs_1, _⟩
      set cur_m := ex + dR + 3
      have hsm0 : stepMacro1 (mkSys .AL0 L ((.O1, dR) :: (.O01, d2) :: r1)) =
          some (finishA cur_m Ls (pushO1 1 (peelO01 d2 r1))) := by
        dsimp only [stepMacro1, stepFromC]
        rw [show ex + 2 + dR + 1 = cur_m by omega]
      rcases finishA_afterC_props (by omega : 3 ≤ cur_m) Ls hm_xs hv0_xs with
        ⟨xs_o, hfin, hm_full, hm_xso, hodd_p, hev_p⟩
      rw [hfin] at hsm0
      rw [okAl0_eq] at hok
      simp only [Bool.false_eq_true, ite_false] at hok
      by_cases hev_dR : dR % 2 = 0
      · rw [ite_eq_left hev_dR, ite_eq_right (Bool.eq_false_iff.mp
          (guard_al0_false hc_xs_1 hc_xs_odd hb_xs_3 hb_xs_odd))] at hok
        set c_al := 2 ^ (dR / 2 + 1) * compSl ((.O01, d2) :: r1) + 1
        set b_al := stackBitLen specR ((.O01, d2) :: r1) + dR + 2
        have hp2 : 2 ≤ 2 ^ (dR / 2 + 1) := by
          rw [Nat.pow_succ']; have := pow2_pos_le (dR / 2); omega
        have hcal_ge3 : 3 ≤ c_al := by
          have := Nat.mul_le_mul hp2 hc_xs_1; omega
        have hcal_odd : c_al % 2 = 1 := by
          dsimp only [c_al]; rw [Nat.pow_succ', Nat.mul_assoc]; omega
        rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp (guard_dl_false (by omega) hcal_odd (by
          omega) (by omega))),
          ite_eq_right (by omega : c_al ≠ 1)] at hok
        rcases hex_le2 with h0 | h1 | h2
        · rw [ite_eq_left h0] at hok
          have hodd_m : cur_m % 2 = 1 := by omega
          rw [ite_eq_left hodd_m] at hsm0
          rcases hodd_p hodd_m with ⟨hv1_o, hcs_o, hbl_o⟩
          have hq_eq : cur_m / 2 = dR / 2 + 1 := by omega
          rw [hq_eq] at hcs_o hbl_o
          refine ⟨.DL, (.O1, 0) :: xs_o, hsm0, hm_full, ?_, by
            rw [bitLenR_O1, bitLenR_O1, hbl_o]; omega⟩
          dsimp only [validStateBool]
          rw [hv1_o, Bool.true_and, hcs_o, hbl_o,
            show 2 ^ (dR / 2 + 1) * compSl ((.O01, d2) :: r1) - 1 = c_al - 2 by omega,
            show stackBitLen specR ((.O01, d2) :: r1) + 2 * (dR / 2 + 1) = b_al by omega]
          exact hok
        · rw [ite_eq_right (by omega), ite_eq_left h1] at hok
          have hev_m : cur_m % 2 = 0 := by omega
          rw [ite_eq_right (by omega : ¬ cur_m % 2 = 1)] at hsm0
          rcases hev_p hev_m with ⟨hv0_o, hcs_o, hbl_o⟩
          rcases validSl0_props hm_xso hv0_o with ⟨hbo_odd, hbo_3, hco_odd, hco_1, _⟩
          have hq_eq : cur_m / 2 = dR / 2 + 2 := by omega
          rw [hq_eq] at hcs_o hbl_o
          have h2c : 2 * compSl xs_o + 1 = 2 * c_al - 3 := by
            rw [hcs_o, Nat.pow_succ', Nat.mul_assoc]; omega
          have hb_o2 : stackBitLen specR xs_o + 2 = b_al + 2 := by omega
          refine ⟨.AL0, (.O1, 0) :: xs_o, hsm0, hm_full, ?_, by rw [bitLenR_O1, bitLenR_O1]; omega⟩
          cases hxs : xs_o with
          | nil => rw [hxs] at hv0_o; nomatch hv0_o
          | cons f_o r_o =>
              dsimp only [validStateBool]
              rw [← hxs, hv0_o, Bool.true_and,
                okAl0_zero_eq_okAl0E hco_1 hco_odd hbo_3 hbo_odd, h2c, hb_o2]
              cases hLs : Ls with
              | nil =>
                  dsimp only [Ls] at hLs; rw [hLs] at hok
                  rw [okAl0E_nil_of_gt1 (by omega) (by omega) (by omega) (by omega)]
                  exact hok
              | cons g gs => dsimp only [Ls] at hLs; rw [hLs] at hok; exact hok
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2] at hok
          have hodd_m : cur_m % 2 = 1 := by omega
          rw [ite_eq_left hodd_m] at hsm0
          rcases hodd_p hodd_m with ⟨hv1_o, hcs_o, hbl_o⟩
          have hq_eq : cur_m / 2 = dR / 2 + 2 := by omega
          rw [hq_eq] at hcs_o hbl_o
          have hcs_2 : compSl xs_o = 2 * c_al - 3 := by
            rw [hcs_o, Nat.pow_succ', Nat.mul_assoc]; omega
          have hbl_2 : stackBitLen specR xs_o = b_al + 2 := by omega
          refine ⟨.DL, (.O1, 0) :: xs_o, hsm0, hm_full, ?_, by
            rw [bitLenR_O1, bitLenR_O1, hbl_2]; omega⟩
          dsimp only [validStateBool]
          rw [hv1_o, Bool.true_and, hcs_2, hbl_2]; exact hok
      · rw [ite_eq_right hev_dR, ite_eq_right (Bool.eq_false_iff.mp
          (guard_al0_false hc_xs_1 hc_xs_odd hb_xs_3 hb_xs_odd))] at hok
        have hcur_eq : dR + ex + 3 = cur_m := by omega
        rw [hcur_eq] at hok
        by_cases hodd_m : cur_m % 2 = 1
        · rw [ite_eq_left hodd_m] at hok hsm0
          rcases hodd_p hodd_m with ⟨hv1_o, hcs_o, hbl_o⟩
          refine ⟨.DL, (.O1, 0) :: xs_o, hsm0, hm_full, ?_, by
            rw [bitLenR_O1, bitLenR_O1, hbl_o]; omega⟩
          dsimp only [validStateBool]
          rw [hv1_o, Bool.true_and, hcs_o, hbl_o]; exact hok
        · rw [ite_eq_right hodd_m] at hok hsm0
          rcases hev_p (by omega) with ⟨hv0_o, hcs_o, hbl_o⟩
          rcases validSl0_props hm_xso hv0_o with ⟨hbo_odd, hbo_3, hco_odd, hco_1, _⟩
          refine ⟨.AL0, (.O1, 0) :: xs_o, hsm0, hm_full, ?_, by rw [bitLenR_O1, bitLenR_O1]; omega⟩
          cases hxs : xs_o with
          | nil => rw [hxs] at hv0_o; nomatch hv0_o
          | cons f_o r_o =>
              dsimp only [validStateBool]
              rw [← hxs, hv0_o, Bool.true_and,
                okAl0_zero_eq_okAl0E hco_1 hco_odd hbo_3 hbo_odd, hcs_o, hbl_o]
              exact hok

private theorem stepDl_fromC_alg {m0 dR_1 : ℕ} (hm3 : 3 ≤ m0 + dR_1 + 1)
    (Lnext : List (TokL × ℕ)) {xs : List (TokR × ℕ)}
    (hm_xs : MergedRunFrames specR xs) (hv1_xs : validSl1 xs = true)
    (hok : (if (m0 + dR_1 + 1) % 2 = 1 then
              okDl 0 ((2 ^ ((m0 + dR_1 + 1) / 2)) * compSl xs - 1)
                (stackBitLen specR xs + 2 * ((m0 + dR_1 + 1) / 2)) Lnext 3
            else
              okAl0E ((2 ^ ((m0 + dR_1 + 1) / 2)) * compSl xs - 1)
                (stackBitLen specR xs + 2 * ((m0 + dR_1 + 1) / 2)) Lnext 3) = true) :
    ∃ md_o xs_o,
      stepFromC m0 Lnext ((.O1, dR_1) :: xs) = some (mkSys md_o Lnext ((.O1, 0) :: xs_o)) ∧
      MergedRunFrames specR ((.O1, 0) :: xs_o) ∧
      validStateBool md_o Lnext ((.O1, 0) :: xs_o) = true ∧
      stackBitLen specR xs + (m0 + dR_1) ≤ stackBitLen specR ((.O1, 0) :: xs_o) := by
  cases xs with
  | nil => nomatch hv1_xs
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d2⟩
      cases t1 with
      | O1 => nomatch hv1_xs
      | O01 =>
          have hv0_xs := validSl1_to_validSl0 hv1_xs
          rcases finishA_afterC_props hm3 Lnext hm_xs hv0_xs with
            ⟨xs_o, hfin, hm_full, hm_xso, hodd_p, hev_p⟩
          have hsc : stepFromC m0 Lnext ((.O1, dR_1) :: (.O01, d2) :: r1) =
              some (mkSys (if (m0 + dR_1 + 1) % 2 = 1 then .DL else .AL0) Lnext
                ((.O1, 0) :: xs_o)) := by
            dsimp only [stepFromC]; rw [hfin]
          by_cases hodd : (m0 + dR_1 + 1) % 2 = 1
          · rw [ite_eq_left hodd] at hok hsc
            rcases hodd_p hodd with ⟨hv1_o, hcs_o, hbl_o⟩
            refine ⟨.DL, xs_o, hsc, hm_full, ?_, by rw [bitLenR_O1, hbl_o]; omega⟩
            dsimp only [validStateBool]
            rw [hv1_o, Bool.true_and, hcs_o, hbl_o]; exact hok
          · rw [ite_eq_right hodd] at hok hsc
            rcases hev_p (by omega) with ⟨hv0_o, hcs_o, hbl_o⟩
            rcases validSl0_props hm_xso hv0_o with ⟨hbo_odd, hbo_3, hco_odd, hco_1, _⟩
            refine ⟨.AL0, xs_o, hsc, hm_full, ?_, by rw [bitLenR_O1]; omega⟩
            cases hxs : xs_o with
            | nil => rw [hxs] at hv0_o; nomatch hv0_o
            | cons f_o r_o =>
                dsimp only [validStateBool]
                rw [← hxs, hv0_o, Bool.true_and,
                  okAl0_zero_eq_okAl0E hco_1 hco_odd hbo_3 hbo_odd, hcs_o, hbl_o]
                exact hok

-- ============================================================================
-- 6. Left-Tape Algebra, Zero-Drain, Core Closure, and Empty/Z00 Bounce Lemmas
-- ============================================================================

-- 6A. `pushZerosL`, `peelZeroL`, `okBr`, and `okDl_drain_3k`

private theorem prependZ00_snoc : ∀ (n : ℕ) (L : List (TokL × ℕ)),
    prependZ00 n ((.Z00, 0) :: L) = (.Z00, 0) :: prependZ00 n L
  | 0, _ => rfl
  | n + 1, L => by simp only [prependZ00, prependZ00_snoc n L]

private theorem pushZerosL_ne_nil (cnt : ℕ) {L : List (TokL × ℕ)} (hne : L ≠ []) :
    pushZerosL cnt L ≠ [] := by
  dsimp [pushZerosL]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd]; exact prependZ00_ne_nil _ (bumpZeroL_ne_nil hne)
  · rw [ite_eq_right hodd]; exact prependZ00_ne_nil _ hne

private theorem pushZerosL_zero (L : List (TokL × ℕ)) : pushZerosL 0 L = L := rfl

private theorem pushZerosL_one (L : List (TokL × ℕ)) : pushZerosL 1 L = bumpZeroL L := rfl

private theorem pushZerosL_add2 (n : ℕ) (L : List (TokL × ℕ)) :
    pushZerosL (n + 2) L = (.Z00, 0) :: pushZerosL n L := by
  dsimp [pushZerosL]
  have hq : (n + 2) / 2 = n / 2 + 1 := by omega
  have hm : (n + 2) % 2 = n % 2 := by omega
  rw [hq, hm, prependZ00]

private theorem bumpZeroL_bumpZeroL : ∀ {L : List (TokL × ℕ)},
    MergedRunFrames specL L → AnchoredFrames specL L → L ≠ [] →
    bumpZeroL (bumpZeroL L) = (.Z00, 0) :: L
  | [], _, _, hne => absurd rfl hne
  | (.W01, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by cases r with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      cases r with
      | nil => rfl
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg <;> dsimp [bumpZeroL, pushW001, pushRun, peelW001]
  | (.D011, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by cases r with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0; rfl
  | (.W001, d) :: r, hm, _, _ => by
      dsimp [bumpZeroL]
      cases d with
      | zero =>
          cases r with
          | nil => rfl
          | cons g gs =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | W001 => exact False.elim (hm.2.1 (by decide) rfl)
              | Z00 | W01 | D011 | D0011 => rfl
      | succ d' =>
          dsimp [pushW001, pushRun, peelW001]
  | (.D0011, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by cases r with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0; rfl
  | (.Z00, d) :: r, hm, ha, _ => by
      have hd0 : d = 0 := by cases r with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      cases r with
      | nil => exact False.elim (z00_not_last ha)
      | cons g gs =>
          dsimp [bumpZeroL]
          rw [bumpZeroL_bumpZeroL (mergedRunFrames_tail hm) (anchoredFrames_tail ha) (fun hc =>
            nomatch hc)]

private theorem pushZerosL_succ (n : ℕ) {L : List (TokL × ℕ)}
    (hm : MergedRunFrames specL L) (ha : AnchoredFrames specL L) (hne : L ≠ []) :
    pushZerosL (n + 1) L = pushZerosL n (bumpZeroL L) := by
  dsimp [pushZerosL]
  by_cases hodd : n % 2 = 1
  · have hev : ¬ ((n + 1) % 2 = 1) := by omega
    have hq : (n + 1) / 2 = n / 2 + 1 := by omega
    rw [ite_eq_right hev, ite_eq_left hodd, hq, bumpZeroL_bumpZeroL hm ha hne, prependZ00_snoc,
      prependZ00]
  · have hod : (n + 1) % 2 = 1 := by omega
    have hq : (n + 1) / 2 = n / 2 := by omega
    rw [ite_eq_left hod, ite_eq_right hodd, hq]

private theorem pushZerosL_add : ∀ (a b : ℕ) {L : List (TokL × ℕ)},
    MergedRunFrames specL L → AnchoredFrames specL L → L ≠ [] →
    pushZerosL (a + b) L = pushZerosL a (pushZerosL b L)
  | a, 0, _, _, _, _ => by simp [pushZerosL_zero]
  | a, b + 1, L, hm, ha, hne => by
      rw [show a + (b + 1) = (a + b) + 1 by omega,
        pushZerosL_succ (a + b) hm ha hne,
        pushZerosL_succ b hm ha hne]
      exact pushZerosL_add a b (mrgL_bumpZeroL hm) (ancL_bumpZeroL ha) (bumpZeroL_ne_nil hne)

private theorem peelZeroL_bumpZeroL : ∀ {L : List (TokL × ℕ)},
    MergedRunFrames specL L → AnchoredFrames specL L → L ≠ [] →
    peelZeroL (bumpZeroL L) = (0, L)
  | [], _, _, hne => absurd rfl hne
  | (.W01, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by cases r with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      cases r with
      | nil => rfl
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg <;> dsimp [bumpZeroL, pushW001, pushRun, peelZeroL, peelW001]
  | (.D011, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by cases r with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0; rfl
  | (.W001, d) :: r, hm, _, _ => by
      dsimp [bumpZeroL, peelZeroL]
      cases d with
      | zero =>
          cases r with
          | nil => rfl
          | cons g gs =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | W001 => exact False.elim (hm.2.1 (by decide) rfl)
              | Z00 | W01 | D011 | D0011 => rfl
      | succ d' =>
          dsimp [pushW001, pushRun, peelW001]
  | (.D0011, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by cases r with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0; rfl
  | (.Z00, d) :: r, hm, ha, _ => by
      have hd0 : d = 0 := by cases r with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      cases r with
      | nil => exact False.elim (z00_not_last ha)
      | cons g gs =>
          have hmr := mergedRunFrames_tail hm
          have har := anchoredFrames_tail ha
          have hner : (g :: gs) ≠ [] := fun hc => nomatch hc
          have hbb := bumpZeroL_bumpZeroL hmr har hner
          dsimp only [bumpZeroL]
          cases hb : bumpZeroL (g :: gs) with
          | nil => exact False.elim (bumpZeroL_ne_nil hner hb)
          | cons f rf =>
              rcases f with ⟨tf, df⟩
              cases tf with
              | W01 =>
                  have hbm : bumpZeroL ((.W01, df) :: rf) = pushW001 0 rf := rfl
                  rw [hb] at hbb; rw [hbm] at hbb
                  dsimp only [peelZeroL]; rw [hbm, hbb]
              | D011 =>
                  have hbm : bumpZeroL ((.D011, df) :: rf) = (.D0011, 0) :: rf := rfl
                  rw [hb] at hbb; rw [hbm] at hbb
                  dsimp only [peelZeroL]; rw [hbm, hbb]
              | Z00 | W001 | D0011 =>
                  rw [hb] at hbb
                  dsimp only [peelZeroL]; rw [hbb]

private theorem peelZeroL_pushZerosL_succ (n : ℕ) {L : List (TokL × ℕ)}
    (hm : MergedRunFrames specL L) (ha : AnchoredFrames specL L) (hne : L ≠ []) :
    peelZeroL (pushZerosL (n + 1) L) = (0, pushZerosL n L) := by
  induction n generalizing L with
  | zero => exact peelZeroL_bumpZeroL hm ha hne
  | succ n ih =>
      rw [pushZerosL_add2 n L]
      cases hL : pushZerosL n L with
      | nil => exact False.elim (pushZerosL_ne_nil n hne hL)
      | cons f rf =>
          rw [show pushZerosL (n + 1) L = bumpZeroL (pushZerosL n L) by
            rw [show n + 1 = 1 + n by omega, pushZerosL_add 1 n hm ha hne, pushZerosL_one]]
          rcases f with ⟨tf, df⟩
          rw [hL]
          cases tf <;> dsimp [peelZeroL, bumpZeroL]

private theorem push3m1_w01_rew (m : ℕ) (sub : List (TokL × ℕ)) :
    pushZerosL (3 * m + 1) ((.W01, 0) :: sub) = pushZerosL (3 * m) (pushW001 0 sub) := by
  by_cases hsub : sub = []
  · subst hsub
    dsimp [pushZerosL, pushW001, pushRun, bumpZeroL]
    by_cases hodd : (3 * m) % 2 = 1
    · have hev2 : ¬ ((3 * m + 1) % 2 = 1) := by omega
      have hq2 : (3 * m + 1) / 2 = (3 * m) / 2 + 1 := by omega
      rw [ite_eq_left hodd, ite_eq_right hev2, hq2, prependZ00_snoc]; rfl
    · have hod2 : (3 * m + 1) % 2 = 1 := by omega
      have hq2 : (3 * m + 1) / 2 = (3 * m) / 2 := by omega
      rw [ite_eq_right hodd, ite_eq_left hod2, hq2]
  · dsimp [pushZerosL]
    by_cases hodd : (3 * m) % 2 = 1
    · have hev2 : ¬ ((3 * m + 1) % 2 = 1) := by omega
      have hq2 : (3 * m + 1) / 2 = (3 * m) / 2 + 1 := by omega
      rw [ite_eq_left hodd, ite_eq_right hev2, hq2]
      cases sub with
      | nil => exact absurd rfl hsub
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | W001 =>
              dsimp [pushW001, pushRun, bumpZeroL, peelW001]
              rw [prependZ00_snoc]; rfl
          | Z00 | W01 | D011 | D0011 =>
              dsimp [pushW001, pushRun, bumpZeroL]; rw [prependZ00_snoc]; rfl
    · have hod2 : (3 * m + 1) % 2 = 1 := by omega
      have hq2 : (3 * m + 1) / 2 = (3 * m) / 2 := by omega
      rw [ite_eq_right hodd, ite_eq_left hod2, hq2]; rfl

private theorem okBr_one_eq_okDl (M : ℕ) (L : List (TokL × ℕ)) (ar : ℕ) (hM2 : 2 ≤ M) :
    okBr 1 (2 * M + 1) L ar = okDl 0 (2 ^ M - 1) (2 * M + 1) L ar := by
  have hbad := guard_dl_false (c := 1) (b := 2 * M + 1) (by decide) (by decide) (by omega) (by
    omega)
  rw [okBr_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_left rfl]
  dsimp only
  rw [show (2 * M + 1 - 1) / 2 = M by omega]

private theorem okBr_ge5_eq_okDl {c b ar : ℕ} {L : List (TokL × ℕ)}
    (hc5 : 5 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hp0 : (peelZeroL L).1 = 0) :
    okBr c b L ar = okDl 0 (c - 4) b (peelZeroL L).2 ar := by
  have hbad1 := guard_dl_false (by omega : 1 ≤ c) hcodd hb5 hbodd
  have hbad2 := guard_dl_false (c := c - 2) (by omega) (by omega) hb5 hbodd
  rw [okBr_eq, ite_eq_right (Bool.eq_false_iff.mp hbad1), ite_eq_right (by omega),
    okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad2), ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_left hp0, show c - 2 - 2 = c - 4 by omega]

private theorem okBr_three_to_okDl {L0 : List (TokL × ℕ)} (k M ar : ℕ)
    (hm0 : MergedRunFrames specL L0) (ha0 : AnchoredFrames specL L0) (hne0 : L0 ≠ [])
    (hM2 : 2 ≤ M) :
    okBr 3 (2 * M + 1) (pushZerosL (3 * k + 2) L0) ar =
      okDl 0 (2 ^ (M + 1) - 3) (2 * (M + 1) + 1) (pushZerosL (3 * k) L0) ar := by
  have hbad3 := guard_dl_false (c := 3) (b := 2 * M + 1) (by decide) (by decide) (by omega) (by
    omega)
  have hbad1 := guard_dl_false (c := 1) (b := 2 * M + 1) (by decide) (by decide) (by omega) (by
    omega)
  have hp1 : peelZeroL (pushZerosL (3 * k + 2) L0) = (0, pushZerosL (3 * k + 1) L0) := by
    rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
    exact peelZeroL_pushZerosL_succ (3 * k + 1) hm0 ha0 hne0
  have hp2 : peelZeroL (pushZerosL (3 * k + 1) L0) = (0, pushZerosL (3 * k) L0) :=
    peelZeroL_pushZerosL_succ (3 * k) hm0 ha0 hne0
  rw [okBr_eq, ite_eq_right (Bool.eq_false_iff.mp hbad3), ite_eq_right (by decide)]
  rw [show (3 : ℕ) - 2 = 1 by decide, okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad1),
    ite_eq_left rfl]
  dsimp only
  rw [hp1, ite_eq_left rfl]
  cases hL2 : pushZerosL (3 * k + 2) L0 with
  | nil => exact False.elim (pushZerosL_ne_nil _ hne0 hL2)
  | cons f2 r2 =>
      dsimp only
      have hdiv : (2 * M + 1 - 1) / 2 = M := by omega
      have h2M1 : 8 ≤ 2 ^ (M + 1) :=
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2M1_odd : (2 ^ (M + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ']; have := pow2_pos_le M; omega
      have hbad_c1 := guard_dl_false (c := 2 ^ (M + 1) - 1) (b := 2 * M + 1 + 2)
        (by omega) h2M1_odd (by omega) (by omega)
      rw [hdiv, okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad_c1), ite_eq_right (by omega)]
      dsimp only
      rw [hp2, ite_eq_left rfl, show 2 ^ (M + 1) - 1 - 2 = 2 ^ (M + 1) - 3 by omega,
        show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by omega]

private theorem okDl_empty_core {dR c b ar : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hcore : okEmptyCore dR c b = true) :
    okDl dR c b [] ar = true := by
  have hbad := guard_dl_false hc1 hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only; rw [ite_eq_left hcore]

private theorem okDl_z00_drain0 {k c b d0 ar : ℕ} {g : TokL × ℕ} {gs : List (TokL × ℕ)}
    (hc5 : 5 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hkb : 2 * k + 3 ≤ b) (hp0 : (peelZeroL (g :: gs)).1 = 0)
    (hnext : okDl 0 (c - 4) b (pushZerosL (3 * k + 1) ((.W01, 0) :: (peelZeroL (g :: gs)).2)) ar
      = true) :
    okDl (3 * k) c b ((.Z00, d0) :: g :: gs) ar = true := by
  have hbad := guard_dl_false (by omega : 1 ≤ c) hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  by_cases hsh : (3 * k % 3 = 0 && okAll2Shortcut (3 * k / 3) c b ((.Z00, d0) :: g :: gs)) = true
  · rw [ite_eq_left hsh]
  · rw [ite_eq_right hsh]
    have h13 : (c = 1 || c = 3 : Bool) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hc5b : (decide (5 ≤ c) && decide (2 * (3 * k / 3) + 3 ≤ b)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [ite_eq_right (Bool.eq_false_iff.mp h13), ite_eq_left hc5b, ite_eq_left hp0]
    exact hnext

private theorem okDl_z00_drain1 {k c b d0 ar : ℕ} {g : TokL × ℕ} {gs : List (TokL × ℕ)}
    (hc5 : 5 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hkb : 2 * k + 3 ≤ b) (hp1 : (peelZeroL (g :: gs)).1 = 1)
    (hnext : okDl 0 (c - 4) b (pushZerosL (3 * k + 1) ((.D011, 0) :: (peelZeroL (g :: gs)).2)) ar
      = true) :
    okDl (3 * k) c b ((.Z00, d0) :: g :: gs) ar = true := by
  have hbad := guard_dl_false (by omega : 1 ≤ c) hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  by_cases hsh : (3 * k % 3 = 0 && okAll2Shortcut (3 * k / 3) c b ((.Z00, d0) :: g :: gs)) = true
  · rw [ite_eq_left hsh]
  · rw [ite_eq_right hsh]
    have h13 : (c = 1 || c = 3 : Bool) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hc5b : (decide (5 ≤ c) && decide (2 * (3 * k / 3) + 3 ≤ b)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [ite_eq_right (Bool.eq_false_iff.mp h13), ite_eq_left hc5b, ite_eq_right (by omega),
      ite_eq_left hp1]
    exact hnext

private theorem okDl_w001_step {dR d0 c b ar : ℕ} {rest : List (TokL × ℕ)}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    okDl dR c b ((.W001, d0) :: rest) ar = okDl (dR + 3 * d0 + 3) c b rest ar := by
  have hbad := guard_dl_false hc1 hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]

private theorem okDl_pushW001_zero {dR c b ar : ℕ} {rest : List (TokL × ℕ)}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    okDl dR c b (pushW001 0 rest) ar = okDl (dR + 3) c b rest ar := by
  cases rest with
  | nil =>
      dsimp [pushW001, pushRun]
      rw [okDl_w001_step hc1 hcodd hb5 hbodd]
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | W001 =>
          dsimp [pushW001, pushRun]
          rw [okDl_w001_step hc1 hcodd hb5 hbodd, okDl_w001_step hc1 hcodd hb5 hbodd]
          congr 1; omega
      | Z00 | W01 | D011 | D0011 =>
          dsimp [pushW001, pushRun]
          rw [okDl_w001_step hc1 hcodd hb5 hbodd]

private theorem okDl_drain_3k :
    ∀ (m k0 c b : ℕ) (L0 : List (TokL × ℕ)) (ar : ℕ),
      MergedRunFrames specL L0 → AnchoredFrames specL L0 → L0 ≠ [] →
      4 * (2 ^ k0) * (2 ^ m - 1) + 1 ≤ c →
      c % 2 = 1 →
      2 * (k0 + m) + 3 ≤ b →
      5 ≤ b → b % 2 = 1 →
      okDl (3 * (k0 + m)) (c - 4 * (2 ^ k0) * (2 ^ m - 1)) b L0 ar = true →
      okDl (3 * k0) c b (pushZerosL (3 * m) L0) ar = true
  | 0, k0, c, b, L0, ar, _, _, _, _, _, _, _, _, hnext => by
      simpa [pushZerosL_zero] using hnext
  | 1, k0, c, b, L0, ar, hm0, ha0, hne0, hc_lo, hcodd, hkb, hb5, hbodd, hnext => by
      have hp_k0 : 1 ≤ 2 ^ k0 := pow2_pos_le k0
      have hc5 : 5 ≤ c := by
        simp only [Nat.pow_one, show (2 : ℕ) - 1 = 1 by decide, Nat.mul_one] at hc_lo; omega
      have hrew : pushZerosL 3 L0 = (.Z00, 0) :: bumpZeroL L0 := by
        rw [show (3 : ℕ) = 1 + 2 by decide, pushZerosL_add2, pushZerosL_one]
      rw [hrew]
      cases hbm : bumpZeroL L0 with
      | nil => exact False.elim (bumpZeroL_ne_nil hne0 hbm)
      | cons g gs =>
          have hp0_bm : peelZeroL (g :: gs) = (0, L0) := by
            rw [← hbm]; exact peelZeroL_bumpZeroL hm0 ha0 hne0
          apply okDl_z00_drain0 hc5 hcodd hb5 hbodd (by omega) (congrArg Prod.fst hp0_bm)
          rw [congrArg Prod.snd hp0_bm, push3m1_w01_rew k0 L0]
          have hsub : c - 4 - 4 * (2 ^ 0) * (2 ^ k0 - 1) = c - 4 * (2 ^ k0) * (2 ^ 1 - 1) := by
            simp only [Nat.pow_zero, Nat.pow_one]; omega
          have hm_w : MergedRunFrames specL (pushW001 0 L0) := mrgL_pushW001 0 hm0
          have ha_w : AnchoredFrames specL (pushW001 0 L0) := ancL_pushW001 0 ha0
          have hne_w : pushW001 0 L0 ≠ [] := by
            cases L0 with
            | nil => exact absurd rfl hne0
            | cons f r => rcases f with ⟨tf, df⟩; cases tf <;> simp [pushW001, pushRun]
          apply okDl_drain_3k k0 0 (c - 4) b (pushW001 0 L0) ar hm_w ha_w hne_w
            (by simp only [Nat.pow_zero]; simp only [Nat.pow_one] at hc_lo; omega)
            (by omega) (by omega) hb5 hbodd
          rw [Nat.zero_add, hsub, okDl_pushW001_zero (by omega) (by omega) hb5 hbodd]
          simpa [show 3 * k0 + 3 = 3 * (k0 + 1) by omega] using hnext
  | m' + 2, k0, c, b, L0, ar, hm0, ha0, hne0, hc_lo, hcodd, hkb, hb5, hbodd, hnext => by
      have hm1_l : MergedRunFrames specL (pushZerosL (3 * m' + 3) L0) := mrgL_pushZerosL _ hm0
      have ha1_l : AnchoredFrames specL (pushZerosL (3 * m' + 3) L0) := ancL_pushZerosL _ hne0 ha0
      have hne1_l : pushZerosL (3 * m' + 3) L0 ≠ [] := pushZerosL_ne_nil _ hne0
      have hsplit : pushZerosL (3 * (m' + 2)) L0 =
          pushZerosL 3 (pushZerosL (3 * (m' + 1)) L0) := by
        rw [show 3 * (m' + 2) = 3 + 3 * (m' + 1) by omega]
        exact pushZerosL_add 3 (3 * (m' + 1)) hm0 ha0 hne0
      rw [hsplit]
      have hp_k0 : 1 ≤ 2 ^ k0 := pow2_pos_le k0
      have hp_m1 : 2 ≤ 2 ^ (m' + 1) :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_m2 : 2 ^ (m' + 2) = 2 * 2 ^ (m' + 1) := by rw [Nat.pow_succ']
      have hpow_k1 : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ']
      have hc_lo1 : 4 * (2 ^ k0) * (2 ^ 1 - 1) + 1 ≤ c := by
        rw [hpow_m2] at hc_lo; simp only [Nat.pow_one]
        have := Nat.mul_le_mul_left (4 * 2 ^ k0) (show 1 ≤ 2 * 2 ^ (m' + 1) - 1 by omega)
        omega
      apply okDl_drain_3k 1 k0 c b (pushZerosL (3 * (m' + 1)) L0) ar
        hm1_l ha1_l hne1_l hc_lo1 hcodd (by omega) hb5 hbodd
      have hdrop_eq : c - 4 * (2 ^ k0) * (2 ^ 1 - 1) - 4 * (2 ^ (k0 + 1)) * (2 ^ (m' + 1) - 1) =
          c - 4 * (2 ^ k0) * (2 ^ (m' + 2) - 1) := by
        rw [hpow_m2, hpow_k1]; simp only [Nat.pow_one]
        have h1 : 4 * (2 ^ k0) * (2 * 2 ^ (m' + 1) - 1) =
            4 * (2 ^ k0) + 4 * (2 * 2 ^ k0) * (2 ^ (m' + 1) - 1) := by
          have : 2 * 2 ^ (m' + 1) - 1 = 1 + 2 * (2 ^ (m' + 1) - 1) := by omega
          rw [this]; ring
        omega
      have hc_lo2 : 4 * (2 ^ (k0 + 1)) * (2 ^ (m' + 1) - 1) + 1 ≤ c - 4 * (2 ^ k0)
        * (2 ^ 1 - 1) := by
        rw [hpow_m2] at hc_lo; rw [hpow_k1]; simp only [Nat.pow_one]
        have : 4 * (2 ^ k0) * (2 * 2 ^ (m' + 1) - 1) =
            4 * (2 ^ k0) + 4 * (2 * 2 ^ k0) * (2 ^ (m' + 1) - 1) := by
          have : 2 * 2 ^ (m' + 1) - 1 = 1 + 2 * (2 ^ (m' + 1) - 1) := by omega
          rw [this]; ring
        omega
      apply okDl_drain_3k (m' + 1) (k0 + 1) (c - 4 * (2 ^ k0) * (2 ^ 1 - 1)) b L0 ar
        hm0 ha0 hne0 hc_lo2 (by simp only [Nat.pow_one]; omega) (by omega) hb5 hbodd
      rw [show k0 + 1 + (m' + 1) = k0 + (m' + 2) by omega, hdrop_eq]
      exact hnext

-- 6B. `splitAll2Aux` Algebra & Unified `InPool` Induction Engine

private theorem splitAll2Aux_shift : ∀ (L : List (TokL × ℕ)) (k d dr : ℕ),
    splitAll2Aux (k + d) dr L =
      let r := splitAll2Aux k 0 L
      (r.1 + d, dr + (2 ^ d) * r.2.1, r.2.2)
  | [], k, d, dr => by simp [splitAll2Aux]
  | (.W001, d0) :: rest, k, d, dr => by
      dsimp only [splitAll2Aux]
      rw [show k + d + d0 + 1 = (k + d0 + 1) + d by omega]
      exact splitAll2Aux_shift rest (k + d0 + 1) d dr
  | (.Z00, d0) :: (.Z00, d1) :: (.W01, d2) :: rest, k, d, dr => by
      dsimp only [splitAll2Aux]
      rw [show k + d + 2 = (k + 2) + d by omega,
        splitAll2Aux_shift rest (k + 2) d (dr + 4 * (2 ^ (k + d))),
        splitAll2Aux_shift rest (k + 2) 0 (0 + 4 * (2 ^ k))]
      simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
      rw [Nat.pow_add 2 k d]
      congr 1; congr 1; ring
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.W001, d3) :: rest, k, d, dr => by
      dsimp only [splitAll2Aux]
      rw [show k + d + d3 + 3 = (k + d3 + 3) + d by omega,
        splitAll2Aux_shift rest (k + d3 + 3) d (dr + 12 * (2 ^ (k + d))),
        splitAll2Aux_shift rest (k + d3 + 3) 0 (0 + 12 * (2 ^ k))]
      simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
      rw [Nat.pow_add 2 k d]
      congr 1; congr 1; ring
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.Z00, d4) :: rest, k, d, dr => by
      dsimp only [splitAll2Aux]
      rw [show k + d + 2 = (k + 2) + d by omega,
        splitAll2Aux_shift ((.Z00, d4) :: rest) (k + 2) d (dr + 12 * (2 ^ (k + d))),
        splitAll2Aux_shift ((.Z00, d4) :: rest) (k + 2) 0 (0 + 12 * (2 ^ k))]
      simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
      rw [Nat.pow_add 2 k d]
      congr 1; congr 1; ring
  | [(.Z00, d0), (.W001, 0)], k, d, dr => by
      simp only [splitAll2Aux]
      rw [show k + d + 1 = k + 1 + d by omega, Nat.pow_add 2 k d]
      congr 1; congr 1; ring
  | [(.Z00, d0), (.Z00, d1), (.Z00, d2), (.W01, d3)], k, d, dr => by
      simp only [splitAll2Aux]
      rw [show k + d + 2 = k + 2 + d by omega, Nat.pow_add 2 k d]
      congr 1; congr 1; ring
  | [(.Z00, d0)], k, d, dr => by simp [splitAll2Aux]
  | [(.Z00, d0), (.W001, _ + 1)], k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.W001, _) :: _ :: _, k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.W01, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.D011, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.D0011, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | [(.Z00, d0), (.Z00, d1)], k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.Z00, d1) :: (.W001, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.Z00, d1) :: (.D011, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.Z00, d1) :: (.D0011, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | [(.Z00, d0), (.Z00, d1), (.Z00, d2)], k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.W01, _) :: _ :: _, k, d, dr => by
      simp [splitAll2Aux]
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.D011, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.D0011, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | (.W01, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | (.D011, _) :: _, k, d, dr => by simp [splitAll2Aux]
  | (.D0011, _) :: _, k, d, dr => by simp [splitAll2Aux]

private inductive PoolKind
  | nil
  | w01
  | zw
  | zzw0
  | halt (g : TokL × ℕ) (gs : List (TokL × ℕ))

private def poolBaseMrgAnc (pk : PoolKind) : Prop :=
  match pk with
  | .halt g gs =>
      MergedRunFrames specL ((.W01, 0) :: g :: gs) ∧
      AnchoredFrames specL ((.W01, 0) :: g :: gs)
  | _ => True

private inductive InPool : PoolKind → ℕ → ℕ → List (TokL × ℕ) → Prop
  | nil : InPool .nil 0 0 []
  | w01Base (r : ℕ) : InPool .w01 r (4 * (2 ^ r - 1)) (pushZerosL (3 * r) [(.W01, 0)])
  | zwBase (r : ℕ) : InPool .zw r (4 * (2 ^ r - 1)) (pushZerosL (3 * r) [(.Z00, 0), (.W01, 0)])
  | zzw0Base (r : ℕ) :
      InPool .zzw0 r (4 * (2 ^ r - 1)) (pushZerosL (3 * r) [(.Z00, 0), (.Z00, 0), (.W001, 0)])
  | haltBase (g : TokL × ℕ) (gs : List (TokL × ℕ)) :
      InPool (.halt g gs) 0 0 ((.W01, 0) :: g :: gs)
  | step {pk : PoolKind} (m kf dr : ℕ) {sub : List (TokL × ℕ)} :
      InPool pk kf dr sub →
      InPool pk (m + 1 + kf) (4 * (2 ^ m - 1) + (2 ^ (m + 1)) * dr)
        (pushZerosL (3 * m + 1) ((.W01, 0) :: sub))

private theorem inPool_mrg_anc {pk : PoolKind} (hba : poolBaseMrgAnc pk) :
    ∀ {kf dr L}, InPool pk kf dr L → MergedRunFrames specL L ∧ AnchoredFrames specL L
  | _, _, _, .nil => ⟨mrgL_nil, trivial⟩
  | _, _, _, .w01Base _ =>
      ⟨mrgL_pushZerosL _ (mergedRunFrames_cons_fixed rfl mrgL_nil),
       ancL_pushZerosL _ (fun hc => nomatch hc) (ancL_nz (t := .W01) (by decide) 0 trivial)⟩
  | _, _, _, .zwBase _ =>
      ⟨mrgL_pushZerosL _ (mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)),
       ancL_pushZerosL _ (fun hc => nomatch hc)
         (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc)
           (ancL_nz (t := TokL.W01) (by decide) 0 trivial))⟩
  | _, _, _, .zzw0Base _ =>
      ⟨mrgL_pushZerosL _ (mergedRunFrames_cons_fixed rfl
          (mergedRunFrames_cons_fixed rfl (mrgL_pushW001 0 mrgL_nil))),
       ancL_pushZerosL _ (fun hc => nomatch hc)
         (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)]) (fun hc =>
           nomatch hc)
           (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc => nomatch hc)
             (ancL_nz (t := TokL.W001) (by decide) 0 trivial)))⟩
  | _, _, _, .haltBase _ _ => hba
  | _, _, _, .step _ _ _ h =>
      let ⟨hm, ha⟩ := inPool_mrg_anc hba h
      ⟨mrgL_pushZerosL _ (mergedRunFrames_cons_fixed rfl hm),
       ancL_pushZerosL _ (fun hc => nomatch hc) (ancL_nz (t := .W01) (by decide) 0 ha)⟩

private theorem inPool_dr_lt_bound :
    ∀ {pk kf dr L}, InPool pk kf dr L → dr + 4 ≤ 4 * (2 ^ kf)
  | _, _, _, _, .nil => by decide
  | _, _, _, _, .w01Base r => by have := pow2_pos_le r; omega
  | _, _, _, _, .zwBase r => by have := pow2_pos_le r; omega
  | _, _, _, _, .zzw0Base r => by have := pow2_pos_le r; omega
  | _, _, _, _, .haltBase _ _ => by decide
  | _, _, _, _, .step m kf dr h => by
      have ih := inPool_dr_lt_bound h
      have hp_m : 1 ≤ 2 ^ m := pow2_pos_le m
      have hmul : (2 ^ (m + 1)) * (dr + 4) ≤ (2 ^ (m + 1)) * (4 * (2 ^ kf)) :=
        Nat.mul_le_mul_left _ ih
      have hpow : 2 ^ (m + 1 + kf) = 2 ^ (m + 1) * 2 ^ kf := Nat.pow_add 2 (m + 1) kf
      have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
      rw [hpow]
      have h1 : 2 ^ (m + 1) * (dr + 4) = 2 ^ (m + 1) * dr + 4 * 2 ^ (m + 1) := by ring
      have h2 : 2 ^ (m + 1) * (4 * 2 ^ kf) = 4 * (2 ^ (m + 1) * 2 ^ kf) := by ring
      rw [h1, h2] at hmul; rw [hpow1] at hmul ⊢
      omega

private theorem inPool_dr_mod4 :
    ∀ {pk kf dr L}, InPool pk kf dr L → dr % 4 = 0
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .w01Base _ => by omega
  | _, _, _, _, .zwBase _ => by omega
  | _, _, _, _, .zzw0Base _ => by omega
  | _, _, _, _, .haltBase _ _ => rfl
  | _, _, _, _, .step m _ dr h => by
      have ih := inPool_dr_mod4 h
      have hdiv : 4 ∣ (2 ^ (m + 1)) * dr := by
        obtain ⟨q, hq⟩ : ∃ q, dr = 4 * q := ⟨dr / 4, by omega⟩
        rw [hq]; exact ⟨2 ^ (m + 1) * q, by ring⟩
      omega

private theorem pushZerosL_add6 (n : ℕ) (L : List (TokL × ℕ)) :
    pushZerosL (n + 6) L = (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL n L := by
  rw [show n + 6 = n + 2 + 2 + 2 by omega, pushZerosL_add2, pushZerosL_add2, pushZerosL_add2]

private theorem inPool_prepend3 {pk : PoolKind} {kf dr d4 : ℕ} {r4 : List (TokL × ℕ)}
    (h : InPool pk kf dr ((.Z00, d4) :: r4)) :
    InPool pk (kf + 2) (12 + 4 * dr) ((.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: (.Z00, d4) :: r4) := by
  generalize hL : ((.Z00, d4) :: r4 : List (TokL × ℕ)) = L at h
  cases h with
  | nil => nomatch hL
  | haltBase _ _ => nomatch hL
  | w01Base =>
      cases kf with
      | zero => nomatch hL
      | succ r' =>
          have heq : (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * (r' + 1)) [(.W01, 0)] =
              pushZerosL (3 * (r' + 3)) [(.W01, 0)] := by
            rw [show 3 * (r' + 3) = 3 * (r' + 1) + 6 by omega, pushZerosL_add6]
          have hp : 1 ≤ 2 ^ (r' + 1) := pow2_pos_le _
          have hpow : 2 ^ (r' + 3) = 4 * 2 ^ (r' + 1) := by
            rw [show r' + 3 = 2 + (r' + 1) by omega, Nat.pow_add 2 2 _]
          have hdr : 12 + 4 * (4 * (2 ^ (r' + 1) - 1)) = 4 * (2 ^ (r' + 3) - 1) := by
            rw [hpow]; omega
          rw [show r' + 1 + 2 = r' + 3 by omega, hdr, heq]
          exact InPool.w01Base (r' + 3)
  | zwBase =>
      have heq : (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * kf) [(.Z00, 0), (.W01, 0)] =
          pushZerosL (3 * (kf + 2)) [(.Z00, 0), (.W01, 0)] := by
        rw [show 3 * (kf + 2) = 3 * kf + 6 by omega, pushZerosL_add6]
      have hp : 1 ≤ 2 ^ kf := pow2_pos_le _
      have hpow : 2 ^ (kf + 2) = 4 * 2 ^ kf := by
        rw [show kf + 2 = 2 + kf by omega, Nat.pow_add 2 2 _]
      have hdr : 12 + 4 * (4 * (2 ^ kf - 1)) = 4 * (2 ^ (kf + 2) - 1) := by rw [hpow]; omega
      rw [hdr, heq]
      exact InPool.zwBase (kf + 2)
  | zzw0Base =>
      have heq : (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * kf) [(.Z00, 0), (.Z00, 0),
        (.W001, 0)] =
          pushZerosL (3 * (kf + 2)) [(.Z00, 0), (.Z00, 0), (.W001, 0)] := by
        rw [show 3 * (kf + 2) = 3 * kf + 6 by omega, pushZerosL_add6]
      have hp : 1 ≤ 2 ^ kf := pow2_pos_le _
      have hpow : 2 ^ (kf + 2) = 4 * 2 ^ kf := by
        rw [show kf + 2 = 2 + kf by omega, Nat.pow_add 2 2 _]
      have hdr : 12 + 4 * (4 * (2 ^ kf - 1)) = 4 * (2 ^ (kf + 2) - 1) := by rw [hpow]; omega
      rw [hdr, heq]
      exact InPool.zzw0Base (kf + 2)
  | @step _ m kf' dr' sub hsub =>
      have heq : (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosL (3 * m + 1) ((.W01, 0) :: sub) =
          pushZerosL (3 * (m + 2) + 1) ((.W01, 0) :: sub) := by
        rw [show 3 * (m + 2) + 1 = (3 * m + 1) + 6 by omega, pushZerosL_add6]
      have hp : 1 ≤ 2 ^ m := pow2_pos_le m
      have hpow1 : 2 ^ (m + 2) = 4 * 2 ^ m := by
        rw [show m + 2 = 2 + m by omega, Nat.pow_add 2 2 m]
      have hpow2 : 2 ^ (m + 2 + 1) = 4 * 2 ^ (m + 1) := by
        rw [show m + 2 + 1 = 2 + (m + 1) by omega, Nat.pow_add 2 2 (m + 1)]
      have hdr : 12 + 4 * (4 * (2 ^ m - 1) + 2 ^ (m + 1) * dr') =
          4 * (2 ^ (m + 2) - 1) + 2 ^ (m + 2 + 1) * dr' := by
        rw [hpow1, hpow2]
        have : 4 * (4 * 2 ^ m - 1) = 12 + 4 * (4 * (2 ^ m - 1)) := by omega
        rw [this]; ring
      rw [show m + 1 + kf' + 2 = (m + 2) + 1 + kf' by omega, hdr, heq]
      exact InPool.step (m + 2) kf' dr' hsub

private theorem inPool_cons_w001 {pk : PoolKind} :
    ∀ (d0 kf dr : ℕ) {rest : List (TokL × ℕ)},
      MergedRunFrames specL ((.W001, d0) :: rest) →
      InPool pk kf dr rest →
      InPool pk (d0 + 1 + kf) ((2 ^ (d0 + 1)) * dr) ((.W001, d0) :: rest)
  | 0, kf, dr, rest, hm, hrest => by
      have heq : pushZerosL (3 * 0 + 1) ((.W01, 0) :: rest) = (.W001, 0) :: rest := by
        rw [show 3 * 0 + 1 = 1 by decide, pushZerosL_one]
        dsimp [bumpZeroL, pushW001, pushRun]
        cases rest with
        | nil => rfl
        | cons g gs =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | W001 => exact False.elim (hm.2.1 (by decide) rfl)
            | Z00 | W01 | D011 | D0011 => rfl
      have hdr : 2 ^ (0 + 1) * dr = 4 * (2 ^ 0 - 1) + 2 ^ (0 + 1) * dr := by simp
      rw [hdr, ← heq]
      exact InPool.step 0 kf dr hrest
  | d0' + 1, kf, dr, rest, hm, hrest => by
      have hm' : MergedRunFrames specL ((.W001, d0') :: rest) := mrgL_peelW001 (d0' + 1) hm
      have ih := inPool_cons_w001 d0' kf dr hm' hrest
      have heq : pushZerosL (3 * 0 + 1) ((.W01, 0) :: (.W001, d0') :: rest) =
          (.W001, d0' + 1) :: rest := by
        rw [show 3 * 0 + 1 = 1 by decide, pushZerosL_one]
        dsimp [bumpZeroL, pushW001, pushRun]
      have hdr : 2 ^ (d0' + 1 + 1) * dr = 4 * (2 ^ 0 - 1) + 2 ^ (0 + 1) * (2 ^ (d0' + 1) * dr) := by
        rw [Nat.pow_succ']; simp [Nat.mul_assoc]
      rw [show d0' + 1 + 1 + kf = 0 + 1 + (d0' + 1 + kf) by omega, hdr, ← heq]
      exact InPool.step 0 (d0' + 1 + kf) (2 ^ (d0' + 1) * dr) ih

private theorem splitAll2Aux_to_InPool_aux :
    ∀ (N : ℕ) (L : List (TokL × ℕ)),
      L.length ≤ N → MergedRunFrames specL L → AnchoredFrames specL L →
      ((splitAll2Aux 0 0 L).2.2 = [] → InPool .nil (splitAll2Aux 0 0 L).1
        (splitAll2Aux 0 0 L).2.1 L) ∧
      (∀ dw, (splitAll2Aux 0 0 L).2.2 = [(.W01, dw)] →
        InPool .w01 (splitAll2Aux 0 0 L).1 (splitAll2Aux 0 0 L).2.1 L) ∧
      (∀ dw g gs, (splitAll2Aux 0 0 L).2.2 = (.W01, dw) :: g :: gs →
        InPool (.halt g gs) (splitAll2Aux 0 0 L).1 (splitAll2Aux 0 0 L).2.1 L ∧
        poolBaseMrgAnc (.halt g gs))
  | 0, [], _, _, _ => ⟨fun _ => InPool.nil, fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  | 0, _ :: _, hN, _, _ => by simp at hN
  | N + 1, L, hN, hm, ha => by
      match L with
      | [] => exact ⟨fun _ => InPool.nil, fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
      | (.W001, d0) :: rest =>
          dsimp only [splitAll2Aux]
          rw [show 0 + d0 + 1 = 0 + (d0 + 1) by omega, splitAll2Aux_shift rest 0 (d0 + 1) 0]
          dsimp only
          have ih := splitAll2Aux_to_InPool_aux N rest (by simp at hN; omega)
            (mergedRunFrames_tail hm) (anchoredFrames_tail ha)
          refine ⟨fun h => ?_, fun dw h => ?_, fun dw g gs h => ?_⟩
          · have hr := ih.1 h
            simpa [Nat.add_comm] using inPool_cons_w001 d0 _ _ hm hr
          · have hr := ih.2.1 dw h
            simpa [Nat.add_comm] using inPool_cons_w001 d0 _ _ hm hr
          · rcases ih.2.2 dw g gs h with ⟨hr, hba⟩
            exact ⟨by simpa [Nat.add_comm] using inPool_cons_w001 d0 _ _ hm hr, hba⟩
      | (.Z00, d0) :: (.Z00, d1) :: (.W01, d2) :: rest =>
          have hd0 : d0 = 0 := hm.1 rfl
          have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
          have hd2 : d2 = 0 := by
            have h2 := mergedRunFrames_tail (mergedRunFrames_tail hm)
            cases rest with | nil => exact h2 rfl | cons _ _ => exact h2.1 rfl
          subst hd0 hd1 hd2
          dsimp only [splitAll2Aux]
          rw [show (0 : ℕ) + 2 = 0 + 2 by rfl, splitAll2Aux_shift rest 0 2 (0 + 4 * 2 ^ 0)]
          dsimp only
          have ih := splitAll2Aux_to_InPool_aux N rest (by simp at hN; omega)
            (mergedRunFrames_tail (mergedRunFrames_tail (mergedRunFrames_tail hm)))
            (anchoredFrames_tail (anchoredFrames_tail (anchoredFrames_tail ha)))
          have heq : (.Z00, 0) :: (.Z00, 0) :: (.W01, 0) :: rest =
              pushZerosL (3 * 1 + 1) ((.W01, 0) :: rest) := rfl
          rw [heq]
          refine ⟨fun h => ?_, fun dw h => ?_, fun dw g gs h => ?_⟩
          · simpa [Nat.add_comm] using InPool.step 1 _ _ (ih.1 h)
          · simpa [Nat.add_comm] using InPool.step 1 _ _ (ih.2.1 dw h)
          · rcases ih.2.2 dw g gs h with ⟨hr, hba⟩
            exact ⟨by simpa [Nat.add_comm] using InPool.step 1 _ _ hr, hba⟩
      | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.W001, d3) :: rest =>
          have hd0 : d0 = 0 := hm.1 rfl
          have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
          have hd2 : d2 = 0 := (mergedRunFrames_tail (mergedRunFrames_tail hm)).1 rfl
          subst hd0 hd1 hd2
          dsimp only [splitAll2Aux]
          rw [show 0 + d3 + 3 = 0 + (d3 + 3) by omega,
            splitAll2Aux_shift rest 0 (d3 + 3) (0 + 12 * 2 ^ 0)]
          dsimp only
          have hm3 := mergedRunFrames_tail (mergedRunFrames_tail (mergedRunFrames_tail hm))
          have ha3 := anchoredFrames_tail (anchoredFrames_tail (anchoredFrames_tail ha))
          have ih := splitAll2Aux_to_InPool_aux N rest (by simp at hN; omega)
            (mergedRunFrames_tail hm3) (anchoredFrames_tail ha3)
          have hwrap : ∀ {pk kf dr}, InPool pk kf dr rest →
              InPool pk (kf + (d3 + 3)) (0 + 12 * 2 ^ 0 + 2 ^ (d3 + 3) * dr)
                ((.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: (.W001, d3) :: rest) := by
            intro pk kf dr hrest
            cases d3 with
            | zero =>
                have heq : pushZerosL (3 * 2 + 1) ((.W01, 0) :: rest) =
                    (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: (.W001, 0) :: rest := by
                  rw [show 3 * 2 + 1 = 1 + 6 by decide, pushZerosL_add6, pushZerosL_one]
                  dsimp [bumpZeroL, pushW001, pushRun]
                  cases rest with
                  | nil => rfl
                  | cons g gs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | W001 => exact False.elim (hm3.2.1 (by decide) rfl)
                      | Z00 | W01 | D011 | D0011 => rfl
                rw [← heq]
                simpa [Nat.add_comm] using InPool.step 2 kf dr hrest
            | succ d3' =>
                have hm3' : MergedRunFrames specL ((.W001, d3') :: rest) :=
                  mrgL_peelW001 (d3' + 1) hm3
                have hw := inPool_cons_w001 d3' kf dr hm3' hrest
                have heq : pushZerosL (3 * 2 + 1) ((.W01, 0) :: (.W001, d3') :: rest) =
                    (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: (.W001, d3' + 1) :: rest := by
                  rw [show 3 * 2 + 1 = 1 + 6 by decide, pushZerosL_add6, pushZerosL_one]
                  dsimp [bumpZeroL, pushW001, pushRun]
                have hpow : 2 ^ (d3' + 1 + 3) = 2 ^ (2 + 1) * 2 ^ (d3' + 1) := by
                  rw [show d3' + 1 + 3 = (2 + 1) + (d3' + 1) by omega, Nat.pow_add]
                have hstep := InPool.step 2 (d3' + 1 + kf) (2 ^ (d3' + 1) * dr) hw
                rw [heq] at hstep
                have hk : 2 + 1 + (d3' + 1 + kf) = kf + (d3' + 1 + 3) := by omega
                have hdr : 4 * (2 ^ 2 - 1) + 2 ^ (2 + 1) * (2 ^ (d3' + 1) * dr) =
                    0 + 12 * 2 ^ 0 + 2 ^ (d3' + 1 + 3) * dr := by
                  rw [hpow]; simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add]; ring
                rwa [hk, hdr] at hstep
          exact ⟨fun h => hwrap (ih.1 h), fun dw h => hwrap (ih.2.1 dw h),
            fun dw g gs h => ⟨hwrap (ih.2.2 dw g gs h).1, (ih.2.2 dw g gs h).2⟩⟩
      | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.Z00, d4) :: rest =>
          have hd0 : d0 = 0 := hm.1 rfl
          have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
          have hd2 : d2 = 0 := (mergedRunFrames_tail (mergedRunFrames_tail hm)).1 rfl
          subst hd0 hd1 hd2
          dsimp only [splitAll2Aux]
          rw [show (0 : ℕ) + 2 = 0 + 2 by rfl,
            splitAll2Aux_shift ((.Z00, d4) :: rest) 0 2 (0 + 12 * 2 ^ 0)]
          dsimp only
          have hm3 := mergedRunFrames_tail (mergedRunFrames_tail (mergedRunFrames_tail hm))
          have ha3 := anchoredFrames_tail (anchoredFrames_tail (anchoredFrames_tail ha))
          have ih := splitAll2Aux_to_InPool_aux N ((.Z00, d4) :: rest) (by
            simp at hN ⊢; omega) hm3 ha3
          exact ⟨fun h => by simpa using inPool_prepend3 (ih.1 h),
            fun dw h => by simpa using inPool_prepend3 (ih.2.1 dw h),
            fun dw g gs h => ⟨by simpa using inPool_prepend3 (ih.2.2 dw g gs h).1,
              (ih.2.2 dw g gs h).2⟩⟩
      | [(.Z00, d0), (.W001, 0)] =>
          have hd0 : d0 = 0 := hm.1 rfl; subst hd0
          refine ⟨fun h => (nomatch h), fun dw _ => ?_, fun _ _ _ h => (nomatch h)⟩
          exact InPool.w01Base 1
      | [(.Z00, d0), (.Z00, d1), (.Z00, d2), (.W01, d3)] =>
          have hd0 : d0 = 0 := hm.1 rfl
          have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
          have hd2 : d2 = 0 := (mergedRunFrames_tail (mergedRunFrames_tail hm)).1 rfl
          have hd3 : d3 = 0 := (mergedRunFrames_tail (mergedRunFrames_tail
            (mergedRunFrames_tail hm))) rfl
          subst hd0 hd1 hd2 hd3
          refine ⟨fun h => (nomatch h), fun dw _ => ?_, fun _ _ _ h => (nomatch h)⟩
          exact InPool.w01Base 2
      | (.W01, dw) :: rest =>
          have hdw0 : dw = 0 := by cases rest with
            | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
          subst hdw0
          cases rest with
          | nil =>
              exact ⟨fun h => (nomatch h), fun _ _ => InPool.w01Base 0, fun _ _ _ h => (nomatch h)⟩
          | cons g gs =>
              refine ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ g' gs' h => ?_⟩
              dsimp only [splitAll2Aux] at h
              injection h with h1 h2; injection h2 with hg hgs; subst hg hgs
              exact ⟨InPool.haltBase g gs, ⟨hm, ha⟩⟩
      | [(.Z00, _)] | [(.Z00, _), (.W001, _ + 1)] | (.Z00, _) :: (.W001, _) :: _ :: _
      | (.Z00, _) :: (.W01, _) :: _ | (.Z00, _) :: (.D011, _) :: _ | (.Z00, _) :: (.D0011, _) :: _
      | [(.Z00, _), (.Z00, _)] | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _
      | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _ | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _
      | [(.Z00, _), (.Z00, _), (.Z00, _)] | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _
          :: _
      | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _
      | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _
      | (.D011, _) :: _ | (.D0011, _) :: _ =>
          refine ⟨?_, ?_, ?_⟩
          · intro h; simp [splitAll2Aux] at h
          · intro _ h; simp [splitAll2Aux] at h
          · intro _ _ _ h; simp [splitAll2Aux] at h

private theorem splitAll2Aux_to_InPool {L : List (TokL × ℕ)} (k : ℕ)
    (hm : MergedRunFrames specL L) (ha : AnchoredFrames specL L) :
    let r := splitAll2Aux k 0 L
    (r.2.2 = [] → ∃ dr0, InPool .nil (r.1 - k) dr0 L ∧ k ≤ r.1 ∧ r.2.1 = (2 ^ k) * dr0) ∧
    (∀ dw, r.2.2 = [(.W01, dw)] → ∃ dr0, InPool .w01 (r.1 - k) dr0 L ∧ k ≤ r.1 ∧ r.2.1
      = (2 ^ k) * dr0) ∧
    (∀ dw g gs, r.2.2 = (.W01, dw) :: g :: gs →
      ∃ dr0, InPool (.halt g gs) (r.1 - k) dr0 L ∧ poolBaseMrgAnc (.halt g gs) ∧
        k ≤ r.1 ∧ r.2.1 = (2 ^ k) * dr0) := by
  have hsh := splitAll2Aux_shift L 0 k 0
  simp only [Nat.zero_add] at hsh
  have h0 := splitAll2Aux_to_InPool_aux L.length L le_rfl hm ha
  dsimp only; rw [hsh]; dsimp only
  rw [show (splitAll2Aux 0 0 L).1 + k - k = (splitAll2Aux 0 0 L).1 by omega]
  refine ⟨fun h => ⟨_, h0.1 h, by omega, rfl⟩,
    fun dw h => ⟨_, h0.2.1 dw h, by omega, rfl⟩,
    fun dw g gs h => ⟨_, (h0.2.2 dw g gs h).1, (h0.2.2 dw g gs h).2, by omega, rfl⟩⟩

private theorem inPool_z00_peel {pk : PoolKind} (hba : poolBaseMrgAnc pk)
    {kf dr d0 : ℕ} {rest : List (TokL × ℕ)}
    (h : InPool pk kf dr ((.Z00, d0) :: rest)) (hdr_pos : 0 < dr) :
    rest ≠ [] ∧ (peelZeroL rest).1 = 0 ∧ 1 ≤ kf ∧
    InPool pk (kf - 1) ((dr - 4) / 2) (peelZeroL rest).2 ∧
    dr = 4 + 2 * ((dr - 4) / 2) := by
  generalize hL : ((.Z00, d0) :: rest : List (TokL × ℕ)) = L at h
  cases h with
  | nil => nomatch hL
  | haltBase _ _ => nomatch hL
  | w01Base =>
      cases kf with
      | zero => nomatch hL
      | succ r' =>
          have hrew : pushZerosL (3 * (r' + 1)) [(.W01, 0)] =
              (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.W01, 0)] := by
            rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
          rw [hrew] at hL; injection hL with _ hrest; subst hrest
          have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
          have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
          have hp := peelZeroL_pushZerosL_succ (3 * r') hm0 ha0 (fun hc => nomatch hc)
          have hp_r : 1 ≤ 2 ^ r' := pow2_pos_le r'
          have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := Nat.pow_succ'
          have hdiv : (4 * (2 ^ (r' + 1) - 1) - 4) / 2 = 4 * (2 ^ r' - 1) := by rw [hpow]; omega
          refine ⟨pushZerosL_ne_nil _ (fun hc => nomatch hc), congrArg Prod.fst hp, by omega, ?_, by
            rw [hpow]; omega⟩
          rw [congrArg Prod.snd hp, show r' + 1 - 1 = r' by omega, hdiv]
          exact InPool.w01Base r'
  | zwBase =>
      cases kf with
      | zero => simp at hdr_pos
      | succ r' =>
          have hrew : pushZerosL (3 * (r' + 1)) [(.Z00, 0), (.W01, 0)] =
              (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.Z00, 0), (.W01, 0)] := by
            rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
          rw [hrew] at hL; injection hL with _ hrest; subst hrest
          have hm0 : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
            mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
          have ha0 : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
            anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc)
              (ancL_nz (t := TokL.W01) (by decide) 0 trivial)
          have hp := peelZeroL_pushZerosL_succ (3 * r') hm0 ha0 (fun hc => nomatch hc)
          have hp_r : 1 ≤ 2 ^ r' := pow2_pos_le r'
          have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := Nat.pow_succ'
          have hdiv : (4 * (2 ^ (r' + 1) - 1) - 4) / 2 = 4 * (2 ^ r' - 1) := by rw [hpow]; omega
          refine ⟨pushZerosL_ne_nil _ (fun hc => nomatch hc), congrArg Prod.fst hp, by omega, ?_, by
            rw [hpow]; omega⟩
          rw [congrArg Prod.snd hp, show r' + 1 - 1 = r' by omega, hdiv]
          exact InPool.zwBase r'
  | zzw0Base =>
      cases kf with
      | zero => simp at hdr_pos
      | succ r' =>
          have hrew : pushZerosL (3 * (r' + 1)) [(.Z00, 0), (.Z00, 0), (.W001, 0)] =
              (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.Z00, 0), (.Z00, 0), (.W001, 0)] := by
            rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
          rw [hrew] at hL; injection hL with _ hrest; subst hrest
          have hm0 : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
            mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
              (mrgL_pushW001 0 mrgL_nil))
          have ha0 : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
            anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)]) (fun hc =>
              nomatch hc)
              (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc =>
                nomatch hc)
                (ancL_nz (t := TokL.W001) (by decide) 0 trivial))
          have hp := peelZeroL_pushZerosL_succ (3 * r') hm0 ha0 (fun hc => nomatch hc)
          have hp_r : 1 ≤ 2 ^ r' := pow2_pos_le r'
          have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := Nat.pow_succ'
          have hdiv : (4 * (2 ^ (r' + 1) - 1) - 4) / 2 = 4 * (2 ^ r' - 1) := by rw [hpow]; omega
          refine ⟨pushZerosL_ne_nil _ (fun hc => nomatch hc), congrArg Prod.fst hp, by omega, ?_, by
            rw [hpow]; omega⟩
          rw [congrArg Prod.snd hp, show r' + 1 - 1 = r' by omega, hdiv]
          exact InPool.zzw0Base r'
  | @step _ m kf' dr' sub hsub =>
      cases m with
      | zero =>
          rw [show 3 * 0 + 1 = 1 by decide, pushZerosL_one] at hL
          dsimp [bumpZeroL, pushW001, pushRun] at hL
          cases sub with
          | nil => nomatch hL
          | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> nomatch hL
      | succ m' =>
          have hrew : pushZerosL (3 * (m' + 1) + 1) ((.W01, 0) :: sub) =
              (.Z00, 0) :: pushZerosL (3 * m' + 2) ((.W01, 0) :: sub) := by
            rw [show 3 * (m' + 1) + 1 = (3 * m' + 2) + 2 by omega, pushZerosL_add2]
          rw [hrew] at hL; injection hL with _ hrest; subst hrest
          rcases inPool_mrg_anc hba hsub with ⟨hm_s, ha_s⟩
          have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_s
          have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (by decide) 0 ha_s
          have hp : peelZeroL (pushZerosL (3 * m' + 2) ((.W01, 0) :: sub)) =
              (0, pushZerosL (3 * m' + 1) ((.W01, 0) :: sub)) := by
            rw [show 3 * m' + 2 = (3 * m' + 1) + 1 by omega]
            exact peelZeroL_pushZerosL_succ (3 * m' + 1) hm0 ha0 (fun hc => nomatch hc)
          have hp_m : 1 ≤ 2 ^ m' := pow2_pos_le m'
          have hpow1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := Nat.pow_succ'
          have hpow2 : 2 ^ (m' + 1 + 1) = 2 * 2 ^ (m' + 1) := Nat.pow_succ'
          have hmul : 2 ^ (m' + 1 + 1) * dr' = 2 * (2 ^ (m' + 1) * dr') := by
            rw [hpow2, Nat.mul_assoc]
          have hdiv : (4 * (2 ^ (m' + 1) - 1) + 2 ^ (m' + 1 + 1) * dr' - 4) / 2 =
              4 * (2 ^ m' - 1) + 2 ^ (m' + 1) * dr' := by
            rw [hmul, hpow1]; omega
          refine ⟨pushZerosL_ne_nil _ (fun hc => nomatch hc), congrArg Prod.fst hp, by
            omega, ?_, ?_⟩
          · rw [congrArg Prod.snd hp, show m' + 1 + 1 + kf' - 1 = m' + 1 + kf' by omega, hdiv]
            exact InPool.step m' kf' dr' hsub
          · rw [hdiv, hmul, hpow1]; omega

-- 6C. Universal Drain, Large-`c` Strong Induction (`F1`–`F4`), and `okBr` Closure

private theorem okDl_nil_core0 {k c M ar : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hM2 : 2 ≤ M)
    (hkM : k + 1 ≤ M) (hsum : c + 4 * (2 ^ k) ≤ 2 * (2 ^ M)) :
    okDl (3 * k) c (2 * M + 1) [] ar = true := by
  apply okDl_empty_core hc1 hcodd (by omega) (by omega)
  dsimp only [okEmptyCore]
  rw [ite_eq_left (by omega : (3 * k) % 3 = 0), show (3 * k) / 3 = k by omega]
  simp only [okAll2Core, Bool.and_eq_true, decide_eq_true_eq, show (2 * M + 1 - 1) / 2 = M by omega]
  exact ⟨⟨by omega, by omega⟩, hsum⟩

private theorem okDl_nil_core1_a {k c M ar : ℕ}
    (hcodd : c % 2 = 1) (hM2 : 2 ≤ M) (hkM : k + 1 ≤ M) (hbig : 8 * (2 ^ k) < c) :
    okDl (3 * k + 1) c (2 * M + 1) [] ar = true := by
  have hp := pow2_pos_le k
  apply okDl_empty_core (by omega) hcodd (by omega) (by omega)
  dsimp only [okEmptyCore]
  rw [ite_eq_right (by omega : ¬ (3 * k + 1) % 3 = 0), ite_eq_left (by omega : (3 * k + 1) % 3 = 1),
    show (3 * k + 1) / 3 = k by omega]
  simp only [okCoreMod1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨by omega, Or.inl hbig⟩

private theorem okDl_nil_core1_b {k c M ar : ℕ}
    (hcm4 : c % 4 = 1) (hM2 : 2 ≤ M) (hkM : k + 1 ≤ M) (hMle : M ≤ k + 2)
    (hbig : 2 * (2 ^ M) < 3 * c) (hclt : c < 2 ^ M) :
    okDl (3 * k + 1) c (2 * M + 1) [] ar = true := by
  apply okDl_empty_core (by omega) (by omega) (by omega) (by omega)
  dsimp only [okEmptyCore]
  rw [ite_eq_right (by omega : ¬ (3 * k + 1) % 3 = 0), ite_eq_left (by omega : (3 * k + 1) % 3 = 1),
    show (3 * k + 1) / 3 = k by omega]
  simp only [okCoreMod1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    show (2 * M + 1 - 1) / 2 = M by omega]
  exact ⟨by omega, Or.inr ⟨⟨⟨by omega, hcm4⟩, hbig⟩, hclt⟩⟩

private theorem okDl_nil_core2_big {k c M ar : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hM3 : 3 ≤ M) (hkM : k + 2 ≤ M)
    (hlo : 2 * (2 ^ M) < 3 * c + 8 * (2 ^ k)) (hhi : 3 * c + 8 * (2 ^ k) < 4 * (2 ^ M)) :
    okDl (3 * k + 2) c (2 * M + 1) [] ar = true := by
  apply okDl_empty_core hc1 hcodd (by omega) (by omega)
  dsimp only [okEmptyCore]
  rw [ite_eq_right (by omega : ¬ (3 * k + 2) % 3 = 0), ite_eq_right (by
    omega : ¬ (3 * k + 2) % 3 = 1),
    show (3 * k + 2) / 3 = k by omega]
  simp only [okCoreMod2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    show (2 * M + 1 - 1) / 2 = M by omega]
  exact ⟨⟨⟨by omega, by omega⟩, hhi⟩, Or.inl (Or.inl (Or.inl hlo))⟩

private theorem okDl_all2Shortcut {k c b d0 ar : ℕ} {g : TokL × ℕ} {gs : List (TokL × ℕ)}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hsh : okAll2Shortcut k c b ((.Z00, d0) :: g :: gs) = true) :
    okDl (3 * k) c b ((.Z00, d0) :: g :: gs) ar = true := by
  have hbad := guard_dl_false hc1 hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  have hc : ((3 * k) % 3 = 0 && okAll2Shortcut ((3 * k) / 3) c b ((.Z00, d0) :: g :: gs))
    = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, show (3 * k) / 3 = k by omega]
    exact ⟨by omega, hsh⟩
  rw [ite_eq_left hc]

private theorem okDl_d0011_step {dR c b d0 ar : ℕ} {rest : List (TokL × ℕ)}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    okDl dR c b ((.D0011, d0) :: rest) ar = okAl0 (dR + 3) false c b rest ar := by
  have hbad := guard_dl_false hc1 hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]

private theorem okDl_w01_halt {dR c b d0 ar : ℕ} {rest : List (TokL × ℕ)}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hp1 : (peelZeroL rest).1 ≠ 0) :
    okDl dR c b ((.W01, d0) :: rest) ar = true := by
  have hbad := guard_dl_false hc1 hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only; rw [ite_eq_left hp1]

private theorem okDl_w01_nil_eq {dR c b d0 ar : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    okDl dR c b [(.W01, d0)] ar = okDl (dR + 5) c b [] ar := by
  have hbad := guard_dl_false hc1 hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  simp [peelZeroL]

private theorem okDl_d011_nil_core {dR c M ar : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hM2 : 2 ≤ M) (hclt : c < 2 ^ M) :
    okDl dR c (2 * M + 1) [(.D011, 0)] ar = true := by
  have hbad := guard_dl_false hc1 hcodd (by omega : 5 ≤ 2 * M + 1) (by omega)
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  set q := (dR + 4) / 2
  have hq2 : 2 ≤ q := by omega
  have h2q4 : 4 ≤ 2 ^ q := calc 4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq2
  have h2q_ev : 2 ∣ 2 ^ q := by
    rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
  have hpowM : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
  have hcn_ge3 : 3 ≤ 2 ^ q * c - 1 := by
    have := Nat.mul_le_mul h2q4 hc1; omega
  have hcn_odd : (2 ^ q * c - 1) % 2 = 1 := by
    rcases h2q_ev with ⟨t, ht⟩
    have ht1 : 1 ≤ t * c := by nlinarith
    rw [ht, Nat.mul_assoc]; omega
  have hcn_lt : 2 ^ q * c < 2 ^ (M + q) := by
    rw [hpowM]; exact Nat.mul_lt_mul_of_pos_left hclt (by omega)
  have hP_ge16 : 16 ≤ 2 ^ (M + q) := calc 16 = 2 ^ 4 := rfl
    _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2 * M + 1 + 2 * q = 2 * (M + q) + 1 by omega]
  by_cases hodd : (dR + 4) % 2 = 1
  · rw [ite_eq_left hodd]
    exact okDl_nil_core0 (k := 0) (by omega) hcn_odd (by omega) (by omega) (by omega)
  · rw [ite_eq_right hodd, okAl0E_nil_of_gt1 hcn_ge3 hcn_odd (by omega) (by omega)]
    exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem okAl0_nil_core {dR c M ar : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hM2 : 2 ≤ M) (hclt : c < 2 ^ M) :
    okAl0 dR false c (2 * M + 1) [] ar = true := by
  have hbad := guard_al0_false hc1 hcodd (by omega : 3 ≤ 2 * M + 1) (by omega)
  rw [okAl0_eq]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hev : dR % 2 = 0
  · rw [ite_eq_left hev, ite_eq_right (Bool.eq_false_iff.mp hbad)]
    set q := dR / 2 + 1
    have hq1 : 1 ≤ q := by omega
    have h2q2 : 2 ≤ 2 ^ q := calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq1
    have h2q_ev : 2 ∣ 2 ^ q := by
      rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
    have hpowM : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
    have hc_ge3 : 3 ≤ 2 ^ q * c + 1 := by have := Nat.mul_le_mul h2q2 hc1; omega
    have hc_odd : (2 ^ q * c + 1) % 2 = 1 := by
      rcases h2q_ev with ⟨t, ht⟩; rw [ht, Nat.mul_assoc]; omega
    have hclt' : 2 ^ q * c < 2 ^ (M + q) := by
      rw [hpowM]; exact Nat.mul_lt_mul_of_pos_left hclt (by omega)
    have hP8 : 8 ≤ 2 ^ (M + q) := calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2 * M + 1 + dR + 2 = 2 * (M + q) + 1 by omega,
      okAl0E_nil_of_gt1 hc_ge3 hc_odd (by omega) (by omega)]
    exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [ite_eq_right hev, ite_eq_right (Bool.eq_false_iff.mp hbad)]
    have hne_odd : ¬ (dR + (peelZeroL []).1 + 3) % 2 = 1 := by simp only [peelZeroL]; omega
    rw [ite_eq_right hne_odd]
    simp only [peelZeroL]
    set q := (dR + 0 + 3) / 2
    have hq2 : 2 ≤ q := by omega
    have h2q4 : 4 ≤ 2 ^ q := calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq2
    have h2q_ev : 2 ∣ 2 ^ q := by
      rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
    have hpowM : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
    have hcn_ge3 : 3 ≤ 2 ^ q * c - 1 := by have := Nat.mul_le_mul h2q4 hc1; omega
    have hcn_odd : (2 ^ q * c - 1) % 2 = 1 := by
      rcases h2q_ev with ⟨t, ht⟩
      have ht1 : 1 ≤ t * c := by nlinarith
      rw [ht, Nat.mul_assoc]; omega
    have hclt' : 2 ^ q * c < 2 ^ (M + q) := by
      rw [hpowM]; exact Nat.mul_lt_mul_of_pos_left hclt (by omega)
    have hP16 : 16 ≤ 2 ^ (M + q) := calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2 * M + 1 + 2 * q = 2 * (M + q) + 1 by omega,
      okAl0E_nil_of_gt1 hcn_ge3 hcn_odd (by omega) (by omega)]
    exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem okDl_z00_mod2_drain0 {k c b d0 ar : ℕ} {g : TokL × ℕ} {gs : List (TokL × ℕ)}
    (hc5 : 5 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hkb : 2 * k + 3 ≤ b) (hp0 : (peelZeroL (g :: gs)).1 = 0)
    (hnext : okDl 0 (c - 4) b (pushZerosL (3 * (k + 1)) ((.W01, 0) :: (peelZeroL (g :: gs)).2)) ar
      = true) :
    okDl (3 * k + 2) c b ((.Z00, d0) :: g :: gs) ar = true := by
  have hbad := guard_dl_false (by omega : 1 ≤ c) hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  have hsh : ((3 * k + 2) % 3 = 0 && okAll2Shortcut ((3 * k + 2) / 3) c b ((.Z00, d0) :: g :: gs))
    = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
  have h13 : (c = 1 || c = 3 : Bool) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hc5b : (decide (5 ≤ c) && decide (2 * ((3 * k + 2) / 3) + 3 ≤ b)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [ite_eq_right (Bool.eq_false_iff.mp hsh), ite_eq_right (Bool.eq_false_iff.mp h13),
    ite_eq_left hc5b, ite_eq_left hp0,
    show 3 * k + 2 + 1 = 3 * (k + 1) by omega]
  exact hnext

private theorem okDl_z00_mod2_drain1 {k c b d0 ar : ℕ} {g : TokL × ℕ} {gs : List (TokL × ℕ)}
    (hc5 : 5 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hkb : 2 * k + 3 ≤ b) (hp1 : (peelZeroL (g :: gs)).1 = 1)
    (hnext : okDl 0 (c - 4) b (pushZerosL (3 * (k + 1)) ((.D011, 0) :: (peelZeroL (g :: gs)).2)) ar
      = true) :
    okDl (3 * k + 2) c b ((.Z00, d0) :: g :: gs) ar = true := by
  have hbad := guard_dl_false (by omega : 1 ≤ c) hcodd hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  have hsh : ((3 * k + 2) % 3 = 0 && okAll2Shortcut ((3 * k + 2) / 3) c b ((.Z00, d0) :: g :: gs))
    = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
  have h13 : (c = 1 || c = 3 : Bool) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hc5b : (decide (5 ≤ c) && decide (2 * ((3 * k + 2) / 3) + 3 ≤ b)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [ite_eq_right (Bool.eq_false_iff.mp hsh), ite_eq_right (Bool.eq_false_iff.mp h13),
    ite_eq_left hc5b,
    ite_eq_right (by omega), ite_eq_left hp1, show 3 * k + 2 + 1 = 3 * (k + 1) by omega]
  exact hnext

private theorem okDl_z00_mod2_step {k c b d0 ar : ℕ} {g : TokL × ℕ} {gs : List (TokL × ℕ)}
    (hm : MergedRunFrames specL (g :: gs)) (ha : AnchoredFrames specL (g :: gs))
    (hc_lo : 4 * (2 ^ (k + 1)) + 1 ≤ c) (hcodd : c % 2 = 1)
    (hkb : 2 * (k + 1) + 3 ≤ b) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hp0 : (peelZeroL (g :: gs)).1 = 0)
    (hnext : okDl (3 * (k + 1)) (c - 4 * (2 ^ (k + 1))) b ((.W01, 0) :: (peelZeroL (g :: gs)).2) ar
      = true) :
    okDl (3 * k + 2) c b ((.Z00, d0) :: g :: gs) ar = true := by
  have hp_k1 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ']; have := pow2_pos_le k; omega
  apply okDl_z00_mod2_drain0 (by omega) hcodd hb5 hbodd (by omega) hp0
  have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
    mergedRunFrames_cons_fixed rfl (mrgL_peelZeroL hm)
  have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
    ancL_nz (by decide) 0 (ancL_peelZeroL ha)
  apply okDl_drain_3k (k + 1) 0 (c - 4) b _ ar hm0 ha0 (fun hc => nomatch hc)
    (by simp only [Nat.pow_zero, Nat.mul_one]; omega) (by omega) (by omega) hb5 hbodd
  simpa [Nat.zero_add, Nat.pow_zero, Nat.mul_one,
    show c - 4 - 4 * (2 ^ (k + 1) - 1) = c - 4 * (2 ^ (k + 1)) by omega] using hnext

private theorem okDl_z00_mod2_step1 {k c b d0 ar : ℕ}
    (hc_lo : 4 * (2 ^ (k + 1)) + 1 ≤ c) (hcodd : c % 2 = 1)
    (hkb : 2 * (k + 1) + 3 ≤ b) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hnext : okDl (3 * (k + 1)) (c - 4 * (2 ^ (k + 1))) b [(.D011, 0)] ar = true) :
    okDl (3 * k + 2) c b [(.Z00, d0), (.W01, 0)] ar = true := by
  have hp_k1 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ']; have := pow2_pos_le k; omega
  apply okDl_z00_mod2_drain1 (by omega) hcodd hb5 hbodd (by omega) rfl
  have hm0 : MergedRunFrames specL [(.D011, 0)] := fun _ => rfl
  have ha0 : AnchoredFrames specL [(.D011, 0)] := ancL_nz (by decide) 0 trivial
  apply okDl_drain_3k (k + 1) 0 (c - 4) b [(.D011, 0)] ar hm0 ha0 (fun hc => nomatch hc)
    (by simp only [Nat.pow_zero, Nat.mul_one]; omega) (by omega) (by omega) hb5 hbodd
  simpa [Nat.zero_add, Nat.pow_zero, Nat.mul_one,
    show c - 4 - 4 * (2 ^ (k + 1) - 1) = c - 4 * (2 ^ (k + 1)) by omega] using hnext

private theorem okDl_zw_base {k c M ar : ℕ}
    (hc_lo : 4 * (2 ^ k) + 1 ≤ c) (hcodd : c % 2 = 1) (hclt : c < 2 ^ M)
    (hkM : k + 1 ≤ M) (hM2 : 2 ≤ M) :
    okDl (3 * k) c (2 * M + 1) [(.Z00, 0), (.W01, 0)] ar = true := by
  have hp_k : 1 ≤ 2 ^ k := pow2_pos_le k
  apply okDl_z00_drain1 (by omega) hcodd (by omega) (by omega) (by omega) rfl
  dsimp only [peelZeroL]
  have hmD : MergedRunFrames specL [(.D011, 0)] := fun _ => rfl
  have haD : AnchoredFrames specL [(.D011, 0)] := ancL_nz (by decide) 0 trivial
  rw [pushZerosL_succ (3 * k) hmD haD (fun hc => nomatch hc)]
  dsimp only [bumpZeroL]
  have hmD0 : MergedRunFrames specL [(.D0011, 0)] := fun _ => rfl
  have haD0 : AnchoredFrames specL [(.D0011, 0)] := ancL_nz (by decide) 0 trivial
  apply okDl_drain_3k k 0 (c - 4) (2 * M + 1) [(.D0011, 0)] ar hmD0 haD0 (fun hc => nomatch hc)
    (by simp only [Nat.pow_zero, Nat.mul_one]; omega) (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one,
    show c - 4 - 4 * (2 ^ k - 1) = c - 4 * 2 ^ k by omega]
  rw [okDl_d0011_step (by omega) (by omega) (by omega) (by omega)]
  exact okAl0_nil_core (by omega) (by omega) hM2 (by omega)

private theorem okDl_zzw0_base {k c M ar : ℕ}
    (hc_lo : 12 * (2 ^ k) + 1 ≤ c) (hcodd : c % 2 = 1) (hclt : c < 2 ^ M)
    (hkM : k + 2 ≤ M) (hM2 : 2 ≤ M) :
    okDl (3 * k) c (2 * M + 1) [(.Z00, 0), (.Z00, 0), (.W001, 0)] ar = true := by
  have hp_k : 1 ≤ 2 ^ k := pow2_pos_le k
  apply okDl_z00_drain0 (by omega) hcodd (by omega) (by omega) (by omega) rfl
  dsimp only [peelZeroL, bumpZeroL, peelW001]
  rw [push3m1_w01_rew k [(.Z00, 0), (.W01, 0)]]
  have hm0 : MergedRunFrames specL (pushW001 0 [(.Z00, 0), (.W01, 0)]) :=
    mrgL_pushW001 0 (mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil))
  have ha0 : AnchoredFrames specL (pushW001 0 [(.Z00, 0), (.W01, 0)]) :=
    ancL_pushW001 0 (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc =>
      nomatch hc)
      (ancL_nz (t := TokL.W01) (by decide) 0 trivial))
  apply okDl_drain_3k k 0 (c - 4) (2 * M + 1) _ ar hm0 ha0 (fun hc => nomatch hc)
    (by simp only [Nat.pow_zero, Nat.mul_one]; omega) (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one,
    show c - 4 - 4 * (2 ^ k - 1) = c - 4 * 2 ^ k by omega]
  rw [okDl_pushW001_zero (by omega) (by omega) (by omega) (by omega),
    show 3 * k + 3 = 3 * (k + 1) by omega]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
  exact okDl_zw_base (by rw [hpow]; omega) (by omega) (by omega) hkM hM2

private theorem peelZeroL_pushW001_zero (sub : List (TokL × ℕ)) :
    peelZeroL (pushW001 0 sub) = (0, (.W01, 0) :: sub) := by
  cases sub with
  | nil => rfl
  | cons g gs =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | W001 => dsimp [pushW001, pushRun, peelZeroL, peelW001]
      | Z00 | W01 | D011 | D0011 => rfl

private theorem okDl_w01_peel3_push {dR c b d0 ar n : ℕ} {L0 : List (TokL × ℕ)}
    (hm0 : MergedRunFrames specL L0) (ha0 : AnchoredFrames specL L0) (hne0 : L0 ≠ [])
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    okDl dR c b ((.W01, d0) :: pushZerosL (n + 3) L0) ar = okDl (dR + 5) c b
      (pushZerosL n L0) ar := by
  have hbad := guard_dl_false hc1 hcodd hb5 hbodd
  have hp1 : peelZeroL (pushZerosL (n + 3) L0) = (0, pushZerosL (n + 2) L0) :=
    peelZeroL_pushZerosL_succ (n + 2) hm0 ha0 hne0
  have hp2 : peelZeroL (pushZerosL (n + 2) L0) = (0, pushZerosL (n + 1) L0) :=
    peelZeroL_pushZerosL_succ (n + 1) hm0 ha0 hne0
  have hp3 : peelZeroL (pushZerosL (n + 1) L0) = (0, pushZerosL n L0) :=
    peelZeroL_pushZerosL_succ n hm0 ha0 hne0
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  rw [hp1, ite_eq_right (fun h => h rfl), hp2, ite_eq_left rfl, hp3, ite_eq_left rfl]

private def poolBase : PoolKind → List (TokL × ℕ)
  | .nil => []
  | .w01 => [(.W01, 0)]
  | .zw => [(.Z00, 0), (.W01, 0)]
  | .zzw0 => [(.Z00, 0), (.Z00, 0), (.W001, 0)]
  | .halt g gs => (.W01, 0) :: g :: gs

private theorem okDl_drain_inPool {pk : PoolKind} (hba : poolBaseMrgAnc pk) :
    ∀ {kf dr L} (k0 c b ar : ℕ),
      InPool pk kf dr L →
      (2 ^ k0) * dr + 1 ≤ c → c % 2 = 1 →
      2 * (k0 + kf) + 3 ≤ b → 5 ≤ b → b % 2 = 1 →
      okDl (3 * (k0 + kf)) (c - (2 ^ k0) * dr) b (poolBase pk) ar = true →
      okDl (3 * k0) c b L ar = true
  | _, _, _, k0, c, b, ar, .nil, _, _, _, _, _, hnext => by
      simpa [poolBase] using hnext
  | _, _, _, k0, c, b, ar, .haltBase g gs, _, _, _, _, _, hnext => by
      simpa [poolBase] using hnext
  | _, _, _, k0, c, b, ar, .w01Base r, hclo, hcodd, hkb, hb5, hbodd, hnext => by
      have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
      have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
      have hmul : 4 * 2 ^ k0 * (2 ^ r - 1) = 2 ^ k0 * (4 * (2 ^ r - 1)) := by ring
      apply okDl_drain_3k r k0 c b [(.W01, 0)] ar hm0 ha0 (fun hc => nomatch hc)
        (by rw [hmul]; exact hclo) hcodd hkb hb5 hbodd
      simpa [poolBase, hmul] using hnext
  | _, _, _, k0, c, b, ar, .zwBase r, hclo, hcodd, hkb, hb5, hbodd, hnext => by
      have hm0 : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
        mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
      have ha0 : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
        anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc)
          (ancL_nz (t := TokL.W01) (by decide) 0 trivial)
      have hmul : 4 * 2 ^ k0 * (2 ^ r - 1) = 2 ^ k0 * (4 * (2 ^ r - 1)) := by ring
      apply okDl_drain_3k r k0 c b [(.Z00, 0), (.W01, 0)] ar hm0 ha0 (fun hc => nomatch hc)
        (by rw [hmul]; exact hclo) hcodd hkb hb5 hbodd
      simpa [poolBase, hmul] using hnext
  | _, _, _, k0, c, b, ar, .zzw0Base r, hclo, hcodd, hkb, hb5, hbodd, hnext => by
      have hm0 : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
        mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl (mrgL_pushW001 0 mrgL_nil))
      have ha0 : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
        anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)]) (fun hc =>
          nomatch hc)
          (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc => nomatch hc)
            (ancL_nz (t := TokL.W001) (by decide) 0 trivial))
      have hmul : 4 * 2 ^ k0 * (2 ^ r - 1) = 2 ^ k0 * (4 * (2 ^ r - 1)) := by ring
      apply okDl_drain_3k r k0 c b [(.Z00, 0), (.Z00, 0), (.W001, 0)] ar hm0 ha0 (fun hc =>
        nomatch hc)
        (by rw [hmul]; exact hclo) hcodd hkb hb5 hbodd
      simpa [poolBase, hmul] using hnext
  | _, _, _, k0, c, b, ar, @InPool.step _ m kf' dr' sub hsub, hclo, hcodd, hkb, hb5, hbodd, hnext =>
      by
      rcases inPool_mrg_anc hba hsub with ⟨hm_s, ha_s⟩
      have hm_w : MergedRunFrames specL (pushW001 0 sub) := mrgL_pushW001 0 hm_s
      have ha_w : AnchoredFrames specL (pushW001 0 sub) := ancL_pushW001 0 ha_s
      have hne_w : pushW001 0 sub ≠ [] := pushRun_ne_nil .W001 0 sub
      rw [push3m1_w01_rew m sub]
      have hsplit : 2 ^ k0 * (4 * (2 ^ m - 1) + 2 ^ (m + 1) * dr') =
          4 * 2 ^ k0 * (2 ^ m - 1) + 2 ^ (k0 + m + 1) * dr' := by
        rw [show k0 + m + 1 = k0 + (m + 1) by omega, Nat.pow_add 2 k0 (m + 1)]; ring
      rw [hsplit] at hclo hnext
      apply okDl_drain_3k m k0 c b (pushW001 0 sub) ar hm_w ha_w hne_w
        (by omega) hcodd (by omega) hb5 hbodd
      have hc1_odd : (c - 4 * 2 ^ k0 * (2 ^ m - 1)) % 2 = 1 := by
        have h4 : 4 ∣ 4 * 2 ^ k0 * (2 ^ m - 1) := ⟨2 ^ k0 * (2 ^ m - 1), by ring⟩
        omega
      rw [okDl_pushW001_zero (by omega) hc1_odd hb5 hbodd,
        show 3 * (k0 + m) + 3 = 3 * (k0 + m + 1) by omega]
      apply okDl_drain_inPool hba (k0 + m + 1) (c - 4 * 2 ^ k0 * (2 ^ m - 1)) b ar hsub
        (by omega) hc1_odd (by omega) hb5 hbodd
      simpa [show k0 + m + 1 + kf' = k0 + (m + 1 + kf') by omega,
        show c - 4 * 2 ^ k0 * (2 ^ m - 1) - 2 ^ (k0 + m + 1) * dr' =
          c - (4 * 2 ^ k0 * (2 ^ m - 1) + 2 ^ (k0 + m + 1) * dr') by omega] using hnext

private theorem okDl_halt_pool {g : TokL × ℕ} {gs : List (TokL × ℕ)} {kf dr k0 c b ar : ℕ}
    {L : List (TokL × ℕ)}
    (hba : poolBaseMrgAnc (.halt g gs))
    (hp_ne : (peelZeroL (g :: gs)).1 ≠ 0)
    (h : InPool (.halt g gs) kf dr L)
    (hclo : (2 ^ k0) * dr + 1 ≤ c) (hcodd : c % 2 = 1)
    (hkb : 2 * (k0 + kf) + 3 ≤ b) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    okDl (3 * k0) c b L ar = true := by
  apply okDl_drain_inPool hba k0 c b ar h hclo hcodd hkb hb5 hbodd
  have hdr4 := inPool_dr_mod4 h
  have hdiv2 : 2 ∣ (2 ^ k0) * dr := by
    obtain ⟨q, hq⟩ : ∃ q, dr = 4 * q := ⟨dr / 4, by omega⟩
    rw [hq]; exact ⟨2 ^ k0 * 2 * q, by ring⟩
  exact okDl_w01_halt (by omega) (by omega) hb5 hbodd hp_ne

private def NonHaltPk (pk : PoolKind) : Prop :=
  pk = .nil ∨ pk = .w01 ∨ pk = .zw ∨ pk = .zzw0

private theorem nonHaltPk_mrgAnc {pk : PoolKind} (h : NonHaltPk pk) : poolBaseMrgAnc pk := by
  rcases h with rfl | rfl | rfl | rfl <;> trivial

private theorem div2_2n1 (n : ℕ) : (2 * n + 1 - 1) / 2 = n := by
  rw [Nat.add_sub_cancel]; exact Nat.mul_div_right n (by decide)

private theorem mod2_2n1 (n : ℕ) : (2 * n + 1) % 2 = 1 := Nat.mul_add_mod 2 n 1

private theorem odd_sub2 {c : ℕ} (hge : 3 ≤ c) (h : c % 2 = 1) : (c - 2) % 2 = 1 := by omega

private theorem odd_sub4 {c : ℕ} (hge : 5 ≤ c) (h : c % 2 = 1) : (c - 4) % 2 = 1 := by omega

private theorem sub4_add_eq {a b x y : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (h : a - 4 + x = y + (b - 4)) : a + x = y + b := by omega

private theorem ge1_sub4 {c : ℕ} (h1 : 1 ≤ c) (hodd : c % 2 = 1) (h13 : ¬(c = 1 ∨ c = 3)) :
    1 ≤ c - 4 ∧ 5 ≤ c := by omega

private theorem descent_hdr_new (p d : ℕ) (hp : 1 ≤ p) :
    4 * (p - 1) + 2 * p * d = p * (4 + 2 * d) - 4 := by
  have : p * (4 + 2 * d) = 4 * p + 2 * p * d := by ring
  omega

private theorem okAl0E_bump_inPool_big {pk : PoolKind} {kf dr c M : ℕ} {L : List (TokL × ℕ)}
    (hpk : NonHaltPk pk) (h : InPool pk kf dr L) (hne : L ≠ [])
    (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hM : kf + 5 ≤ M) (hbig : 2 * (2 ^ M) < 3 * c) :
    okAl0E c (2 * M + 1) (bumpZeroL L) 0 = true := by
  have hba := nonHaltPk_mrgAnc hpk
  rcases inPool_mrg_anc hba h with ⟨hmL, haL⟩
  have h2M : 32 * 2 ^ kf ≤ 2 ^ M := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hM
    rw [show kf + 5 = 5 + kf by omega, Nat.pow_add 2 5 kf] at this
    exact this
  have hpkf : 1 ≤ 2 ^ kf := pow2_pos_le kf
  have hc_ge : 21 * 2 ^ kf ≤ c := by omega
  have hdr_lt := inPool_dr_lt_bound h
  have hdr4 := inPool_dr_mod4 h
  have hbad := guard_dl_false (c := c) (b := 2 * M + 1) (by omega) hcodd (by omega) (by omega)
  rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
  dsimp only
  rw [peelZeroL_bumpZeroL hmL haL hne, ite_eq_left rfl]
  apply okDl_drain_inPool hba 0 (c - 2) (2 * M + 1) 0 h
    (by simp only [Nat.pow_zero, Nat.one_mul]; omega) (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul]
  set c_end := c - 2 - dr
  have hcend_odd : c_end % 2 = 1 := by omega
  have hcend_lo : 17 * 2 ^ kf + 2 ≤ c_end := by omega
  rcases hpk with rfl | rfl | rfl | rfl
  · dsimp only [poolBase]
    exact okDl_nil_core0 (by omega) hcend_odd (by omega) (by omega) (by omega)
  · dsimp only [poolBase]
    rw [okDl_w01_nil_eq (by omega) hcend_odd (by omega) (by omega),
      show 3 * kf + 5 = 3 * (kf + 1) + 2 by omega]
    have hpow : 2 ^ (kf + 1) = 2 * 2 ^ kf := Nat.pow_succ'
    apply okDl_nil_core2_big (by omega) hcend_odd (by omega) (by omega)
    · rw [hpow]; omega
    · rw [hpow]; omega
  · dsimp only [poolBase]
    exact okDl_zw_base (by omega) hcend_odd (by omega) (by omega) (by omega)
  · dsimp only [poolBase]
    exact okDl_zzw0_base (by omega) hcend_odd (by omega) (by omega) (by omega)

private theorem pow2_mod3_ne0 : ∀ n : ℕ, 2 ^ n % 3 ≠ 0
  | 0 => by decide
  | n + 1 => by
      have ih := pow2_mod3_ne0 n
      rw [Nat.pow_succ']; omega

private theorem three_c_sub_two_pow_ge7 {c M : ℕ}
    (hcm4 : c % 4 = 1) (hM2 : 2 ≤ M) (hgt : 2 * 2 ^ M < 3 * c) :
    7 ≤ 3 * c - 2 * 2 ^ M := by
  have h4 : 4 ∣ 2 * 2 ^ M := by
    rw [show M = (M - 1) + 1 by omega, Nat.pow_succ']
    exact ⟨2 ^ (M - 1), by ring⟩
  have h3 : (2 * 2 ^ M) % 3 ≠ 0 := by
    rw [← Nat.pow_succ']; exact pow2_mod3_ne0 (M + 1)
  rcases h4 with ⟨t, ht⟩
  omega

private def WalkMOk (pk : PoolKind) (k kf c M : ℕ) : Prop :=
  (k + kf + 6 ≤ M) ∨
  (pk = .nil ∧ (k + kf + 4 ≤ M ∨ (M = k + kf + 3 ∧ c % 4 = 1))) ∨
  (pk = .w01 ∧ c % 4 = 1 ∧ (M = k + kf + 3 ∨ M = k + kf + 4))

private theorem walkMOk_ge {pk : PoolKind} {k kf c M : ℕ} (h : WalkMOk pk k kf c M) :
    k + kf + 3 ≤ M ∧ 3 ≤ M := by
  rcases h with h1 | ⟨_, h2 | ⟨h2, _⟩⟩ | ⟨_, _, h3 | h4⟩ <;> omega

private def InPoolBigN (N : ℕ) : Prop :=
  (∀ {pk kf dr c M L}, kf ≤ N → NonHaltPk pk → InPool pk kf dr L →
    c % 2 = 1 → c < 2 ^ M → kf + 5 ≤ M → 2 * (2 ^ M) + 12 * (2 ^ kf) < 3 * c →
    okAl0E c (2 * M + 1) L 0 = true) ∧
  (∀ {pk kf dr c M L}, kf ≤ N → NonHaltPk pk → InPool pk kf dr L → L ≠ [] →
    c % 2 = 1 → c < 2 ^ M → kf + 5 ≤ M → 2 * (2 ^ M) + 12 * (2 ^ kf) < 3 * c →
    okDl 0 c (2 * M + 1) (bumpZeroL L) 0 = true) ∧
  (∀ {pk kf dr k c M L}, kf ≤ N → NonHaltPk pk → InPool pk kf dr L →
    c % 2 = 1 → c < 2 ^ M → WalkMOk pk k kf c M →
    2 * (2 ^ M) + 8 * (2 ^ (k + kf)) < 3 * c + 16 * (2 ^ k) →
    (c % 4 = 1 ∨ 2 * (2 ^ M) + 12 * (2 ^ (k + kf)) < 3 * c + 16 * (2 ^ k)) →
    (pk = .nil → kf = 0 → M = k + 3 → 3 * c + 16 * (2 ^ k) < 4 * (2 ^ M)) →
    okDl (3 * k) c (2 * M + 1) ((.W01, 0) :: L) 0 = true) ∧
  (∀ {pk kf dr k c M L}, kf ≤ N → NonHaltPk pk → InPool pk kf dr L →
    c % 2 = 1 → c < 2 ^ M → WalkMOk pk k kf c M →
    2 * (2 ^ M) + 8 * (2 ^ (k + kf)) < 3 * c + 8 * (2 ^ k) →
    (c % 4 = 1 ∨ 2 * (2 ^ M) + 12 * (2 ^ (k + kf)) < 3 * c + 8 * (2 ^ k)) →
    okDl (3 * k + 2) c (2 * M + 1) L 0 = true)

private theorem inPool_big_F4_step {N : ℕ} (ih : ∀ n < N, InPoolBigN n)
    {pk kf dr k c M L} (hkfN : kf ≤ N) (hpk : NonHaltPk pk) (hIn : InPool pk kf dr L)
    (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hMOk : WalkMOk pk k kf c M)
    (hbig : 2 * (2 ^ M) + 8 * (2 ^ (k + kf)) < 3 * c + 8 * (2 ^ k))
    (hcm : c % 4 = 1 ∨ 2 * (2 ^ M) + 12 * (2 ^ (k + kf)) < 3 * c + 8 * (2 ^ k)) :
    okDl (3 * k + 2) c (2 * M + 1) L 0 = true := by
        rcases walkMOk_ge hMOk with ⟨hMge, hM3⟩
        have hpkf_pos : 1 ≤ 2 ^ (k + kf) := pow2_pos_le _
        have hpk_pos : 1 ≤ 2 ^ k := pow2_pos_le k
        have hpow_kkf : 2 ^ (k + kf) = 2 ^ k * 2 ^ kf := Nat.pow_add 2 k kf
        have h2M_lo : 8 * 2 ^ (k + kf) ≤ 2 ^ M := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) hMge
          rw [show k + kf + 3 = 3 + (k + kf) by omega, Nat.pow_add 2 3 _] at this; exact this
        have hc_ge5 : 5 ≤ c := by
          have : 2 ^ k ≤ 2 ^ (k + kf) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        cases hIn with
        | nil =>
            simp only [Nat.add_zero] at hbig h2M_lo
            exact okDl_nil_core2_big (by omega) hcodd hM3 (by omega) (by omega) (by omega)
        | haltBase _ _ => rcases hpk with h | h | h | h <;> nomatch h
        | w01Base =>
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero,
                  okDl_w01_nil_eq (by omega) hcodd (by omega) (by omega),
                  show 3 * k + 2 + 5 = 3 * (k + 2) + 1 by omega]
                rcases hMOk with h1 | ⟨hEq, _⟩ | ⟨_, hcm4, hM34⟩
                · have h2M64 : 64 * 2 ^ k ≤ 2 ^ M := by
                    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 6 ≤ M by omega)
                    rw [show k + 6 = 6 + k by omega, Nat.pow_add 2 6 k] at this; exact this
                  have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
                    rw [show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
                  simp only [Nat.add_zero] at hbig
                  exact okDl_nil_core1_a hcodd (by omega) (by omega) (by rw [hpow2]; omega)
                · nomatch hEq
                · simp only [Nat.add_zero] at hbig
                  exact okDl_nil_core1_b hcm4 (by omega) (by omega) (by omega) (by omega) hclt
            | succ r' =>
                have hrew : pushZerosL (3 * (r' + 1)) [(.W01, 0)] =
                    (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.W01, 0)] := by
                  rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
                rw [hrew]
                have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
                have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
                have hp := peelZeroL_pushZerosL_succ (3 * r') hm0 ha0 (fun hc => nomatch hc)
                have hpow_kkf2 : 2 * 2 ^ k ≤ 2 ^ (k + (r' + 1)) := by
                  rw [Nat.pow_add 2 k (r' + 1), Nat.pow_succ']
                  have := pow2_pos_le r'
                  have := Nat.mul_le_mul_left (2 ^ k) (show 2 ≤ 2 * 2 ^ r' by omega)
                  omega
                have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
                cases hrest : pushZerosL (3 * r' + 1) [(.W01, 0)] with
                | nil => exact absurd hrest (pushZerosL_ne_nil _ (fun hc => nomatch hc))
                | cons g gs =>
                    have hm_r : MergedRunFrames specL (g :: gs) := hrest ▸ mrgL_pushZerosL _ hm0
                    have ha_r : AnchoredFrames specL (g :: gs) :=
                      hrest ▸ ancL_pushZerosL _ (fun hc => nomatch hc) ha0
                    have hp_r : peelZeroL (g :: gs) = (0, pushZerosL (3 * r') [(.W01, 0)]) :=
                      hrest ▸ hp
                    apply okDl_z00_mod2_step hm_r ha_r
                      (by rw [hpow_k1]; omega) hcodd (by omega) (by omega) (by
                        omega) (congrArg Prod.fst hp_r)
                    rw [congrArg Prod.snd hp_r]
                    have hsub_m4 : (c - 4 * 2 ^ (k + 1)) % 4 = c % 4 := by
                      have h4 : 4 ∣ 4 * 2 ^ (k + 1) := ⟨2 ^ (k + 1), rfl⟩; omega
                    have hWalk' : WalkMOk .w01 (k + 1) r' (c - 4 * 2 ^ (k + 1)) M := by
                      rcases hMOk with h1 | ⟨hEq, _⟩ | ⟨_, hcm4, hM34⟩
                      · left; omega
                      · nomatch hEq
                      · right; right; exact ⟨rfl, by omega, by omega⟩
                    have hbig' : 2 * 2 ^ M + 8 * 2 ^ (k + 1 + r') <
                        3 * (c - 4 * 2 ^ (k + 1)) + 16 * 2 ^ (k + 1) := by
                      rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega
                    have hcm' : (c - 4 * 2 ^ (k + 1)) % 4 = 1 ∨
                        2 * 2 ^ M + 12 * 2 ^ (k + 1 + r') <
                          3 * (c - 4 * 2 ^ (k + 1)) + 16 * 2 ^ (k + 1) := by
                      rcases hcm with h1 | h2
                      · left; omega
                      · right; rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega
                    exact (ih r' (by omega)).2.2.1 le_rfl (Or.inr (Or.inl rfl))
                      (InPool.w01Base r') (by omega) (by omega) hWalk' hbig' hcm' (fun h =>
                        nomatch h)
        | zwBase =>
            have hMge6 : k + kf + 6 ≤ M := by
              rcases hMOk with h1 | ⟨hEq, _⟩ | ⟨hEq, _⟩
              · exact h1
              · nomatch hEq
              · nomatch hEq
            have h2M64 : 64 * 2 ^ (k + kf) ≤ 2 ^ M := by
              have := Nat.pow_le_pow_right (n := 2) (by decide) hMge6
              rw [show k + kf + 6 = 6 + (k + kf) by omega, Nat.pow_add 2 6 _] at this; exact this
            have hpk_le : 2 ^ k ≤ 2 ^ (k + kf) := Nat.pow_le_pow_right (by decide) (by omega)
            have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
                apply okDl_z00_mod2_step1 (by rw [hpow_k1]; omega) hcodd (by omega) (by omega) (by
                  omega)
                exact okDl_d011_nil_core (by rw [hpow_k1]; omega) (by omega) (by omega) (by omega)
            | succ r' =>
                have hrew : pushZerosL (3 * (r' + 1)) [(.Z00, 0), (.W01, 0)] =
                    (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.Z00, 0), (.W01, 0)] := by
                  rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
                rw [hrew]
                have hm0 : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
                  mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
                have ha0 : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
                  anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc =>
                    nomatch hc)
                    (ancL_nz (t := TokL.W01) (by decide) 0 trivial)
                have hp := peelZeroL_pushZerosL_succ (3 * r') hm0 ha0 (fun hc => nomatch hc)
                cases hrest : pushZerosL (3 * r' + 1) [(.Z00, 0), (.W01, 0)] with
                | nil => exact absurd hrest (pushZerosL_ne_nil _ (fun hc => nomatch hc))
                | cons g gs =>
                    have hm_r : MergedRunFrames specL (g :: gs) := hrest ▸ mrgL_pushZerosL _ hm0
                    have ha_r : AnchoredFrames specL (g :: gs) :=
                      hrest ▸ ancL_pushZerosL _ (fun hc => nomatch hc) ha0
                    have hp_r : peelZeroL (g :: gs) = (0, pushZerosL (3 * r') [(.Z00, 0),
                      (.W01, 0)]) := hrest ▸ hp
                    apply okDl_z00_mod2_step hm_r ha_r
                      (by rw [hpow_k1]; omega) hcodd (by omega) (by omega) (by
                        omega) (congrArg Prod.fst hp_r)
                    rw [congrArg Prod.snd hp_r]
                    have hsub_m4 : (c - 4 * 2 ^ (k + 1)) % 4 = c % 4 := by
                      have h4 : 4 ∣ 4 * 2 ^ (k + 1) := ⟨2 ^ (k + 1), rfl⟩; omega
                    exact (ih r' (by omega)).2.2.1 le_rfl (Or.inr (Or.inr (Or.inl rfl)))
                      (InPool.zwBase r') (by omega) (by omega) (Or.inl (by omega))
                      (by rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
                      (by rcases hcm with h1 | h2
                          · left; omega
                          · right; rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
                      (fun h => nomatch h)
        | zzw0Base =>
            have hMge6 : k + kf + 6 ≤ M := by
              rcases hMOk with h1 | ⟨hEq, _⟩ | ⟨hEq, _⟩
              · exact h1
              · nomatch hEq
              · nomatch hEq
            have h2M64 : 64 * 2 ^ (k + kf) ≤ 2 ^ M := by
              have := Nat.pow_le_pow_right (n := 2) (by decide) hMge6
              rw [show k + kf + 6 = 6 + (k + kf) by omega, Nat.pow_add 2 6 _] at this; exact this
            have hpk_le : 2 ^ k ≤ 2 ^ (k + kf) := Nat.pow_le_pow_right (by decide) (by omega)
            have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
            have hm0 : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
              mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
                (mrgL_pushW001 0 mrgL_nil))
            have ha0 : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)]) (fun hc =>
                nomatch hc)
                (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc =>
                  nomatch hc)
                  (ancL_nz (t := TokL.W001) (by decide) 0 trivial))
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
                apply okDl_z00_mod2_step (mergedRunFrames_tail hm0) (anchoredFrames_tail ha0)
                  (by rw [hpow_k1]; omega) hcodd (by omega) (by omega) (by omega) rfl
                dsimp only [peelZeroL, bumpZeroL, peelW001]
                have hbad := guard_dl_false (c := c - 4 * 2 ^ (k + 1)) (b := 2 * M + 1)
                  (by rw [hpow_k1]; omega) (by omega) (by omega) (by omega)
                rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
                simp only [peelZeroL, bumpZeroL, pushW001, pushRun, peelW001, ne_eq,
                  not_true_eq_false, ite_false, ite_true, one_ne_zero]
                exact okAl0_nil_core (by rw [hpow_k1]; omega) (by omega) (by omega) (by omega)
            | succ r' =>
                have hrew : pushZerosL (3 * (r' + 1)) [(.Z00, 0), (.Z00, 0), (.W001, 0)] =
                    (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.Z00, 0), (.Z00, 0), (.W001, 0)] := by
                  rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
                rw [hrew]
                have hp := peelZeroL_pushZerosL_succ (3 * r') hm0 ha0 (fun hc => nomatch hc)
                cases hrest : pushZerosL (3 * r' + 1) [(.Z00, 0), (.Z00, 0), (.W001, 0)] with
                | nil => exact absurd hrest (pushZerosL_ne_nil _ (fun hc => nomatch hc))
                | cons g gs =>
                    have hm_r : MergedRunFrames specL (g :: gs) := hrest ▸ mrgL_pushZerosL _ hm0
                    have ha_r : AnchoredFrames specL (g :: gs) :=
                      hrest ▸ ancL_pushZerosL _ (fun hc => nomatch hc) ha0
                    have hp_r : peelZeroL (g :: gs) = (0, pushZerosL (3 * r') [(.Z00, 0), (.Z00, 0),
                      (.W001, 0)]) := hrest ▸ hp
                    apply okDl_z00_mod2_step hm_r ha_r
                      (by rw [hpow_k1]; omega) hcodd (by omega) (by omega) (by
                        omega) (congrArg Prod.fst hp_r)
                    rw [congrArg Prod.snd hp_r]
                    have hsub_m4 : (c - 4 * 2 ^ (k + 1)) % 4 = c % 4 := by
                      have h4 : 4 ∣ 4 * 2 ^ (k + 1) := ⟨2 ^ (k + 1), rfl⟩; omega
                    exact (ih r' (by omega)).2.2.1 le_rfl (Or.inr (Or.inr (Or.inr rfl)))
                      (InPool.zzw0Base r') (by omega) (by omega) (Or.inl (by omega))
                      (by rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
                      (by rcases hcm with h1 | h2
                          · left; omega
                          · right; rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
                      (fun h => nomatch h)
        | @step _ m kf' dr' sub hsub =>
            have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
            cases m with
            | zero =>
                rw [show 3 * 0 + 1 = 1 by decide, pushZerosL_one]
                dsimp only [bumpZeroL]
                rw [okDl_pushW001_zero (by omega) hcodd (by omega) (by omega),
                  show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by omega]
                have hWalk' : WalkMOk pk (k + 1) kf' c M := by
                  rcases hMOk with h1 | ⟨hEq, h2 | ⟨h2, hcm4⟩⟩ | ⟨hEq, hcm4, hM34⟩
                  · left; omega
                  · right; left; exact ⟨hEq, Or.inl (by omega)⟩
                  · right; left; exact ⟨hEq, Or.inr ⟨by omega, hcm4⟩⟩
                  · right; right; exact ⟨hEq, hcm4, by omega⟩
                exact (ih kf' (by omega)).2.2.2 le_rfl hpk hsub hcodd hclt hWalk'
                  (by rw [show k + 1 + kf' = k + (0 + 1 + kf') by omega, hpow_k1]; omega)
                  (by rcases hcm with h1 | h2
                      · left; exact h1
                      · right; rw [show k + 1 + kf' = k + (0 + 1 + kf') by omega, hpow_k1]; omega)
            | succ m' =>
                have hrew : pushZerosL (3 * (m' + 1) + 1) ((.W01, 0) :: sub) =
                    (.Z00, 0) :: pushZerosL (3 * m' + 2) ((.W01, 0) :: sub) := by
                  rw [show 3 * (m' + 1) + 1 = (3 * m' + 2) + 2 by omega, pushZerosL_add2]
                rw [hrew]
                rcases inPool_mrg_anc (nonHaltPk_mrgAnc hpk) hsub with ⟨hm_s, ha_s⟩
                have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) :=
                  mergedRunFrames_cons_fixed rfl hm_s
                have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (by decide) 0 ha_s
                have hp : peelZeroL (pushZerosL (3 * m' + 2) ((.W01, 0) :: sub)) =
                    (0, pushZerosL (3 * m' + 1) ((.W01, 0) :: sub)) := by
                  rw [show 3 * m' + 2 = (3 * m' + 1) + 1 by omega]
                  exact peelZeroL_pushZerosL_succ (3 * m' + 1) hm0 ha0 (fun hc => nomatch hc)
                have hpow_kkf2 : 2 * 2 ^ k ≤ 2 ^ (k + (m' + 1 + 1 + kf')) := by
                  rw [Nat.pow_add 2 k _]
                  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ m' + 1 + 1 + kf' by
                    omega)
                  have := Nat.mul_le_mul_left (2 ^ k) this
                  omega
                cases hrest : pushZerosL (3 * m' + 2) ((.W01, 0) :: sub) with
                | nil => exact absurd hrest (pushZerosL_ne_nil _ (fun hc => nomatch hc))
                | cons g gs =>
                    have hm_r : MergedRunFrames specL (g :: gs) := hrest ▸ mrgL_pushZerosL _ hm0
                    have ha_r : AnchoredFrames specL (g :: gs) :=
                      hrest ▸ ancL_pushZerosL _ (fun hc => nomatch hc) ha0
                    have hp_r : peelZeroL (g :: gs) = (0, pushZerosL (3 * m' + 1)
                      ((.W01, 0) :: sub)) := hrest ▸ hp
                    apply okDl_z00_mod2_step hm_r ha_r
                      (by rw [hpow_k1]; omega) hcodd (by omega) (by omega) (by
                        omega) (congrArg Prod.fst hp_r)
                    rw [congrArg Prod.snd hp_r]
                    have hsub_m4 : (c - 4 * 2 ^ (k + 1)) % 4 = c % 4 := by
                      have h4 : 4 ∣ 4 * 2 ^ (k + 1) := ⟨2 ^ (k + 1), rfl⟩; omega
                    have hWalk' : WalkMOk pk (k + 1) (m' + 1 + kf') (c - 4 * 2 ^ (k + 1)) M := by
                      rcases hMOk with h1 | ⟨hEq, h2 | ⟨h2, hcm4⟩⟩ | ⟨hEq, hcm4, hM34⟩
                      · left; omega
                      · right; left; exact ⟨hEq, Or.inl (by omega)⟩
                      · right; left; exact ⟨hEq, Or.inr ⟨by omega, by omega⟩⟩
                      · right; right; exact ⟨hEq, by omega, by omega⟩
                    exact (ih (m' + 1 + kf') (by omega)).2.2.1 le_rfl hpk
                      (InPool.step m' kf' dr' hsub) (by omega) (by omega) hWalk'
                      (by
                        rw [show k + 1 + (m' + 1 + kf') = k + (m' + 1 + 1 + kf') by
                          omega, hpow_k1]; omega)
                      (by rcases hcm with h1 | h2
                          · left; omega
                          · right; rw [show k + 1 + (m' + 1 + kf') = k + (m' + 1 + 1 + kf') by
                              omega, hpow_k1]; omega)
                      (fun _ h0 _ => by omega)
private theorem inPool_big_F3_step {N : ℕ} (ih : ∀ n < N, InPoolBigN n)
    {pk kf dr k c M L} (hkfN : kf ≤ N) (hpk : NonHaltPk pk) (hIn : InPool pk kf dr L)
    (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hMOk : WalkMOk pk k kf c M)
    (hbig : 2 * (2 ^ M) + 8 * (2 ^ (k + kf)) < 3 * c + 16 * (2 ^ k))
    (hcm : c % 4 = 1 ∨ 2 * (2 ^ M) + 12 * (2 ^ (k + kf)) < 3 * c + 16 * (2 ^ k))
    (hnil16 : pk = .nil → kf = 0 → M = k + 3 → 3 * c + 16 * (2 ^ k) < 4 * (2 ^ M)) :
    okDl (3 * k) c (2 * M + 1) ((.W01, 0) :: L) 0 = true := by
        rcases walkMOk_ge hMOk with ⟨hMge, hM3⟩
        have hpk_pos : 1 ≤ 2 ^ k := pow2_pos_le k
        have h2M_lo : 8 * 2 ^ (k + kf) ≤ 2 ^ M := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) hMge
          rw [show k + kf + 3 = 3 + (k + kf) by omega, Nat.pow_add 2 3 _] at this; exact this
        have hpk_le : 2 ^ k ≤ 2 ^ (k + kf) := Nat.pow_le_pow_right (by decide) (by omega)
        have hc_ge3 : 3 ≤ c := by omega
        have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        cases hIn with
        | nil =>
            rw [okDl_w01_nil_eq (by omega) hcodd (by omega) (by omega),
              show 3 * k + 5 = 3 * (k + 1) + 2 by omega]
            simp only [Nat.add_zero] at hbig hMge
            have hlt4 : 3 * c + 16 * 2 ^ k < 4 * 2 ^ M := by
              by_cases hM3eq : M = k + 3
              · exact hnil16 rfl rfl hM3eq
              · have h2M16 : 16 * 2 ^ k ≤ 2 ^ M := by
                  have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 4 ≤ M by omega)
                  rw [show k + 4 = 4 + k by omega, Nat.pow_add 2 4 k] at this; exact this
                omega
            exact okDl_nil_core2_big (by omega) hcodd hM3 (by omega)
              (by rw [hpow_k1]; omega) (by rw [hpow_k1]; omega)
        | haltBase _ _ => rcases hpk with h | h | h | h <;> nomatch h
        | w01Base =>
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
                exact okDl_w01_halt (by omega) hcodd (by omega) (by omega) (by decide)
            | succ r' =>
                have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
                have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
                rw [show 3 * (r' + 1) = 3 * r' + 3 by omega,
                  okDl_w01_peel3_push hm0 ha0 (fun hc => nomatch hc) (by omega) hcodd (by omega) (by
                    omega),
                  show 3 * k + 5 = 3 * (k + 1) + 2 by omega]
                have hWalk' : WalkMOk .w01 (k + 1) r' c M := by
                  rcases hMOk with h1 | ⟨hEq, _⟩ | ⟨_, hcm4, hM34⟩
                  · left; omega
                  · nomatch hEq
                  · right; right; exact ⟨rfl, hcm4, by omega⟩
                exact (ih r' (by omega)).2.2.2 le_rfl (Or.inr (Or.inl rfl))
                  (InPool.w01Base r') hcodd hclt hWalk'
                  (by rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
                  (by rcases hcm with h1 | h2
                      · left; exact h1
                      · right; rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
        | zwBase =>
            have hMge6 : k + kf + 6 ≤ M := by
              rcases hMOk with h1 | ⟨hEq, _⟩ | ⟨hEq, _⟩
              · exact h1
              · nomatch hEq
              · nomatch hEq
            have hm0 : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
              mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
            have ha0 : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc)
                (ancL_nz (t := TokL.W01) (by decide) 0 trivial)
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
                have hbad := guard_dl_false (c := c) (b := 2 * M + 1) (by omega) hcodd (by
                  omega) (by omega)
                rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
                simp only [peelZeroL, bumpZeroL, pushW001, pushRun, peelW001, ne_eq,
                  not_true_eq_false, ite_false, ite_true, one_ne_zero]
                exact okAl0_nil_core (by omega) hcodd (by omega) hclt
            | succ r' =>
                rw [show 3 * (r' + 1) = 3 * r' + 3 by omega,
                  okDl_w01_peel3_push hm0 ha0 (fun hc => nomatch hc) (by omega) hcodd (by omega) (by
                    omega),
                  show 3 * k + 5 = 3 * (k + 1) + 2 by omega]
                exact (ih r' (by omega)).2.2.2 le_rfl (Or.inr (Or.inr (Or.inl rfl)))
                  (InPool.zwBase r') hcodd hclt (Or.inl (by omega))
                  (by rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
                  (by rcases hcm with h1 | h2
                      · left; exact h1
                      · right; rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
        | zzw0Base =>
            have hMge6 : k + kf + 6 ≤ M := by
              rcases hMOk with h1 | ⟨hEq, _⟩ | ⟨hEq, _⟩
              · exact h1
              · nomatch hEq
              · nomatch hEq
            have hm0 : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
              mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
                (mrgL_pushW001 0 mrgL_nil))
            have ha0 : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)]) (fun hc =>
                nomatch hc)
                (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc =>
                  nomatch hc)
                  (ancL_nz (t := TokL.W001) (by decide) 0 trivial))
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
                have hbad := guard_dl_false (c := c) (b := 2 * M + 1) (by omega) hcodd (by
                  omega) (by omega)
                rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
                simp only [peelZeroL, bumpZeroL, pushW001, pushRun, peelW001, ne_eq,
                  not_true_eq_false, ite_false, ite_true]
                rw [show 3 * k + 5 = 3 * (k + 1) + 2 by omega]
                have h2M64 : 64 * 2 ^ k ≤ 2 ^ M := by
                  have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 6 ≤ M by omega)
                  rw [show k + 6 = 6 + k by omega, Nat.pow_add 2 6 k] at this; exact this
                have hpow_k2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
                  rw [show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
                apply okDl_z00_mod2_step1 (by rw [hpow_k2]; omega) hcodd (by omega) (by omega) (by
                  omega)
                exact okDl_d011_nil_core (by rw [hpow_k2]; omega) (by omega) (by omega) (by omega)
            | succ r' =>
                rw [show 3 * (r' + 1) = 3 * r' + 3 by omega,
                  okDl_w01_peel3_push hm0 ha0 (fun hc => nomatch hc) (by omega) hcodd (by omega) (by
                    omega),
                  show 3 * k + 5 = 3 * (k + 1) + 2 by omega]
                exact (ih r' (by omega)).2.2.2 le_rfl (Or.inr (Or.inr (Or.inr rfl)))
                  (InPool.zzw0Base r') hcodd hclt (Or.inl (by omega))
                  (by rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
                  (by rcases hcm with h1 | h2
                      · left; exact h1
                      · right; rw [show k + 1 + r' = k + (r' + 1) by omega, hpow_k1]; omega)
        | @step _ m kf' dr' sub hsub =>
            cases m with
            | zero =>
                rw [show 3 * 0 + 1 = 1 by decide, pushZerosL_one]
                dsimp only [bumpZeroL]
                have hbad := guard_dl_false (c := c) (b := 2 * M + 1) (by omega) hcodd (by
                  omega) (by omega)
                rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
                dsimp only
                rw [peelZeroL_pushW001_zero, ite_eq_right (fun h => h rfl)]
                have hp2_1 : (peelZeroL (0, (.W01, 0) :: sub).2).1 = 1 := rfl
                have hp2_2 : (peelZeroL (0, (.W01, 0) :: sub).2).2 = sub := rfl
                rw [hp2_1, hp2_2, ite_eq_right (by decide), ite_eq_left (by decide),
                  ite_eq_left rfl]
                set q := (3 * k + 5) / 2
                have hq2 : 2 ≤ q := by omega
                have h2q4 : 4 ≤ 2 ^ q := calc 4 = 2 ^ 2 := rfl
                  _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq2
                have h2q_ev : 2 ∣ 2 ^ q := by
                  rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
                have hpowMq : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
                have hcn_ge3 : 3 ≤ 2 ^ q * c - 1 := by
                  have := Nat.mul_le_mul h2q4 (show 1 ≤ c by omega); omega
                have hcn_odd : (2 ^ q * c - 1) % 2 = 1 := by
                  rcases h2q_ev with ⟨t, ht⟩
                  have ht1 : 1 ≤ t * c := by nlinarith
                  rw [ht, Nat.mul_assoc]; omega
                have hcn_lt : 2 ^ q * c - 1 < 2 ^ (M + q) := by
                  have := Nat.mul_lt_mul_of_pos_left hclt (by omega : 0 < 2 ^ q)
                  rw [← hpowMq] at this; omega
                rw [show 2 * M + 1 + 2 * q = 2 * (M + q) + 1 by omega]
                clear h2q_ev
                cases hsub_eq : sub with
                | nil =>
                    dsimp only [bumpZeroL]
                    have hP16 : 16 ≤ 2 ^ (M + q) := calc 16 = 2 ^ 4 := rfl
                      _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
                    by_cases hodd : (3 * k + 5) % 2 = 1
                    · rw [ite_eq_left hodd]; clear hodd hcodd
                      exact okDl_nil_core0 (k := 0) (by omega) hcn_odd (by omega) (by omega) (by
                        clear hcn_odd; omega)
                    · rw [ite_eq_right hodd]; clear hodd hcodd
                      rw [okAl0E_nil_of_gt1 hcn_ge3 hcn_odd (by omega) (mod2_2n1 _)]
                      exact okDl_nil_core0 (k := 0) (by omega) (odd_sub2 hcn_ge3 hcn_odd) (by
                        omega) (by omega) (by clear hcn_odd; omega)
                | cons gs gss =>
                    rw [← hsub_eq]
                    have hne_s : sub ≠ [] := by rw [hsub_eq]; intro hc; nomatch hc
                    have hpow_kf' : 2 ^ (k + (0 + 1 + kf')) = 2 * 2 ^ k * 2 ^ kf' := by
                      rw [show k + (0 + 1 + kf') = 1 + k + kf' by omega, Nat.pow_add, Nat.pow_add]
                    have hpkf'_pos : 1 ≤ 2 ^ kf' := pow2_pos_le kf'
                    have hdiff : 4 * 2 ^ kf' + 3 ≤ 3 * c - 2 * 2 ^ M := by
                      clear hcn_odd hcn_ge3 hcn_lt hbad hcodd hpowMq h2q4 hq2
                      rw [hpow_kf'] at hbig
                      by_cases hkf0 : kf' = 0
                      · subst hkf0
                        simp only [Nat.pow_zero, Nat.mul_one] at hbig ⊢
                        rcases hcm with hcm4 | hbig12
                        · exact three_c_sub_two_pow_ge7 hcm4 (by omega) (by omega)
                        · rw [hpow_kf'] at hbig12; simp only [Nat.pow_zero, Nat.mul_one] at hbig12;
                          omega
                      · have h2kf : 2 ≤ 2 ^ kf' := calc 2 = 2 ^ 1 := rfl
                          _ ≤ 2 ^ kf' := Nat.pow_le_pow_right (by decide) (by omega)
                        have h1 : 2 ^ kf' ≤ 2 * 2 ^ kf' - 2 := by omega
                        have h2 := Nat.mul_le_mul_left (8 * 2 ^ k) h1
                        rw [Nat.mul_sub_left_distrib] at h2
                        have h3a : 8 * 2 ^ k * (2 * 2 ^ kf') = 16 * 2 ^ k * 2 ^ kf' := by ring
                        have h3b : 8 * 2 ^ k * 2 = 16 * 2 ^ k := by ring
                        have h82 : 8 * (2 * 2 ^ k * 2 ^ kf') = 16 * 2 ^ k * 2 ^ kf' := by ring
                        rw [h3a, h3b] at h2
                        rw [h82] at hbig
                        have h4 : 8 * 2 ^ kf' ≤ 8 * 2 ^ k * 2 ^ kf' :=
                          Nat.mul_le_mul_right (2 ^ kf') (by omega)
                        clear hMOk hcm h2kf h1 h3a h3b h82
                        omega
                    have hbig_n : 2 * 2 ^ (M + q) + 12 * 2 ^ kf' < 3 * (2 ^ q * c - 1) := by
                      have hmul := Nat.mul_le_mul h2q4 hdiff
                      rw [hpowMq]
                      have h1 : 2 ^ q * (3 * c - 2 * 2 ^ M) = 2 ^ q * (3 * c) - 2 ^ q
                        * (2 * 2 ^ M) :=
                        Nat.mul_sub_left_distrib _ _ _
                      have h2 : 2 * 2 ^ M ≤ 3 * c := by clear hcn_odd hcodd hMOk hcm hmul h1; omega
                      have h5 : 2 ^ q * (3 * c) = 3 * (2 ^ q * c) := by ring
                      have h6 : 2 ^ q * (2 * 2 ^ M) = 2 * (2 ^ q * 2 ^ M) := by ring
                      clear hcn_odd hcn_lt hbad hcodd hMOk hcm hpowMq hdiff hbig hclt
                      omega
                    by_cases hodd : (3 * k + 5) % 2 = 1
                    · rw [ite_eq_left hodd]; clear hodd hcodd
                      exact (ih kf' (by omega)).2.1 le_rfl hpk hsub hne_s
                        hcn_odd hcn_lt (by omega) hbig_n
                    · rw [ite_eq_right hodd]; clear hodd hcodd
                      exact okAl0E_bump_inPool_big hpk hsub hne_s hcn_odd hcn_lt (by omega) (by
                        omega)
            | succ m' =>
                rcases inPool_mrg_anc (nonHaltPk_mrgAnc hpk) hsub with ⟨hm_s, ha_s⟩
                have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) :=
                  mergedRunFrames_cons_fixed rfl hm_s
                have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (by decide) 0 ha_s
                rw [show 3 * (m' + 1) + 1 = (3 * m' + 1) + 3 by omega,
                  okDl_w01_peel3_push hm0 ha0 (fun hc => nomatch hc) (by omega) hcodd (by omega) (by
                    omega),
                  show 3 * k + 5 = 3 * (k + 1) + 2 by omega]
                have hWalk' : WalkMOk pk (k + 1) (m' + 1 + kf') c M := by
                  rcases hMOk with h1 | ⟨hEq, h2 | ⟨h2, hcm4⟩⟩ | ⟨hEq, hcm4, hM34⟩
                  · left; omega
                  · right; left; exact ⟨hEq, Or.inl (by omega)⟩
                  · right; left; exact ⟨hEq, Or.inr ⟨by omega, hcm4⟩⟩
                  · right; right; exact ⟨hEq, hcm4, by omega⟩
                exact (ih (m' + 1 + kf') (by omega)).2.2.2 le_rfl hpk
                  (InPool.step m' kf' dr' hsub) hcodd hclt hWalk'
                  (by
                    rw [show k + 1 + (m' + 1 + kf') = k + (m' + 1 + 1 + kf') by
                      omega, hpow_k1]; omega)
                  (by rcases hcm with h1 | h2
                      · left; exact h1
                      · right; rw [show k + 1 + (m' + 1 + kf') = k + (m' + 1 + 1 + kf') by
                          omega, hpow_k1]; omega)
private theorem inPool_big_F1_step {N : ℕ} (ih : ∀ n < N, InPoolBigN n)
    {pk kf dr c M L} (hkfN : kf ≤ N) (hpk : NonHaltPk pk) (hIn : InPool pk kf dr L)
    (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hM5 : kf + 5 ≤ M)
    (hbig : 2 * (2 ^ M) + 12 * (2 ^ kf) < 3 * c) :
    okAl0E c (2 * M + 1) L 0 = true := by
        have h2M32 : 32 * 2 ^ kf ≤ 2 ^ M := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) hM5
          rw [show kf + 5 = 5 + kf by omega, Nat.pow_add 2 5 kf] at this; exact this
        have hpkf : 1 ≤ 2 ^ kf := pow2_pos_le kf
        have hc_ge : 25 * 2 ^ kf ≤ c := by omega
        have hbad := guard_dl_false (c := c) (b := 2 * M + 1) (by omega) hcodd (by omega) (by omega)
        cases hIn with
        | nil =>
            rw [okAl0E_nil_of_gt1 (by omega) hcodd (by omega) (by omega)]
            exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
        | haltBase _ _ => rcases hpk with h | h | h | h <;> nomatch h
        | w01Base =>
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero,
                  okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
                simp only [peelZeroL, ite_true]
                rw [show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by omega]
                have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := Nat.pow_succ'
                exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega) (by
                  rw [hpow]; omega)
            | succ r' =>
                have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
                have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
                have hp := peelZeroL_pushZerosL_succ (3 * r' + 2) hm0 ha0 (fun hc => nomatch hc)
                rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
                dsimp only
                rw [show 3 * (r' + 1) = (3 * r' + 2) + 1 by omega, hp, ite_eq_left rfl]
                have hrew : pushZerosL (3 * r' + 2) [(.W01, 0)] =
                    pushZerosL (3 * r') [(.Z00, 0), (.W01, 0)] := by
                  rw [pushZerosL_add (3 * r') 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
                rw [hrew]
                have hmZ : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
                  mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
                have haZ : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
                  anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc =>
                    nomatch hc)
                    (ancL_nz (t := TokL.W01) (by decide) 0 trivial)
                have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := Nat.pow_succ'
                have hpr' : 1 ≤ 2 ^ r' := pow2_pos_le r'
                apply okDl_drain_3k r' 0 (c - 2) (2 * M + 1) [(.Z00, 0), (.W01, 0)] 0
                  hmZ haZ (fun hc => nomatch hc)
                  (by simp only [Nat.pow_zero, Nat.mul_one]; rw [hpow] at hc_ge; omega)
                  (by omega) (by omega) (by omega) (by omega)
                simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
                exact okDl_zw_base (by rw [hpow] at hc_ge; omega) (by omega) (by omega) (by
                  omega) (by omega)
        | zwBase =>
            have hm0 : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
              mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
            have ha0 : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc)
                (ancL_nz (t := TokL.W01) (by decide) 0 trivial)
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero,
                  okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
                simp only [peelZeroL, bumpZeroL, pushW001, pushRun, ite_true]
                rw [okDl_w001_step (by omega) (by omega) (by omega) (by omega)]
                exact okDl_nil_core0 (k := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
            | succ r' =>
                have hp := peelZeroL_pushZerosL_succ (3 * r' + 2) hm0 ha0 (fun hc => nomatch hc)
                rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
                dsimp only
                rw [show 3 * (r' + 1) = (3 * r' + 2) + 1 by omega, hp, ite_eq_left rfl]
                have hrew : pushZerosL (3 * r' + 2) [(.Z00, 0), (.W01, 0)] =
                    pushZerosL (3 * r') [(.Z00, 0), (.Z00, 0), (.W01, 0)] := by
                  rw [pushZerosL_add (3 * r') 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
                rw [hrew]
                have hmZ : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W01, 0)] :=
                  mergedRunFrames_cons_fixed rfl hm0
                have haZ : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W01, 0)] :=
                  anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W01, 0)])
                    (fun hc => nomatch hc) ha0
                have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := Nat.pow_succ'
                have hpow2 : 2 ^ (r' + 2) = 4 * 2 ^ r' := by
                  rw [show r' + 2 = 2 + r' by omega, Nat.pow_add 2 2 r']
                have hpr' : 1 ≤ 2 ^ r' := pow2_pos_le r'
                apply okDl_drain_3k r' 0 (c - 2) (2 * M + 1) _ 0 hmZ haZ (fun hc => nomatch hc)
                  (by simp only [Nat.pow_zero, Nat.mul_one]; rw [hpow] at hc_ge; omega)
                  (by omega) (by omega) (by omega) (by omega)
                simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
                apply okDl_all2Shortcut (by rw [hpow] at hc_ge; omega) (by omega) (by omega) (by
                  omega)
                simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
                have hlt_sh : 4 * 2 ^ r' < c - 2 - 4 * (2 ^ r' - 1) := by rw [hpow] at hc_ge; omega
                simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
                  okAll2Core, Bool.and_eq_true, decide_eq_true_eq,
                  show (2 * M + 1 - 1) / 2 = M by omega, Nat.zero_add]
                rw [hpow] at h2M32 hc_ge; rw [hpow2]
                exact ⟨⟨by omega, by omega⟩, by omega⟩
        | zzw0Base =>
            have hm0 : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
              mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
                (mrgL_pushW001 0 mrgL_nil))
            have ha0 : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)]) (fun hc =>
                nomatch hc)
                (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc =>
                  nomatch hc)
                  (ancL_nz (t := TokL.W001) (by decide) 0 trivial))
            cases kf with
            | zero =>
                rw [show 3 * 0 = 0 by decide, pushZerosL_zero,
                  okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
                simp only [peelZeroL, bumpZeroL, peelW001, ite_true]
                apply okDl_all2Shortcut (k := 0) (by omega) (by omega) (by omega) (by omega)
                simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
                have hlt_sh : 0 + 4 * 2 ^ 0 < c - 2 := by omega
                simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
                  okAll2Core, Bool.and_eq_true, decide_eq_true_eq,
                  show (2 * M + 1 - 1) / 2 = M by omega]
                exact ⟨⟨by omega, by omega⟩, by omega⟩
            | succ r' =>
                have hp := peelZeroL_pushZerosL_succ (3 * r' + 2) hm0 ha0 (fun hc => nomatch hc)
                rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
                dsimp only
                rw [show 3 * (r' + 1) = (3 * r' + 2) + 1 by omega, hp, ite_eq_left rfl]
                have hrew : pushZerosL (3 * r' + 2) [(.Z00, 0), (.Z00, 0), (.W001, 0)] =
                    pushZerosL (3 * r') [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)] := by
                  rw [pushZerosL_add (3 * r') 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
                rw [hrew]
                have hmZ : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)] :=
                  mergedRunFrames_cons_fixed rfl hm0
                have haZ : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)] :=
                  anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
                    (xs := [(.Z00, 0), (.Z00, 0), (.W001, 0)]) (fun hc => nomatch hc) ha0
                have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := Nat.pow_succ'
                have hpow3 : 2 ^ (r' + 3) = 8 * 2 ^ r' := by
                  rw [show r' + 3 = 3 + r' by omega, Nat.pow_add 2 3 r']
                have hpr' : 1 ≤ 2 ^ r' := pow2_pos_le r'
                apply okDl_drain_3k r' 0 (c - 2) (2 * M + 1) _ 0 hmZ haZ (fun hc => nomatch hc)
                  (by simp only [Nat.pow_zero, Nat.mul_one]; rw [hpow] at hc_ge; omega)
                  (by omega) (by omega) (by omega) (by omega)
                simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
                apply okDl_all2Shortcut (by rw [hpow] at hc_ge; omega) (by omega) (by omega) (by
                  omega)
                simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
                have hlt_sh : 12 * 2 ^ r' < c - 2 - 4 * (2 ^ r' - 1) := by rw [hpow] at hc_ge; omega
                simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
                  okAll2Core, Bool.and_eq_true, decide_eq_true_eq,
                  show (2 * M + 1 - 1) / 2 = M by omega, Nat.zero_add, Nat.add_zero]
                rw [hpow] at h2M32 hc_ge; rw [hpow3]
                exact ⟨⟨by omega, by omega⟩, by omega⟩
        | @step _ m kf' dr' sub hsub =>
            rcases inPool_mrg_anc (nonHaltPk_mrgAnc hpk) hsub with ⟨hm_s, ha_s⟩
            have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) :=
              mergedRunFrames_cons_fixed rfl hm_s
            have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (by decide) 0 ha_s
            have hp := peelZeroL_pushZerosL_succ (3 * m) hm0 ha0 (fun hc => nomatch hc)
            rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
            dsimp only
            rw [hp, ite_eq_left rfl]
            have hpm : 1 ≤ 2 ^ m := pow2_pos_le m
            have hpm_le : 2 * 2 ^ m ≤ 2 ^ (m + 1 + kf') := by
              rw [show m + 1 + kf' = (m + 1) + kf' by omega, Nat.pow_add 2 (m + 1) kf',
                Nat.pow_succ']
              have := pow2_pos_le kf'
              have := Nat.mul_le_mul_left (2 * 2 ^ m) this
              omega
            apply okDl_drain_3k m 0 (c - 2) (2 * M + 1) ((.W01, 0) :: sub) 0
              hm0 ha0 (fun hc => nomatch hc)
              (by simp only [Nat.pow_zero, Nat.mul_one]; omega)
              (by omega) (by omega) (by omega) (by omega)
            simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
            have hpow_le : 2 ^ (m + kf') ≤ 2 ^ (m + 1 + kf') := Nat.pow_le_pow_right (by decide) (by
              omega)
            exact (ih kf' (by omega)).2.2.1 le_rfl hpk hsub (by omega) (by omega)
              (Or.inl (by omega)) (by omega) (Or.inr (by omega)) (fun _ _ _ => by omega)
private theorem okAl0_inPool_big_of_ih {N : ℕ} (hN : InPoolBigN N)
    {pk : PoolKind} {kf dr dR c M : ℕ} {L : List (TokL × ℕ)}
    (hkfN : kf ≤ N) (hpk : NonHaltPk pk) (h : InPool pk kf dr L) (hdR3 : 3 ≤ dR)
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hM2 : 2 ≤ M)
    (hMq : kf + 5 ≤ M + (dR + 3) / 2)
    (hbig : 12 * (2 ^ kf) + 3 < (2 ^ ((dR + 3) / 2)) * (3 * c - 2 * (2 ^ M)) ∧ 2 * (2 ^ M)
      < 3 * c) :
    okAl0 dR false c (2 * M + 1) L 0 = true := by
  have hbad := guard_al0_false hc1 hcodd (by omega : 3 ≤ 2 * M + 1) (by omega)
  rw [okAl0_eq]; simp only [Bool.false_eq_true, ite_false]
  rcases hbig with ⟨hgap, hgt⟩
  by_cases hev : dR % 2 = 0
  · rw [ite_eq_left hev, ite_eq_right (Bool.eq_false_iff.mp hbad)]
    set q := dR / 2 + 1
    have hq_eq3 : q = (dR + 3) / 2 := by omega
    rw [← hq_eq3] at hMq hgap
    have hq2 : 2 ≤ q := by omega
    have h2q4 : 4 ≤ 2 ^ q := calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq2
    have h2q_ev : 2 ∣ 2 ^ q := by
      rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
    have hpowMq : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
    rw [show 2 * M + 1 + dR + 2 = 2 * (M + q) + 1 by omega]
    have hcn_odd : (2 ^ q * c + 1) % 2 = 1 := by
      rcases h2q_ev with ⟨t, ht⟩; rw [ht, Nat.mul_assoc]; omega
    have hcn_lt : 2 ^ q * c + 1 < 2 ^ (M + q) := by
      have hle : 2 ^ q * (c + 1) ≤ 2 ^ (M + q) := by
        rw [hpowMq]; exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    have hbig_n : 2 * 2 ^ (M + q) + 12 * 2 ^ kf < 3 * (2 ^ q * c + 1) := by
      rw [hpowMq]
      have h1 : 2 ^ q * (3 * c - 2 * 2 ^ M) = 2 ^ q * (3 * c) - 2 ^ q * (2 * 2 ^ M) :=
        Nat.mul_sub_left_distrib _ _ _
      have h5 : 2 ^ q * (3 * c) = 3 * (2 ^ q * c) := by ring
      have h6 : 2 ^ q * (2 * 2 ^ M) = 2 * (2 ^ q * 2 ^ M) := by ring
      omega
    exact hN.1 hkfN hpk h hcn_odd hcn_lt hMq hbig_n
  · rw [ite_eq_right hev, ite_eq_right (Bool.eq_false_iff.mp hbad)]
    set q := (dR + 3) / 2
    have hq3 : 3 ≤ q := by omega
    have h2q8 : 8 ≤ 2 ^ q := calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq3
    have h2q_ev : 2 ∣ 2 ^ q := by
      rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
    have hpowMq : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
    have hcn_odd : (2 ^ q * c - 1) % 2 = 1 := by
      rcases h2q_ev with ⟨t, ht⟩
      have : 1 ≤ t * c := by nlinarith
      rw [ht, Nat.mul_assoc]; omega
    have hcn_ge3 : 3 ≤ 2 ^ q * c - 1 := by have := Nat.mul_le_mul h2q8 hc1; omega
    have hcn_lt : 2 ^ q * c - 1 < 2 ^ (M + q) := by
      have := Nat.mul_lt_mul_of_pos_left hclt (by omega : 0 < 2 ^ q)
      rw [← hpowMq] at this; omega
    have hbig_n : 2 * 2 ^ (M + q) + 12 * 2 ^ kf < 3 * (2 ^ q * c - 1) := by
      rw [hpowMq]
      have h1 : 2 ^ q * (3 * c - 2 * 2 ^ M) = 2 ^ q * (3 * c) - 2 ^ q * (2 * 2 ^ M) :=
        Nat.mul_sub_left_distrib _ _ _
      have h5 : 2 ^ q * (3 * c) = 3 * (2 ^ q * c) := by ring
      have h6 : 2 ^ q * (2 * 2 ^ M) = 2 * (2 ^ q * 2 ^ M) := by ring
      omega
    have hbadE := guard_dl_false (c := 2 ^ q * c - 1) (b := 2 * (M + q) + 1)
      (by omega) hcn_odd (by omega) (mod2_2n1 _)
    have hne_dR : ¬ (dR + 0 + 3) % 2 = 1 := by omega
    have hpos_dR : (dR + 1 + 3) % 2 = 1 := by omega
    have hq_0 : (dR + 0 + 3) / 2 = q := by omega
    have hq_1 : (dR + 1 + 3) / 2 = q := by omega
    have hb_eq : 2 * M + 1 + 2 * q = 2 * (M + q) + 1 := by omega
    clear hev hcodd hclt hgap hgt h2q_ev hpowMq h2q8 hdR3 hc1 hbad
    cases h with
    | nil =>
        rw [ite_eq_right (by simpa only [peelZeroL] using hne_dR)]
        simp only [peelZeroL]
        rw [hq_0, hb_eq, okAl0E_nil_of_gt1 hcn_ge3 hcn_odd (by omega) (mod2_2n1 _)]
        have hP16 : 16 ≤ 2 ^ (M + q) := calc 16 = 2 ^ 4 := rfl
          _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
        exact okDl_nil_core0 (k := 0) (by omega) (odd_sub2 hcn_ge3 hcn_odd) (by omega) (by
          omega) (by clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)
    | haltBase _ _ => rcases hpk with h | h | h | h <;> nomatch h
    | w01Base =>
        cases kf with
        | zero =>
            rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
            rw [ite_eq_left (by simpa only [peelZeroL] using hpos_dR)]
            simp only [peelZeroL]
            rw [hq_1, hb_eq]
            have hP16 : 16 ≤ 2 ^ (M + q) := calc 16 = 2 ^ 4 := rfl
              _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
            exact okDl_nil_core0 (k := 0) (by omega) hcn_odd (by omega) (by omega) (by
              clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)
        | succ r1' =>
            have hmw : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
            have haw : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
            have hp1 := peelZeroL_pushZerosL_succ (3 * r1' + 2) hmw haw (fun hc => nomatch hc)
            have hp2 := peelZeroL_pushZerosL_succ (3 * r1' + 1) hmw haw (fun hc => nomatch hc)
            rw [show 3 * (r1' + 1) = (3 * r1' + 2) + 1 by omega, hp1, ite_eq_right (by
              dsimp only; exact hne_dR)]
            dsimp only
            rw [hq_0, hb_eq, okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbadE), ite_eq_right (by
              omega)]
            dsimp only
            rw [hp2, ite_eq_left rfl,
              show pushZerosL (3 * r1' + 1) [(.W01, 0)] = bumpZeroL
                (pushZerosL (3 * r1') [(.W01, 0)]) by
                rw [← pushZerosL_one, ← pushZerosL_add 1 (3 * r1') hmw haw (fun hc => nomatch hc),
                  show 1 + 3 * r1' = 3 * r1' + 1 by omega]]
            have hpowr : 2 ^ (r1' + 1) = 2 * 2 ^ r1' := Nat.pow_succ'
            have hpr1' : 1 ≤ 2 ^ r1' := pow2_pos_le r1'
            exact hN.2.1 (by omega) (Or.inr (Or.inl rfl)) (InPool.w01Base r1')
              (pushZerosL_ne_nil _ (fun hc => nomatch hc)) (odd_sub2 hcn_ge3 hcn_odd) (by omega) (by
                omega)
              (by rw [hpowr] at hbig_n; clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)
    | zwBase =>
        have hmz : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
          mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
        have haz : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
          anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc)
            (ancL_nz (t := TokL.W01) (by decide) 0 trivial)
        cases kf with
        | zero =>
            rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
            rw [ite_eq_right (by simpa only [peelZeroL] using hne_dR)]
            simp only [peelZeroL, bumpZeroL, pushW001, pushRun]
            rw [hq_0, hb_eq, okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbadE), ite_eq_right (by
              omega)]
            simp only [peelZeroL, peelW001, ite_true]
            rw [okDl_w01_nil_eq (by omega) (odd_sub2 hcn_ge3 hcn_odd) (by omega) (mod2_2n1 _)]
            have hP16 : 16 ≤ 2 ^ (M + q) := calc 16 = 2 ^ 4 := rfl
              _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
            exact okDl_nil_core2_big (k := 1) (by omega) (odd_sub2 hcn_ge3 hcn_odd) (by omega) (by
              omega)
              (by omega) (by clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)
        | succ r1' =>
            have hp1 := peelZeroL_pushZerosL_succ (3 * r1' + 2) hmz haz (fun hc => nomatch hc)
            have hp2 := peelZeroL_pushZerosL_succ (3 * r1' + 1) hmz haz (fun hc => nomatch hc)
            rw [show 3 * (r1' + 1) = (3 * r1' + 2) + 1 by omega, hp1, ite_eq_right (by
              dsimp only; exact hne_dR)]
            dsimp only
            rw [hq_0, hb_eq, okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbadE), ite_eq_right (by
              omega)]
            dsimp only
            rw [hp2, ite_eq_left rfl,
              show pushZerosL (3 * r1' + 1) [(.Z00, 0), (.W01, 0)] =
                bumpZeroL (pushZerosL (3 * r1') [(.Z00, 0), (.W01, 0)]) by
                rw [← pushZerosL_one, ← pushZerosL_add 1 (3 * r1') hmz haz (fun hc => nomatch hc),
                  show 1 + 3 * r1' = 3 * r1' + 1 by omega]]
            have hpowr : 2 ^ (r1' + 1) = 2 * 2 ^ r1' := Nat.pow_succ'
            have hpr1' : 1 ≤ 2 ^ r1' := pow2_pos_le r1'
            exact hN.2.1 (by omega) (Or.inr (Or.inr (Or.inl rfl))) (InPool.zwBase r1')
              (pushZerosL_ne_nil _ (fun hc => nomatch hc)) (odd_sub2 hcn_ge3 hcn_odd) (by omega) (by
                omega)
              (by rw [hpowr] at hbig_n; clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)
    | zzw0Base =>
        have hmz : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
          mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl (mrgL_pushW001 0 mrgL_nil))
        have haz : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
          anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)]) (fun hc =>
            nomatch hc)
            (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc => nomatch hc)
              (ancL_nz (t := TokL.W001) (by decide) 0 trivial))
        cases kf with
        | zero =>
            rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
            rw [ite_eq_right (by simpa only [peelZeroL] using hne_dR)]
            simp only [peelZeroL, bumpZeroL, peelW001]
            rw [hq_0, hb_eq, okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbadE), ite_eq_right (by
              omega)]
            simp only [peelZeroL, bumpZeroL, pushW001, pushRun, ite_true]
            apply okDl_all2Shortcut (k := 0) (by omega) (odd_sub2 hcn_ge3 hcn_odd) (by
              omega) (mod2_2n1 _)
            simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
            have hP32 : 32 ≤ 2 ^ (M + q) := calc 32 = 2 ^ 5 := rfl
              _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
            have hlt_sh : 0 + 4 * 2 ^ 0 < 2 ^ q * c - 1 - 2 := by
              clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega
            simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
              okCoreMod2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, div2_2n1]
            exact ⟨⟨⟨by omega, by omega⟩, by clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega⟩,
              Or.inl (Or.inl (Or.inl (by clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)))⟩
        | succ r1' =>
            have hp1 := peelZeroL_pushZerosL_succ (3 * r1' + 2) hmz haz (fun hc => nomatch hc)
            have hp2 := peelZeroL_pushZerosL_succ (3 * r1' + 1) hmz haz (fun hc => nomatch hc)
            rw [show 3 * (r1' + 1) = (3 * r1' + 2) + 1 by omega, hp1, ite_eq_right (by
              dsimp only; exact hne_dR)]
            dsimp only
            rw [hq_0, hb_eq, okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbadE), ite_eq_right (by
              omega)]
            dsimp only
            rw [hp2, ite_eq_left rfl,
              show pushZerosL (3 * r1' + 1) [(.Z00, 0), (.Z00, 0), (.W001, 0)] =
                bumpZeroL (pushZerosL (3 * r1') [(.Z00, 0), (.Z00, 0), (.W001, 0)]) by
                rw [← pushZerosL_one, ← pushZerosL_add 1 (3 * r1') hmz haz (fun hc => nomatch hc),
                  show 1 + 3 * r1' = 3 * r1' + 1 by omega]]
            have hpowr : 2 ^ (r1' + 1) = 2 * 2 ^ r1' := Nat.pow_succ'
            have hpr1' : 1 ≤ 2 ^ r1' := pow2_pos_le r1'
            exact hN.2.1 (by omega) (Or.inr (Or.inr (Or.inr rfl))) (InPool.zzw0Base r1')
              (pushZerosL_ne_nil _ (fun hc => nomatch hc)) (odd_sub2 hcn_ge3 hcn_odd) (by omega) (by
                omega)
              (by rw [hpowr] at hbig_n; clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)
    | @step _ m1 kf1 dr1 s1 hs1 =>
        rcases inPool_mrg_anc (nonHaltPk_mrgAnc hpk) hs1 with ⟨hm1, ha1⟩
        have hm01 : MergedRunFrames specL ((.W01, 0) :: s1) := mergedRunFrames_cons_fixed rfl hm1
        have ha01 : AnchoredFrames specL ((.W01, 0) :: s1) := ancL_nz (by decide) 0 ha1
        have hp1 := peelZeroL_pushZerosL_succ (3 * m1) hm01 ha01 (fun hc => nomatch hc)
        rw [hp1, ite_eq_right (by dsimp only; exact hne_dR)]
        dsimp only
        rw [hq_0, hb_eq]
        cases m1 with
        | zero =>
            rw [show 3 * 0 = 0 by decide, pushZerosL_zero,
              okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbadE), ite_eq_right (by omega)]
            simp only [peelZeroL, ite_true]
            rw [show 2 * (M + q) + 1 + 2 = 2 * (M + q + 1) + 1 by omega]
            have hpow1 : 2 ^ (M + q + 1) = 2 * 2 ^ (M + q) := Nat.pow_succ'
            have hpowkf1 : 2 ^ (0 + 1 + kf1) = 2 * 2 ^ kf1 := by
              rw [show 0 + 1 + kf1 = kf1 + 1 by omega, Nat.pow_succ']
            have hpkf1 : 1 ≤ 2 ^ kf1 := pow2_pos_le kf1
            cases hs1_eq : s1 with
            | nil =>
                dsimp only
                have hP32 : 32 ≤ 2 ^ (M + q + 1) := calc 32 = 2 ^ 5 := rfl
                  _ ≤ 2 ^ (M + q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                exact okDl_nil_core0 (k := 0) (by clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)
                  (by clear hne_dR hpos_dR hq_0 hq_1; omega) (by omega) (by omega)
                  (by rw [hpow1]; clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)
            | cons u us =>
                dsimp only; rw [← hs1_eq]
                exact hN.1 (by omega) hpk hs1 (by clear hne_dR hpos_dR hq_0 hq_1; omega)
                  (by rw [hpow1]; clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega) (by omega)
                  (by
                    rw [hpow1]; rw [hpowkf1] at hbig_n; clear hcn_odd hne_dR hpos_dR hq_0 hq_1;
                    omega)
        | succ m1' =>
            have hp2 := peelZeroL_pushZerosL_succ (3 * m1' + 2) hm01 ha01 (fun hc => nomatch hc)
            rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbadE), ite_eq_right (by omega)]
            dsimp only
            rw [show 3 * (m1' + 1) = (3 * m1' + 2) + 1 by omega, hp2, ite_eq_left rfl,
              show pushZerosL (3 * m1' + 2) ((.W01, 0) :: s1) =
                bumpZeroL (pushZerosL (3 * m1' + 1) ((.W01, 0) :: s1)) by
                rw [← pushZerosL_one, ← pushZerosL_add 1 (3 * m1' + 1) hm01 ha01 (fun hc =>
                  nomatch hc),
                  show 1 + (3 * m1' + 1) = 3 * m1' + 2 by omega]]
            have hpowm1 : 2 ^ (m1' + 1 + 1 + kf1) = 2 * 2 ^ (m1' + 1 + kf1) := by
              rw [show m1' + 1 + 1 + kf1 = (m1' + 1 + kf1) + 1 by omega, Nat.pow_succ']
            have hpm1 : 1 ≤ 2 ^ (m1' + 1 + kf1) := pow2_pos_le _
            exact hN.2.1 (by omega) hpk (InPool.step m1' kf1 dr1 hs1)
              (pushZerosL_ne_nil _ (fun hc => nomatch hc)) (odd_sub2 hcn_ge3 hcn_odd) (by omega) (by
                omega)
              (by rw [hpowm1] at hbig_n; clear hcn_odd hne_dR hpos_dR hq_0 hq_1; omega)

private theorem inPool_big_F2_step {N : ℕ} (ih : ∀ n < N, InPoolBigN n)
    {pk kf dr c M L} (hkfN : kf ≤ N) (hpk : NonHaltPk pk) (hIn : InPool pk kf dr L) (hne : L ≠ [])
    (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hM5 : kf + 5 ≤ M)
    (hbig : 2 * (2 ^ M) + 12 * (2 ^ kf) < 3 * c) :
    okDl 0 c (2 * M + 1) (bumpZeroL L) 0 = true := by
        have h2M32 : 32 * 2 ^ kf ≤ 2 ^ M := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) hM5
          rw [show kf + 5 = 5 + kf by omega, Nat.pow_add 2 5 kf] at this; exact this
        have hpkf : 1 ≤ 2 ^ kf := pow2_pos_le kf
        have hc_ge : 25 * 2 ^ kf ≤ c := by omega
        cases hIn with
        | nil => exact absurd rfl hne
        | haltBase _ _ => rcases hpk with h | h | h | h <;> nomatch h
        | w01Base =>
            have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
            have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
            rw [← pushZerosL_one, ← pushZerosL_add 1 (3 * kf) hm0 ha0 (fun hc => nomatch hc),
              show 1 + 3 * kf = 3 * kf + 1 by omega, push3m1_w01_rew kf []]
            dsimp only [pushW001, pushRun]
            apply okDl_drain_3k kf 0 c (2 * M + 1) [(.W001, 0)] 0
              (mrgL_pushW001 0 mrgL_nil) (ancL_pushW001 0 (L := []) trivial) (fun hc => nomatch hc)
              (by simp only [Nat.pow_zero, Nat.mul_one]; omega) hcodd (by omega) (by omega) (by
                omega)
            simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
            rw [okDl_w001_step (by omega) (by omega) (by omega) (by omega),
              show 3 * kf + 3 * 0 + 3 = 3 * (kf + 1) by omega]
            have hpow : 2 ^ (kf + 1) = 2 * 2 ^ kf := Nat.pow_succ'
            exact okDl_nil_core0 (by omega) (by omega) (by omega) (by omega) (by rw [hpow]; omega)
        | zwBase =>
            have hm0 : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
              mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)
            have ha0 : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc)
                (ancL_nz (t := TokL.W01) (by decide) 0 trivial)
            have hbm : bumpZeroL (pushZerosL (3 * kf) [(.Z00, 0), (.W01, 0)]) =
                pushZerosL (3 * kf) [(.Z00, 0), (.W001, 0)] := by
              rw [← pushZerosL_one, ← pushZerosL_add 1 (3 * kf) hm0 ha0 (fun hc => nomatch hc),
                show 1 + 3 * kf = 3 * kf + 1 by omega,
                pushZerosL_add (3 * kf) 1 hm0 ha0 (fun hc => nomatch hc)]; rfl
            rw [hbm]
            have hmZ : MergedRunFrames specL [(.Z00, 0), (.W001, 0)] :=
              mergedRunFrames_cons_fixed rfl (mrgL_pushW001 0 mrgL_nil)
            have haZ : AnchoredFrames specL [(.Z00, 0), (.W001, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc =>
                nomatch hc)
                (ancL_nz (t := TokL.W001) (by decide) 0 trivial)
            apply okDl_drain_3k kf 0 c (2 * M + 1) [(.Z00, 0), (.W001, 0)] 0
              hmZ haZ (fun hc => nomatch hc)
              (by simp only [Nat.pow_zero, Nat.mul_one]; omega) hcodd (by omega) (by omega) (by
                omega)
            simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
            apply okDl_all2Shortcut (by omega) (by omega) (by omega) (by omega)
            simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
            have hlt_sh : 4 * 2 ^ kf < c - 4 * (2 ^ kf - 1) := by omega
            simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
              okCoreMod2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
              show (2 * M + 1 - 1) / 2 = M by omega, Nat.zero_add]
            have hpow2 : 2 ^ (kf + 1 + 1) = 4 * 2 ^ kf := by
              rw [show kf + 1 + 1 = 2 + kf by omega, Nat.pow_add 2 2 kf]
            rw [hpow2]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, Or.inl (Or.inl (Or.inl (by omega)))⟩
        | zzw0Base =>
            have hm0 : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
              mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
                (mrgL_pushW001 0 mrgL_nil))
            have ha0 : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W001, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)]) (fun hc =>
                nomatch hc)
                (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)]) (fun hc =>
                  nomatch hc)
                  (ancL_nz (t := TokL.W001) (by decide) 0 trivial))
            have hbm : bumpZeroL (pushZerosL (3 * kf) [(.Z00, 0), (.Z00, 0), (.W001, 0)]) =
                pushZerosL (3 * kf) [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] := by
              rw [← pushZerosL_one, ← pushZerosL_add 1 (3 * kf) hm0 ha0 (fun hc => nomatch hc),
                show 1 + 3 * kf = 3 * kf + 1 by omega,
                pushZerosL_add (3 * kf) 1 hm0 ha0 (fun hc => nomatch hc)]; rfl
            rw [hbm]
            have hmZ : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] :=
              mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
                (mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl mrgL_nil)))
            have haZ : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
                (xs := [(.Z00, 0), (.Z00, 0), (.W01, 0)]) (fun hc => nomatch hc)
                (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
                  (xs := [(.Z00, 0), (.W01, 0)]) (fun hc => nomatch hc)
                  (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
                    (xs := [(.W01, 0)]) (fun hc => nomatch hc)
                    (ancL_nz (t := TokL.W01) (by decide) 0 trivial)))
            apply okDl_drain_3k kf 0 c (2 * M + 1) _ 0 hmZ haZ (fun hc => nomatch hc)
              (by simp only [Nat.pow_zero, Nat.mul_one]; omega) hcodd (by omega) (by omega) (by
                omega)
            simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
            apply okDl_all2Shortcut (by omega) (by omega) (by omega) (by omega)
            simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
            have hlt_sh : 12 * 2 ^ kf < c - 4 * (2 ^ kf - 1) := by omega
            simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
              okCoreMod2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, div2_2n1,
                Nat.zero_add]
            have hpow3 : 2 ^ (kf + 2 + 1) = 8 * 2 ^ kf := by
              rw [show kf + 2 + 1 = 3 + kf by omega, Nat.pow_add 2 3 kf]
            rw [hpow3]
            exact ⟨⟨⟨by omega, by omega⟩, by clear hcodd; omega⟩,
              Or.inl (Or.inl (Or.inl (by clear hcodd; omega)))⟩
        | @step _ m kf' dr' sub hsub =>
            rcases inPool_mrg_anc (nonHaltPk_mrgAnc hpk) hsub with ⟨hm_s, ha_s⟩
            have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) :=
              mergedRunFrames_cons_fixed rfl hm_s
            have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (by decide) 0 ha_s
            have hbm : bumpZeroL (pushZerosL (3 * m + 1) ((.W01, 0) :: sub)) =
                pushZerosL (3 * m) ((.Z00, 0) :: (.W01, 0) :: sub) := by
              rw [← pushZerosL_one, ← pushZerosL_add 1 (3 * m + 1) hm0 ha0 (fun hc => nomatch hc),
                show 1 + (3 * m + 1) = 3 * m + 2 by omega,
                pushZerosL_add (3 * m) 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
            rw [hbm]
            have hmZ : MergedRunFrames specL ((.Z00, 0) :: (.W01, 0) :: sub) :=
              mergedRunFrames_cons_fixed rfl hm0
            have haZ : AnchoredFrames specL ((.Z00, 0) :: (.W01, 0) :: sub) :=
              anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := (.W01, 0) :: sub)
                (fun hc => nomatch hc) ha0
            have hpm : 1 ≤ 2 ^ m := pow2_pos_le m
            have hpkf' : 1 ≤ 2 ^ kf' := pow2_pos_le kf'
            have hpow_kf : 2 ^ (m + 1 + kf') = 2 * 2 ^ m * 2 ^ kf' := by
              rw [show m + 1 + kf' = 1 + m + kf' by omega, Nat.pow_add, Nat.pow_add]
            have hpm_le : 2 * 2 ^ m ≤ 2 ^ (m + 1 + kf') := by
              rw [hpow_kf]; have := Nat.mul_le_mul_left (2 * 2 ^ m) hpkf'; omega
            apply okDl_drain_3k m 0 c (2 * M + 1) _ 0 hmZ haZ (fun hc => nomatch hc)
              (by simp only [Nat.pow_zero, Nat.mul_one]; clear hcodd; omega) hcodd (by omega) (by
                omega) (mod2_2n1 _)
            simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
            apply okDl_z00_drain1 (by clear hcodd; omega) (by omega) (by omega) (mod2_2n1 _) (by
              omega) rfl
            dsimp only [peelZeroL]
            have hmD : MergedRunFrames specL ((.D011, 0) :: sub) :=
              mergedRunFrames_cons_fixed rfl hm_s
            have haD : AnchoredFrames specL ((.D011, 0) :: sub) := ancL_nz (by decide) 0 ha_s
            rw [pushZerosL_succ (3 * m) hmD haD (fun hc => nomatch hc)]
            dsimp only [bumpZeroL]
            have hmD0 : MergedRunFrames specL ((.D0011, 0) :: sub) :=
              mergedRunFrames_cons_fixed rfl hm_s
            have haD0 : AnchoredFrames specL ((.D0011, 0) :: sub) := ancL_nz (by decide) 0 ha_s
            apply okDl_drain_3k m 0 (c - 4 * (2 ^ m - 1) - 4) (2 * M + 1) _ 0
              hmD0 haD0 (fun hc => nomatch hc)
              (by simp only [Nat.pow_zero, Nat.mul_one]; clear hcodd; omega) (by omega) (by
                omega) (by omega) (mod2_2n1 _)
            simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
            set c2 := c - 4 * (2 ^ m - 1) - 4 - 4 * (2 ^ m - 1)
            have hc2_eq : c2 = c - 8 * 2 ^ m + 4 := by clear hcodd; omega
            have hc2_odd : c2 % 2 = 1 := by rw [hc2_eq]; omega
            rw [okDl_d0011_step (by rw [hc2_eq]; clear hcodd hc2_odd; omega) hc2_odd (by
              omega) (mod2_2n1 _)]
            have hdiff : 4 * 2 ^ kf' + 4 ≤ 3 * c2 - 2 * 2 ^ M := by
              rw [hc2_eq]
              clear hcodd hc2_odd hc2_eq
              rw [hpow_kf] at hbig
              by_cases hkf0 : kf' = 0
              · subst hkf0; simp only [Nat.pow_zero, Nat.mul_one] at hbig ⊢; omega
              · have h2kf : 2 ≤ 2 ^ kf' := calc 2 = 2 ^ 1 := rfl
                  _ ≤ 2 ^ kf' := Nat.pow_le_pow_right (by decide) (by omega)
                have h1 : 2 ^ kf' ≤ 2 * 2 ^ kf' - 2 := by omega
                have h2 := Nat.mul_le_mul_left (12 * 2 ^ m) h1
                rw [Nat.mul_sub_left_distrib] at h2
                have h3a : 12 * 2 ^ m * (2 * 2 ^ kf') = 24 * 2 ^ m * 2 ^ kf' := by ring
                have h3b : 12 * 2 ^ m * 2 = 24 * 2 ^ m := by ring
                have h122 : 12 * (2 * 2 ^ m * 2 ^ kf') = 24 * 2 ^ m * 2 ^ kf' := by ring
                rw [h3a, h3b] at h2
                rw [h122] at hbig
                have h4 : 12 * 2 ^ kf' ≤ 12 * 2 ^ m * 2 ^ kf' :=
                  Nat.mul_le_mul_right (2 ^ kf') (by omega)
                clear h2kf h1 h3a h3b h122 hpow_kf
                omega
            have h2q8 : 8 ≤ 2 ^ ((3 * m + 3 + 3) / 2) := calc 8 = 2 ^ 3 := rfl
              _ ≤ 2 ^ ((3 * m + 3 + 3) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
            have hmul := Nat.mul_le_mul h2q8 hdiff
            exact okAl0_inPool_big_of_ih (ih kf' (by omega)) le_rfl hpk hsub
              (by omega) (by rw [hc2_eq]; clear hcodd hc2_odd hmul h2q8; omega) hc2_odd
              (by rw [hc2_eq]; clear hcodd hc2_odd hmul h2q8; omega) (by omega) (by omega)
              ⟨by clear hcodd hc2_odd hc2_eq hbig hclt; omega,
               by clear hcodd hc2_odd hc2_eq hmul h2q8 hbig hclt; omega⟩

private theorem inPool_big_ind : ∀ (N : ℕ), InPoolBigN N
  | N =>
      have ih : ∀ n < N, InPoolBigN n := fun n _ => inPool_big_ind n
      ⟨inPool_big_F1_step ih, inPool_big_F2_step ih, inPool_big_F3_step ih, inPool_big_F4_step ih⟩


private theorem okDl_bump_inPool_big {pk : PoolKind} {kf dr c M : ℕ} {L : List (TokL × ℕ)}
    (hpk : NonHaltPk pk) (h : InPool pk kf dr L) (hne : L ≠ [])
    (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hM5 : kf + 5 ≤ M)
    (hbig : 2 * (2 ^ M) + 12 * (2 ^ kf) < 3 * c) :
    okDl 0 c (2 * M + 1) (bumpZeroL L) 0 = true :=
  (inPool_big_ind kf).2.1 le_rfl hpk h hne hcodd hclt hM5 hbig

private theorem okDl_walk_w01_big {pk : PoolKind} {kf dr k c M : ℕ} {L : List (TokL × ℕ)}
    (hpk : NonHaltPk pk) (h : InPool pk kf dr L)
    (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hMOk : WalkMOk pk k kf c M)
    (hbig : 2 * (2 ^ M) + 8 * (2 ^ (k + kf)) < 3 * c + 16 * (2 ^ k))
    (hcm : c % 4 = 1 ∨ 2 * (2 ^ M) + 12 * (2 ^ (k + kf)) < 3 * c + 16 * (2 ^ k))
    (hnil16 : pk = .nil → kf = 0 → M = k + 3 → 3 * c + 16 * (2 ^ k) < 4 * (2 ^ M)) :
    okDl (3 * k) c (2 * M + 1) ((.W01, 0) :: L) 0 = true :=
  (inPool_big_ind kf).2.2.1 le_rfl hpk h hcodd hclt hMOk hbig hcm hnil16

private theorem okAl0_inPool_big {pk : PoolKind} {kf dr dR c M : ℕ} {L : List (TokL × ℕ)}
    (hpk : NonHaltPk pk) (h : InPool pk kf dr L) (hdR3 : 3 ≤ dR)
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hM2 : 2 ≤ M)
    (hMq : kf + 5 ≤ M + (dR + 3) / 2)
    (hbig : 12 * (2 ^ kf) + 3 < (2 ^ ((dR + 3) / 2)) * (3 * c - 2 * (2 ^ M)) ∧ 2 * (2 ^ M)
      < 3 * c) :
    okAl0 dR false c (2 * M + 1) L 0 = true :=
  okAl0_inPool_big_of_ih (inPool_big_ind kf) le_rfl hpk h hdR3 hc1 hcodd hclt hM2 hMq hbig

private theorem grow_al0_of_br1 {pk : PoolKind} {kf dr k M : ℕ} {sub : List (TokL × ℕ)}
    (hpk : NonHaltPk pk) (h : InPool pk kf dr sub)
    (hMk5 : k + 5 ≤ M) (hMkkf : k + kf + 2 ≤ M) :
    okAl0 (3 * k + 3) false (2 ^ M - 8 * (2 ^ k) + 3) (2 * M + 1) sub 0 = true := by
  have hpk_pos : 1 ≤ 2 ^ k := pow2_pos_le k
  have hpkf_pos : 1 ≤ 2 ^ kf := pow2_pos_le kf
  have h2M32 : 32 * 2 ^ k ≤ 2 ^ M := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hMk5
    rw [show k + 5 = 5 + k by omega, Nat.pow_add 2 5 k] at this; exact this
  have h2Mkkf : 4 * (2 ^ k * 2 ^ kf) ≤ 2 ^ M := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hMkkf
    rw [show k + kf + 2 = 2 + (k + kf) by omega, Nat.pow_add 2 2 (k + kf),
      Nat.pow_add 2 k kf] at this
    exact this
  have h2M_ev : 2 ∣ 2 ^ M := by
    rw [show M = (M - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (M - 1), rfl⟩
  have hcodd : (2 ^ M - 8 * 2 ^ k + 3) % 2 = 1 := by
    rcases h2M_ev with ⟨tM, htM⟩; rw [htM]; omega
  apply okAl0_inPool_big hpk h (by omega) (by omega) hcodd (by omega) (by omega) (by omega)
  refine ⟨?_, by omega⟩
  have hdiff : 3 * (2 ^ M - 8 * 2 ^ k + 3) - 2 * 2 ^ M = 2 ^ M - 24 * 2 ^ k + 9 := by omega
  rw [hdiff]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] at h2M32 h2Mkkf ⊢
    have h8 : 8 ≤ 2 ^ ((3 * 0 + 3 + 3) / 2) := by decide
    by_cases hkf2 : kf ≤ 2
    · have h2kf4 : 2 ^ kf ≤ 4 := calc 2 ^ kf ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hkf2
        _ = 4 := rfl
      have := Nat.mul_le_mul h8 (show 17 ≤ 2 ^ M - 24 + 9 by omega)
      omega
    · have h2kf8 : 8 ≤ 2 ^ kf := calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ kf := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul h8 (show 4 * 2 ^ kf - 15 ≤ 2 ^ M - 24 + 9 by omega)
      omega
  · have h2k2 : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hq_ge3 : k + 3 ≤ (3 * k + 3 + 3) / 2 := by omega
    have h2q8 : 8 * 2 ^ k ≤ 2 ^ ((3 * k + 3 + 3) / 2) := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hq_ge3
      rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k] at this; exact this
    have hlo : 2 ^ kf + 9 ≤ 2 ^ M - 24 * 2 ^ k + 9 := by
      have hpkf_le : 2 ^ kf ≤ 2 ^ k * 2 ^ kf := by
        have := Nat.mul_le_mul_right (2 ^ kf) hpk_pos; simpa using this
      set P := 2 ^ M
      have : 4 * P ≥ 3 * (32 * 2 ^ k) + 4 * (2 ^ k * 2 ^ kf) := by omega
      omega
    have hmul := Nat.mul_le_mul (show 16 ≤ 2 ^ ((3 * k + 3 + 3) / 2) by omega) hlo
    omega


private theorem inPool_w01_ne_nil {kf dr : ℕ} {L : List (TokL × ℕ)} (h : InPool .w01 kf dr L) :
    L ≠ [] := by
  cases h with
  | w01Base r => exact pushZerosL_ne_nil _ (fun hc => nomatch hc)
  | step m _ _ _ => exact pushZerosL_ne_nil _ (fun hc => nomatch hc)

private theorem inPool_w01_dr_mod8 {kf dr : ℕ} {L : List (TokL × ℕ)}
    (h : InPool .w01 kf dr L) (h8 : dr % 8 = 0) :
    (kf = 0 ∧ dr = 0 ∧ L = [(.W01, 0)]) ∨
    (∃ kf' dr' sub, InPool .w01 kf' dr' sub ∧ kf = kf' + 1 ∧ dr = 2 * dr' ∧ L
      = pushW001 0 sub) := by
  cases h with
  | w01Base =>
      cases kf with
      | zero => exact Or.inl ⟨rfl, rfl, rfl⟩
      | succ r' =>
          have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := Nat.pow_succ'
          have hp := pow2_pos_le r'
          rw [hpow] at h8
          omega
  | @step _ m kf' dr' sub hsub =>
      have hdr4 := inPool_dr_mod4 hsub
      have hdiv8 : 8 ∣ 2 ^ (m + 1) * dr' := by
        obtain ⟨q, hq⟩ : ∃ q, dr' = 4 * q := ⟨dr' / 4, by omega⟩
        rw [hq, Nat.pow_succ']
        exact ⟨2 ^ m * q, by ring⟩
      cases m with
      | zero =>
          right
          refine ⟨kf', dr', sub, hsub, by omega, by simp, ?_⟩
          rw [show 3 * 0 + 1 = 1 by decide, push3m1_w01_rew 0 sub, pushZerosL_zero]
      | succ m' =>
          have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := Nat.pow_succ'
          have hp := pow2_pos_le m'
          rcases hdiv8 with ⟨t, ht⟩
          rw [ht, hpow] at h8
          omega

private theorem okBr_three_inPool_nil {kf dr k M : ℕ} {sub : List (TokL × ℕ)}
    (h : InPool .nil kf dr sub) (hMge : k + kf + 2 ≤ M) :
    okBr 3 (2 * M + 1) (pushZerosL (3 * k + 2) ((.W01, 0) :: sub)) 0 = true := by
  rcases inPool_mrg_anc (pk := .nil) trivial h with ⟨hm_s, ha_s⟩
  have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_s
  have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (by decide) 0 ha_s
  have hpk := pow2_pos_le k
  have hpkf := pow2_pos_le (k + kf)
  have hpk_le : 2 ^ k ≤ 2 ^ (k + kf) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2M1_lo : 8 * 2 ^ (k + kf) ≤ 2 ^ (M + 1) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + kf + 3 ≤ M + 1 by omega)
    rw [show k + kf + 3 = 3 + (k + kf) by omega, Nat.pow_add 2 3 _] at this; exact this
  rw [okBr_three_to_okDl k M 0 hm0 ha0 (fun hc => nomatch hc) (by omega)]
  have h2M1_ev : 4 ∣ 2 ^ (M + 1) := by
    rw [show M + 1 = 2 + (M - 1) by omega, Nat.pow_add 2 2 _]; exact ⟨2 ^ (M - 1), rfl⟩
  have hc0_odd : (2 ^ (M + 1) - 3) % 2 = 1 := by rcases h2M1_ev with ⟨t, ht⟩; rw [ht]; omega
  apply okDl_drain_3k k 0 (2 ^ (M + 1) - 3) (2 * (M + 1) + 1) ((.W01, 0) :: sub) 0
    hm0 ha0 (fun hc => nomatch hc)
    (by simp only [Nat.pow_zero, Nat.mul_one]; omega) hc0_odd (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
  set c_new := 2 ^ (M + 1) - 3 - 4 * (2 ^ k - 1)
  have hcn_eq : c_new = 2 ^ (M + 1) - 4 * 2 ^ k + 1 := by omega
  have hcn_m4 : c_new % 4 = 1 := by
    rcases h2M1_ev with ⟨t, ht⟩; rw [hcn_eq, ht]; omega
  have hWalk : WalkMOk .nil k kf c_new (M + 1) := by
    by_cases hM3 : M = k + kf + 2
    · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨by omega, hcn_m4⟩⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩)
  exact okDl_walk_w01_big (Or.inl rfl) h (by omega) (by omega) hWalk
    (by omega) (Or.inl hcn_m4) (fun _ hkf0 hMeq => by
      subst hkf0
      have h2M8 : 2 ^ (M + 1) = 8 * 2 ^ k := by
        rw [hMeq, show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k]
      omega)

private theorem okBr_three_inPool_w01 {kf dr k M : ℕ} {sub : List (TokL × ℕ)}
    (h : InPool .w01 kf dr sub) (hMge : k + kf + 2 ≤ M)
    (hmod8 : M = k + kf + 4 → dr % 8 = 0) :
    okBr 3 (2 * M + 1) (pushZerosL (3 * k + 2) ((.W01, 0) :: sub)) 0 = true := by
  rcases inPool_mrg_anc (pk := .w01) trivial h with ⟨hm_s, ha_s⟩
  have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_s
  have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (by decide) 0 ha_s
  have hpk := pow2_pos_le k
  have hpkf := pow2_pos_le (k + kf)
  have hpk_le : 2 ^ k ≤ 2 ^ (k + kf) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2M1_lo : 8 * 2 ^ (k + kf) ≤ 2 ^ (M + 1) := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + kf + 3 ≤ M + 1 by omega)
    rw [show k + kf + 3 = 3 + (k + kf) by omega, Nat.pow_add 2 3 _] at this; exact this
  rw [okBr_three_to_okDl k M 0 hm0 ha0 (fun hc => nomatch hc) (by omega)]
  have h2M1_ev : 4 ∣ 2 ^ (M + 1) := by
    rw [show M + 1 = 2 + (M - 1) by omega, Nat.pow_add 2 2 _]; exact ⟨2 ^ (M - 1), rfl⟩
  have hc0_odd : (2 ^ (M + 1) - 3) % 2 = 1 := by rcases h2M1_ev with ⟨t, ht⟩; rw [ht]; omega
  apply okDl_drain_3k k 0 (2 ^ (M + 1) - 3) (2 * (M + 1) + 1) ((.W01, 0) :: sub) 0
    hm0 ha0 (fun hc => nomatch hc)
    (by simp only [Nat.pow_zero, Nat.mul_one]; omega) hc0_odd (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
  set c_new := 2 ^ (M + 1) - 3 - 4 * (2 ^ k - 1)
  have hcn_eq : c_new = 2 ^ (M + 1) - 4 * 2 ^ k + 1 := by omega
  have hcn_m4 : c_new % 4 = 1 := by
    rcases h2M1_ev with ⟨t, ht⟩; rw [hcn_eq, ht]; omega
  by_cases hM4 : M = k + kf + 4
  · rcases inPool_w01_dr_mod8 h (hmod8 hM4) with ⟨_, _, rfl⟩ | ⟨kf', dr', sub', hsub', hkf_eq, _,
      rfl⟩
    · exact okDl_w01_halt (by omega) (by omega) (by omega) (by omega) (by decide)
    · have hbad := guard_dl_false (c := c_new) (b := 2 * (M + 1) + 1)
        (by omega) (by omega) (by omega) (by omega)
      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
      dsimp only
      rw [peelZeroL_pushW001_zero, ite_eq_right (fun h => h rfl)]
      have hp2_1 : (peelZeroL (0, (.W01, 0) :: sub').2).1 = 1 := rfl
      have hp2_2 : (peelZeroL (0, (.W01, 0) :: sub').2).2 = sub' := rfl
      rw [hp2_1, hp2_2, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left rfl]
      set q := (3 * k + 5) / 2
      have hq2 : 2 ≤ q := by omega
      have h2q4 : 4 ≤ 2 ^ q := calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq2
      have h2q_ev : 2 ∣ 2 ^ q := by
        rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
      have hpowMq : 2 ^ (M + 1 + q) = 2 ^ q * 2 ^ (M + 1) := by rw [Nat.add_comm, Nat.pow_add]
      have hcn2_odd : (2 ^ q * c_new - 1) % 2 = 1 := by
        rcases h2q_ev with ⟨t, ht⟩
        have : 1 ≤ t * c_new := by nlinarith
        rw [ht, Nat.mul_assoc]; omega
      have hcn2_lt : 2 ^ q * c_new - 1 < 2 ^ (M + 1 + q) := by
        have := Nat.mul_lt_mul_of_pos_left (show c_new < 2 ^ (M + 1) by omega) (by
          omega : 0 < 2 ^ q)
        rw [← hpowMq] at this; omega
      have h2M64 : 2 ^ (M + 1) = 64 * 2 ^ k * 2 ^ kf' := by
        rw [show M + 1 = 6 + k + kf' by omega, Nat.pow_add, Nat.pow_add]
      have hpkf' := pow2_pos_le kf'
      have hdiff : 52 * 2 ^ kf' + 3 ≤ 3 * c_new - 2 * 2 ^ (M + 1) := by
        clear hc0_odd hcn_m4 h2M1_ev h2q_ev hcn2_odd hcn2_lt hbad hpowMq h2q4 hq2
        have h1 : 12 * 2 ^ k ≤ 12 * 2 ^ k * 2 ^ kf' := by
          have := Nat.mul_le_mul_left (12 * 2 ^ k) hpkf'; simpa using this
        have h2 : 52 * 2 ^ kf' ≤ 52 * 2 ^ k * 2 ^ kf' := by
          have := Nat.mul_le_mul_right (2 ^ kf') (show 52 ≤ 52 * 2 ^ k by
            omega); simpa [Nat.mul_assoc] using this
        have h64 : 64 * 2 ^ k * 2 ^ kf' = 12 * 2 ^ k * 2 ^ kf' + 52 * 2 ^ k * 2 ^ kf' := by ring
        rw [hcn_eq, h2M64]
        clear hcn_eq h2M64
        omega
      have hbig_n : 2 * 2 ^ (M + 1 + q) + 12 * 2 ^ kf' < 3 * (2 ^ q * c_new - 1) := by
        have hmul := Nat.mul_le_mul h2q4 hdiff
        rw [hpowMq]
        have h1 : 2 ^ q * (3 * c_new - 2 * 2 ^ (M + 1)) =
            2 ^ q * (3 * c_new) - 2 ^ q * (2 * 2 ^ (M + 1)) := Nat.mul_sub_left_distrib _ _ _
        have h2 : 2 * 2 ^ (M + 1) ≤ 3 * c_new := by
          clear hc0_odd hcn_m4 h2M1_ev h2q_ev hcn2_odd hcn2_lt hbad hpowMq hmul h1; omega
        have h5 : 2 ^ q * (3 * c_new) = 3 * (2 ^ q * c_new) := by ring
        have h6 : 2 ^ q * (2 * 2 ^ (M + 1)) = 2 * (2 ^ q * 2 ^ (M + 1)) := by ring
        clear hc0_odd hcn_m4 h2M1_ev h2q_ev hcn2_odd hcn2_lt hbad hpowMq hdiff h2M64 hcn_eq
        omega
      rw [show 2 * (M + 1) + 1 + 2 * q = 2 * (M + 1 + q) + 1 by omega]
      clear hc0_odd hcn_m4 h2M1_ev h2q_ev hbad hpowMq hdiff
      by_cases hodd : (3 * k + 5) % 2 = 1
      · rw [ite_eq_left hodd]; clear hodd
        exact okDl_bump_inPool_big (Or.inr (Or.inl rfl)) hsub' (inPool_w01_ne_nil hsub')
          hcn2_odd hcn2_lt (by omega) hbig_n
      · rw [ite_eq_right hodd]; clear hodd
        exact okAl0E_bump_inPool_big (Or.inr (Or.inl rfl)) hsub' (inPool_w01_ne_nil hsub')
          hcn2_odd hcn2_lt (by omega) (by clear hcn2_odd; omega)
  · have hWalk : WalkMOk .w01 k kf c_new (M + 1) := by
      by_cases hM5 : k + kf + 5 ≤ M
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr ⟨rfl, hcn_m4, by omega⟩)
    exact okDl_walk_w01_big (Or.inr (Or.inl rfl)) h (by omega) (by omega) hWalk
      (by omega) (Or.inl hcn_m4) (fun hEq => nomatch hEq)

private theorem okBr_one_push3k2_w01_of_al0 {k M ar : ℕ} {sub : List (TokL × ℕ)}
    (hm_s : MergedRunFrames specL sub) (ha_s : AnchoredFrames specL sub)
    (hMk3 : k + 3 ≤ M)
    (hal0 : okAl0 (3 * k + 3) false (2 ^ M - 8 * (2 ^ k) + 3) (2 * M + 1) sub ar = true) :
    okBr 1 (2 * M + 1) (pushZerosL (3 * k + 2) ((.W01, 0) :: sub)) ar = true := by
  have hm0 : MergedRunFrames specL ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_s
  have ha0 : AnchoredFrames specL ((.W01, 0) :: sub) := ancL_nz (by decide) 0 ha_s
  have hpk := pow2_pos_le k
  have h2M8 : 8 * 2 ^ k ≤ 2 ^ M := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hMk3
    rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k] at this; exact this
  have h2M_ev : 2 ∣ 2 ^ M := by
    rw [show M = (M - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (M - 1), rfl⟩
  have hodd0 : (2 ^ M - 1) % 2 = 1 := by rcases h2M_ev with ⟨t, ht⟩; rw [ht]; omega
  rw [okBr_one_eq_okDl M _ ar (by omega)]
  have hrew : pushZerosL (3 * k + 2) ((.W01, 0) :: sub) =
      pushZerosL (3 * k) ((.Z00, 0) :: (.W01, 0) :: sub) := by
    rw [pushZerosL_add (3 * k) 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
  rw [hrew]
  have hmZ : MergedRunFrames specL ((.Z00, 0) :: (.W01, 0) :: sub) :=
    mergedRunFrames_cons_fixed rfl hm0
  have haZ : AnchoredFrames specL ((.Z00, 0) :: (.W01, 0) :: sub) :=
    anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := (.W01, 0) :: sub) (fun hc => nomatch hc) ha0
  apply okDl_drain_3k k 0 (2 ^ M - 1) (2 * M + 1) _ ar hmZ haZ (fun hc => nomatch hc)
    (by simp only [Nat.pow_zero, Nat.mul_one]; omega) hodd0 (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
  apply okDl_z00_drain1 (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  dsimp only [peelZeroL]
  have hmD : MergedRunFrames specL ((.D011, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_s
  have haD : AnchoredFrames specL ((.D011, 0) :: sub) := ancL_nz (by decide) 0 ha_s
  rw [pushZerosL_succ (3 * k) hmD haD (fun hc => nomatch hc)]
  dsimp only [bumpZeroL]
  have hmD0 : MergedRunFrames specL ((.D0011, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_s
  have haD0 : AnchoredFrames specL ((.D0011, 0) :: sub) := ancL_nz (by decide) 0 ha_s
  apply okDl_drain_3k k 0 (2 ^ M - 1 - 4 * (2 ^ k - 1) - 4) (2 * M + 1) _ ar hmD0 haD0
    (fun hc => nomatch hc) (by simp only [Nat.pow_zero, Nat.mul_one]; omega)
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one,
    show 2 ^ M - 1 - 4 * (2 ^ k - 1) - 4 - 4 * (2 ^ k - 1) = 2 ^ M - 8 * 2 ^ k + 3 by omega]
  rw [okDl_d0011_step (by omega) (by omega) (by omega) (by omega)]
  exact hal0

private theorem okAl0E_step0 {c b ar : ℕ} {L : List (TokL × ℕ)}
    (hc3 : 3 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hp0 : (peelZeroL L).1 = 0) :
    okAl0E c b L ar = okDl 0 (c - 2) b (peelZeroL L).2 ar := by
  have hbad := guard_dl_false (by omega : 1 ≤ c) hcodd hb5 hbodd
  rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
  dsimp only; rw [ite_eq_left hp0]

private theorem okAl0E_step1_nil {c b ar : ℕ}
    (hc3 : 3 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    okAl0E c b [(.W01, 0)] ar = okDl 0 (2 * c - 5) (b + 2) [] ar := by
  have hbad := guard_dl_false (by omega : 1 ≤ c) hcodd hb5 hbodd
  rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
  simp only [peelZeroL, one_ne_zero, ite_false, ite_true, show 2 * c - 3 - 2 = 2 * c - 5 by omega]

private theorem okAl0E_step1_cons {c b ar : ℕ} {g : TokL × ℕ} {gs : List (TokL × ℕ)}
    (hc3 : 3 ≤ c) (hcodd : c % 2 = 1) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1) :
    okAl0E c b ((.W01, 0) :: g :: gs) ar = okAl0E (2 * c - 3) (b + 2) (g :: gs) ar := by
  have hbad := guard_dl_false (by omega : 1 ≤ c) hcodd hb5 hbodd
  rw [okAl0E_eq, ite_eq_right (Bool.eq_false_iff.mp hbad), ite_eq_right (by omega)]
  simp only [peelZeroL, one_ne_zero, ite_false, ite_true]

private theorem okAl0_br1_step {k M c0 : ℕ} {L : List (TokL × ℕ)}
    (hc1 : 1 ≤ c0) (hcodd : c0 % 2 = 1) (hclt : c0 < 2 ^ M) (hM3 : 3 ≤ M)
    (hp0 : (peelZeroL L).1 = 0)
    (heven : ∀ q, k % 2 = 0 → q = (3 * k + 6) / 2 → 3 ≤ q → 8 ≤ 2 ^ q → 8 ∣ 2 ^ q →
      (2 ^ q * c0 - 1) % 2 = 1 → 2 ^ q * c0 - 1 < 2 ^ (M + q) →
      okAl0E (2 ^ q * c0 - 1) (2 * (M + q) + 1) (peelZeroL L).2 0 = true)
    (hodd : ∀ q, k % 2 = 1 → q = (3 * k + 3) / 2 + 1 → 4 ≤ q → 16 ≤ 2 ^ q → 16 ∣ 2 ^ q →
      (2 ^ q * c0 + 1) % 2 = 1 → 2 ^ q * c0 + 1 < 2 ^ (M + q) →
      okAl0E (2 ^ q * c0 + 1) (2 * (M + q) + 1) L 0 = true) :
    okAl0 (3 * k + 3) false c0 (2 * M + 1) L 0 = true := by
  have hbad := guard_al0_false hc1 hcodd (by omega : 3 ≤ 2 * M + 1) (by omega)
  rw [okAl0_eq]; simp only [Bool.false_eq_true, ite_false]
  by_cases hev : (3 * k + 3) % 2 = 0
  · rw [ite_eq_left hev, ite_eq_right (Bool.eq_false_iff.mp hbad)]
    set q := (3 * k + 3) / 2 + 1
    have hq4 : 4 ≤ q := by omega
    have h2q16 : 16 ≤ 2 ^ q := calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq4
    have h16div : 16 ∣ 2 ^ q := by
      rw [show q = 4 + (q - 4) by omega, Nat.pow_add 2 4 _]; exact ⟨2 ^ (q - 4), rfl⟩
    have hpowMq : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
    have hcn_odd : (2 ^ q * c0 + 1) % 2 = 1 := by
      rcases h16div with ⟨t, ht⟩; rw [ht, Nat.mul_assoc]; omega
    have hcn_lt : 2 ^ q * c0 + 1 < 2 ^ (M + q) := by
      have hle : 2 ^ q * (c0 + 1) ≤ 2 ^ (M + q) := by
        rw [hpowMq]; exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    rw [show 2 * M + 1 + (3 * k + 3) + 2 = 2 * (M + q) + 1 by omega]
    exact hodd q (by omega) rfl hq4 h2q16 h16div hcn_odd hcn_lt
  · rw [ite_eq_right hev, ite_eq_right (Bool.eq_false_iff.mp hbad)]
    rw [hp0, ite_eq_right (by omega)]
    set q := (3 * k + 3 + 0 + 3) / 2
    have hq3 : 3 ≤ q := by omega
    have h2q8 : 8 ≤ 2 ^ q := calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq3
    have h8div : 8 ∣ 2 ^ q := by
      rw [show q = 3 + (q - 3) by omega, Nat.pow_add 2 3 _]; exact ⟨2 ^ (q - 3), rfl⟩
    have hpowMq : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
    have hcn_odd : (2 ^ q * c0 - 1) % 2 = 1 := by
      rcases h8div with ⟨t, ht⟩
      have : 1 ≤ t * c0 := by nlinarith
      rw [ht, Nat.mul_assoc]; omega
    have hcn_lt : 2 ^ q * c0 - 1 < 2 ^ (M + q) := by
      have := Nat.mul_lt_mul_of_pos_left hclt (by omega : 0 < 2 ^ q)
      rw [← hpowMq] at this; omega
    rw [show 2 * M + 1 + 2 * q = 2 * (M + q) + 1 by omega]
    exact heven q (by omega) rfl hq3 h2q8 h8div hcn_odd hcn_lt

private theorem okBr_one_inPool_nil {kf dr k M : ℕ} {sub : List (TokL × ℕ)}
    (h : InPool .nil kf dr sub) (hMge : k + kf + 2 ≤ M) :
    okBr 1 (2 * M + 1) (pushZerosL (3 * k + 2) ((.W01, 0) :: sub)) 1 = true := by
  by_cases hMk5 : k + 5 ≤ M
  · rcases inPool_mrg_anc (pk := .nil) trivial h with ⟨hm_s, ha_s⟩
    exact okBr_mono (by decide : 0 ≤ 1)
      (okBr_one_push3k2_w01_of_al0 hm_s ha_s (by omega)
        (grow_al0_of_br1 (Or.inl rfl) h hMk5 hMge))
  · by_cases hM2 : M = k + 2
    · have hkf0 : kf = 0 := by omega
      subst hM2
      cases h with
      | step _ _ _ _ => omega
      | nil =>
          have hpk := pow2_pos_le k
          have h2M4 : 2 ^ (k + 2) = 4 * 2 ^ k := by
            rw [show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
          have hodd0 : (2 ^ (k + 2) - 1) % 2 = 1 := by rw [h2M4]; omega
          rw [okBr_one_eq_okDl (k + 2) _ 1 (by omega)]
          have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
          have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
          have hrew : pushZerosL (3 * k + 2) [(.W01, 0)] =
              pushZerosL (3 * k) [(.Z00, 0), (.W01, 0)] := by
            rw [pushZerosL_add (3 * k) 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
          rw [hrew]
          have hmZ : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
            mergedRunFrames_cons_fixed rfl hm0
          have haZ : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
            anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc =>
              nomatch hc) ha0
          apply okDl_drain_3k k 0 (2 ^ (k + 2) - 1) (2 * (k + 2) + 1) _ 1 hmZ haZ
            (fun hc => nomatch hc) (by simp only [Nat.pow_zero, Nat.mul_one]; rw [h2M4]; omega)
            hodd0 (by omega) (by omega) (by omega)
          simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one,
            show 2 ^ (k + 2) - 1 - 4 * (2 ^ k - 1) = 3 by rw [h2M4]; omega]
          have hbad := guard_dl_false (c := 3) (b := 2 * (k + 2) + 1)
            (by decide) (by decide) (by omega) (by omega)
          rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
          dsimp only
          have hsh_f : okAll2Shortcut (3 * k / 3) 3 (2 * (k + 2) + 1) [(.Z00, 0), (.W01, 0)]
            = false := by
            simp [okAll2Shortcut, splitAll2, splitAll2Aux]
          rw [hsh_f, Bool.and_false, ite_eq_right Bool.false_ne_true, ite_eq_left (by decide),
            ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
          simp only [peelZeroL, one_ne_zero, ite_false, ite_true]
          have hmD : MergedRunFrames specL [(.D011, 0)] := fun _ => rfl
          have haD : AnchoredFrames specL [(.D011, 0)] := ancL_nz (by decide) 0 trivial
          rw [okBr_three_to_okDl k (k + 2) 0 hmD haD (fun hc => nomatch hc) (by omega)]
          have h2M8 : 2 ^ (k + 2 + 1) = 8 * 2 ^ k := by
            rw [show k + 2 + 1 = 3 + k by omega, Nat.pow_add 2 3 k]
          apply okDl_drain_3k k 0 (2 ^ (k + 2 + 1) - 3) (2 * (k + 2 + 1) + 1) [(.D011, 0)] 0
            hmD haD (fun hc => nomatch hc)
            (by simp only [Nat.pow_zero, Nat.mul_one]; rw [h2M8]; omega)
            (by rw [h2M8]; omega) (by omega) (by omega) (by omega)
          simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
          exact okDl_d011_nil_core (by rw [h2M8]; omega) (by rw [h2M8]; omega)
            (by omega) (by rw [h2M8]; omega)
    · -- M ∈ {k + 3, k + 4}, kf ≤ 2
      rcases inPool_mrg_anc (pk := .nil) trivial h with ⟨hm_s, ha_s⟩
      apply okBr_mono (by decide : 0 ≤ 1)
      apply okBr_one_push3k2_w01_of_al0 hm_s ha_s (by omega)
      have hpk := pow2_pos_le k
      have h2M8 : 8 * 2 ^ k ≤ 2 ^ M := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 3 ≤ M by omega)
        rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k] at this; exact this
      have h2M_ev : 2 ∣ 2 ^ M := by
        rw [show M = (M - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (M - 1), rfl⟩
      set c0 := 2 ^ M - 8 * 2 ^ k + 3
      have hc0_ge3 : 3 ≤ c0 := by omega
      have hc0_odd : c0 % 2 = 1 := by rcases h2M_ev with ⟨t, ht⟩; omega
      have hc0_lt : c0 < 2 ^ M := by omega
      cases h with
      | nil => exact okAl0_nil_core (by omega) hc0_odd (by omega) hc0_lt
      | @step _ m kf1 dr1 s1 hs1 =>
          have hkf1_le : m + 1 + kf1 ≤ 2 := by omega
          cases m with
          | zero =>
              cases hs1 with
              | nil =>
                  -- nil_1: sub = [(.W001, 0)]
                  rw [show 3 * 0 + 1 = 1 by decide, push3m1_w01_rew 0 [], pushZerosL_zero]
                  dsimp only [pushW001, pushRun]
                  apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                  · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
                    clear hkp hqe h8d h2M_ev hc0_odd h2M8 hpk hc0_lt
                    dsimp only [peelZeroL, peelW001]
                    have hc1_ge3 : 3 ≤ 2 ^ q * c0 - 1 := by
                      have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                    rw [okAl0E_step1_nil hc1_ge3 hc1_odd (by omega) (mod2_2n1 _),
                      show 2 * (M + q) + 1 + 2 = 2 * (M + q + 1) + 1 by omega]
                    have hpow1 : 2 ^ (M + q + 1) = 2 * 2 ^ (M + q) := Nat.pow_succ'
                    have hP16 : 16 ≤ 2 ^ (M + q + 1) := calc 16 = 2 ^ 4 := rfl
                      _ ≤ 2 ^ (M + q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega)
                      (by rw [hpow1]; clear hc1_odd; omega)
                  · intro q hkp hqe hq4 h2q16 h16div hc1_odd hc1_lt
                    clear hkp hqe h2M_ev hc0_odd h2M8 hpk hc0_lt
                    have hc1_ge5 : 5 ≤ 2 ^ q * c0 + 1 := by
                      have := Nat.mul_le_mul h2q16 hc0_ge3; omega
                    rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                    dsimp only [peelZeroL, peelW001]
                    rw [okDl_w01_nil_eq (by omega) (odd_sub2 (by omega) hc1_odd) (by
                      omega) (mod2_2n1 _)]
                    apply okDl_empty_core (by omega) (odd_sub2 (by omega) hc1_odd) (by
                      omega) (mod2_2n1 _)
                    dsimp only [okEmptyCore]
                    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
                    simp only [okCoreMod2, Bool.and_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq, div2_2n1]
                    have hP64 : 64 ≤ 2 ^ (M + q) := calc 64 = 2 ^ 6 := rfl
                      _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
                    have hm16 : (2 ^ q * c0 + 1 - 2) % 16 = 15 := by
                      rcases h16div with ⟨t, ht⟩
                      have : 1 ≤ t * c0 := by nlinarith
                      rw [ht, Nat.mul_assoc]; clear hc1_odd hc1_lt hP64; omega
                    exact ⟨⟨⟨by omega, by omega⟩, by clear hc1_odd hm16; omega⟩,
                      Or.inl (Or.inr ⟨by decide, Or.inr hm16⟩)⟩
              | @step _ m2 kf2 dr2 s2 hs2 =>
                  have hm2_0 : m2 = 0 := by omega
                  have hkf2_0 : kf2 = 0 := by omega
                  subst hm2_0
                  cases hs2 with
                  | step _ _ _ _ => omega
                  | nil =>
                      -- nil_2a: sub = [(.W001, 1)], M = k + 4
                      rw [show 3 * 0 + 1 = 1 by decide, push3m1_w01_rew 0 _, pushZerosL_zero,
                        push3m1_w01_rew 0 [], pushZerosL_zero]
                      simp only [pushW001, pushRun, ite_true]
                      apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                      · intro q hkp hqe hq3 h2q8 h8div hc1_odd hc1_lt
                        clear hkp hqe h2M_ev hc0_odd h2M8 hpk hc0_lt
                        dsimp only [peelZeroL, peelW001]
                        have hc1_ge5 : 5 ≤ 2 ^ q * c0 - 1 := by
                          have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                        rw [okAl0E_step1_cons (by omega) hc1_odd (by omega) (mod2_2n1 _),
                          okAl0E_step0 (by omega) (by omega) (by omega) (by omega) rfl]
                        dsimp only [peelZeroL, peelW001]
                        rw [okDl_w01_nil_eq (by omega) (by omega) (by omega) (by omega),
                          show 2 * (M + q) + 1 + 2 = 2 * (M + q + 1) + 1 by omega]
                        apply okDl_empty_core (by omega) (by omega) (by omega) (mod2_2n1 _)
                        dsimp only [okEmptyCore]
                        rw [ite_eq_right (by decide), ite_eq_right (by decide)]
                        simp only [okCoreMod2, Bool.and_eq_true, Bool.or_eq_true,
                          decide_eq_true_eq, div2_2n1]
                        have hpow1 : 2 ^ (M + q + 1) = 2 * 2 ^ (M + q) := Nat.pow_succ'
                        have hP64 : 64 ≤ 2 ^ (M + q + 1) := calc 64 = 2 ^ 6 := rfl
                          _ ≤ 2 ^ (M + q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                        have hm16 : (2 * (2 ^ q * c0 - 1) - 3 - 2) % 16 = 9 := by
                          rcases h8div with ⟨t, ht⟩
                          have : 1 ≤ t * c0 := by nlinarith
                          rw [ht, Nat.mul_assoc]; clear hc1_odd hc1_lt hP64 hpow1; omega
                        exact ⟨⟨⟨by omega, by clear hm16; omega⟩, by
                          rw [hpow1]; clear hc1_odd hm16; omega⟩,
                          Or.inl (Or.inr ⟨by decide, Or.inl hm16⟩)⟩
                      · intro q hkp hqe hq4 h2q16 h16d hc1_odd hc1_lt
                        clear hkp hqe h16d h2M_ev hc0_odd h2M8 hpk hc0_lt
                        have hc1_ge5 : 5 ≤ 2 ^ q * c0 + 1 := by
                          have := Nat.mul_le_mul h2q16 hc0_ge3; omega
                        rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                        dsimp only [peelZeroL, peelW001]
                        have hbad := guard_dl_false (c := 2 ^ q * c0 + 1 - 2) (b := 2 * (M + q) + 1)
                          (by omega) (odd_sub2 (by omega) hc1_odd) (by omega) (mod2_2n1 _)
                        rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
                        simp only [peelZeroL, peelW001, bumpZeroL, one_ne_zero, ite_true, ite_false]
                        rw [show 2 * (M + q) + 1 + 2 * 2 = 2 * (M + q + 2) + 1 by omega]
                        have hpow2 : 2 ^ (M + q + 2) = 4 * 2 ^ (M + q) := by
                          rw [show M + q + 2 = 2 + (M + q) by omega, Nat.pow_add 2 2 _]
                        have hP16 : 16 ≤ 2 ^ (M + q + 2) := calc 16 = 2 ^ 4 := rfl
                          _ ≤ 2 ^ (M + q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                        exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega)
                          (by rw [hpow2]; clear hc1_odd; omega)
          | succ m' =>
              have hm'_0 : m' = 0 := by omega
              have hkf1_0 : kf1 = 0 := by omega
              subst hm'_0
              cases hs1 with
              | step _ _ _ _ => omega
              | nil =>
                  -- nil_2b: sub = [(.Z00, 0), (.Z00, 0), (.W01, 0)], M = k + 4
                  have hM4 : M = k + 4 := by omega
                  rw [show 3 * 1 + 1 = 4 by decide]
                  dsimp only [pushZerosL, prependZ00, Nat.mod_self]
                  apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                  · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
                    clear hkp hqe h8d h2M_ev hc0_odd h2M8 hpk hc0_lt
                    dsimp only [peelZeroL, bumpZeroL, pushW001, pushRun]
                    have hc1_ge15 : 15 ≤ 2 ^ q * c0 - 1 := by
                      have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                    rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                    dsimp only [peelZeroL, bumpZeroL, peelW001]
                    exact okDl_zw_base (k := 0) (by omega) (odd_sub2 (by omega) hc1_odd) (by
                      clear hc1_odd; omega) (by omega) (by omega)
                  · intro q hk_odd hq_eq hq4 h2q16 h16d hc1_odd hc1_lt
                    have hq_case : (k = 1 ∧ q = 4) ∨ 7 ≤ q := by omega
                    clear hk_odd hq_eq h16d h2M_ev hc0_odd h2M8 hpk hc0_lt
                    have hc1_ge15 : 15 ≤ 2 ^ q * c0 + 1 := by
                      have := Nat.mul_le_mul h2q16 hc0_ge3; omega
                    rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                    dsimp only [peelZeroL, bumpZeroL, pushW001, pushRun]
                    apply okDl_all2Shortcut (k := 0) (by omega) (odd_sub2 (by omega) hc1_odd) (by
                      omega) (mod2_2n1 _)
                    simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
                    have hlt_sh : 0 + 4 * 2 ^ 0 < 2 ^ q * c0 + 1 - 2 := by omega
                    simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
                      okCoreMod2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, div2_2n1]
                    have hP256 : 256 ≤ 2 ^ (M + q) := calc 256 = 2 ^ 8 := rfl
                      _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
                    refine ⟨⟨⟨by omega, by omega⟩, by clear hc1_odd; omega⟩, Or.inr ⟨by decide, ?_⟩⟩
                    rcases hq_case with ⟨rfl, rfl⟩ | hq7
                    · subst hM4
                      have hc0_19 : c0 = 19 := by decide
                      rw [hc0_19]; decide
                    · have h32div : 32 ∣ 2 ^ q := by
                        rw [show q = 5 + (q - 5) from (Nat.add_sub_of_le (by omega : 5 ≤ q)).symm,
                          Nat.pow_add 2 5 _]; exact ⟨2 ^ (q - 5), rfl⟩
                      left
                      rcases h32div with ⟨t, ht⟩
                      have : 1 ≤ t * c0 := by nlinarith
                      rw [ht, Nat.mul_assoc]; clear hc1_odd hc1_lt hP256; omega

private theorem okBr_one_inPool_w01 {kf dr k M : ℕ} {sub : List (TokL × ℕ)}
    (h : InPool .w01 kf dr sub) (hMk3 : k + 3 ≤ M) (hMge : k + kf + 2 ≤ M) :
    okBr 1 (2 * M + 1) (pushZerosL (3 * k + 2) ((.W01, 0) :: sub)) 0 = true := by
  rcases inPool_mrg_anc (pk := .w01) trivial h with ⟨hm_s, ha_s⟩
  apply okBr_one_push3k2_w01_of_al0 hm_s ha_s hMk3
  by_cases hMk5 : k + 5 ≤ M
  · exact grow_al0_of_br1 (Or.inr (Or.inl rfl)) h hMk5 hMge
  · have hpk := pow2_pos_le k
    have h2M8 : 8 * 2 ^ k ≤ 2 ^ M := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hMk3
      rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k] at this; exact this
    have h2M_ev : 2 ∣ 2 ^ M := by
      rw [show M = (M - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (M - 1), rfl⟩
    set c0 := 2 ^ M - 8 * 2 ^ k + 3
    have hc0_ge3 : 3 ≤ c0 := by omega
    have hc0_odd : c0 % 2 = 1 := by rcases h2M_ev with ⟨t, ht⟩; omega
    have hc0_lt : c0 < 2 ^ M := by omega
    have hkf_le2 : kf ≤ 2 := by omega
    cases h with
    | w01Base =>
        cases kf with
        | zero =>
            -- w01_0: sub = [(.W01, 0)]
            rw [show 3 * 0 = 0 by decide, pushZerosL_zero]
            have hbad := guard_al0_false (by omega : 1 ≤ c0) hc0_odd (by omega : 3 ≤ 2 * M + 1) (by
              omega)
            rw [okAl0_eq]; simp only [Bool.false_eq_true, ite_false]
            by_cases hev : (3 * k + 3) % 2 = 0
            · rw [ite_eq_left hev, ite_eq_right (Bool.eq_false_iff.mp hbad)]
              set q := (3 * k + 3) / 2 + 1
              have hq4 : 4 ≤ q := by omega
              have h2q16 : 16 ≤ 2 ^ q := calc 16 = 2 ^ 4 := rfl
                _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq4
              have h2div : 2 ∣ 2 ^ q := by
                rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
              have hpowMq : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
              have hc1_ge5 : 5 ≤ 2 ^ q * c0 + 1 := by have := Nat.mul_le_mul h2q16 hc0_ge3; omega
              have hc1_odd : (2 ^ q * c0 + 1) % 2 = 1 := by
                rcases h2div with ⟨t, ht⟩; rw [ht, Nat.mul_assoc]; omega
              have hc1_lt : 2 ^ q * c0 + 1 < 2 ^ (M + q) := by
                have hle : 2 ^ q * (c0 + 1) ≤ 2 ^ (M + q) := by
                  rw [hpowMq]; exact Nat.mul_le_mul_left _ (by omega)
                rw [Nat.mul_add, Nat.mul_one] at hle; omega
              rw [show 2 * M + 1 + (3 * k + 3) + 2 = 2 * (M + q) + 1 by omega]
              clear hev h2div h2M_ev hc0_odd h2M8 hpk hc0_lt hpowMq hbad
              rw [okAl0E_step1_nil (by omega) hc1_odd (by omega) (mod2_2n1 _),
                show 2 * (M + q) + 1 + 2 = 2 * (M + q + 1) + 1 by omega]
              have hpow1 : 2 ^ (M + q + 1) = 2 * 2 ^ (M + q) := Nat.pow_succ'
              have hP16 : 16 ≤ 2 ^ (M + q + 1) := calc 16 = 2 ^ 4 := rfl
                _ ≤ 2 ^ (M + q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega) (by
                rw [hpow1]; clear hc1_odd; omega)
            · rw [ite_eq_right hev, ite_eq_right (Bool.eq_false_iff.mp hbad),
                ite_eq_left (by dsimp only [peelZeroL]; omega)]
              dsimp only [peelZeroL]
              set q := (3 * k + 3 + 1 + 3) / 2
              have hq3 : 3 ≤ q := by omega
              have h2q8 : 8 ≤ 2 ^ q := calc 8 = 2 ^ 3 := rfl
                _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq3
              have h2div : 2 ∣ 2 ^ q := by
                rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
              have hpowMq : 2 ^ (M + q) = 2 ^ q * 2 ^ M := by rw [Nat.add_comm, Nat.pow_add]
              have hc1_ge5 : 5 ≤ 2 ^ q * c0 - 1 := by have := Nat.mul_le_mul h2q8 hc0_ge3; omega
              have hc1_odd : (2 ^ q * c0 - 1) % 2 = 1 := by
                rcases h2div with ⟨t, ht⟩
                have : 1 ≤ t * c0 := by nlinarith
                rw [ht, Nat.mul_assoc]; omega
              have hc1_lt : 2 ^ q * c0 - 1 < 2 ^ (M + q) := by
                have := Nat.mul_lt_mul_of_pos_left hc0_lt (by omega : 0 < 2 ^ q); rw
                  [← hpowMq] at this; omega
              have hP16 : 16 ≤ 2 ^ (M + q) := calc 16 = 2 ^ 4 := rfl
                _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
              rw [show 2 * M + 1 + 2 * q = 2 * (M + q) + 1 by omega]
              clear hev h2div h2M_ev hc0_odd h2M8 hpk hc0_lt hpowMq hbad
              exact okDl_nil_core0 (k := 0) (by omega) hc1_odd (by omega) (by omega) (by
                clear hc1_odd; omega)
        | succ r1 =>
            cases r1 with
            | zero =>
                -- w01_1a: sub = [(.Z00, 0), (.W001, 0)]
                rw [show pushZerosL (3 * 1) [(.W01, 0)] = [(.Z00, 0), (.W001, 0)] by rfl]
                apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
                  clear hkp hqe h8d h2M_ev hc0_odd h2M8 hpk hc0_lt
                  rw [show (peelZeroL [(.Z00, 0), (.W001, 0)]).2 = [(.Z00, 0), (.W01, 0)] by rfl]
                  have hc1_ge5 : 5 ≤ 2 ^ q * c0 - 1 := by have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                  rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                  rw [show (peelZeroL [(.Z00, 0), (.W01, 0)]).2 = [(.W001, 0)] by rfl]
                  rw [okDl_w001_step (by omega) (odd_sub2 (by omega) hc1_odd) (by
                    omega) (mod2_2n1 _)]
                  have hP16 : 16 ≤ 2 ^ (M + q) := calc 16 = 2 ^ 4 := rfl
                    _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
                  exact okDl_nil_core0 (k := 1) (by omega) (odd_sub2 (by omega) hc1_odd) (by
                    omega) (by omega) (by clear hc1_odd; omega)
                · intro q hkp hqe hq4 h2q16 h16d hc1_odd hc1_lt
                  clear hkp hqe h16d h2M_ev hc0_odd h2M8 hpk hc0_lt
                  have hc1_ge15 : 15 ≤ 2 ^ q * c0 + 1 := by
                    have := Nat.mul_le_mul h2q16 hc0_ge3; omega
                  rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                  rw [show (peelZeroL [(.Z00, 0), (.W001, 0)]).2 = [(.Z00, 0), (.W01, 0)] by rfl]
                  exact okDl_zw_base (k := 0) (by omega) (odd_sub2 (by omega) hc1_odd) (by
                    clear hc1_odd; omega) (by omega) (by omega)
            | succ r2 =>
                have hr2_0 : r2 = 0 := by omega
                subst hr2_0
                -- w01_2a: sub = [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
                rw [show pushZerosL (3 * 2) [(.W01, 0)] =
                  [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] by rfl]
                apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
                  clear hkp hqe h8d h2M_ev hc0_odd h2M8 hpk hc0_lt
                  rw [show (peelZeroL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]).2 =
                    [(.Z00, 0), (.Z00, 0), (.W001, 0)] by rfl]
                  have hc1_ge15 : 15 ≤ 2 ^ q * c0 - 1 := by
                    have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                  rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                  rw [show (peelZeroL [(.Z00, 0), (.Z00, 0), (.W001, 0)]).2 =
                    [(.Z00, 0), (.Z00, 0), (.W01, 0)] by rfl]
                  apply okDl_all2Shortcut (k := 0) (by omega) (odd_sub2 (by omega) hc1_odd) (by
                    omega) (mod2_2n1 _)
                  simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
                  have hlt_sh : 0 + 4 * 2 ^ 0 < 2 ^ q * c0 - 1 - 2 := by omega
                  simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
                    okAll2Core, Bool.and_eq_true, decide_eq_true_eq, div2_2n1]
                  have hP64 : 64 ≤ 2 ^ (M + q) := calc 64 = 2 ^ 6 := rfl
                    _ ≤ 2 ^ (M + q) := Nat.pow_le_pow_right (by decide) (by omega)
                  exact ⟨⟨by omega, by clear hc1_odd; omega⟩, by clear hc1_odd; omega⟩
                · intro q hkp hqe hq4 h2q16 h16d hc1_odd hc1_lt
                  clear hkp hqe h16d h2M_ev hc0_odd h2M8 hpk hc0_lt
                  have hc1_ge25 : 25 ≤ 2 ^ q * c0 + 1 := by
                    have := Nat.mul_le_mul h2q16 hc0_ge3; omega
                  rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                  rw [show (peelZeroL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]).2 =
                    [(.Z00, 0), (.Z00, 0), (.W001, 0)] by rfl]
                  exact okDl_zzw0_base (k := 0) (by omega) (odd_sub2 (by omega) hc1_odd) (by
                    clear hc1_odd; omega) (by omega) (by omega)
    | @step _ m kf1 dr1 s1 hs1 =>
        cases m with
        | zero =>
            cases hs1 with
            | w01Base =>
                cases kf1 with
                | zero =>
                    -- w01_1b: sub = [(.W001, 0), (.W01, 0)]
                    rw [show pushZerosL (3 * 0 + 1) ((.W01, 0) :: pushZerosL (3 * 0) [(.W01, 0)]) =
                      [(.W001, 0), (.W01, 0)] by rfl]
                    apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                    · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
                      clear hkp hqe h8d h2M_ev hc0_odd h2M8 hpk hc0_lt
                      rw [show (peelZeroL [(.W001, 0), (.W01, 0)]).2 = [(.W01, 0), (.W01, 0)] by
                        rfl]
                      have hc1_ge5 : 5 ≤ 2 ^ q * c0 - 1 := by
                        have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                      rw [okAl0E_step1_cons (by omega) hc1_odd (by omega) (mod2_2n1 _),
                        okAl0E_step1_nil (by omega) (by omega) (by omega) (by omega),
                        show 2 * (M + q) + 1 + 2 + 2 = 2 * (M + q + 2) + 1 by omega]
                      have hpow2 : 2 ^ (M + q + 2) = 4 * 2 ^ (M + q) := by
                        rw [show M + q + 2 = 2 + (M + q) by omega, Nat.pow_add 2 2 _]
                      have hP16 : 16 ≤ 2 ^ (M + q + 2) := calc 16 = 2 ^ 4 := rfl
                        _ ≤ 2 ^ (M + q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                      exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega)
                        (by rw [hpow2]; clear hc1_odd; omega)
                    · intro q hkp hqe hq4 h2q16 h16d hc1_odd hc1_lt
                      clear hkp hqe h16d h2M_ev hc0_odd h2M8 hpk hc0_lt
                      have hc1_ge5 : 5 ≤ 2 ^ q * c0 + 1 := by
                        have := Nat.mul_le_mul h2q16 hc0_ge3; omega
                      rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                      rw [show (peelZeroL [(.W001, 0), (.W01, 0)]).2 = [(.W01, 0), (.W01, 0)] by
                        rfl]
                      exact okDl_w01_halt (by omega) (odd_sub2 (by omega) hc1_odd) (by
                        omega) (mod2_2n1 _) (by decide)
                | succ r2 =>
                    have hr2_0 : r2 = 0 := by omega
                    subst hr2_0
                    -- w01_2b: sub = [(.W001, 0), (.Z00, 0), (.W001, 0)], M = k + 4
                    have hM4 : M = k + 4 := by omega
                    rw [show pushZerosL (3 * 0 + 1) ((.W01, 0) :: pushZerosL (3 * 1) [(.W01, 0)]) =
                      [(.W001, 0), (.Z00, 0), (.W001, 0)] by rfl]
                    apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                    · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
                      clear hkp hqe h8d h2M_ev hc0_odd h2M8 hpk hc0_lt
                      rw [show (peelZeroL [(.W001, 0), (.Z00, 0), (.W001, 0)]).2 =
                        [(.W01, 0), (.Z00, 0), (.W001, 0)] by rfl]
                      have hc1_ge5 : 5 ≤ 2 ^ q * c0 - 1 := by
                        have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                      rw [okAl0E_step1_cons (by omega) hc1_odd (by omega) (mod2_2n1 _),
                        okAl0E_step0 (by omega) (by omega) (by omega) (by omega) rfl]
                      rw [show (peelZeroL [(.Z00, 0), (.W001, 0)]).2 = [(.Z00, 0), (.W01, 0)] by
                        rfl]
                      rw [show 2 * (M + q) + 1 + 2 = 2 * (M + q + 1) + 1 by omega]
                      have hpow1 : 2 ^ (M + q + 1) = 2 * 2 ^ (M + q) := Nat.pow_succ'
                      exact okDl_zw_base (k := 0) (by omega) (by omega) (by
                        rw [hpow1]; clear hc1_odd; omega)
                        (by omega) (by omega)
                    · intro q hk_odd hqe hq4 h2q16 h16d hc1_odd hc1_lt
                      have hk1 : 1 ≤ k := by omega
                      clear hk_odd hqe h16d h2M_ev hc0_odd h2M8 hpk hc0_lt
                      have h2k2 : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := rfl
                        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
                      have h2M16 : 2 ^ M = 16 * 2 ^ k := by
                        rw [hM4, show k + 4 = 4 + k by omega, Nat.pow_add 2 4 k]
                      have hc0_19 : 19 ≤ c0 := by clear hc1_odd hc1_lt; omega
                      have hc1_ge300 : 300 ≤ 2 ^ q * c0 + 1 := by
                        have := Nat.mul_le_mul h2q16 hc0_19; omega
                      rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                      rw [show (peelZeroL [(.W001, 0), (.Z00, 0), (.W001, 0)]).2 =
                        [(.W01, 0), (.Z00, 0), (.W001, 0)] by rfl]
                      have hbad := guard_dl_false (c := 2 ^ q * c0 + 1 - 2) (b := 2 * (M + q) + 1)
                        (by omega) (odd_sub2 (by omega) hc1_odd) (by omega) (mod2_2n1 _)
                      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
                      simp only [peelZeroL, bumpZeroL, peelW001, pushW001, pushRun, ite_true]
                      rw [okDl_w01_nil_eq (by omega) (odd_sub2 (by omega) hc1_odd) (by
                        omega) (mod2_2n1 _)]
                      exact okDl_nil_core1_a (k := 3) (odd_sub2 (by omega) hc1_odd) (by omega)
                        (by omega) (by clear hc1_odd; omega)
            | @step _ m2 kf2 dr2 s2 hs2 =>
                have hm2_0 : m2 = 0 := by omega
                have hkf2_0 : kf2 = 0 := by omega
                subst hm2_0
                cases hs2 with
                | step _ _ _ _ => omega
                | w01Base =>
                    subst hkf2_0
                    -- w01_2c: sub = [(.W001, 1), (.W01, 0)]
                    rw [show pushZerosL (3 * 0 + 1) ((.W01, 0) :: pushZerosL (3 * 0 + 1)
                      ((.W01, 0) :: pushZerosL (3 * 0) [(.W01, 0)])) =
                      [(.W001, 1), (.W01, 0)] by rfl]
                    apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                    · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
                      clear hkp hqe h8d h2M_ev hc0_odd h2M8 hpk hc0_lt
                      rw [show (peelZeroL [(.W001, 1), (.W01, 0)]).2 =
                        [(.W01, 0), (.W001, 0), (.W01, 0)] by rfl]
                      have hc1_ge5 : 5 ≤ 2 ^ q * c0 - 1 := by
                        have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                      rw [okAl0E_step1_cons (by omega) hc1_odd (by omega) (mod2_2n1 _),
                        okAl0E_step0 (by omega) (by omega) (by omega) (by omega) rfl]
                      rw [show (peelZeroL [(.W001, 0), (.W01, 0)]).2 = [(.W01, 0), (.W01, 0)] by
                        rfl]
                      exact okDl_w01_halt (by omega) (by omega) (by omega) (by omega) (by decide)
                    · intro q hkp hqe hq4 h2q16 h16d hc1_odd hc1_lt
                      clear hkp hqe h16d h2M_ev hc0_odd h2M8 hpk hc0_lt
                      have hc1_ge5 : 5 ≤ 2 ^ q * c0 + 1 := by
                        have := Nat.mul_le_mul h2q16 hc0_ge3; omega
                      rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                      rw [show (peelZeroL [(.W001, 1), (.W01, 0)]).2 =
                        [(.W01, 0), (.W001, 0), (.W01, 0)] by rfl]
                      have hbad := guard_dl_false (c := 2 ^ q * c0 + 1 - 2) (b := 2 * (M + q) + 1)
                        (by omega) (odd_sub2 (by omega) hc1_odd) (by omega) (mod2_2n1 _)
                      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
                      simp only [peelZeroL, peelW001, bumpZeroL, pushW001, pushRun, one_ne_zero,
                        ite_true, ite_false]
                      rw [okDl_w001_step (by omega) (by omega) (by omega) (by omega),
                        show 2 * (M + q) + 1 + 2 * 2 = 2 * (M + q + 2) + 1 by omega]
                      have hpow2 : 2 ^ (M + q + 2) = 4 * 2 ^ (M + q) := by
                        rw [show M + q + 2 = 2 + (M + q) by omega, Nat.pow_add 2 2 _]
                      have hP32 : 32 ≤ 2 ^ (M + q + 2) := calc 32 = 2 ^ 5 := rfl
                        _ ≤ 2 ^ (M + q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                      exact okDl_nil_core0 (k := 1) (by omega) (by omega) (by omega) (by omega)
                        (by rw [hpow2]; clear hc1_odd; omega)
        | succ m' =>
            have hm'_0 : m' = 0 := by omega
            have hkf1_0 : kf1 = 0 := by omega
            subst hm'_0
            cases hs1 with
            | step _ _ _ _ => omega
            | w01Base =>
                subst hkf1_0
                -- w01_2d: sub = [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W01, 0)]
                rw [show pushZerosL (3 * 1 + 1) ((.W01, 0) :: pushZerosL (3 * 0) [(.W01, 0)]) =
                  [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W01, 0)] by rfl]
                apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
                · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
                  clear hkp hqe h8d h2M_ev hc0_odd h2M8 hpk hc0_lt
                  rw [show (peelZeroL [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W01, 0)]).2 =
                    [(.Z00, 0), (.W001, 0), (.W01, 0)] by rfl]
                  have hc1_ge15 : 15 ≤ 2 ^ q * c0 - 1 := by
                    have := Nat.mul_le_mul h2q8 hc0_ge3; omega
                  rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                  rw [show (peelZeroL [(.Z00, 0), (.W001, 0), (.W01, 0)]).2 =
                    [(.Z00, 0), (.W01, 0), (.W01, 0)] by rfl]
                  apply okDl_z00_drain1 (k := 0) (by omega) (odd_sub2 (by omega) hc1_odd) (by
                    omega) (mod2_2n1 _) (by omega) rfl
                  rw [show pushZerosL (3 * 0 + 1) ((.D011, 0) :: (peelZeroL [(.W01, 0),
                    (.W01, 0)]).2) =
                    [(.D0011, 0), (.W01, 0)] by rfl]
                  rw [okDl_d0011_step (by omega) (odd_sub4 (by omega) (odd_sub2 (by omega) hc1_odd))
                    (by omega) (mod2_2n1 _)]
                  have hbad := guard_al0_false (c := 2 ^ q * c0 - 1 - 2 - 4) (b := 2 * (M + q) + 1)
                    (by omega) (odd_sub4 (by omega) (odd_sub2 (by omega) hc1_odd)) (by
                      omega) (mod2_2n1 _)
                  rw [okAl0_eq]; simp only [Bool.false_eq_true, ite_false]
                  rw [ite_eq_right (by decide), ite_eq_right (Bool.eq_false_iff.mp hbad),
                    ite_eq_left (by decide)]
                  dsimp only [peelZeroL]
                  rw [show 2 * (M + q) + 1 + 2 * 3 = 2 * (M + q + 3) + 1 by omega]
                  have hpow3 : 2 ^ (M + q + 3) = 8 * 2 ^ (M + q) := by
                    rw [show M + q + 3 = 3 + (M + q) by omega, Nat.pow_add 2 3 _]
                  have hP64 : 64 ≤ 2 ^ (M + q + 3) := calc 64 = 2 ^ 6 := rfl
                    _ ≤ 2 ^ (M + q + 3) := Nat.pow_le_pow_right (by decide) (by omega)
                  exact okDl_nil_core0 (k := 0) (by omega) (by omega) (by omega) (by omega)
                    (by rw [hpow3]; clear hc1_odd; omega)
                · intro q hkp hqe hq4 h2q16 h16d hc1_odd hc1_lt
                  clear hkp hqe h16d h2M_ev hc0_odd h2M8 hpk hc0_lt
                  have hc1_ge15 : 15 ≤ 2 ^ q * c0 + 1 := by
                    have := Nat.mul_le_mul h2q16 hc0_ge3; omega
                  rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
                  rw [show (peelZeroL [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W01, 0)]).2 =
                    [(.Z00, 0), (.W001, 0), (.W01, 0)] by rfl]
                  apply okDl_z00_drain0 (k := 0) (by omega) (odd_sub2 (by omega) hc1_odd) (by
                    omega) (mod2_2n1 _) (by omega) rfl
                  rw [show pushZerosL (3 * 0 + 1) ((.W01, 0) :: (peelZeroL [(.W001, 0),
                    (.W01, 0)]).2) =
                    [(.W001, 0), (.W01, 0), (.W01, 0)] by rfl]
                  rw [okDl_w001_step (by omega) (odd_sub4 (by omega) (odd_sub2 (by omega) hc1_odd))
                    (by omega) (mod2_2n1 _)]
                  exact okDl_w01_halt (by omega) (odd_sub4 (by omega) (odd_sub2 (by omega) hc1_odd))
                    (by omega) (mod2_2n1 _) (by decide)

private theorem okBr_one_zw_1b {k M : ℕ} (hM4 : M = k + 4) :
    okBr 1 (2 * M + 1)
      (pushZerosL (3 * k + 2) ((.W01, 0) :: [(.W001, 0), (.Z00, 0), (.W01, 0)])) 0 = true := by
  have hm_s : MergedRunFrames specL [(.W001, 0), (.Z00, 0), (.W01, 0)] := by
    simpa [pushW001, pushRun] using
      mrgL_pushW001 0 (mergedRunFrames_cons_fixed (t := .Z00) rfl
        (mergedRunFrames_cons_fixed (t := .W01) rfl mrgL_nil))
  have ha_s : AnchoredFrames specL [(.W001, 0), (.Z00, 0), (.W01, 0)] :=
    ancL_pushW001 0 (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)])
      (fun hc => nomatch hc) (ancL_nz (t := .W01) (by decide) 0 trivial))
  apply okBr_one_push3k2_w01_of_al0 hm_s ha_s (by omega)
  have hpk := pow2_pos_le k
  have h2M16 : 2 ^ M = 16 * 2 ^ k := by
    rw [hM4, show k + 4 = 4 + k by omega, Nat.pow_add 2 4 k]
  set c0 := 2 ^ M - 8 * 2 ^ k + 3
  have hc0_ge11 : 11 ≤ c0 := by omega
  have hc0_odd : c0 % 2 = 1 := by omega
  have hc0_lt : c0 < 2 ^ M := by omega
  apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
  · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
    clear hkp hqe h8d hpk h2M16 hc0_odd hc0_lt
    dsimp only [peelZeroL, peelW001]
    have hc1_ge15 : 15 ≤ 2 ^ q * c0 - 1 := by have := Nat.mul_le_mul h2q8 hc0_ge11; omega
    rw [okAl0E_step1_cons (by omega) hc1_odd (by omega) (mod2_2n1 _),
      okAl0E_step0 (by omega) (by omega) (by omega) (by omega) rfl]
    dsimp only [peelZeroL, bumpZeroL, pushW001, pushRun]
    rw [okDl_w001_step (by omega) (by omega) (by omega) (by omega),
      show 2 * (M + q) + 1 + 2 = 2 * (M + q + 1) + 1 by omega]
    have hpow1 : 2 ^ (M + q + 1) = 2 * 2 ^ (M + q) := Nat.pow_succ'
    have hP32 : 32 ≤ 2 ^ (M + q + 1) := calc 32 = 2 ^ 5 := rfl
      _ ≤ 2 ^ (M + q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact okDl_nil_core0 (k := 1) (by omega) (by omega) (by omega) (by omega) (by
      rw [hpow1]; clear hc1_odd; omega)
  · intro q hkp hqe hq4 h2q16 h16d hc1_odd hc1_lt
    clear hkp hqe h16d hpk h2M16 hc0_odd hc0_lt
    have hc1_ge15 : 15 ≤ 2 ^ q * c0 + 1 := by have := Nat.mul_le_mul h2q16 hc0_ge11; omega
    rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
    dsimp only [peelZeroL, peelW001]
    have hbad := guard_dl_false (c := 2 ^ q * c0 + 1 - 2) (b := 2 * (M + q) + 1)
      (by omega) (odd_sub2 (by omega) hc1_odd) (by omega) (mod2_2n1 _)
    rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
    simp only [peelZeroL, bumpZeroL, pushW001, pushRun, peelW001, one_ne_zero, ite_true, ite_false]
    exact okAl0_nil_core (by omega) (odd_sub2 (by omega) hc1_odd) (by omega) (by
      clear hc1_odd; omega)

private theorem okBr_one_zzw0_1b {k M : ℕ} (hM4 : M = k + 4) :
    okBr 1 (2 * M + 1)
      (pushZerosL (3 * k + 2) ((.W01, 0) :: [(.W001, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)])) 0
        = true := by
  have hm_s : MergedRunFrames specL [(.W001, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)] := by
    simpa [pushW001, pushRun] using
      mrgL_pushW001 0 (mergedRunFrames_cons_fixed (t := .Z00) rfl
        (mergedRunFrames_cons_fixed (t := .Z00) rfl (mrgL_pushW001 0 mrgL_nil)))
  have ha_s : AnchoredFrames specL [(.W001, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)] :=
    ancL_pushW001 0 (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W001, 0)])
      (fun hc => nomatch hc)
      (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W001, 0)])
        (fun hc => nomatch hc) (ancL_nz (t := .W001) (by decide) 0 trivial)))
  apply okBr_one_push3k2_w01_of_al0 hm_s ha_s (by omega)
  have hpk := pow2_pos_le k
  have h2M16 : 2 ^ M = 16 * 2 ^ k := by
    rw [hM4, show k + 4 = 4 + k by omega, Nat.pow_add 2 4 k]
  set c0 := 2 ^ M - 8 * 2 ^ k + 3
  have hc0_ge11 : 11 ≤ c0 := by omega
  have hc0_odd : c0 % 2 = 1 := by omega
  have hc0_lt : c0 < 2 ^ M := by omega
  apply okAl0_br1_step (by omega) hc0_odd hc0_lt (by omega) rfl
  · intro q hkp hqe hq3 h2q8 h8d hc1_odd hc1_lt
    clear hkp hqe h8d hpk h2M16 hc0_odd hc0_lt
    dsimp only [peelZeroL, peelW001]
    have hc1_ge15 : 15 ≤ 2 ^ q * c0 - 1 := by have := Nat.mul_le_mul h2q8 hc0_ge11; omega
    rw [okAl0E_step1_cons (by omega) hc1_odd (by omega) (mod2_2n1 _),
      okAl0E_step0 (by omega) (by omega) (by omega) (by omega) rfl]
    dsimp only [peelZeroL, bumpZeroL, peelW001]
    rw [show 2 * (M + q) + 1 + 2 = 2 * (M + q + 1) + 1 by omega]
    apply okDl_all2Shortcut (k := 0) (by omega) (by omega) (by omega) (mod2_2n1 _)
    simp only [okAll2Shortcut, splitAll2, splitAll2Aux]
    have hlt_sh : 0 + 4 * 2 ^ 0 < 2 * (2 ^ q * c0 - 1) - 3 - 2 := by omega
    simp only [hlt_sh, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
      okAll2Core, Bool.and_eq_true, decide_eq_true_eq, div2_2n1]
    have hpow1 : 2 ^ (M + q + 1) = 2 * 2 ^ (M + q) := Nat.pow_succ'
    have hP64 : 64 ≤ 2 ^ (M + q + 1) := calc 64 = 2 ^ 6 := rfl
      _ ≤ 2 ^ (M + q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨⟨by omega, by omega⟩, by rw [hpow1]; clear hc1_odd; omega⟩
  · intro q hkp hqe hq4 h2q16 h16d hc1_odd hc1_lt
    clear hkp hqe h16d hpk h2M16 hc0_odd hc0_lt
    have hc1_ge50 : 50 ≤ 2 ^ q * c0 + 1 := by have := Nat.mul_le_mul h2q16 hc0_ge11; omega
    rw [okAl0E_step0 (by omega) hc1_odd (by omega) (mod2_2n1 _) rfl]
    dsimp only [peelZeroL, peelW001]
    have hbad := guard_dl_false (c := 2 ^ q * c0 + 1 - 2) (b := 2 * (M + q) + 1)
      (by omega) (odd_sub2 (by omega) hc1_odd) (by omega) (mod2_2n1 _)
    rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
    simp only [peelZeroL, bumpZeroL, peelW001, pushW001, pushRun, ne_eq, not_true_eq_false,
      ite_true, ite_false]
    apply okDl_z00_mod2_step1 (k := 1) (by omega) (odd_sub2 (by omega) hc1_odd) (by omega) (by
      omega) (mod2_2n1 _)
    exact okDl_d011_nil_core (by omega) (by omega) (by omega) (by clear hc1_odd; omega)

-- 6D. Descent, Empty-Core Closure (`okCoreMod1`, `okAll2Core`, `okCoreMod2`), & Section 7 Exports

private theorem okDl_z00_hit0 {k c b d0 ar : ℕ} {g : TokL × ℕ} {gs : List (TokL × ℕ)}
    (hc13 : c = 1 ∨ c = 3) (hkb : 2 * k + 3 ≤ b) (hb5 : 5 ≤ b) (hbodd : b % 2 = 1)
    (hp0 : (peelZeroL (g :: gs)).1 = 0)
    (hnext : okBr c b (pushZerosL (3 * k + 2) ((.W01, 0) :: (peelZeroL (g :: gs)).2)) ar = true) :
    okDl (3 * k) c b ((.Z00, d0) :: g :: gs) (ar + 1) = true := by
  have hbad := guard_dl_false (c := c) (b := b) (by omega) (by omega) hb5 hbodd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
  dsimp only
  by_cases hsh : ((3 * k) % 3 = 0 && okAll2Shortcut ((3 * k) / 3) c b ((.Z00, d0) :: g :: gs))
    = true
  · rw [ite_eq_left hsh]
  · rw [ite_eq_right hsh, ite_eq_left (by rcases hc13 with rfl | rfl <;> decide),
      ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩),
      ite_eq_left hp0, show ar + 1 - 1 = ar by omega]
    exact hnext

private theorem inPool_descent_z00_case {pk : PoolKind} (hba : poolBaseMrgAnc pk)
    {M ar C_cur k0 kf dr : ℕ} {rest : List (TokL × ℕ)} (hM2 : 2 ≤ M)
    (ih : ∀ c_lt, c_lt < C_cur → ∀ {k0 kf dr : ℕ} {L : List (TokL × ℕ)},
      InPool pk kf dr L → 1 ≤ c_lt → c_lt % 2 = 1 → c_lt ≤ (2 ^ k0) * dr → k0 + kf + 1 ≤ M →
      (∀ kc kf' dr' sub c_hit,
        InPool pk kf' dr' sub → (c_hit = 1 ∨ c_hit = 3) →
        kc + kf' + 1 = k0 + kf →
        c_lt + 4 * (2 ^ kc) + (2 ^ (kc + 1)) * dr' = c_hit + (2 ^ k0) * dr →
        okBr c_hit (2 * M + 1) (pushZerosL (3 * kc + 2) ((.W01, 0) :: sub)) ar = true) →
      okDl (3 * k0) c_lt (2 * M + 1) L (ar + 1) = true)
    (hInZ : InPool pk kf dr ((.Z00, 0) :: rest)) (hdr_pos : 0 < dr)
    (hc1 : 1 ≤ C_cur) (hcodd : C_cur % 2 = 1) (hle : C_cur ≤ (2 ^ k0) * dr) (hMle : k0 + kf + 1 ≤ M)
    (hhit : ∀ kc kf' dr' sub c_hit,
      InPool pk kf' dr' sub → (c_hit = 1 ∨ c_hit = 3) →
      kc + kf' + 1 = k0 + kf →
      C_cur + 4 * (2 ^ kc) + (2 ^ (kc + 1)) * dr' = c_hit + (2 ^ k0) * dr →
      okBr c_hit (2 * M + 1) (pushZerosL (3 * kc + 2) ((.W01, 0) :: sub)) ar = true) :
    okDl (3 * k0) C_cur (2 * M + 1) ((.Z00, 0) :: rest) (ar + 1) = true := by
  rcases inPool_z00_peel hba hInZ hdr_pos with ⟨hne, hp0, hkf1, hsub, hdr_eq⟩
  cases hrest : rest with
  | nil => exact absurd hrest hne
  | cons g gs =>
      rw [hrest] at hp0 hsub
      set dr_sub := (dr - 4) / 2
      have hmul : 2 ^ k0 * dr = 4 * 2 ^ k0 + 2 ^ (k0 + 1) * dr_sub := by
        conv_lhs => rw [hdr_eq]
        rw [Nat.pow_succ']; ring
      by_cases hc13 : C_cur = 1 ∨ C_cur = 3
      · apply okDl_z00_hit0 hc13 (by omega) (by omega) (mod2_2n1 M) hp0
        exact hhit k0 _ _ _ C_cur hsub hc13 (by omega) (by rw [hmul, Nat.add_assoc])
      · have ⟨hc_ge1, hc_ge5⟩ := ge1_sub4 hc1 hcodd hc13
        have hpk := pow2_pos_le k0
        have h4le : 4 ≤ 2 ^ k0 * dr := by clear hcodd hc13 hdr_eq hmul; omega
        apply okDl_z00_drain0 hc_ge5 hcodd (by omega) (mod2_2n1 M) (by omega) hp0
        have hstep := InPool.step k0 (kf - 1) dr_sub hsub
        have hdr_new : 4 * (2 ^ k0 - 1) + 2 ^ (k0 + 1) * dr_sub = 2 ^ k0 * dr - 4 := by
          rw [Nat.pow_succ']; conv_rhs => rw [hdr_eq]
          exact descent_hdr_new (2 ^ k0) dr_sub hpk
        have hle' : C_cur - 4 ≤ 2 ^ 0 * (4 * (2 ^ k0 - 1) + 2 ^ (k0 + 1) * dr_sub) := by
          simp only [Nat.pow_zero, Nat.one_mul]; rw [hdr_new]
          exact Nat.sub_le_sub_right hle 4
        apply ih (C_cur - 4) (by clear hcodd hc13 hdr_eq hdr_new hmul hle; omega)
          (k0 := 0) hstep hc_ge1 (odd_sub4 hc_ge5 hcodd) hle' (by
            clear hcodd hc13 hdr_eq hdr_new hmul hle; omega)
        intro kc kf' dr' sub' c_hit hs' hc' hsum heq
        simp only [Nat.pow_zero, Nat.one_mul] at heq
        rw [hdr_new] at heq
        have hsum' : kc + kf' + 1 = k0 + kf := by
          clear hcodd hc13 hdr_eq hdr_new hmul hle hc' heq; omega
        have heq' : C_cur + 4 * 2 ^ kc + 2 ^ (kc + 1) * dr' = c_hit + 2 ^ k0 * dr := by
          rw [Nat.add_assoc] at heq ⊢
          exact sub4_add_eq (by omega) h4le heq
        exact hhit kc kf' dr' sub' c_hit hs' hc' hsum' heq'

private theorem inPool_descent_step {pk : PoolKind} (hba : poolBaseMrgAnc pk) {M ar C_cur : ℕ}
    (hM2 : 2 ≤ M)
    (ih : ∀ c_lt, c_lt < C_cur → ∀ {k0 kf dr : ℕ} {L : List (TokL × ℕ)},
      InPool pk kf dr L → 1 ≤ c_lt → c_lt % 2 = 1 → c_lt ≤ (2 ^ k0) * dr → k0 + kf + 1 ≤ M →
      (∀ kc kf' dr' sub c_hit,
        InPool pk kf' dr' sub → (c_hit = 1 ∨ c_hit = 3) →
        kc + kf' + 1 = k0 + kf →
        c_lt + 4 * (2 ^ kc) + (2 ^ (kc + 1)) * dr' = c_hit + (2 ^ k0) * dr →
        okBr c_hit (2 * M + 1) (pushZerosL (3 * kc + 2) ((.W01, 0) :: sub)) ar = true) →
      okDl (3 * k0) c_lt (2 * M + 1) L (ar + 1) = true) :
    ∀ {k0 kf dr : ℕ} {L : List (TokL × ℕ)},
      InPool pk kf dr L →
      1 ≤ C_cur → C_cur % 2 = 1 → C_cur ≤ (2 ^ k0) * dr → k0 + kf + 1 ≤ M →
      (∀ kc kf' dr' sub c_hit,
        InPool pk kf' dr' sub → (c_hit = 1 ∨ c_hit = 3) →
        kc + kf' + 1 = k0 + kf →
        C_cur + 4 * (2 ^ kc) + (2 ^ (kc + 1)) * dr' = c_hit + (2 ^ k0) * dr →
        okBr c_hit (2 * M + 1) (pushZerosL (3 * kc + 2) ((.W01, 0) :: sub)) ar = true) →
      okDl (3 * k0) C_cur (2 * M + 1) L (ar + 1) = true := by
  intro k0 kf dr L hIn
  induction hIn generalizing k0 with
  | nil => intro hc1 _ hle; simp at hle; omega
  | haltBase _ _ => intro hc1 _ hle; simp at hle; omega
  | w01Base r =>
      intro hc1 hcodd hle hMle hhit
      cases r with
      | zero => simp at hle; omega
      | succ r' =>
          have hrew : pushZerosL (3 * (r' + 1)) [(.W01, 0)] =
              (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.W01, 0)] := by
            rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
          have hInZ : InPool .w01 (r' + 1) (4 * (2 ^ (r' + 1) - 1))
              ((.Z00, 0) :: pushZerosL (3 * r' + 1) [(.W01, 0)]) := hrew ▸ InPool.w01Base (r' + 1)
          have hdr_pos : 0 < 4 * (2 ^ (r' + 1) - 1) := by
            have := pow2_pos_le r'; rw [Nat.pow_succ']; omega
          rw [hrew]
          exact inPool_descent_z00_case hba hM2 ih hInZ hdr_pos hc1 hcodd hle hMle hhit
  | zwBase r =>
      intro hc1 hcodd hle hMle hhit
      cases r with
      | zero => simp at hle; omega
      | succ r' =>
          have hrew : pushZerosL (3 * (r' + 1)) [(.Z00, 0), (.W01, 0)] =
              (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.Z00, 0), (.W01, 0)] := by
            rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
          have hInZ : InPool .zw (r' + 1) (4 * (2 ^ (r' + 1) - 1))
              ((.Z00, 0) :: pushZerosL (3 * r' + 1) [(.Z00, 0), (.W01, 0)]) :=
                hrew ▸ InPool.zwBase (r' + 1)
          have hdr_pos : 0 < 4 * (2 ^ (r' + 1) - 1) := by
            have := pow2_pos_le r'; rw [Nat.pow_succ']; omega
          rw [hrew]
          exact inPool_descent_z00_case hba hM2 ih hInZ hdr_pos hc1 hcodd hle hMle hhit
  | zzw0Base r =>
      intro hc1 hcodd hle hMle hhit
      cases r with
      | zero => simp at hle; omega
      | succ r' =>
          have hrew : pushZerosL (3 * (r' + 1)) [(.Z00, 0), (.Z00, 0), (.W001, 0)] =
              (.Z00, 0) :: pushZerosL (3 * r' + 1) [(.Z00, 0), (.Z00, 0), (.W001, 0)] := by
            rw [show 3 * (r' + 1) = (3 * r' + 1) + 2 by omega, pushZerosL_add2]
          have hInZ : InPool .zzw0 (r' + 1) (4 * (2 ^ (r' + 1) - 1))
              ((.Z00, 0) :: pushZerosL (3 * r' + 1) [(.Z00, 0), (.Z00, 0), (.W001, 0)]) :=
            hrew ▸ InPool.zzw0Base (r' + 1)
          have hdr_pos : 0 < 4 * (2 ^ (r' + 1) - 1) := by
            have := pow2_pos_le r'; rw [Nat.pow_succ']; omega
          rw [hrew]
          exact inPool_descent_z00_case hba hM2 ih hInZ hdr_pos hc1 hcodd hle hMle hhit
  | @step pk' m kf1 dr1 s1 hs1 ih_sub =>
      intro hc1 hcodd hle hMle hhit
      cases m with
      | zero =>
          rw [show 3 * 0 + 1 = 1 by decide, push3m1_w01_rew 0 s1, pushZerosL_zero,
            okDl_pushW001_zero hc1 hcodd (by omega) (mod2_2n1 M),
            show 3 * k0 + 3 = 3 * (k0 + 1) by omega]
          have hpow1 : 2 ^ (k0 + 1) * dr1 = 2 ^ k0 * (4 * (2 ^ 0 - 1) + 2 ^ (0 + 1) * dr1) := by
            rw [Nat.pow_succ']; simp only [Nat.pow_zero, Nat.sub_self, Nat.mul_zero, Nat.zero_add,
              Nat.pow_one]; ring
          apply ih_sub hba ih (k0 := k0 + 1) hc1 hcodd (by rw [hpow1]; exact hle) (by omega)
          intro kc kf' dr' sub' c_hit hs' hc' hsum heq
          exact hhit kc kf' dr' sub' c_hit hs' hc' (by omega) (by rw [← hpow1]; exact heq)
      | succ m' =>
          have hrew : pushZerosL (3 * (m' + 1) + 1) ((.W01, 0) :: s1) =
              (.Z00, 0) :: pushZerosL (3 * m' + 2) ((.W01, 0) :: s1) := by
            rw [show 3 * (m' + 1) + 1 = (3 * m' + 2) + 2 by omega, pushZerosL_add2]
          set dr_tot := 4 * (2 ^ (m' + 1) - 1) + 2 ^ (m' + 1 + 1) * dr1
          have hInZ : InPool pk' (m' + 1 + 1 + kf1) dr_tot
              ((.Z00, 0) :: pushZerosL (3 * m' + 2) ((.W01, 0) :: s1)) :=
            hrew ▸ InPool.step (m' + 1) kf1 dr1 hs1
          have hdr_pos : 0 < dr_tot := by
            have := pow2_pos_le m';
            rw [show dr_tot = 4 * (2 ^ (m' + 1) - 1) + 2 ^ (m' + 1 + 1) * dr1 from rfl,
              Nat.pow_succ']; omega
          rw [hrew]
          exact inPool_descent_z00_case hba hM2 ih hInZ hdr_pos hc1 hcodd hle hMle hhit

private theorem inPool_descent {pk : PoolKind} (hba : poolBaseMrgAnc pk) {M ar : ℕ} (hM2 : 2 ≤ M) :
    ∀ (C : ℕ) {k0 kf dr c : ℕ} {L : List (TokL × ℕ)},
      c ≤ C → InPool pk kf dr L →
      1 ≤ c → c % 2 = 1 → c ≤ (2 ^ k0) * dr → k0 + kf + 1 ≤ M →
      (∀ kc kf' dr' sub c_hit,
        InPool pk kf' dr' sub → (c_hit = 1 ∨ c_hit = 3) →
        kc + kf' + 1 = k0 + kf →
        c + 4 * (2 ^ kc) + (2 ^ (kc + 1)) * dr' = c_hit + (2 ^ k0) * dr →
        okBr c_hit (2 * M + 1) (pushZerosL (3 * kc + 2) ((.W01, 0) :: sub)) ar = true) →
      okDl (3 * k0) c (2 * M + 1) L (ar + 1) = true
  | C => fun hcC hIn hc1 hcodd hle hMle hhit =>
      inPool_descent_step hba hM2
        (fun c_lt hlt => inPool_descent hba hM2 c_lt (by omega))
        hIn hc1 hcodd hle hMle hhit

private theorem okCoreMod1_step {k c M : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hclt : c < 2 ^ M) (hM2 : 2 ≤ M)
    (hcore : okCoreMod1 k c (2 * M + 1) = true) :
    okBr c (2 * M + 1) (pushZerosL (3 * k + 3) [(.W01, 0)]) 1 = true := by
  simp only [okCoreMod1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    show (2 * M + 1 - 1) / 2 = M by omega] at hcore
  rcases hcore with ⟨hkb, hbig | ⟨⟨⟨hMle, hcm4⟩, h3c⟩, _⟩⟩
  · have hpk := pow2_pos_le k
    have hc5 : 5 ≤ c := by omega
    have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
    have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
    have hp := peelZeroL_pushZerosL_succ (3 * k + 2) hm0 ha0 (fun hc => nomatch hc)
    rw [okBr_ge5_eq_okDl hc5 hcodd (by omega) (by omega) (congrArg Prod.fst hp),
      congrArg Prod.snd hp]
    have hrew : pushZerosL (3 * k + 2) [(.W01, 0)] =
        pushZerosL (3 * k) [(.Z00, 0), (.W01, 0)] := by
      rw [pushZerosL_add (3 * k) 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
    rw [hrew]
    have hmZ : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] :=
      mergedRunFrames_cons_fixed rfl hm0
    have haZ : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
      anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc) ha0
    apply okDl_drain_3k k 0 (c - 4) (2 * M + 1) _ 1 hmZ haZ (fun hc => nomatch hc)
      (by simp only [Nat.pow_zero, Nat.mul_one]; omega) (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    exact okDl_zw_base (by omega) (by omega) (by omega) (by omega) hM2
  · have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
    have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
    have h2M4 : 4 ≤ 2 ^ M := calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM2
    have hc5 : 5 ≤ c := by omega
    have hp := peelZeroL_pushZerosL_succ (3 * k + 2) hm0 ha0 (fun hc => nomatch hc)
    rw [okBr_ge5_eq_okDl hc5 hcodd (by omega) (by omega) (congrArg Prod.fst hp),
      congrArg Prod.snd hp]
    by_cases hM2eq : M = k + 2
    · have hrew : pushZerosL (3 * k + 2) [(.W01, 0)] =
          pushZerosL (3 * k) [(.Z00, 0), (.W01, 0)] := by
        rw [pushZerosL_add (3 * k) 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
      rw [hrew]
      have h2M4k : 2 ^ M = 4 * 2 ^ k := by
        rw [hM2eq, show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
      have hk2 : 2 ≤ k := by
        by_contra hlt
        cases k with
        | zero => simp [hM2eq] at h3c hclt; omega
        | succ k' =>
            cases k' with
            | zero => simp [hM2eq] at h3c hclt; omega
            | succ k'' => omega
      have h2k4 : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
      apply inPool_descent (pk := .zw) trivial hM2 (c - 4) (k0 := 0) le_rfl (InPool.zwBase k)
        (by omega) (by omega) (by simp only [Nat.pow_zero, Nat.one_mul]; omega) (by omega)
      intro kc kf' dr' sub c_hit hs' hc' hsum heq
      simp only [Nat.pow_zero, Nat.one_mul] at heq
      have hdr4 := inPool_dr_mod4 hs'
      have hc_hit1 : c_hit = 1 := by
        have hdiv4_1 : 4 ∣ 4 * 2 ^ kc := ⟨2 ^ kc, rfl⟩
        have hdiv4_2 : 4 ∣ 2 ^ (kc + 1) * dr' := by
          obtain ⟨q, hq⟩ : ∃ q, dr' = 4 * q := ⟨dr' / 4, by omega⟩
          rw [hq]; exact ⟨2 ^ (kc + 1) * q, by ring⟩
        have hdiv4_3 : 4 ∣ 4 * (2 ^ k - 1) := ⟨2 ^ k - 1, rfl⟩
        omega
      subst hc_hit1
      have hpkc := pow2_pos_le kc
      have hpow_M : 2 ^ M = 8 * 2 ^ (kc + kf') := by
        rw [show M = 3 + (kc + kf') by omega, Nat.pow_add 2 3 _]
      by_cases hkf0 : kf' = 0
      · subst hkf0; simp only [Nat.add_zero] at hpow_M; omega
      · by_cases hkf1 : kf' = 1
        · have hpow16 : 2 ^ M = 16 * 2 ^ kc := by
            rw [show M = 4 + kc by omega, Nat.pow_add 2 4 kc]
          have hdr0 : dr' = 0 := by
            by_contra hne
            have hdr_ge4 : 4 ≤ dr' := by omega
            have hmul : 8 * 2 ^ kc ≤ 2 ^ (kc + 1) * dr' := by
              rw [Nat.pow_succ']
              have := Nat.mul_le_mul_left (2 * 2 ^ kc) hdr_ge4; omega
            omega
          cases hs' with
          | zwBase => rw [hkf1] at hdr0; norm_num at hdr0
          | @step _ m1 kf2 dr2 s2 hs2 =>
              have hm1_0 : m1 = 0 := by omega
              have hkf2_0 : kf2 = 0 := by omega
              subst hm1_0
              cases hs2 with
              | step _ _ _ _ => omega
              | zwBase =>
                  subst hkf2_0
                  rw [show pushZerosL (3 * 0 + 1) ((.W01, 0) :: pushZerosL (3 * 0) [(.Z00, 0),
                    (.W01, 0)]) =
                    [(.W001, 0), (.Z00, 0), (.W01, 0)] by rfl]
                  exact okBr_one_zw_1b (by omega)
        · rcases inPool_mrg_anc (pk := .zw) trivial hs' with ⟨hm_s, ha_s⟩
          exact okBr_one_push3k2_w01_of_al0 hm_s ha_s (by omega)
            (grow_al0_of_br1 (Or.inr (Or.inr (Or.inl rfl))) hs' (by omega) (by omega))
    · have hM1eq : M = k + 1 := by omega
      have hk3 : 3 ≤ k := by
        by_contra hlt
        cases k with
        | zero => omega
        | succ k' =>
            cases k' with
            | zero => simp [hM1eq] at h3c hclt; omega
            | succ k'' =>
                cases k'' with
                | zero => simp [hM1eq] at h3c hclt; omega
                | succ k''' => omega
      set k1 := k - 1
      have hk_eq : k = k1 + 1 := by omega
      have hrew : pushZerosL (3 * k + 2) [(.W01, 0)] =
          pushZerosL (3 * k1) [(.Z00, 0), (.Z00, 0), (.W001, 0)] := by
        rw [show 3 * k + 2 = 3 * k1 + 5 by omega,
          pushZerosL_add (3 * k1) 5 hm0 ha0 (fun hc => nomatch hc)]; rfl
      rw [hrew]
      have h2M4k : 2 ^ M = 4 * 2 ^ k1 := by
        rw [show M = 2 + k1 by omega, Nat.pow_add 2 2 k1]
      have h2k1_4 : 4 ≤ 2 ^ k1 := calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) (by omega)
      apply inPool_descent (pk := .zzw0) trivial hM2 (c - 4) (k0 := 0) le_rfl (InPool.zzw0Base k1)
        (by omega) (by omega) (by simp only [Nat.pow_zero, Nat.one_mul]; omega) (by omega)
      intro kc kf' dr' sub c_hit hs' hc' hsum heq
      simp only [Nat.pow_zero, Nat.one_mul] at heq
      have hdr4 := inPool_dr_mod4 hs'
      have hc_hit1 : c_hit = 1 := by
        have hdiv4_1 : 4 ∣ 4 * 2 ^ kc := ⟨2 ^ kc, rfl⟩
        have hdiv4_2 : 4 ∣ 2 ^ (kc + 1) * dr' := by
          obtain ⟨q, hq⟩ : ∃ q, dr' = 4 * q := ⟨dr' / 4, by omega⟩
          rw [hq]; exact ⟨2 ^ (kc + 1) * q, by ring⟩
        have hdiv4_3 : 4 ∣ 4 * (2 ^ k1 - 1) := ⟨2 ^ k1 - 1, rfl⟩
        omega
      subst hc_hit1
      have hpkc := pow2_pos_le kc
      have hpow_M : 2 ^ M = 8 * 2 ^ (kc + kf') := by
        rw [show M = 3 + (kc + kf') by omega, Nat.pow_add 2 3 _]
      by_cases hkf0 : kf' = 0
      · subst hkf0; simp only [Nat.add_zero] at hpow_M; omega
      · by_cases hkf1 : kf' = 1
        · have hpow16 : 2 ^ M = 16 * 2 ^ kc := by
            rw [show M = 4 + kc by omega, Nat.pow_add 2 4 kc]
          have hdr0 : dr' = 0 := by
            by_contra hne
            have hdr_ge4 : 4 ≤ dr' := by omega
            have hmul : 8 * 2 ^ kc ≤ 2 ^ (kc + 1) * dr' := by
              rw [Nat.pow_succ']
              have := Nat.mul_le_mul_left (2 * 2 ^ kc) hdr_ge4; omega
            omega
          cases hs' with
          | zzw0Base => rw [hkf1] at hdr0; norm_num at hdr0
          | @step _ m1 kf2 dr2 s2 hs2 =>
              have hm1_0 : m1 = 0 := by omega
              have hkf2_0 : kf2 = 0 := by omega
              subst hm1_0
              cases hs2 with
              | step _ _ _ _ => omega
              | zzw0Base =>
                  subst hkf2_0
                  rw [show pushZerosL (3 * 0 + 1) ((.W01, 0) :: pushZerosL (3 * 0) [(.Z00, 0),
                    (.Z00, 0), (.W001, 0)]) =
                    [(.W001, 0), (.Z00, 0), (.Z00, 0), (.W001, 0)] by rfl]
                  exact okBr_one_zzw0_1b (by omega)
        · rcases inPool_mrg_anc (pk := .zzw0) trivial hs' with ⟨hm_s, ha_s⟩
          exact okBr_one_push3k2_w01_of_al0 hm_s ha_s (by omega)
            (grow_al0_of_br1 (Or.inr (Or.inr (Or.inr rfl))) hs' (by omega) (by omega))

private theorem okAll2Core_step {k c M : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1) (hM2 : 2 ≤ M)
    (hcore : okAll2Core k c (2 * M + 1) = true) :
    okBr c (2 * M + 1) (pushZerosL (3 * k + 2) [(.W01, 0)]) 2 = true := by
  simp only [okAll2Core, Bool.and_eq_true, decide_eq_true_eq,
    show (2 * M + 1 - 1) / 2 = M by omega] at hcore
  rcases hcore with ⟨⟨hkb, _⟩, hsum⟩
  have hpk := pow2_pos_le k
  have hMk2 : k + 2 ≤ M := by
    by_contra hlt
    have hMeq : M = k + 1 := by omega
    rw [hMeq, Nat.pow_succ'] at hsum; omega
  by_cases hc1eq : c = 1
  · subst hc1eq
    exact okBr_mono (by decide : 1 ≤ 2) (okBr_one_inPool_nil InPool.nil hMk2)
  · by_cases hc3eq : c = 3
    · subst hc3eq
      exact okBr_mono (by decide : 0 ≤ 2) (okBr_three_inPool_nil InPool.nil hMk2)
    · have hc5 : 5 ≤ c := by omega
      have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
      have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
      have hp := peelZeroL_pushZerosL_succ (3 * k + 1) hm0 ha0 (fun hc => nomatch hc)
      rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
      rw [okBr_ge5_eq_okDl hc5 hcodd (by omega) (by omega) (congrArg Prod.fst hp),
        congrArg Prod.snd hp]
      have hStep : InPool .nil (k + 1) (4 * (2 ^ k - 1)) (pushZerosL (3 * k + 1) [(.W01, 0)]) := by
        simpa [Nat.add_zero] using InPool.step k 0 0 InPool.nil
      by_cases hgt : 4 * (2 ^ k - 1) < c - 4
      · apply okDl_drain_inPool (pk := .nil) trivial 0 (c - 4) (2 * M + 1) 2 hStep
          (by simp only [Nat.pow_zero, Nat.one_mul]; omega) (by omega) (by omega) (by omega) (by
            omega)
        simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, poolBase]
        have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        exact okDl_nil_core0 (by omega) (by omega) hM2 (by omega) (by rw [hpow1]; omega)
      · apply inPool_descent (pk := .nil) trivial hM2 (c - 4) (k0 := 0) le_rfl hStep
          (by omega) (by omega) (by simp only [Nat.pow_zero, Nat.one_mul]; omega) (by omega)
        intro kc kf' dr' sub c_hit hs' hc' hsum_k _
        rcases hc' with rfl | rfl
        · exact okBr_one_inPool_nil hs' (by omega)
        · exact okBr_mono (by decide : 0 ≤ 1) (okBr_three_inPool_nil hs' (by omega))

private theorem okCoreMod2_step {k c M : ℕ}
    (hc1 : 1 ≤ c) (hcodd : c % 2 = 1)
    (hcore : okCoreMod2 k c (2 * M + 1) = true) :
    okBr c (2 * M + 1) (pushZerosL (3 * k + 4) [(.W01, 0)]) 2 = true := by
  simp only [okCoreMod2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    show (2 * M + 1 - 1) / 2 = M by omega] at hcore
  rcases hcore with ⟨⟨⟨hM3, hkM2⟩, hhi⟩, hdisj⟩
  have hpk := pow2_pos_le k
  have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
  have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
  have h2M4 : 4 * 2 ^ k ≤ 2 ^ M := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 2 ≤ M by omega)
    rw [show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k] at this; exact this
  by_cases hc1eq : c = 1
  · subst hc1eq
    have hcasesM : M = k + 2 ∨ k + 5 ≤ M := by
      rcases hdisj with ((h1 | h2) | ⟨_, hm16⟩) | ⟨_, hm32 | ⟨_, hg⟩⟩
      · left
        by_contra hne
        have h2M8 : 8 * 2 ^ k ≤ 2 ^ M := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 3 ≤ M by omega)
          rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k] at this; exact this
        omega
      · right
        by_contra hlt
        have hMle4 : M ≤ k + 4 := by omega
        have h2Mle : 2 ^ M ≤ 16 * 2 ^ k := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) hMle4
          rw [show k + 4 = 4 + k by omega, Nat.pow_add 2 4 k] at this; exact this
        omega
      · rcases hm16 with h | h <;> omega
      · omega
      · rcases hg with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
    rw [okBr_one_eq_okDl M _ 2 (by omega)]
    rcases hcasesM with hMeq2 | hMk5
    · subst hMeq2
      have h2M4eq : 2 ^ (k + 2) = 4 * 2 ^ k := by
        rw [show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
      have hrew : pushZerosL (3 * k + 4) [(.W01, 0)] =
          pushZerosL (3 * k) [(.Z00, 0), (.Z00, 0), (.W01, 0)] := by
        rw [pushZerosL_add (3 * k) 4 hm0 ha0 (fun hc => nomatch hc)]; rfl
      rw [hrew]
      have hmZ : MergedRunFrames specL [(.Z00, 0), (.Z00, 0), (.W01, 0)] :=
        mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl hm0)
      have haZ : AnchoredFrames specL [(.Z00, 0), (.Z00, 0), (.W01, 0)] :=
        anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.Z00, 0), (.W01, 0)]) (fun hc =>
          nomatch hc)
          (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc =>
            nomatch hc) ha0)
      apply okDl_drain_3k k 0 (2 ^ (k + 2) - 1) (2 * (k + 2) + 1) _ 2 hmZ haZ
        (fun hc => nomatch hc) (by simp only [Nat.pow_zero, Nat.mul_one]; rw [h2M4eq]; omega)
        (by rw [h2M4eq]; omega) (by omega) (by omega) (by omega)
      simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one,
        show 2 ^ (k + 2) - 1 - 4 * (2 ^ k - 1) = 3 by rw [h2M4eq]; omega]
      apply okDl_z00_hit0 (Or.inr rfl) (by omega) (by omega) (by omega) rfl
      dsimp only [peelZeroL, bumpZeroL, pushW001, pushRun]
      have hmW : MergedRunFrames specL [(.W01, 0), (.W001, 0)] :=
        mergedRunFrames_cons_fixed rfl (mrgL_pushW001 0 mrgL_nil)
      have haW : AnchoredFrames specL [(.W01, 0), (.W001, 0)] :=
        ancL_nz (by decide) 0 (ancL_pushW001 0 (L := []) trivial)
      rw [okBr_three_to_okDl k (k + 2) 1 hmW haW (fun hc => nomatch hc) (by omega)]
      have h2M8eq : 2 ^ (k + 2 + 1) = 8 * 2 ^ k := by
        rw [show k + 2 + 1 = 3 + k by omega, Nat.pow_add 2 3 k]
      apply okDl_drain_3k k 0 (2 ^ (k + 2 + 1) - 3) (2 * (k + 2 + 1) + 1) _ 1 hmW haW
        (fun hc => nomatch hc) (by simp only [Nat.pow_zero, Nat.mul_one]; rw [h2M8eq]; omega)
        (by rw [h2M8eq]; omega) (by omega) (by omega) (by omega)
      simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      set c_w := 2 ^ (k + 2 + 1) - 3 - 4 * (2 ^ k - 1)
      have hcw_eq : c_w = 4 * 2 ^ k + 1 := by dsimp only [c_w]; rw [h2M8eq]; omega
      have hbad := guard_dl_false (c := c_w) (b := 2 * (k + 2 + 1) + 1)
        (by omega) (by omega) (by omega) (by omega)
      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)]
      simp only [peelZeroL, peelW001, bumpZeroL, one_ne_zero, ite_true, ite_false]
      set q := (3 * k + 5) / 2
      have hq2 : 2 ≤ q := by omega
      have h2q4 : 4 ≤ 2 ^ q := calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq2
      have h2q_ev : 2 ∣ 2 ^ q := by
        rw [show q = (q - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (q - 1), rfl⟩
      have hpowMq : 2 ^ (k + 3 + q) = 2 ^ q * 2 ^ (k + 3) := by rw [Nat.add_comm, Nat.pow_add]
      have hcn_ge3 : 3 ≤ 2 ^ q * c_w - 1 := by
        have := Nat.mul_le_mul h2q4 (show 1 ≤ c_w by omega); omega
      have hcn_odd : (2 ^ q * c_w - 1) % 2 = 1 := by
        rcases h2q_ev with ⟨t, ht⟩
        have : 1 ≤ t * c_w := by nlinarith
        rw [ht, Nat.mul_assoc]; omega
      have hcn_lt : 2 ^ q * c_w - 1 < 2 ^ (k + 3 + q) := by
        have := Nat.mul_lt_mul_of_pos_left (show c_w < 2 ^ (k + 3) by
          rw [show k + 3 = k + 2 + 1 by omega, h2M8eq]; omega)
          (by omega : 0 < 2 ^ q)
        rw [← hpowMq] at this; omega
      have hP32 : 32 ≤ 2 ^ (k + 3 + q) := calc 32 = 2 ^ 5 := rfl
        _ ≤ 2 ^ (k + 3 + q) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show 2 * (k + 2 + 1) + 1 + 2 * q = 2 * (k + 3 + q) + 1 by omega]
      clear h2q_ev hpowMq hbad hcw_eq h2M8eq
      by_cases hodd : (3 * k + 5) % 2 = 1
      · rw [ite_eq_left hodd]; clear hodd
        exact okDl_nil_core0 (k := 0) (by omega) hcn_odd (by omega) (by omega) (by
          clear hcn_odd; omega)
      · rw [ite_eq_right hodd]; clear hodd
        rw [okAl0E_nil_of_gt1 hcn_ge3 hcn_odd (by omega) (mod2_2n1 _)]
        exact okDl_nil_core0 (k := 0) (by omega) (odd_sub2 hcn_ge3 hcn_odd) (by omega) (by
          omega) (by clear hcn_odd; omega)
    · have h2M32 : 32 * 2 ^ k ≤ 2 ^ M := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hMk5
        rw [show k + 5 = 5 + k by omega, Nat.pow_add 2 5 k] at this; exact this
      have h2M_ev : 2 ∣ 2 ^ M := by
        rw [show M = (M - 1) + 1 by omega, Nat.pow_succ']; exact ⟨2 ^ (M - 1), rfl⟩
      have hodd0 : (2 ^ M - 1) % 2 = 1 := by rcases h2M_ev with ⟨t, ht⟩; rw [ht]; omega
      rw [show 3 * k + 4 = 3 * (k + 1) + 1 by omega, push3m1_w01_rew (k + 1) []]
      dsimp only [pushW001, pushRun]
      have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
      have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
      apply okDl_drain_3k (k + 1) 0 (2 ^ M - 1) (2 * M + 1) [(.W001, 0)] 2
        (mrgL_pushW001 0 mrgL_nil) (ancL_pushW001 0 (L := []) trivial) (fun hc => nomatch hc)
        (by simp only [Nat.pow_zero, Nat.mul_one]; rw [hpow1]; omega)
        hodd0 (by omega) (by omega) (by omega)
      simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      rw [okDl_w001_step (by rw [hpow1]; omega) (by rw [hpow1]; omega) (by omega) (by omega),
        show 3 * (k + 1) + 3 * 0 + 3 = 3 * (k + 2) by omega]
      exact okDl_nil_core0 (by rw [hpow1]; omega) (by rw [hpow1]; omega) (by omega) (by omega)
        (by rw [hpow1, hpow2]; omega)
  · by_cases hc3eq : c = 3
    · subst hc3eq
      have hrew : pushZerosL (3 * k + 4) [(.W01, 0)] =
          pushZerosL (3 * k + 2) [(.Z00, 0), (.W01, 0)] := by
        rw [show 3 * k + 4 = (3 * k + 2) + 2 by omega,
          pushZerosL_add (3 * k + 2) 2 hm0 ha0 (fun hc => nomatch hc)]; rfl
      rw [hrew]
      have hmZ : MergedRunFrames specL [(.Z00, 0), (.W01, 0)] := mergedRunFrames_cons_fixed rfl hm0
      have haZ : AnchoredFrames specL [(.Z00, 0), (.W01, 0)] :=
        anchoredFrames_cons_of_ne_nil (TokL.Z00, 0) (xs := [(.W01, 0)]) (fun hc => nomatch hc) ha0
      rw [okBr_three_to_okDl k M 2 hmZ haZ (fun hc => nomatch hc) (by omega)]
      have h2M1 : 2 ^ (M + 1) = 2 * 2 ^ M := Nat.pow_succ'
      apply okDl_drain_3k k 0 (2 ^ (M + 1) - 3) (2 * (M + 1) + 1) _ 2 hmZ haZ
        (fun hc => nomatch hc) (by simp only [Nat.pow_zero, Nat.mul_one]; rw [h2M1]; omega)
        (by rw [h2M1]; omega) (by omega) (by omega) (by omega)
      simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      exact okDl_zw_base (by rw [h2M1]; omega) (by rw [h2M1]; omega)
        (by rw [h2M1]; omega) (by omega) (by omega)
    · have hc5 : 5 ≤ c := by omega
      -- Handle the 3 concrete b = 19 ground cases first
      by_cases hgr : (2 * M + 1 = 19 ∧ (((k = 2 ∧ c = 299) ∨ (k = 4 ∧ c = 267))
        ∨ (k = 6 ∧ c = 139)))
      · rcases hgr with ⟨hM9, (⟨hk, hc⟩ | ⟨hk, hc⟩) | ⟨hk, hc⟩⟩
        · subst hk; subst hc
          have hM : M = 9 := by omega
          subst hM
          rw [show (2 * 9 + 1 : ℕ) = 19 by decide, show 3 * 2 + 4 = 10 by decide,
            okBr_ge5_eq_okDl (by decide) (by decide) (by decide) (by decide)
              (rfl : (peelZeroL (pushZerosL 10 [(.W01, 0)])).1 = 0),
            show (peelZeroL (pushZerosL 10 [(.W01, 0)])).2 = pushZerosL (3 * 3) [(.W01, 0)] by rfl]
          apply okDl_drain_3k 3 0 (299 - 4) 19 [(.W01, 0)] 2 hm0 ha0 (fun hc => nomatch hc)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [okDl_w01_nil_eq (by decide) (by decide) (by decide) (by decide)]
          exact okDl_empty_core (by decide) (by decide) (by decide) (by decide) (by decide)
        · subst hk; subst hc
          have hM : M = 9 := by omega
          subst hM
          rw [show (2 * 9 + 1 : ℕ) = 19 by decide, show 3 * 4 + 4 = 16 by decide,
            okBr_ge5_eq_okDl (by decide) (by decide) (by decide) (by decide)
              (rfl : (peelZeroL (pushZerosL 16 [(.W01, 0)])).1 = 0),
            show (peelZeroL (pushZerosL 16 [(.W01, 0)])).2 = pushZerosL (3 * 5) [(.W01, 0)] by rfl]
          apply okDl_drain_3k 5 0 (267 - 4) 19 [(.W01, 0)] 2 hm0 ha0 (fun hc => nomatch hc)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [okDl_w01_nil_eq (by decide) (by decide) (by decide) (by decide)]
          exact okDl_empty_core (by decide) (by decide) (by decide) (by decide) (by decide)
        · subst hk; subst hc
          have hM : M = 9 := by omega
          subst hM
          rw [show (2 * 9 + 1 : ℕ) = 19 by decide, show 3 * 6 + 4 = 22 by decide,
            okBr_ge5_eq_okDl (by decide) (by decide) (by decide) (by decide)
              (rfl : (peelZeroL (pushZerosL 22 [(.W01, 0)])).1 = 0)]
          have hmL5 : MergedRunFrames specL (pushZerosL 6 [(.W01, 0)]) := mrgL_pushZerosL 6 hm0
          have haL5 : AnchoredFrames specL (pushZerosL 6 [(.W01, 0)]) :=
            ancL_pushZerosL 6 (fun hc => nomatch hc) ha0
          rw [show (peelZeroL (pushZerosL 22 [(.W01, 0)])).2 =
            pushZerosL (3 * 5) (pushZerosL 6 [(.W01, 0)]) by rfl]
          apply okDl_drain_3k 5 0 (139 - 4) 19 (pushZerosL 6 [(.W01, 0)]) 2 hmL5 haL5
            (fun hc => nomatch hc) (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [show 3 * (0 + 5) = 3 * 5 by decide,
            show 139 - 4 - 4 * 2 ^ 0 * (2 ^ 5 - 1) = 11 by decide,
            show pushZerosL 6 [(.W01, 0)] = [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] by rfl]
          apply okDl_z00_drain0 (k := 5) (by decide) (by decide) (by decide) (by decide) (by
            decide) rfl
          rw [show pushZerosL (3 * 5 + 1) ((.W01, 0) :: (peelZeroL [(.Z00, 0), (.Z00, 0),
            (.W01, 0)]).2) =
            [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
              (.W01, 0), (.Z00, 0), (.W001, 0)] by rfl]
          apply okDl_z00_drain0 (k := 0) (by decide) (by decide) (by decide) (by decide) (by
            decide) rfl
          rw [show pushZerosL (3 * 0 + 1) ((.W01, 0) :: (peelZeroL [(.Z00, 0), (.Z00, 0), (.Z00, 0),
            (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.Z00, 0), (.W001, 0)]).2) =
            [(.W001, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
              (.W001, 0), (.Z00, 0), (.W001, 0)] by rfl]
          rw [okDl_w001_step (by decide) (by decide) (by decide) (by decide),
            okDl_eq, ite_eq_right (by decide)]
          dsimp only
          rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
            ite_eq_left (by decide)]
          have hm_b : MergedRunFrames specL [(.W01, 0), (.Z00, 0), (.W001, 0)] :=
            mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl
              (mrgL_pushW001 0 mrgL_nil))
          have ha_b : AnchoredFrames specL [(.W01, 0), (.Z00, 0), (.W001, 0)] :=
            ancL_nz (t := .W01) (by decide) 0 (anchoredFrames_cons_of_ne_nil (TokL.Z00, 0)
              (xs := [(.W001, 0)]) (fun hc => nomatch hc) (ancL_nz (t := .W001) (by
                decide) 0 trivial))
          have hm_sub : MergedRunFrames specL (pushZerosL 10 [(.W01, 0), (.Z00, 0), (.W001, 0)]) :=
            mrgL_pushZerosL 10 hm_b
          have ha_sub : AnchoredFrames specL (pushZerosL 10 [(.W01, 0), (.Z00, 0), (.W001, 0)]) :=
            ancL_pushZerosL 10 (fun hc => nomatch hc) ha_b
          have hm_sub2 : MergedRunFrames specL ((.W01, 0) :: pushZerosL 10 [(.W01, 0), (.Z00, 0),
            (.W001, 0)]) :=
            mergedRunFrames_cons_fixed rfl hm_sub
          have ha_sub2 : AnchoredFrames specL ((.W01, 0) :: pushZerosL 10 [(.W01, 0), (.Z00, 0),
            (.W001, 0)]) :=
            ancL_nz (t := .W01) (by decide) 0 ha_sub
          rw [show 11 - 4 - 4 = 3 by decide, show 2 - 1 = 1 by decide,
            show 0 + 3 * 0 + 3 + 2 = 3 * 1 + 2 by decide, show (19 : ℕ) = 2 * 9 + 1 by decide,
            show (peelZeroL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0),
              (.Z00, 0), (.W001, 0)]).2 =
              pushZerosL 10 [(.W01, 0), (.Z00, 0), (.W001, 0)] by rfl,
            okBr_three_to_okDl 1 9 1 hm_sub2 ha_sub2 (fun hc => nomatch hc) (by decide),
            show 2 ^ (9 + 1) - 3 = 1021 by decide, show 2 * (9 + 1) + 1 = 21 by decide]
          apply okDl_drain_3k 1 0 1021 21 ((.W01, 0) :: pushZerosL 10 [(.W01, 0), (.Z00, 0),
            (.W001, 0)]) 1
            hm_sub2 ha_sub2 (fun hc => nomatch hc) (by decide) (by decide) (by decide) (by
              decide) (by decide)
          rw [show 3 * (0 + 1) = 3 by decide, show 1021 - 4 * 2 ^ 0 * (2 ^ 1 - 1) = 1017 by decide,
            okDl_eq, ite_eq_right (by decide)]
          dsimp only
          rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
            show 3 + 5 = 8 by decide,
            show (peelZeroL (peelZeroL (peelZeroL (pushZerosL 10 [(.W01, 0), (.Z00, 0),
              (.W001, 0)])).2).2).2 =
              [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.W001, 0)] by rfl,
            okDl_eq, ite_eq_right (by decide)]
          dsimp only
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
            ite_eq_left (by decide)]
          have hm_sub3 : MergedRunFrames specL ((.W01, 0) :: pushZerosL 4 [(.W01, 0), (.Z00, 0),
            (.W001, 0)]) :=
            mergedRunFrames_cons_fixed rfl (mrgL_pushZerosL 4 hm_b)
          have ha_sub3 : AnchoredFrames specL ((.W01, 0) :: pushZerosL 4 [(.W01, 0), (.Z00, 0),
            (.W001, 0)]) :=
            ancL_nz (t := .W01) (by decide) 0 (ancL_pushZerosL 4 (fun hc => nomatch hc) ha_b)
          rw [show 1017 - 4 = 1013 by decide, show 8 + 1 = 3 * 3 by decide,
            show (peelZeroL [(.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0), (.W001, 0)]).2 =
              pushZerosL 4 [(.W01, 0), (.Z00, 0), (.W001, 0)] by rfl]
          apply okDl_drain_3k 3 0 1013 21 ((.W01, 0) :: pushZerosL 4 [(.W01, 0), (.Z00, 0),
            (.W001, 0)]) 1
            hm_sub3 ha_sub3 (fun hc => nomatch hc) (by decide) (by decide) (by decide) (by
              decide) (by decide)
          rw [show 3 * (0 + 3) = 9 by decide, show 1013 - 4 * 2 ^ 0 * (2 ^ 3 - 1) = 985 by decide,
            okDl_eq, ite_eq_right (by decide)]
          dsimp only
          rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
            show 9 + 5 = 14 by decide,
            show (peelZeroL (peelZeroL (peelZeroL (pushZerosL 4 [(.W01, 0), (.Z00, 0),
              (.W001, 0)])).2).2).2 =
              [(.W001, 0), (.Z00, 0), (.W001, 0)] by rfl,
            okDl_w001_step (by decide) (by decide) (by decide) (by decide),
            show 14 + 3 * 0 + 3 = 17 by decide,
            okDl_eq, ite_eq_right (by decide)]
          dsimp only
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
            ite_eq_left (by decide)]
          have hm_sub4 : MergedRunFrames specL [(.W01, 0), (.W01, 0)] :=
            mergedRunFrames_cons_fixed rfl hm0
          have ha_sub4 : AnchoredFrames specL [(.W01, 0), (.W01, 0)] := ancL_nz (t := .W01) (by
            decide) 0 ha0
          rw [show 985 - 4 = 981 by decide, show 17 + 1 = 3 * 6 by decide,
            show ((.W01, 0) :: (peelZeroL [(.W001, 0)]).2) = [(.W01, 0), (.W01, 0)] by rfl]
          apply okDl_drain_3k 6 0 981 21 [(.W01, 0), (.W01, 0)] 1
            hm_sub4 ha_sub4 (fun hc => nomatch hc) (by decide) (by decide) (by decide) (by
              decide) (by decide)
          rw [show 3 * (0 + 6) = 18 by decide, show 981 - 4 * 2 ^ 0 * (2 ^ 6 - 1) = 729 by decide,
            okDl_eq, ite_eq_right (by decide)]
          dsimp only
          rw [ite_eq_left (by decide)]
      · have hdisj' : (2 * 2 ^ M < 3 * c + 8 * 2 ^ k ∨ 2 * (3 * c + 8 * 2 ^ k) < 2 ^ M) ∨
            (1 ≤ k ∧ (c % 16 = 9 ∨ c % 16 = 15)) ∨ (2 ≤ k ∧ c % 32 = 27) := by
          rcases hdisj with ((h1 | h2) | h3) | ⟨hk2, hm32 | ⟨hM19, hg⟩⟩
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr ⟨hk2, hm32⟩)
          · exact absurd ⟨hM19, hg⟩ hgr
        have hp := peelZeroL_pushZerosL_succ (3 * (k + 1)) hm0 ha0 (fun hc => nomatch hc)
        rw [show 3 * k + 4 = 3 * (k + 1) + 1 by omega]
        rw [okBr_ge5_eq_okDl hc5 hcodd (by omega) (by omega) (congrArg Prod.fst hp),
          congrArg Prod.snd hp]
        have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        by_cases hgt : 8 * 2 ^ k < c
        · have hMk4 : k + 4 ≤ M := by
            by_contra hlt
            have h2Mle : 2 ^ M ≤ 8 * 2 ^ k := by
              have := Nat.pow_le_pow_right (n := 2) (by decide) (show M ≤ k + 3 by omega)
              rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k] at this; exact this
            omega
          apply okDl_drain_3k (k + 1) 0 (c - 4) (2 * M + 1) [(.W01, 0)] 2 hm0 ha0
            (fun hc => nomatch hc) (by simp only [Nat.pow_zero, Nat.mul_one]; rw [hpow1]; omega)
            (by omega) (by omega) (by omega) (by omega)
          simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one,
            show c - 4 - 4 * (2 ^ (k + 1) - 1) = c - 8 * 2 ^ k by rw [hpow1]; omega]
          rw [okDl_w01_nil_eq (by omega) (by omega) (by omega) (by omega),
            show 3 * (k + 1) + 5 = 3 * (k + 2) + 2 by omega]
          apply okDl_empty_core (by omega) (by omega) (by omega) (by omega)
          dsimp only [okEmptyCore]
          rw [ite_eq_right (by omega : ¬ (3 * (k + 2) + 2) % 3 = 0),
            ite_eq_right (by omega : ¬ (3 * (k + 2) + 2) % 3 = 1),
            show (3 * (k + 2) + 2) / 3 = k + 2 by omega]
          simp only [okCoreMod2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            show (2 * M + 1 - 1) / 2 = M by omega]
          have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
            rw [show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
          have hs_inv : 3 * (c - 8 * 2 ^ k) + 8 * 2 ^ (k + 2) = 3 * c + 8 * 2 ^ k := by
            rw [hpow2]; omega
          refine ⟨⟨⟨by omega, by omega⟩, by rw [hs_inv]; exact hhi⟩, ?_⟩
          rcases hdisj' with (h1 | h2) | ⟨hk1, hm16⟩ | ⟨hk2, hm32⟩
          · exact Or.inl (Or.inl (Or.inl (by rw [hs_inv]; exact h1)))
          · exact Or.inl (Or.inl (Or.inr (by rw [hs_inv]; exact h2)))
          · have h16div : 16 ∣ 8 * 2 ^ k := by
              rw [show k = 1 + (k - 1) by omega, Nat.pow_add 2 1 _]; exact ⟨2 ^ (k - 1), by ring⟩
            exact Or.inl (Or.inr ⟨by omega, by rcases h16div with ⟨t, ht⟩; omega⟩)
          · have h32div : 32 ∣ 8 * 2 ^ k := by
              rw [show k = 2 + (k - 2) by omega, Nat.pow_add 2 2 _]; exact ⟨2 ^ (k - 2), by ring⟩
            exact Or.inr ⟨by omega, Or.inl (by rcases h32div with ⟨t, ht⟩; omega)⟩
        · apply inPool_descent (pk := .w01) trivial (by omega : 2 ≤ M) (c - 4) (k0 := 0) le_rfl
            (InPool.w01Base (k + 1)) (by omega) (by omega)
            (by simp only [Nat.pow_zero, Nat.one_mul]; rw [hpow1]; omega) (by omega)
          intro kc kf' dr' sub c_hit hs' hc' hsum heq
          simp only [Nat.pow_zero, Nat.one_mul] at heq
          have heq2 : c + 4 * 2 ^ kc + 2 ^ (kc + 1) * dr' = c_hit + 8 * 2 ^ k := by
            rw [hpow1] at heq; omega
          rcases hc' with rfl | rfl
          · have hkc3 : kc + 3 ≤ M := by
              by_cases hkf0 : kf' = 0
              · have hkc_eq : kc = k := by omega
                subst hkc_eq
                by_contra hlt
                have hMeq : M = kc + 2 := by omega
                have h2M4eq : 2 ^ M = 4 * 2 ^ kc := by
                  rw [hMeq, show kc + 2 = 2 + kc by omega, Nat.pow_add 2 2 kc]
                have hdr0 : dr' = 0 := by
                  cases hs' with
                  | w01Base => subst hkf0; rfl
                  | step _ _ _ _ => omega
                subst hdr0
                omega
              · omega
            exact okBr_mono (by decide : 0 ≤ 1) (okBr_one_inPool_w01 hs' hkc3 (by omega))
          · apply okBr_mono (by decide : 0 ≤ 1)
            apply okBr_three_inPool_w01 hs' (by omega)
            intro hM4
            have h2M16 : 2 ^ M = 16 * 2 ^ k := by
              rw [show M = 4 + k by omega, Nat.pow_add 2 4 k]
            have hdr4 := inPool_dr_mod4 hs'
            obtain ⟨q, hq⟩ : ∃ q, dr' = 4 * q := ⟨dr' / 4, by omega⟩
            rcases hdisj' with (h1 | h2) | ⟨hk1, hm16⟩ | ⟨hk2, hm32⟩
            · omega
            · omega
            · have h16k : 16 ∣ 8 * 2 ^ k := by
                rw [show k = 1 + (k - 1) by omega, Nat.pow_add 2 1 _]; exact ⟨2 ^ (k - 1), by ring⟩
              rcases h16k with ⟨tk, htk⟩
              rcases kc with _ | _ | kc2
              · simp only [Nat.pow_zero] at heq2; rw [hq, htk] at heq2; omega
              · simp only [show (2 : ℕ) ^ 2 = 4 by decide] at heq2
                rw [hq, htk] at heq2; omega
              · have h16_1 : 16 ∣ 4 * 2 ^ (kc2 + 2) := by
                  rw [show kc2 + 2 = 2 + kc2 by omega, Nat.pow_add 2 2 kc2]; exact ⟨2 ^ kc2, by
                    ring⟩
                have h16_2 : 16 ∣ 2 ^ (kc2 + 2 + 1) * dr' := by
                  rw [show kc2 + 2 + 1 = 3 + kc2 by omega, Nat.pow_add 2 3 kc2, hq]
                  exact ⟨2 * 2 ^ kc2 * q, by ring⟩
                rcases h16_1 with ⟨t1, ht1⟩; rcases h16_2 with ⟨t2, ht2⟩
                rw [ht1, ht2, htk] at heq2; omega
            · have h32k : 32 ∣ 8 * 2 ^ k := by
                rw [show k = 2 + (k - 2) by omega, Nat.pow_add 2 2 _]; exact ⟨2 ^ (k - 2), by ring⟩
              rcases h32k with ⟨tk, htk⟩
              rcases kc with _ | _ | kc2
              · simp only [Nat.pow_zero] at heq2; rw [hq, htk] at heq2; omega
              · simp only [show (2 : ℕ) ^ 2 = 4 by decide] at heq2
                rw [hq, htk] at heq2; omega
              · have h16_1 : 16 ∣ 4 * 2 ^ (kc2 + 2) := by
                  rw [show kc2 + 2 = 2 + kc2 by omega, Nat.pow_add 2 2 kc2]; exact ⟨2 ^ kc2, by
                    ring⟩
                have h16_2 : 16 ∣ 2 ^ (kc2 + 2 + 1) * dr' := by
                  rw [show kc2 + 2 + 1 = 3 + kc2 by omega, Nat.pow_add 2 3 kc2, hq]
                  exact ⟨2 * 2 ^ kc2 * q, by ring⟩
                rcases h16_1 with ⟨t1, ht1⟩; rcases h16_2 with ⟨t2, ht2⟩
                rw [ht1, ht2, htk] at heq2; omega

private theorem empty_L_bounce {dR c b : ℕ}
    (hb_odd : b % 2 = 1) (hb5 : 5 ≤ b)
    (hc_odd : c % 2 = 1) (hc1 : 1 ≤ c) (hc_lt : c < 2 ^ ((b - 1) / 2))
    (hok : okDl dR c b [] 3 = true) :
    okBr c b (pushZerosL (dR + 2) [(.W01, 0)]) 3 = true := by
  have hbad := guard_dl_false hc1 hc_odd hb5 hb_odd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
  dsimp only at hok
  set M := (b - 1) / 2
  have hb_eq : b = 2 * M + 1 := by omega
  have hM2 : 2 ≤ M := by omega
  by_cases hcore : okEmptyCore dR c b = true
  · dsimp only [okEmptyCore] at hcore
    by_cases hm0 : dR % 3 = 0
    · rw [ite_eq_left hm0] at hcore
      rw [show dR + 2 = 3 * (dR / 3) + 2 by omega, hb_eq]
      rw [hb_eq] at hcore
      exact okBr_mono (by decide : 2 ≤ 3) (okAll2Core_step hc1 hc_odd hM2 hcore)
    · rw [ite_eq_right hm0] at hcore
      by_cases hm1 : dR % 3 = 1
      · rw [ite_eq_left hm1] at hcore
        rw [show dR + 2 = 3 * (dR / 3) + 3 by omega, hb_eq]
        rw [hb_eq] at hcore
        exact okBr_mono (by decide : 1 ≤ 3) (okCoreMod1_step hc1 hc_odd hc_lt hM2 hcore)
      · rw [ite_eq_right hm1] at hcore
        rw [show dR + 2 = 3 * (dR / 3) + 4 by omega, hb_eq]
        rw [hb_eq] at hcore
        exact okBr_mono (by decide : 2 ≤ 3) (okCoreMod2_step hc1 hc_odd hcore)
  · rw [ite_eq_right hcore] at hok
    by_cases hc13 : (1 ≤ 3 && (c = 1 || c = 3) && decide (2 * (dR / 3) + 3 ≤ b)) = true
    · rw [ite_eq_left hc13] at hok
      exact okBr_mono (by decide : 2 ≤ 3) hok
    · rw [ite_eq_right hc13] at hok
      by_cases hc5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
      · rw [ite_eq_left hc5] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
        have hdl := okDlC_false_le_okDl hok
        have hm0 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
        have ha0 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
        have hp := peelZeroL_pushZerosL_succ (dR + 1) hm0 ha0 (fun hc => nomatch hc)
        rw [show dR + 2 = (dR + 1) + 1 by omega,
          okBr_ge5_eq_okDl hc5.1 hc_odd hb5 hb_odd (congrArg Prod.fst hp),
          congrArg Prod.snd hp]
        exact hdl
      · rw [ite_eq_right hc5] at hok; nomatch hok

private theorem inPool_z00_dr_pos {pk : PoolKind} {kf dr d0 : ℕ} {rest : List (TokL × ℕ)}
    (hpk : pk = .nil ∨ pk = .w01 ∨ ∃ g gs, pk = .halt g gs)
    (h : InPool pk kf dr ((.Z00, d0) :: rest)) : 0 < dr := by
  generalize hL : ((.Z00, d0) :: rest : List (TokL × ℕ)) = L at h
  cases h with
  | nil => nomatch hL
  | haltBase _ _ => nomatch hL
  | zwBase _ => rcases hpk with h1 | h1 | ⟨_, _, h1⟩ <;> nomatch h1
  | zzw0Base _ => rcases hpk with h1 | h1 | ⟨_, _, h1⟩ <;> nomatch h1
  | w01Base =>
      cases kf with
      | zero => nomatch hL
      | succ r' => have := pow2_pos_le r'; rw [Nat.pow_succ']; omega
  | @step _ m _ _ sub _ =>
      cases m with
      | zero =>
          rw [show 3 * 0 + 1 = 1 by decide, push3m1_w01_rew 0 sub, pushZerosL_zero] at hL
          cases sub with
          | nil => simp [pushW001, pushRun] at hL
          | cons f fs =>
              rcases f with ⟨tf, df⟩
              cases tf <;> simp [pushW001, pushRun] at hL
      | succ m' => have := pow2_pos_le m'; rw [Nat.pow_succ']; omega

private theorem z00_step_ok {dR c b d0 : ℕ} {rest : List (TokL × ℕ)}
    (hm : MergedRunFrames specL ((.Z00, d0) :: rest))
    (ha : AnchoredFrames specL ((.Z00, d0) :: rest))
    (hb_odd : b % 2 = 1) (hb5 : 5 ≤ b)
    (hc_odd : c % 2 = 1) (hc1 : 1 ≤ c)
    (hok : okDl dR c b ((.Z00, d0) :: rest) 3 = true) :
    rest ≠ [] ∧
    (((peelZeroL rest).1 = 0 ∧
        okBr c b (pushZerosL (dR + 2) ((.W01, 0) :: (peelZeroL rest).2)) 3 = true) ∨
     ((peelZeroL rest).1 = 1 ∧
        okBr c b (pushZerosL (dR + 2) ((.D011, 0) :: (peelZeroL rest).2)) 3 = true)) := by
  have hbad := guard_dl_false hc1 hc_odd hb5 hb_odd
  cases rest with
  | nil =>
      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
      nomatch hok
  | cons g gs =>
      refine ⟨(fun hc => nomatch hc), ?_⟩
      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
      dsimp only at hok
      by_cases hsh : (dR % 3 = 0 && okAll2Shortcut (dR / 3) c b ((.Z00, d0) :: g :: gs)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
        rcases hsh with ⟨hm3, hshort⟩
        set k := dR / 3
        have hdR_eq : dR = 3 * k := by omega
        dsimp only [okAll2Shortcut] at hshort
        by_cases hlt : (splitAll2 k ((.Z00, d0) :: g :: gs)).2.1 < c
        · rw [ite_eq_right (by simp [hlt])] at hshort
          dsimp only [splitAll2] at hshort hlt
          rcases splitAll2Aux_to_InPool k hm ha with ⟨h_nil, h_w01, h_halt⟩
          set r := splitAll2Aux k 0 ((.Z00, d0) :: g :: gs)
          have hm_Ls := mrgL_peelZeroL (mergedRunFrames_tail hm)
          have ha_Ls := ancL_peelZeroL (anchoredFrames_tail ha)
          cases hr2 : r.2.2 with
          | nil =>
              rw [hr2] at hshort
              rcases h_nil hr2 with ⟨dr0, hIn, hk_le, hdr_eq⟩
              have hdr_pos := inPool_z00_dr_pos (Or.inl rfl) hIn
              rcases inPool_z00_peel (pk := .nil) trivial hIn hdr_pos with ⟨_, hp0, hkf1, hsub,
                hdr_split⟩
              refine Or.inl ⟨hp0, ?_⟩
              have hpk := pow2_pos_le k
              have h4dr : 4 ≤ 2 ^ k * dr0 := by
                have := Nat.mul_le_mul hpk (by omega : 4 ≤ dr0); omega
              have hc5 : 5 ≤ c := by rw [hdr_eq] at hlt; omega
              have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                mergedRunFrames_cons_fixed rfl hm_Ls
              have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                ancL_nz (by decide) 0 ha_Ls
              have hp_br := peelZeroL_pushZerosL_succ (dR + 1) hm0 ha0 (fun hc => nomatch hc)
              rw [show dR + 2 = (dR + 1) + 1 by omega,
                okBr_ge5_eq_okDl hc5 hc_odd hb5 hb_odd (congrArg Prod.fst hp_br),
                congrArg Prod.snd hp_br, hdR_eq]
              have hstep := InPool.step k (r.1 - k - 1) ((dr0 - 4) / 2) hsub
              have hdr_new : 4 * (2 ^ k - 1) + 2 ^ (k + 1) * ((dr0 - 4) / 2) = r.2.1 - 4 := by
                rw [hdr_eq, Nat.pow_succ']; conv_rhs => rw [hdr_split]
                have : 2 ^ k * (4 + 2 * ((dr0 - 4) / 2)) =
                    4 * 2 ^ k + 2 * 2 ^ k * ((dr0 - 4) / 2) := by ring
                omega
              have hkb_core : 2 * r.1 + 3 ≤ b := by
                simp only [okAll2Core, Bool.and_eq_true, decide_eq_true_eq] at hshort
                exact hshort.1.1
              apply okDl_drain_inPool (pk := .nil) trivial 0 (c - 4) b 3 hstep
                (by simp only [Nat.pow_zero, Nat.one_mul]; rw [hdr_new]; omega)
                (by omega) (by omega) hb5 hb_odd
              simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, poolBase]
              rw [show k + 1 + (r.1 - k - 1) = r.1 by omega,
                show c - 4 - (4 * (2 ^ k - 1) + 2 ^ (k + 1) * ((dr0 - 4) / 2)) = c - r.2.1 by
                  rw [hdr_new]; omega]
              have hdr0_4 := inPool_dr_mod4 hIn
              have hdiv2 : 2 ∣ r.2.1 := by
                obtain ⟨q, hq⟩ : ∃ q, dr0 = 4 * q := ⟨dr0 / 4, by omega⟩
                rw [hdr_eq, hq]; exact ⟨2 ^ k * 2 * q, by ring⟩
              apply okDl_empty_core (by omega) (by omega) hb5 hb_odd
              dsimp only [okEmptyCore]
              rw [ite_eq_left (by omega : (3 * r.1) % 3 = 0), show (3 * r.1) / 3 = r.1 by omega]
              exact hshort
          | cons t1 ts1 =>
              rcases t1 with ⟨tok1, d1⟩
              cases tok1 with
              | Z00 | W001 | D011 | D0011 => rw [hr2] at hshort; nomatch hshort
              | W01 =>
                  cases ts1 with
                  | nil =>
                      rw [hr2] at hshort
                      rcases h_w01 d1 hr2 with ⟨dr0, hIn, hk_le, hdr_eq⟩
                      have hdr_pos := inPool_z00_dr_pos (Or.inr (Or.inl rfl)) hIn
                      rcases inPool_z00_peel (pk := .w01) trivial hIn hdr_pos with ⟨_, hp0, hkf1,
                        hsub, hdr_split⟩
                      refine Or.inl ⟨hp0, ?_⟩
                      have hpk := pow2_pos_le k
                      have h4dr : 4 ≤ 2 ^ k * dr0 := by
                        have := Nat.mul_le_mul hpk (by omega : 4 ≤ dr0); omega
                      have hc5 : 5 ≤ c := by rw [hdr_eq] at hlt; omega
                      have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                        mergedRunFrames_cons_fixed rfl hm_Ls
                      have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                        ancL_nz (by decide) 0 ha_Ls
                      have hp_br := peelZeroL_pushZerosL_succ (dR + 1) hm0 ha0 (fun hc =>
                        nomatch hc)
                      rw [show dR + 2 = (dR + 1) + 1 by omega,
                        okBr_ge5_eq_okDl hc5 hc_odd hb5 hb_odd (congrArg Prod.fst hp_br),
                        congrArg Prod.snd hp_br, hdR_eq]
                      have hstep := InPool.step k (r.1 - k - 1) ((dr0 - 4) / 2) hsub
                      have hdr_new : 4 * (2 ^ k - 1) + 2 ^ (k + 1) * ((dr0 - 4) / 2)
                        = r.2.1 - 4 := by
                        rw [hdr_eq, Nat.pow_succ']; conv_rhs => rw [hdr_split]
                        have : 2 ^ k * (4 + 2 * ((dr0 - 4) / 2)) =
                            4 * 2 ^ k + 2 * 2 ^ k * ((dr0 - 4) / 2) := by ring
                        omega
                      have hkb_core : 2 * (r.1 + 1) + 5 ≤ b := by
                        simp only [okCoreMod2, Bool.and_eq_true, decide_eq_true_eq] at hshort
                        exact hshort.1.1.2
                      apply okDl_drain_inPool (pk := .w01) trivial 0 (c - 4) b 3 hstep
                        (by simp only [Nat.pow_zero, Nat.one_mul]; rw [hdr_new]; omega)
                        (by omega) (by omega) hb5 hb_odd
                      simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, poolBase]
                      rw [show k + 1 + (r.1 - k - 1) = r.1 by omega,
                        show c - 4 - (4 * (2 ^ k - 1) + 2 ^ (k + 1) * ((dr0 - 4) / 2))
                          = c - r.2.1 by
                          rw [hdr_new]; omega]
                      have hdr0_4 := inPool_dr_mod4 hIn
                      have hdiv2 : 2 ∣ r.2.1 := by
                        obtain ⟨q, hq⟩ : ∃ q, dr0 = 4 * q := ⟨dr0 / 4, by omega⟩
                        rw [hdr_eq, hq]; exact ⟨2 ^ k * 2 * q, by ring⟩
                      rw [okDl_w01_nil_eq (by omega) (by omega) hb5 hb_odd,
                        show 3 * r.1 + 5 = 3 * (r.1 + 1) + 2 by omega]
                      apply okDl_empty_core (by omega) (by omega) hb5 hb_odd
                      dsimp only [okEmptyCore]
                      rw [ite_eq_right (by omega : ¬ (3 * (r.1 + 1) + 2) % 3 = 0),
                        ite_eq_right (by omega : ¬ (3 * (r.1 + 1) + 2) % 3 = 1),
                        show (3 * (r.1 + 1) + 2) / 3 = r.1 + 1 by omega]
                      exact hshort
                  | cons g2 gs2 =>
                      rw [hr2] at hshort
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hshort
                      rcases h_halt d1 g2 gs2 hr2 with ⟨dr0, hIn, hba_h, hk_le, hdr_eq⟩
                      have hdr_pos := inPool_z00_dr_pos (Or.inr (Or.inr ⟨g2, gs2, rfl⟩)) hIn
                      rcases inPool_z00_peel hba_h hIn hdr_pos with ⟨_, hp0, hkf1, hsub, hdr_split⟩
                      refine Or.inl ⟨hp0, ?_⟩
                      have hpk := pow2_pos_le k
                      have h4dr : 4 ≤ 2 ^ k * dr0 := by
                        have := Nat.mul_le_mul hpk (by omega : 4 ≤ dr0); omega
                      have hc5 : 5 ≤ c := by rw [hdr_eq] at hlt; omega
                      have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                        mergedRunFrames_cons_fixed rfl hm_Ls
                      have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                        ancL_nz (by decide) 0 ha_Ls
                      have hp_br := peelZeroL_pushZerosL_succ (dR + 1) hm0 ha0 (fun hc =>
                        nomatch hc)
                      rw [show dR + 2 = (dR + 1) + 1 by omega,
                        okBr_ge5_eq_okDl hc5 hc_odd hb5 hb_odd (congrArg Prod.fst hp_br),
                        congrArg Prod.snd hp_br, hdR_eq]
                      have hstep := InPool.step k (r.1 - k - 1) ((dr0 - 4) / 2) hsub
                      have hdr_new : 4 * (2 ^ k - 1) + 2 ^ (k + 1) * ((dr0 - 4) / 2)
                        = r.2.1 - 4 := by
                        rw [hdr_eq, Nat.pow_succ']; conv_rhs => rw [hdr_split]
                        have : 2 ^ k * (4 + 2 * ((dr0 - 4) / 2)) =
                            4 * 2 ^ k + 2 * 2 ^ k * ((dr0 - 4) / 2) := by ring
                        omega
                      have hkb_h : 2 * r.1 + 3 ≤ b := of_decide_eq_true hshort.2
                      exact okDl_halt_pool (k0 := 0) hba_h hshort.1 hstep
                        (by simp only [Nat.pow_zero, Nat.one_mul]; rw [hdr_new]; omega)
                        (by omega) (by omega) hb5 hb_odd
        · rw [ite_eq_left (by simp [hlt])] at hshort; nomatch hshort
      · rw [ite_eq_right hsh] at hok
        by_cases hc13 : (c = 1 || c = 3) = true
        · rw [ite_eq_left hc13] at hok
          by_cases hcond : (decide (1 ≤ 3) && decide (2 * (dR / 3) + 3 ≤ b)) = true
          · rw [ite_eq_left hcond] at hok
            by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
            · rw [ite_eq_left hp0] at hok
              exact Or.inl ⟨hp0, okBr_mono (by decide : 2 ≤ 3) hok⟩
            · rw [ite_eq_right hp0] at hok
              by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
              · rw [ite_eq_left hp1] at hok
                exact Or.inr ⟨hp1, okBr_mono (by decide : 2 ≤ 3) hok⟩
              · rw [ite_eq_right hp1] at hok; nomatch hok
          · rw [ite_eq_right hcond] at hok; nomatch hok
        · rw [ite_eq_right hc13] at hok
          by_cases hcond5 : (decide (5 ≤ c) && decide (2 * (dR / 3) + 3 ≤ b)) = true
          · rw [ite_eq_left hcond5] at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond5
            have hm_Ls := mrgL_peelZeroL (mergedRunFrames_tail hm)
            have ha_Ls := ancL_peelZeroL (anchoredFrames_tail ha)
            by_cases hp0 : (peelZeroL (g :: gs)).1 = 0
            · rw [ite_eq_left hp0] at hok
              refine Or.inl ⟨hp0, ?_⟩
              have hm0 : MergedRunFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                mergedRunFrames_cons_fixed rfl hm_Ls
              have ha0 : AnchoredFrames specL ((.W01, 0) :: (peelZeroL (g :: gs)).2) :=
                ancL_nz (by decide) 0 ha_Ls
              have hp_br := peelZeroL_pushZerosL_succ (dR + 1) hm0 ha0 (fun hc => nomatch hc)
              rw [show dR + 2 = (dR + 1) + 1 by omega,
                okBr_ge5_eq_okDl hcond5.1 hc_odd hb5 hb_odd (congrArg Prod.fst hp_br),
                congrArg Prod.snd hp_br]
              exact hok
            · rw [ite_eq_right hp0] at hok
              by_cases hp1 : (peelZeroL (g :: gs)).1 = 1
              · rw [ite_eq_left hp1] at hok
                refine Or.inr ⟨hp1, ?_⟩
                have hm0 : MergedRunFrames specL ((.D011, 0) :: (peelZeroL (g :: gs)).2) :=
                  mergedRunFrames_cons_fixed rfl hm_Ls
                have ha0 : AnchoredFrames specL ((.D011, 0) :: (peelZeroL (g :: gs)).2) :=
                  ancL_nz (by decide) 0 ha_Ls
                have hp_br := peelZeroL_pushZerosL_succ (dR + 1) hm0 ha0 (fun hc => nomatch hc)
                rw [show dR + 2 = (dR + 1) + 1 by omega,
                  okBr_ge5_eq_okDl hcond5.1 hc_odd hb5 hb_odd (congrArg Prod.fst hp_br),
                  congrArg Prod.snd hp_br]
                exact hok
              · rw [ite_eq_right hp1] at hok; nomatch hok
          · rw [ite_eq_right hcond5] at hok; nomatch hok


-- ============================================================================
-- 7. Soundness & Exit-Gate Closure (`stepMacro_tm_sound`, `stepMacro_tm_none_halts`)
-- ============================================================================

private theorem mrgR_cons_O1_of_validSl1 (dR : ℕ) {xs : List (TokR × ℕ)}
    (hm : MergedRunFrames specR xs) (hv : validSl1 xs = true) :
    MergedRunFrames specR ((.O1, dR) :: xs) := by
  cases xs with
  | nil => nomatch hv
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      cases t1 with
      | O1 => nomatch hv
      | O01 => exact mrgR_pushO1 dR hm

private theorem stepMacro1_dl_w01_sound (d0 : ℕ) (restL : List (TokL × ℕ))
    (dR : ℕ) (xs : List (TokR × ℕ)) (s' : Sys)
    (hmL : MergedRunFrames specL ((.W01, d0) :: restL))
    (haL : AnchoredFrames specL ((.W01, d0) :: restL))
    (hm_xs : MergedRunFrames specR xs)
    (hv1 : validSl1 xs = true)
    (hb_odd : (stackBitLen specR xs) % 2 = 1) (hb5 : 5 ≤ stackBitLen specR xs)
    (hc_odd : (compSl xs) % 2 = 1) (hc1 : 1 ≤ compSl xs)
    (hok : okDl dR (compSl xs) (stackBitLen specR xs) ((.W01, d0) :: restL) 3 = true)
    (hsm : stepMacro1 (mkSys .DL ((.W01, d0) :: restL) ((.O1, dR) :: xs)) = some s') :
    ValidState s' ∧ ∃ n, 3 ≤ n ∧
      StrictFrameProgress specL specR (mkSys .DL ((.W01, d0) :: restL) ((.O1, dR) :: xs)) s' n ∧
      ((evalCfg (mkSys .DL ((.W01, d0) :: restL) ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s') := by
  have hbad := guard_dl_false hc1 hc_odd hb5 hb_odd
  rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
  dsimp only at hok
  dsimp only [stepMacro1] at hsm
  have hd0_0 : d0 = 0 := by
    cases restL with | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
  have htop2 : topFrameBitLen specL ((.W01, d0) :: restL) = 2 := by
    subst hd0_0; rfl
  set p1 := peelZeroL restL
  by_cases hp1 : p1.1 ≠ 0
  · rw [ite_eq_left hp1] at hsm; nomatch hsm
  · rw [ite_eq_right hp1] at hsm hok
    have hp1_0 : p1.1 = 0 := by omega
    have hm1 := mrgL_peelZeroL (mergedRunFrames_tail hmL)
    have ha1 := ancL_peelZeroL (anchoredFrames_tail haL)
    set p2 := peelZeroL p1.2
    have hm2 := mrgL_peelZeroL hm1
    have ha2 := ancL_peelZeroL ha1
    by_cases hp2_0 : p2.1 = 0
    · rw [ite_eq_left hp2_0] at hsm hok
      set p3 := peelZeroL p2.2
      have hm3 := mrgL_peelZeroL hm2
      have ha3 := ancL_peelZeroL ha2
      by_cases hp3_0 : p3.1 = 0
      · rw [ite_eq_left hp3_0] at hsm hok
        injection hsm with heq; subst heq
        refine ⟨⟨hm3, mrgR_cons_O1_of_validSl1 (dR + 5) hm_xs hv1, ha3, ?_⟩, 7, by omega, ?_,
          stepDl_W01_ex2_0_ex3_0_raw d0 restL dR xs hp1_0 hp2_0 hp3_0⟩
        · dsimp only [validStateBool]; rw [hv1, Bool.true_and]; exact hok
        · exact progR (by omega) (by rw [bitLenR_O1, bitLenR_O1]; omega)
            (fun _ => by rw [htop2]; omega)
      · rw [ite_eq_right hp3_0] at hsm hok
        by_cases hp3_1 : p3.1 = 1
        · rw [ite_eq_left hp3_1] at hsm hok
          injection hsm with heq; subst heq
          refine ⟨⟨hm3, mrgR_cons_O1_of_validSl1 (dR + 5) hm_xs hv1, ha3, ?_⟩, 8, by omega, ?_,
            stepDl_W01_ex2_0_ex3_1_raw d0 restL dR xs hp1_0 hp2_0 hp3_1⟩
          · cases xs with
            | nil => nomatch hv1
            | cons f1 r1 =>
                dsimp only [validStateBool]
                rw [validSl1_to_validSl0 hv1, Bool.true_and]; exact hok
          · exact progR (by omega) (by rw [bitLenR_O1, bitLenR_O1]; omega)
              (fun _ => by rw [htop2]; omega)
        · rw [ite_eq_right hp3_1] at hsm; nomatch hsm
    · rw [ite_eq_right hp2_0] at hsm hok
      by_cases hp2_1 : p2.1 = 1
      · rw [ite_eq_left hp2_1] at hsm
        have hor : (p2.1 = 1 || p2.1 = 2) = true := by simp [hp2_1]
        rw [ite_eq_left hor, ite_eq_left hp2_1] at hok
        have h5 : 1 + (dR + 3) + 1 = dR + 5 := by omega
        rcases stepDl_fromC_alg (m0 := 1) (dR_1 := dR + 3) (by omega) (bumpZeroL p2.2) hm_xs hv1
          (by simpa only [h5] using hok) with ⟨md_o, xs_o, hsc, hmR', hvb', hgrow⟩
        rw [hsc] at hsm; injection hsm with heq; subst heq
        rcases stepDl_W01_ex2_1_raw d0 restL dR xs hp1_0 hp2_1 hsc with ⟨n, hn8, hraw⟩
        refine ⟨⟨mrgL_bumpZeroL hm2, hmR', ancL_bumpZeroL ha2, hvb'⟩, n, by omega, ?_, hraw⟩
        exact progR (by omega) (by dsimp only [mkSys]; rw [bitLenR_O1]; omega)
          (fun _ => by rw [htop2]; omega)
      · rw [ite_eq_right hp2_1] at hsm
        by_cases hp2_2 : p2.1 = 2
        · rw [ite_eq_left hp2_2] at hsm
          have hor : (p2.1 = 1 || p2.1 = 2) = true := by simp [hp2_2]
          rw [ite_eq_left hor, ite_eq_right hp2_1] at hok
          have h5 : 1 + (dR + 3) + 1 = dR + 5 := by omega
          rcases stepDl_fromC_alg (m0 := 1) (dR_1 := dR + 3) (by omega)
            ((.W01, 0) :: p2.2) hm_xs hv1
            (by simpa only [h5] using hok) with ⟨md_o, xs_o, hsc, hmR', hvb', hgrow⟩
          rw [hsc] at hsm; injection hsm with heq; subst heq
          rcases stepDl_W01_ex2_2_raw d0 restL dR xs hp1_0 hp2_2 hsc with ⟨n, hn8, hraw⟩
          refine ⟨⟨mergedRunFrames_cons_fixed rfl hm2, hmR', ancL_nz (by decide) 0 ha2, hvb'⟩,
            n, by omega, ?_, hraw⟩
          exact progR (by omega) (by dsimp only [mkSys]; rw [bitLenR_O1]; omega)
            (fun _ => by rw [htop2]; omega)
        · rw [ite_eq_right hp2_2] at hsm; nomatch hsm

private theorem stepMacro1_dl_z00_sound (d0 : ℕ) (restL : List (TokL × ℕ))
    (dR : ℕ) (xs : List (TokR × ℕ)) (s' : Sys)
    (hmL : MergedRunFrames specL ((.Z00, d0) :: restL))
    (haL : AnchoredFrames specL ((.Z00, d0) :: restL))
    (hm_xs : MergedRunFrames specR xs)
    (hv1 : validSl1 xs = true)
    (hb_odd : (stackBitLen specR xs) % 2 = 1) (hb5 : 5 ≤ stackBitLen specR xs)
    (hc_odd : (compSl xs) % 2 = 1) (hc1 : 1 ≤ compSl xs)
    (hok : okDl dR (compSl xs) (stackBitLen specR xs) ((.Z00, d0) :: restL) 3 = true)
    (hsm : stepMacro1 (mkSys .DL ((.Z00, d0) :: restL) ((.O1, dR) :: xs)) = some s') :
    ValidState s' ∧ ∃ n, 3 ≤ n ∧
      StrictFrameProgress specL specR (mkSys .DL ((.Z00, d0) :: restL) ((.O1, dR) :: xs)) s' n ∧
      ((evalCfg (mkSys .DL ((.Z00, d0) :: restL) ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s') := by
  rcases z00_step_ok hmL haL hb_odd hb5 hc_odd hc1 hok with
    ⟨hne, ⟨hp0, hbr⟩ | ⟨hp1, hbr⟩⟩
  · dsimp only [stepMacro1] at hsm
    rw [ite_eq_left hp0] at hsm
    injection hsm with heq; subst heq
    have hm1 := mergedRunFrames_cons_fixed (t := .W01) rfl (mrgL_peelZeroL
      (mergedRunFrames_tail hmL))
    have ha1 := ancL_nz (t := .W01) (by decide) 0 (ancL_peelZeroL (anchoredFrames_tail haL))
    refine ⟨⟨mrgL_pushZerosL (dR + 2) hm1, hm_xs, ancL_pushZerosL (dR + 2) (fun hc =>
      nomatch hc) ha1,
      by dsimp only [validStateBool]; rw [hv1, Bool.true_and]; exact hbr⟩,
      dR + 6, by omega, ?_, stepDl_Z00_ex0_raw d0 restL dR xs hp0⟩
    apply progL (by omega)
    · have h1 := bitLenL_pushZerosL_eq (dR + 2) hm1 ha1 (fun hc => nomatch hc)
      have h2 := bitLenL_peelZeroL_eq0 (mergedRunFrames_tail hmL) (anchoredFrames_tail haL) hne hp0
      rw [bitLenL_Z00, h1, bitLenL_W01]
      omega
    · intro _; simp only [topFrameBitLen, frameBitLen, specR, List.length]; omega
  · have hp0_ne : (peelZeroL restL).1 ≠ 0 := by omega
    dsimp only [stepMacro1] at hsm
    rw [ite_eq_right hp0_ne, ite_eq_left hp1] at hsm
    injection hsm with heq; subst heq
    have hm1 := mergedRunFrames_cons_fixed (t := .D011) rfl (mrgL_peelZeroL
      (mergedRunFrames_tail hmL))
    have ha1 := ancL_nz (t := .D011) (by decide) 0 (ancL_peelZeroL (anchoredFrames_tail haL))
    refine ⟨⟨mrgL_pushZerosL (dR + 2) hm1, hm_xs, ancL_pushZerosL (dR + 2) (fun hc =>
      nomatch hc) ha1,
      by dsimp only [validStateBool]; rw [hv1, Bool.true_and]; exact hbr⟩,
      dR + 6, by omega, ?_, stepDl_Z00_ex1_raw d0 restL dR xs hp1⟩
    apply progL (by omega)
    · have h1 := bitLenL_pushZerosL_eq (dR + 2) hm1 ha1 (fun hc => nomatch hc)
      have h2 : stackBitLen specL restL = 2 + stackBitLen specL (peelZeroL restL).2 := by
        cases restL with
        | nil => nomatch hp1
        | cons f r =>
            rcases f with ⟨t, d⟩
            cases t with
            | W01 => simp only [peelZeroL, bitLenL_W01]
            | Z00 | W001 | D011 | D0011 => nomatch hp1
      rw [bitLenL_Z00, h1, bitLenL_D011]
      omega
    · intro _; simp only [topFrameBitLen, frameBitLen, specR, List.length]; omega

private theorem stepMacro1_sound_ge3 :
    ∀ s s', ValidState s → stepMacro1 s = some s' →
      ValidState s' ∧ ∃ n, 3 ≤ n ∧ StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [tm]⊢^{n} evalCfg s') := by
  intro s s' hv hsm
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv hsm ⊢
  rcases hv with ⟨hmL, hmR, haL, hvB⟩
  cases m with
  | BR =>
      simp only [validStateBool, Bool.and_eq_true] at hvB
      rcases stepBr_alg hmR hvB.1 hvB.2 with ⟨md_o, R_o, hsm1, hmR', hvb', hnotpop⟩
      rw [hsm1] at hsm; injection hsm with heq; subst heq
      cases R with
      | nil => nomatch hvB.1
      | cons f0 r1 =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 => nomatch hvB.1
          | O01 =>
              dsimp only [stepMacro1] at hsm1
              rcases stepBr_raw L d0 r1 hsm1 with ⟨n, hn3, hraw⟩
              refine ⟨⟨hmL, hmR', haL, hvb'⟩, n, hn3, ?_, hraw⟩
              exact progL (by omega) le_rfl (fun hp => absurd hp hnotpop)
  | AL0 =>
      cases R with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, dR⟩
          cases t0 with
          | O01 => cases xs <;> nomatch hvB
          | O1 =>
              rcases stepAl0_alg hmR hvB with ⟨md_o, R_o, hsm1, hmR', hvb', hgrowR⟩
              rw [hsm1] at hsm; injection hsm with heq; subst heq
              dsimp only [stepMacro1] at hsm1
              rcases stepAl0_raw L dR xs hsm1 with ⟨n, hn5, hraw⟩
              refine ⟨⟨mrgL_peelZeroL hmL, hmR', ancL_peelZeroL haL, hvb'⟩, n, by omega, ?_, hraw⟩
              exact progR (by omega) hgrowR (fun hp => by have := popL_peelZeroL_le hmL hp; omega)
  | DL =>
      cases R with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, dR⟩
          cases t0 with
          | O01 => nomatch hvB
          | O1 =>
              simp only [validStateBool, Bool.and_eq_true] at hvB
              rcases hvB with ⟨hv1, hok⟩
              have hm_xs := mergedRunFrames_tail hmR
              rcases validSl1_props hm_xs hv1 with ⟨hb_odd, hb5, hc_odd, hc1, hc_lt⟩
              cases L with
              | nil =>
                  dsimp only [stepMacro1] at hsm
                  injection hsm with heq; subst heq
                  have hbr := empty_L_bounce hb_odd hb5 hc_odd hc1 hc_lt hok
                  have hm1 : MergedRunFrames specL [(.W01, 0)] := fun _ => rfl
                  have ha1 : AnchoredFrames specL [(.W01, 0)] := ancL_nz (by decide) 0 trivial
                  refine ⟨⟨mrgL_pushZerosL (dR + 2) hm1, hm_xs,
                    ancL_pushZerosL (dR + 2) (fun hc => nomatch hc) ha1,
                    by dsimp only [validStateBool]; rw [hv1, Bool.true_and]; exact hbr⟩,
                    dR + 6, by omega, ?_, stepDl_nil_raw dR xs⟩
                  exact progL (by omega) (Nat.zero_le _)
                    (fun _ => by simp only [topFrameBitLen, frameBitLen, specR, List.length]; omega)
              | cons fL restL =>
                  rcases fL with ⟨tL, dL⟩
                  cases tL with
                  | W001 =>
                      dsimp only [stepMacro1] at hsm
                      injection hsm with heq; subst heq
                      have hbad := guard_dl_false hc1 hc_odd hb5 hb_odd
                      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
                      refine ⟨⟨mergedRunFrames_tail hmL,
                        mrgR_cons_O1_of_validSl1 (dR + 3 * dL + 3) hm_xs hv1,
                        anchoredFrames_tail haL,
                        by dsimp only [validStateBool]; rw [hv1, Bool.true_and]; exact hok⟩,
                        3 * (dL + 1), by omega, ?_, stepDl_W001_raw dL restL dR xs⟩
                      exact progR (by omega) (by rw [bitLenR_O1, bitLenR_O1]; omega)
                        (fun _ => by
                          simp only [topFrameBitLen, frameBitLen, specL, List.length]; omega)
                  | D0011 =>
                      dsimp only [stepMacro1] at hsm
                      injection hsm with heq; subst heq
                      have hbad := guard_dl_false hc1 hc_odd hb5 hb_odd
                      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
                      have hdL_0 : dL = 0 := by
                        cases restL with | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
                      refine ⟨⟨mergedRunFrames_tail hmL,
                        mrgR_cons_O1_of_validSl1 (dR + 3) hm_xs hv1,
                        anchoredFrames_tail haL, ?_⟩,
                        4, by omega, ?_, stepDl_D0011_raw dL restL dR xs⟩
                      · cases xs with
                        | nil => nomatch hv1
                        | cons f1 r1 =>
                            dsimp only [validStateBool]
                            rw [validSl1_to_validSl0 hv1, Bool.true_and]; exact hok
                      · exact progR (by omega) (by rw [bitLenR_O1, bitLenR_O1]; omega)
                          (fun _ => by subst hdL_0; simp [topFrameBitLen, frameBitLen, specL])
                  | D011 =>
                      dsimp only [stepMacro1] at hsm
                      have hbad := guard_dl_false hc1 hc_odd hb5 hb_odd
                      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
                      dsimp only at hok
                      have h4 : 2 + (dR + 1) + 1 = dR + 4 := by omega
                      rcases stepDl_fromC_alg (m0 := 2) (dR_1 := dR + 1) (by omega) restL hm_xs hv1
                        (by simpa only [h4] using hok) with ⟨md_o, xs_o, hsc, hmR', hvb', hgrow⟩
                      rw [hsc] at hsm; injection hsm with heq; subst heq
                      have hdL_0 : dL = 0 := by
                        cases restL with | nil => exact hmL rfl | cons _ _ => exact hmL.1 rfl
                      rcases stepDl_D011_raw dL restL dR xs hsc with ⟨n, hn9, hraw⟩
                      refine ⟨⟨mergedRunFrames_tail hmL, hmR', anchoredFrames_tail haL, hvb'⟩,
                        n, by omega, ?_, hraw⟩
                      exact progR (by omega) (by dsimp only [mkSys]; rw [bitLenR_O1]; omega)
                        (fun _ => by subst hdL_0; simp [topFrameBitLen, frameBitLen, specL]; omega)
                  | W01 =>
                      exact stepMacro1_dl_w01_sound dL restL dR xs s'
                        hmL haL hm_xs hv1 hb_odd hb5 hc_odd hc1 hok hsm
                  | Z00 =>
                      exact stepMacro1_dl_z00_sound dL restL dR xs s'
                        hmL haL hm_xs hv1 hb_odd hb5 hc_odd hc1 hok hsm

private theorem iterFastStep1_sound :
    ∀ (k : ℕ) {s s' : Sys},
      1 ≤ k → ValidState s → iterFastStep1 k s = some s' →
      ValidState s' ∧ ∃ n, 3 ≤ n ∧ ((evalCfg s) [tm]⊢^{n} evalCfg s')
  | 0, _, _, hk, _, _ => absurd hk (by omega)
  | 1, s, s', _, hv, hit => by
      dsimp only [iterFastStep1] at hit
      cases hs1 : stepMacro1 s with
      | none => rw [hs1] at hit; nomatch hit
      | some s1 =>
          rw [hs1] at hit
          dsimp only at hit
          rcases stepMacro1_sound_ge3 s s1 hv hs1 with ⟨hv1, n1, hn3, _, hr1⟩
          by_cases hstop : (decide (18 ≤ topFrameBitLen specL s1.L) ||
              decide (18 ≤ topFrameBitLen specR s1.R)) = true
          · rw [ite_eq_left hstop] at hit; injection hit with heq; subst heq
            exact ⟨hv1, n1, hn3, hr1⟩
          · rw [ite_eq_right hstop] at hit
            injection hit with heq; subst heq
            exact ⟨hv1, n1, hn3, hr1⟩
  | k + 2, s, s', _, hv, hit => by
      dsimp only [iterFastStep1] at hit
      cases hs1 : stepMacro1 s with
      | none => rw [hs1] at hit; nomatch hit
      | some s1 =>
          rw [hs1] at hit
          dsimp only at hit
          rcases stepMacro1_sound_ge3 s s1 hv hs1 with ⟨hv1, n1, hn3, _, hr1⟩
          by_cases hstop : (decide (18 ≤ topFrameBitLen specL s1.L) ||
              decide (18 ≤ topFrameBitLen specR s1.R)) = true
          · rw [ite_eq_left hstop] at hit; injection hit with heq; subst heq
            exact ⟨hv1, n1, hn3, hr1⟩
          · rw [ite_eq_right hstop] at hit
            rcases iterFastStep1_sound (k + 1) (by omega) hv1 hit with ⟨hv', n2, hn2, hr2⟩
            exact ⟨hv', n1 + n2, by omega, multiStep_trans hr1 hr2⟩

theorem stepMacro_tm_sound :
    ∀ s s', ValidState s → stepMacro s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [tm]⊢^{n} evalCfg s') := by
  intro s s' hv hsm
  unfold stepMacro at hsm
  by_cases hfast : (decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3)) = true
  · rw [ite_eq_left hfast] at hsm
    cases hs16 : iterFastStep1 16 s with
    | some s16 =>
        rw [hs16] at hsm; injection hsm with heq; subst heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        rcases hfast with ⟨⟨_, topL3⟩, topR3⟩
        rcases iterFastStep1_sound 16 (by decide) hv hs16 with ⟨hv16, n, hn3, hraw⟩
        refine ⟨hv16, n, ?_, hraw⟩
        exact ⟨by omega, fun _ _ => by omega, fun _ _ => by omega,
          fun _ => by omega, fun _ => by omega⟩
    | none =>
        rw [hs16] at hsm
        rcases stepMacro1_sound_ge3 s s' hv hsm with ⟨hv', n, _, hp, hraw⟩
        exact ⟨hv', n, hp, hraw⟩
  · rw [ite_eq_right hfast] at hsm
    rcases stepMacro1_sound_ge3 s s' hv hsm with ⟨hv', n, _, hp, hraw⟩
    exact ⟨hv', n, hp, hraw⟩

private theorem stepMacro1_none_halts :
    ∀ s, ValidState s → stepMacro1 s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone := by
  intro s hv hsm
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv hsm ⊢
  rcases hv with ⟨hmL, hmR, haL, hvB⟩
  cases m with
  | BR =>
      simp only [validStateBool, Bool.and_eq_true] at hvB
      rcases stepBr_alg hmR hvB.1 hvB.2 with ⟨md_o, R_o, hsm1, _⟩
      rw [hsm1] at hsm; nomatch hsm
  | AL0 =>
      cases R with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, dR⟩
          cases t0 with
          | O01 => cases xs <;> nomatch hvB
          | O1 =>
              rcases stepAl0_alg hmR hvB with ⟨md_o, R_o, hsm1, _⟩
              rw [hsm1] at hsm; nomatch hsm
  | DL =>
      cases R with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, dR⟩
          cases t0 with
          | O01 => nomatch hvB
          | O1 =>
              simp only [validStateBool, Bool.and_eq_true] at hvB
              rcases hvB with ⟨hv1, hok⟩
              have hm_xs := mergedRunFrames_tail hmR
              rcases validSl1_props hm_xs hv1 with ⟨hb_odd, hb5, hc_odd, hc1, hc_lt⟩
              cases L with
              | nil => dsimp only [stepMacro1] at hsm; nomatch hsm
              | cons fL restL =>
                  rcases fL with ⟨tL, dL⟩
                  cases tL with
                  | W001 | D0011 => dsimp only [stepMacro1] at hsm; nomatch hsm
                  | D011 =>
                      have hbad := guard_dl_false hc1 hc_odd hb5 hb_odd
                      rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
                      dsimp only at hok
                      have h4 : 2 + (dR + 1) + 1 = dR + 4 := by omega
                      rcases stepDl_fromC_alg (m0 := 2) (dR_1 := dR + 1) (by omega) restL hm_xs hv1
                        (by simpa only [h4] using hok) with ⟨_, _, hsc, _⟩
                      dsimp only [stepMacro1] at hsm; rw [hsc] at hsm; nomatch hsm
                  | Z00 =>
                      rcases z00_step_ok hmL haL hb_odd hb5 hc_odd hc1 hok with
                        ⟨_, ⟨hp0, _⟩ | ⟨hp1, _⟩⟩
                      · dsimp only [stepMacro1] at hsm; rw [ite_eq_left hp0] at hsm; nomatch hsm
                      · have hp0_ne : (peelZeroL restL).1 ≠ 0 := by omega
                        dsimp only [stepMacro1] at hsm;
                        rw [ite_eq_right hp0_ne, ite_eq_left hp1] at hsm; nomatch hsm
                  | W01 =>
                      by_cases hp1 : (peelZeroL restL).1 ≠ 0
                      · exact stepDl_W01_halts dL restL dR xs hp1
                      · have hbad := guard_dl_false hc1 hc_odd hb5 hb_odd
                        rw [okDl_eq, ite_eq_right (Bool.eq_false_iff.mp hbad)] at hok
                        dsimp only at hok
                        dsimp only [stepMacro1] at hsm
                        rw [ite_eq_right hp1] at hsm hok
                        set p2 := peelZeroL (peelZeroL restL).2
                        by_cases hp2_0 : p2.1 = 0
                        · rw [ite_eq_left hp2_0] at hsm hok
                          set p3 := peelZeroL p2.2
                          by_cases hp3_0 : p3.1 = 0
                          · rw [ite_eq_left hp3_0] at hsm; nomatch hsm
                          · rw [ite_eq_right hp3_0] at hsm hok
                            by_cases hp3_1 : p3.1 = 1
                            · rw [ite_eq_left hp3_1] at hsm; nomatch hsm
                            · rw [ite_eq_right hp3_1] at hok; nomatch hok
                        · rw [ite_eq_right hp2_0] at hsm hok
                          by_cases hp2_1 : p2.1 = 1
                          · rw [ite_eq_left hp2_1] at hsm
                            rw [ite_eq_left (by simp [hp2_1]), ite_eq_left hp2_1] at hok
                            have h5 : 1 + (dR + 3) + 1 = dR + 5 := by omega
                            rcases stepDl_fromC_alg (m0 := 1) (dR_1 := dR + 3) (by omega)
                              (bumpZeroL p2.2) hm_xs hv1 (by simpa only [h5] using hok) with ⟨_, _,
                                hsc, _⟩
                            rw [hsc] at hsm; nomatch hsm
                          · rw [ite_eq_right hp2_1] at hsm
                            by_cases hp2_2 : p2.1 = 2
                            · rw [ite_eq_left hp2_2] at hsm
                              rw [ite_eq_left (by simp [hp2_2]), ite_eq_right hp2_1] at hok
                              have h5 : 1 + (dR + 3) + 1 = dR + 5 := by omega
                              rcases stepDl_fromC_alg (m0 := 1) (dR_1 := dR + 3) (by omega)
                                ((.W01, 0) :: p2.2) hm_xs hv1 (by
                                  simpa only [h5] using hok) with ⟨_, _, hsc, _⟩
                              rw [hsc] at hsm; nomatch hsm
                            · have hnor : (p2.1 = 1 || p2.1 = 2) = false := by simp [hp2_1, hp2_2]
                              rw [ite_eq_right (Bool.eq_false_iff.mp hnor)] at hok; nomatch hok

theorem stepMacro_tm_none_halts :
    ∀ s, ValidState s → stepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone := by
  intro s hv hsm
  unfold stepMacro at hsm
  by_cases hfast : (decide (4 ≤ s.L.length) && decide (13 ≤ s.L.length + s.R.length) &&
      decide (topFrameBitLen specL s.L ≤ 3) && decide (topFrameBitLen specR s.R ≤ 3)) = true
  · rw [ite_eq_left hfast] at hsm
    cases hs16 : iterFastStep1 16 s with
    | some _ => rw [hs16] at hsm; nomatch hsm
    | none => rw [hs16] at hsm; exact stepMacro1_none_halts s hv hsm
  · rw [ite_eq_right hfast] at hsm
    exact stepMacro1_none_halts s hv hsm

-- ============================================================================
-- 8. Unbounded Depth, Orbit Checkpoints, and Goal Witnesses
-- ============================================================================

def altFrames : ℕ → List (TokR × ℕ)
  | 0 => [(.O01, 1), (.O1, 0)]
  | D + 1 => (.O01, 1) :: (.O1, 1) :: altFrames D

private theorem altFrames_props :
    ∀ D : ℕ,
      (∃ d0 f1 r1, altFrames D = (.O01, d0) :: f1 :: r1) ∧
      MergedRunFrames specR (altFrames D) ∧
      validSl1 (altFrames D) = true ∧
      D ≤ (altFrames D).length
  | 0 => ⟨⟨1, (.O1, 0), [], rfl⟩,
      mrgR_pushO01 1 (mrgR_pushO1 0 mrgR_nil),
      by decide, by simp [altFrames]⟩
  | D + 1 => by
      rcases altFrames_props D with ⟨⟨d0, f1, r1, heq⟩, hm, hv1, hlen⟩
      have hv1_in : validSlTail (f1 :: r1) = true ∧ 5 ≤ stackBitLen specR (altFrames D) := by
        rw [heq] at hv1
        simp only [validSl1, Bool.and_eq_true, decide_eq_true_eq] at hv1
        rw [heq]
        exact ⟨hv1.1, hv1.2⟩
      refine ⟨⟨1, (.O1, 1), altFrames D, rfl⟩, ?_, ?_, by simp [altFrames]; omega⟩
      · dsimp only [altFrames]
        have hm1 : MergedRunFrames specR ((.O1, 1) :: altFrames D) := by
          rw [heq] at hm ⊢
          exact mrgR_pushO1 1 hm
        exact mrgR_pushO01 1 hm1
      · dsimp only [altFrames]
        rw [heq]
        simp only [validSl1, validSlTail, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by decide, hv1_in.1⟩, ?_⟩
        rw [← heq]; simp [bitLenR_O01, bitLenR_O1]; omega

theorem valid_s_depth (D : ℕ) :
    ValidState (mkSys .DL [] ((.O1, 0) :: altFrames D)) ∧
    D ≤ (mkSys .DL [] ((.O1, 0) :: altFrames D)).L.length +
      (mkSys .DL [] ((.O1, 0) :: altFrames D)).R.length := by
  rcases altFrames_props D with ⟨⟨d0, f1, r1, heq⟩, hm, hv1, hlen⟩
  rcases validSl1_props hm hv1 with ⟨hb_odd, hb5, hc_odd, hc1, hc_lt⟩
  refine ⟨⟨mrgL_nil, ?_, trivial, ?_⟩, by dsimp; omega⟩
  · rw [heq] at hm ⊢
    exact mrgR_pushO1 0 hm
  · dsimp only [validStateBool]
    rw [hv1, Bool.true_and]
    apply okDl_empty_core hc1 hc_odd hb5 hb_odd
    simp only [okEmptyCore, okAll2Core, Bool.and_eq_true, decide_eq_true_eq,
      Nat.zero_mod, ite_true, Nat.zero_div, Nat.pow_zero]
    set M := (stackBitLen specR (altFrames D) - 1) / 2
    have hM2 : 2 ≤ M := by omega
    have hp4 : 4 ≤ 2 ^ M := calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM2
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
    (forceFramesL s.L fun L' => forceFramesR s.R fun R' => some (mkSys .DL L' R'))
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
  | .DL, .DL | .BR, .BR | .AL0, .AL0 => true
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

def s0 : Sys := mkSys .DL [] [(.O1, 0), (.O01, 0), (.O1, 2)]
def s1 : Sys := mkSys .BR [(.Z00, 0), (.W01, 0)] [(.O01, 0), (.O1, 2)]
theorem reach_s1 : iterWordMacro stepMacro 1 s0 = some s1 :=
  iterFast_eq 1 s0 ▸ beqOptSys_eq (by decide +kernel)
def s3 : Sys := mkSys .BR [(.Z00, 0), (.D011, 0)] [(.O01, 1), (.O1, 0)]
theorem reach_s3 : iterWordMacro stepMacro 3 s0 = some s3 :=
  reach_hop (m := 1) (n := 2) reach_s1 (by decide +kernel)
def s4 : Sys := mkSys .AL0 [(.Z00, 0), (.D011, 0)] [(.O1, 3)]
theorem reach_s4 : iterWordMacro stepMacro 4 s0 = some s4 :=
  reach_hop (m := 3) (n := 1) reach_s3 (by decide +kernel)
def s5 : Sys := mkSys .AL0 [(.D0011, 0)] [(.O1, 0), (.O01, 1), (.O1, 0)]
theorem reach_s5 : iterWordMacro stepMacro 5 s0 = some s5 :=
  reach_hop (m := 4) (n := 1) reach_s4 (by decide +kernel)
def s11 : Sys := mkSys .DL [(.W001, 0)] [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 2)]
theorem reach_s11 : iterWordMacro stepMacro 11 s0 = some s11 :=
  reach_hop (m := 5) (n := 6) reach_s5 (by decide +kernel)
def s18 : Sys := mkSys .DL [(.W001, 1)] [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 4)]
theorem reach_s18 : iterWordMacro stepMacro 18 s0 = some s18 :=
  reach_hop (m := 11) (n := 7) reach_s11 (by decide +kernel)
def s64 : Sys := mkSys .AL0 [(.Z00, 0), (.W01, 0), (.W001, 2), (.Z00, 0), (.Z00, 0),
    (.W01, 0)] [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0),
      (.O1, 0)]
theorem reach_s64 : iterWordMacro stepMacro 64 s0 = some s64 :=
  reach_hop (m := 18) (n := 46) reach_s18 (by decide +kernel)
def s69 : Sys := mkSys .DL [(.W001, 5)] [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 5),
    (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 0)]
theorem reach_s69 : iterWordMacro stepMacro 69 s0 = some s69 :=
  reach_hop (m := 64) (n := 5) reach_s64 (by decide +kernel)
def s70 : Sys := mkSys .DL [] [(.O1, 18), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 1),
    (.O1, 1), (.O01, 0), (.O1, 0)]
theorem reach_s70 : iterWordMacro stepMacro 70 s0 = some s70 :=
  reach_hop (m := 69) (n := 1) reach_s69 (by decide +kernel)
def s71 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O01, 0), (.O1, 3), (.O01, 0),
      (.O1, 5), (.O01, 1), (.O1, 1), (.O01, 0), (.O1, 0)]
def s263 : Sys := mkSys .DL [] [(.O1, 26), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 1), (.O01, 4), (.O1, 0)]
theorem reach_s263 : iterWordMacro stepMacro 263 s0 = some s263 :=
  reach_hop (m := 70) (n := 193) reach_s70 (by decide +kernel)
def s264 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0)] [(.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 4),
        (.O1, 0)]
def s552 : Sys := mkSys .DL [] [(.O1, 32), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 0)]
theorem reach_s552 : iterWordMacro stepMacro 552 s0 = some s552 :=
  reach_hop (m := 263) (n := 289) reach_s263 (by decide +kernel)
def s553 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5),
        (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 0)]
private def s840 : Sys := mkSys .DL [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)] [(.O1, 27),
    (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 1), (.O1, 1), (.O01, 1),
      (.O1, 0)]
private theorem reach_s840 : iterWordMacro stepMacro 840 s0 = some s840 :=
  reach_hop (m := 552) (n := 288) reach_s552 (by decide +kernel)
private def s1128 : Sys := mkSys .DL [(.Z00, 0), (.W001, 0)] [(.O1, 30), (.O01, 1), (.O1, 3),
    (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 0)]
private theorem reach_s1128 : iterWordMacro stepMacro 1128 s0 = some s1128 :=
  reach_hop (m := 840) (n := 288) reach_s840 (by decide +kernel)
private def s1416 : Sys := mkSys .DL [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W01, 0)] [(.O1, 27),
    (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 0),
      (.O1, 0)]
private theorem reach_s1416 : iterWordMacro stepMacro 1416 s0 = some s1416 :=
  reach_hop (m := 1128) (n := 288) reach_s1128 (by decide +kernel)
def s1706 : Sys := mkSys .BR [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
    (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.W01, 0)] [(.O01, 1), (.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 1), (.O01, 0),
          (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)]
theorem reach_s1706 : iterWordMacro stepMacro 1706 s0 = some s1706 :=
  reach_hop (m := 1416) (n := 290) reach_s1416 (by decide +kernel)

theorem step_s69 : stepMacro s69 = some s70 :=
  beqOptSys_eq (by decide +kernel)

theorem step_s70 : stepMacro s70 = some s71 :=
  beqOptSys_eq (by decide +kernel)

theorem step_s263 : stepMacro s263 = some s264 :=
  beqOptSys_eq (by decide +kernel)

theorem step_s552 : stepMacro s552 = some s553 :=
  beqOptSys_eq (by decide +kernel)

def s_fam (d : ℕ) : Sys := mkSys .DL [(.W001, d)] [(.O1, 0), (.O01, d + 2), (.O1, 0)]

theorem valid_s_fam (d : ℕ) : ValidState (s_fam d) := by
  refine ⟨mrgL_pushW001 d mrgL_nil,
    mrgR_pushO1 0 (mrgR_pushO01 (d + 2) (mrgR_pushO1 0 mrgR_nil)),
    ancL_nz (t := .W001) (by decide) d trivial, ?_⟩
  have hbl : stackBitLen specR [(.O01, d + 2), (.O1, 0)] = 2 * d + 7 := by
    simp only [stackBitLen, frameBitLen, specR, List.length]; omega
  have hcs : compSl [(.O01, d + 2), (.O1, 0)] = 2 ^ (d + 3) - 1 := by
    simp [compSl]
  have hv1 : validSl1 [(.O01, d + 2), (.O1, 0)] = true := by
    simp only [validSl1, validSlTail, hbl, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, by omega⟩
  dsimp only [s_fam, validStateBool]
  rw [hv1, Bool.true_and, hcs, hbl]
  have hp_d : 1 ≤ 2 ^ d := Nat.one_le_pow _ 2 (by decide)
  have h2d3 : 2 ^ (d + 3) = 8 * 2 ^ d := by
    rw [show d + 3 = 3 + d by omega, Nat.pow_add 2 3 d]
  have h2d1 : 2 ^ (d + 1) = 2 * 2 ^ d := Nat.pow_succ'
  rw [okDl_w001_step (by rw [h2d3]; omega) (by rw [h2d3]; omega) (by omega) (by omega)]
  apply okDl_empty_core (by rw [h2d3]; omega) (by rw [h2d3]; omega) (by omega) (by omega)
  dsimp only [okEmptyCore]
  rw [ite_eq_left (by omega : (0 + 3 * d + 3) % 3 = 0),
    show (0 + 3 * d + 3) / 3 = d + 1 by omega]
  simp only [okAll2Core, Bool.and_eq_true, decide_eq_true_eq,
    show (2 * d + 7 - 1) / 2 = d + 3 by omega, h2d3, h2d1]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem step_s_fam (d : ℕ) :
    stepMacro (s_fam d) = some (mkSys .DL [] [(.O1, 3 * d + 3), (.O01, d + 2), (.O1, 0)]) := by
  simp [s_fam, stepMacro, stepMacro1, mkSys]

theorem bitlen_s_fam (d : ℕ) :
    topFrameBitLen specL (s_fam d).L ≤
      totalSystemBitLen specL specR (mkSys .DL [] [(.O1, 3 * d + 3), (.O01, d + 2), (.O1, 0)])
        + 8 := by
  simp [s_fam, mkSys, topFrameBitLen, totalSystemBitLen, stackBitLen, frameBitLen, regsBitLenAux,
    specL, specR]
  omega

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

theorem valid_s0 : ValidState s0 := by
  refine ⟨mrgL_nil,
    mrgR_pushO1 0 (mrgR_pushO01 0 (mrgR_pushO1 2 mrgR_nil)),
    trivial, ?_⟩
  have hv1 : validSl1 [(.O01, 0), (.O1, 2)] = true := by decide
  have hcs : compSl [(.O01, 0), (.O1, 2)] = 1 := by decide
  have hbl : stackBitLen specR [(.O01, 0), (.O1, 2)] = 5 := by decide
  dsimp only [s0, validStateBool]
  rw [hv1, Bool.true_and, hcs, hbl]
  exact okDl_empty_core (by decide) (by decide) (by decide) (by decide) (by decide)

theorem init_reaches_s0_tm : ((init []) [tm]⊢^{33} (evalCfg s0)) :=
  chkLR 33 0 3 [] [] [] [0, 1, 0, 1, 1, 1, 1] rfl
    (by
      have hR : encHalf specR Fin.elim0 [(.O1, 0), (.O01, 0), (.O1, 2)] =
          [1, 0, 1, 1, 1, 1] +> (default : ListBlank (Fin 2)) := by
        simp only [encHalf, encRegs, encRegsAux, specR, ← append_assoc_blank]
        rfl
      have hL : encHalf specL Fin.elim0 [] = [0] +> (default : ListBlank (Fin 2)) :=
        ListBlank.cons_zero_default.symm
      dsimp only [s0, evalCfg, mkSys]
      rw [hL, hR]
      rfl)
    (by decide)

end BusyBeaver.M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH
