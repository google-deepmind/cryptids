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
# Busy Beaver Holdout `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 1 Dir.right)


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction


private inductive WordMode where
  | BR
  | CL
  | ER
  | FR
  deriving DecidableEq

private inductive TokL where
  | O1
  | O01
  deriving DecidableEq

private inductive TokR where
  | W001
  | Z00
  | W01
  | D011
  | D0011
  | T0111
  | T00111
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .O1 => [1]
    | .O01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .W001 => [0, 0, 1]
    | .Z00 => [0, 0]
    | .W01 => [0, 1]
    | .D011 => [0, 1, 1]
    | .D0011 => [0, 0, 1, 1]
    | .T0111 => [0, 1, 1, 1]
    | .T00111 => [0, 0, 1, 1, 1]
  stride
    | .W001 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .BR => 1
  | .CL => 2
  | .ER => 4
  | .FR => 0

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .CL => (encHalf specL s.regsL s.L) <{{2}} (encHalf specR s.regsR s.R)
  | m => (encHalf specL s.regsL s.L) {{qMode m}}> (encHalf specR s.regsR s.R)

-- ============================================================================
-- 1. Stack Manipulation Primitives
-- ============================================================================

private abbrev pushO1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O1 n L
private abbrev pushO01 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O01 n L
private abbrev pushW001 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W001 n R

private def pushO01Cnt : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, L => pushO01 k L

private def peelO1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O1, d) :: rest

private def peelO01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O01, d) :: rest

private def pushZeroFromO1 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (_, d) :: rest => pushO01 0 (peelO1 d rest)

private def peelW001 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W001, d) :: rest

private def prependZ00 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | q + 1, R => (.Z00, 0) :: prependZ00 q R

private def bumpZeroR : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.Z00, _) :: rest => (.Z00, 0) :: bumpZeroR rest
  | (.W01, _) :: rest => pushW001 0 rest
  | (.W001, d) :: rest => (.Z00, 0) :: (.W01, 0) :: peelW001 d rest
  | (.D011, _) :: rest => (.D0011, 0) :: rest
  | (.D0011, _) :: rest => (.Z00, 0) :: (.D011, 0) :: rest
  | (.T0111, _) :: rest => (.T00111, 0) :: rest
  | (.T00111, _) :: rest => (.Z00, 0) :: (.T0111, 0) :: rest

private def pushZerosR (cnt : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  prependZ00 (cnt / 2) (if cnt % 2 = 1 then bumpZeroR R else R)

private def peelZeroR : List (TokR × ℕ) → ℕ × List (TokR × ℕ)
  | [] => (0, [])
  | (.Z00, _) :: rest => (0, bumpZeroR rest)
  | (.W001, d) :: rest => (0, (.W01, 0) :: peelW001 d rest)
  | (.D0011, _) :: rest => (0, (.D011, 0) :: rest)
  | (.T00111, _) :: rest => (0, (.T0111, 0) :: rest)
  | (.W01, _) :: rest => (1, rest)
  | (.D011, _) :: rest => (2, rest)
  | (.T0111, _) :: rest => (3, rest)

private def finishOnesB (L_at_B : List (TokL × ℕ)) (tot : ℕ) (Rs : List (TokR × ℕ)) : Sys :=
  if tot = 0 then mkSys .BR L_at_B Rs
  else
    let L_cur := pushO01Cnt (tot / 2) L_at_B
    if tot % 2 = 0 then mkSys .BR L_cur Rs
    else mkSys .ER (pushO1 0 L_cur) Rs

private def bounceTailB (tailL : List (TokL × ℕ)) (r_ones extra : ℕ)
    (Rs : List (TokR × ℕ)) : Option Sys :=
  let tot := r_ones + extra
  match tailL with
  | [] => some (finishOnesB [(.O01, 0), (.O1, 0)] (tot - 1) Rs)
  | (.O01, d2) :: r2 =>
      let tail2 := peelO01 d2 r2
      let L_at_B := pushZeroFromO1 (pushO1 2 tail2)
      some (finishOnesB L_at_B (tot - 1) Rs)
  | (.O1, _) :: _ => none

private def stepClO01 : List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | (.O01, d) :: rest, R =>
      let tail1 := peelO01 d rest
      match tail1 with
      | (.O1, d2) :: r2 => bounceTailB r2 (d2 + 2) 0 R
      | _ => bounceTailB tail1 1 0 R
  | _, _ => none

private def stepBrO01 : List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | (.O01, d) :: rest, R =>
      let (extra, Rs) := peelZeroR R
      match d, rest with
      | 0, (.O1, d2) :: r2 => bounceTailB r2 (d2 + 3) extra Rs
      | _, _ => bounceTailB (peelO01 d rest) 2 extra Rs
  | _, _ => none

private def stepClChain (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Option Sys :=
  match stepClO01 L R with
  | some s1 =>
      match s1.mode, s1.L with
      | .BR, (.O01, _) :: _ =>
          if (peelZeroR s1.R).1 = 0 then stepBrO01 s1.L s1.R else some s1
      | _, _ => some s1
  | none => none

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .ER =>
      match s.R with
      | [] => some (mkSys .BR (pushO1 1 s.L) [])
      | (.W001, d) :: rest => some (mkSys .ER (pushO1 (3 * d + 2) s.L) rest)
      | (.Z00, _) :: rest =>
          match s.L with
          | (.O1, dL) :: xs =>
              match xs with
              | (.O01, _) :: _ =>
                  let (ex1, Rs1) := peelZeroR rest
                  if ex1 = 0 then
                    stepClChain xs (pushZerosR (dL + 2) ((.W01, 0) :: Rs1))
                  else if ex1 = 1 then
                    some (mkSys .CL xs (pushZerosR (dL + 2) ((.D011, 0) :: Rs1)))
                  else if ex1 = 2 then
                    some (mkSys .CL xs (pushZerosR (dL + 2) ((.T0111, 0) :: Rs1)))
                  else none
              | _ => none
          | _ => none
      | (.D0011, _) :: rest => some (mkSys .BR (pushZeroFromO1 (pushO1 2 s.L)) rest)
      | (.T00111, _) :: rest => some (finishOnesB (pushO1 1 s.L) 3 rest)
      | (.W01, _) :: rest => some (mkSys .FR (pushO1 1 s.L) rest)
      | (.D011, _) :: _ => none
      | (.T0111, _) :: _ => none
  | .BR =>
      match s.L with
      | [] => none
      | (.O1, d) :: xs =>
          let (extra, Rs) := peelZeroR s.R
          if extra = 0 then
            some (mkSys .CL xs (pushZerosR d ((.W01, 0) :: Rs)))
          else none
      | (.O01, _) :: _ => stepBrO01 s.L s.R
  | .CL =>
      match s.L with
      | (.O01, _) :: _ => stepClChain s.L s.R
      | _ => none
  | .FR =>
      match s.L with
      | (.O1, d0) :: xs =>
          match xs with
          | (.O01, _) :: _ =>
              let (ex1, Rs1) := peelZeroR s.R
              if ex1 = 0 then
                let (ex2, Rs2) := peelZeroR Rs1
                if ex2 = 0 then
                  some (mkSys .CL xs (pushZerosR (d0 + 1) ((.W01, 0) :: Rs2)))
                else if ex2 = 1 then
                  some (mkSys .CL xs (pushZerosR (d0 + 1) ((.D011, 0) :: Rs2)))
                else if ex2 = 2 then
                  some (mkSys .CL xs (pushZerosR (d0 + 1) ((.T0111, 0) :: Rs2)))
                else none
              else none
          | _ => none
      | _ => none

-- ============================================================================
-- 2. Closed State Invariant (`ValidState`)
-- ============================================================================

private def rMeasure : List (TokR × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => 2 + rMeasure r
  | (.W01, _) :: r => 2 + rMeasure r
  | (.D011, _) :: r => 3 + rMeasure r
  | (.D0011, _) :: r => 4 + rMeasure r
  | (.T0111, _) :: r => 4 + rMeasure r
  | (.T00111, _) :: r => 5 + rMeasure r
  | (.W001, d) :: r => 3 * d + 3 + rMeasure r

private theorem rMeasure_pushW001_zero (r : List (TokR × ℕ)) :
    rMeasure (pushW001 0 r) = 3 + rMeasure r := by
  cases r with
  | nil => rfl
  | cons f sub =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushW001, pushRun, rMeasure]; try omega)

private theorem rMeasure_peelW001 (d : ℕ) (r : List (TokR × ℕ)) :
    rMeasure (peelW001 d r) = 3 * d + rMeasure r := by
  cases d <;> (simp [peelW001, rMeasure]; try omega)

private theorem rMeasure_bumpZeroR_le :
    ∀ R : List (TokR × ℕ), rMeasure (bumpZeroR R) ≤ rMeasure R + 1
  | [] => by simp [bumpZeroR, rMeasure]
  | (.Z00, _) :: r => by
      have ih := rMeasure_bumpZeroR_le r
      simp [bumpZeroR, rMeasure]; omega
  | (.W01, _) :: r => by
      simp [bumpZeroR, rMeasure, rMeasure_pushW001_zero]; omega
  | (.W001, d) :: r => by
      simp [bumpZeroR, rMeasure, rMeasure_peelW001]; omega
  | (.D011, _) :: r => by simp [bumpZeroR, rMeasure]; omega
  | (.D0011, _) :: r => by simp [bumpZeroR, rMeasure]; omega
  | (.T0111, _) :: r => by simp [bumpZeroR, rMeasure]; omega
  | (.T00111, _) :: r => by simp [bumpZeroR, rMeasure]; omega

private theorem rMeasure_prependZ00 :
    ∀ (q : ℕ) (R : List (TokR × ℕ)), rMeasure (prependZ00 q R) = 2 * q + rMeasure R
  | 0, R => by simp [prependZ00]
  | q + 1, R => by
      have ih := rMeasure_prependZ00 q R
      simp [prependZ00, rMeasure]; omega

private theorem rMeasure_pushZerosR_le (cnt : ℕ) (R : List (TokR × ℕ)) :
    rMeasure (pushZerosR cnt R) ≤ cnt + rMeasure R := by
  dsimp [pushZerosR]
  rw [rMeasure_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd]
    have hb := rMeasure_bumpZeroR_le R
    omega
  · rw [ite_eq_right hodd]; omega

private theorem rMeasure_peelZeroR_lt :
    ∀ {R : List (TokR × ℕ)}, R ≠ [] → rMeasure (peelZeroR R).2 < rMeasure R
  | [], h => absurd rfl h
  | (.Z00, _) :: r, _ => by
      have hb := rMeasure_bumpZeroR_le r
      simp [peelZeroR, rMeasure]; omega
  | (.W001, d) :: r, _ => by
      simp [peelZeroR, rMeasure, rMeasure_peelW001]; omega
  | (.D0011, _) :: r, _ => by simp [peelZeroR, rMeasure]
  | (.T00111, _) :: r, _ => by simp [peelZeroR, rMeasure]
  | (.W01, _) :: r, _ => by simp [peelZeroR, rMeasure]
  | (.D011, _) :: r, _ => by simp [peelZeroR, rMeasure]
  | (.T0111, _) :: r, _ => by simp [peelZeroR, rMeasure]

private theorem rMeasure_peelZeroR_eq1 :
    ∀ {R : List (TokR × ℕ)}, (peelZeroR R).1 = 1 → rMeasure (peelZeroR R).2 + 2 ≤ rMeasure R
  | [], h => nomatch h
  | (.Z00, _) :: _, h => nomatch h
  | (.W001, _) :: _, h => nomatch h
  | (.D0011, _) :: _, h => nomatch h
  | (.T00111, _) :: _, h => nomatch h
  | (.D011, _) :: _, h => nomatch h
  | (.T0111, _) :: _, h => nomatch h
  | (.W01, _) :: r, _ => by simp [peelZeroR, rMeasure]; omega

private theorem rMeasure_peelZeroR_eq2 :
    ∀ {R : List (TokR × ℕ)}, (peelZeroR R).1 = 2 → rMeasure (peelZeroR R).2 + 3 ≤ rMeasure R
  | [], h => nomatch h
  | (.Z00, _) :: _, h => nomatch h
  | (.W001, _) :: _, h => nomatch h
  | (.D0011, _) :: _, h => nomatch h
  | (.T00111, _) :: _, h => nomatch h
  | (.W01, _) :: _, h => nomatch h
  | (.T0111, _) :: _, h => nomatch h
  | (.D011, _) :: r, _ => by simp [peelZeroR, rMeasure]; omega

private theorem rMeasure_peelZeroR_le (R : List (TokR × ℕ)) :
    rMeasure (peelZeroR R).2 ≤ rMeasure R := by
  cases R with
  | nil => simp [peelZeroR, rMeasure]
  | cons f r => exact Nat.le_of_lt (rMeasure_peelZeroR_lt (fun h => nomatch h))

private def all2R : List (TokR × ℕ) → Bool
  | [] => true
  | (.W001, _) :: r1 => all2R r1
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => all2R r3
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, _) :: r4 => all2R r4
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 => all2R ((.Z00, d4) :: r4)
  | _ => false

private def kAfterAll2 : ℕ → List (TokR × ℕ) → ℕ
  | k, [] => k
  | k, (.W001, d) :: r1 => kAfterAll2 (k + d + 1) r1
  | k, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => kAfterAll2 (k + 2) r3
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4 => kAfterAll2 (k + d3 + 3) r4
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 =>
      kAfterAll2 (k + 2) ((.Z00, d4) :: r4)
  | k, _ => k

private def dropAll2 : ℕ → List (TokR × ℕ) → ℕ
  | _, [] => 0
  | k, (.W001, d) :: r1 => dropAll2 (k + d + 1) r1
  | k, (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3 => 4 * (2 ^ k) + dropAll2 (k + 2) r3
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4 =>
      12 * (2 ^ k) + dropAll2 (k + d3 + 3) r4
  | k, (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4 =>
      12 * (2 ^ k) + dropAll2 (k + 2) ((.Z00, d4) :: r4)
  | _, _ => 0

private def okAll2Core (k c b : ℕ) (R : List (TokR × ℕ)) : Bool :=
  decide (2 * kAfterAll2 k R + 3 ≤ b) &&
  decide (dropAll2 k R < c) &&
  decide (c + 4 * (2 ^ kAfterAll2 k R) ≤ dropAll2 k R + 2 * (2 ^ ((b - 1) / 2)))

private theorem okAll2Core_iff (k c b : ℕ) (R : List (TokR × ℕ)) :
    okAll2Core k c b R = true ↔
      (2 * kAfterAll2 k R + 3 ≤ b ∧ dropAll2 k R < c) ∧
      c + 4 * (2 ^ kAfterAll2 k R) ≤ dropAll2 k R + 2 * (2 ^ ((b - 1) / 2)) := by
  simp only [okAll2Core, Bool.and_eq_true, decide_eq_true_eq]

private abbrev Lex5 :=
  Prod.Lex (· < · : ℕ → ℕ → Prop)
    (Prod.Lex (· < · : ℕ → ℕ → Prop)
      (Prod.Lex (· < · : ℕ → ℕ → Prop)
        (Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop))))

private theorem lex5_1 {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℕ} (h : a₁ < a₂) :
    Lex5 (a₁, b₁, c₁, d₁, e₁) (a₂, b₂, c₂, d₂, e₂) :=
  Prod.Lex.left _ _ h

private theorem lex5_2 {a b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℕ} (h : b₁ < b₂) :
    Lex5 (a, b₁, c₁, d₁, e₁) (a, b₂, c₂, d₂, e₂) :=
  Prod.Lex.right _ (Prod.Lex.left _ _ h)

private theorem lex5_3 {a b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : ℕ} (hb : b₁ ≤ b₂) (hc : c₁ < c₂) :
    Lex5 (a, b₁, c₁, d₁, e₁) (a, b₂, c₂, d₂, e₂) := by
  by_cases hlt : b₁ < b₂
  · exact lex5_2 hlt
  · have heq : b₁ = b₂ := by omega
    subst heq
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hc))

private theorem lex5_4 {a b₁ b₂ c d₁ d₂ e₁ e₂ : ℕ} (hb : b₁ = b₂) (hd : d₁ < d₂) :
    Lex5 (a, b₁, c, d₁, e₁) (a, b₂, c, d₂, e₂) := by
  subst hb
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hd)))

private theorem lex5_5 {a b c d e₁ e₂ : ℕ} (he : e₁ < e₂) :
    Lex5 (a, b, c, d, e₁) (a, b, c, d, e₂) :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ he)))

private theorem lex5_3_or_4 {a b c₁ c₂ d₁ d₂ e₁ e₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (he : e₁ < e₂) :
    Lex5 (a, b, c₁, d₁, e₁) (a, b, c₂, d₂, e₂) := by
  by_cases hlt : c₁ < c₂
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hlt))
  · have heqc : c₁ = c₂ := by omega
    subst heqc
    by_cases hltd : d₁ < d₂
    · exact lex5_4 rfl hltd
    · have heqd : d₁ = d₂ := by omega
      subst heqd
      exact lex5_5 he

mutual

private def okBrNormal (c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  decide (3 ≤ c) &&
  match R with
  | [] => okAll2Core 0 (c - 2) b []
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      if p.1 = 0 then okEr 0 (c - 2) b p.2 ar
      else if p.1 = 1 then okBrNormal (2 * c - 3) (b + 2) p.2 ar
      else false
termination_by (ar, rMeasure R, 0, 0, 1)
decreasing_by
  all_goals
    simp_wf
    exact lex5_2 (by simpa using rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))

private def okBrEp (j c_sub b_sub : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  let c_grow := (2 ^ (j + 2)) * c_sub - 1
  let b_after := b_sub + 2 * j + 4
  match R with
  | [] => okBrNormal c_grow b_after [] ar
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      if p.1 = 0 then okBrNormal c_grow b_after p.2 ar
      else if p.1 = 1 then okEr 0 c_grow b_after p.2 ar
      else false
termination_by (ar, rMeasure R, 0, 0, 2)
decreasing_by
  · exact lex5_5 (by decide)
  · exact lex5_2 (rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))
  · simp_wf; exact lex5_2 (by simpa using rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))

private def okErEp (k_er j cs bs : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  let cg := (2 ^ (j + 1)) * cs - 1
  let ba := bs + 2 * j + 2
  match R with
  | [] => okEr 0 cg ba (pushZerosR (3 * k_er + 2) [(.W01, 0)]) ar
  | (.W001, d0) :: rest => okErEp (k_er + d0 + 1) j cs bs rest ar
  | (.D011, _) :: _ => true
  | (.T0111, _) :: _ => true
  | (.Z00, _) :: g :: gs =>
      let p := peelZeroR (g :: gs)
      if p.1 = 0 then okEr 0 cg ba (pushZerosR (3 * k_er + 2) ((.W01, 0) :: p.2)) ar
      else if p.1 = 1 then okEr 0 cg ba (pushZerosR (3 * k_er + 2) ((.D011, 0) :: p.2)) ar
      else if p.1 = 2 then okEr 0 cg ba (pushZerosR (3 * k_er + 2) ((.T0111, 0) :: p.2)) ar
      else false
  | _ => false
termination_by (ar, 3 * k_er + 5 + rMeasure R, 0, R.length, 3)
decreasing_by
  · simp_wf
    have hpush := rMeasure_pushZerosR_le (3 * k_er + 2) [(.W01, 0)]
    simp [rMeasure] at hpush ⊢; exact lex5_2 (by omega)
  · simp_wf; simp [rMeasure]; apply lex5_4 <;> omega
  · simp_wf
    have hp_lt := rMeasure_peelZeroR_lt (R := g :: gs) (fun h => nomatch h)
    have hpush := rMeasure_pushZerosR_le (3 * k_er + 2) ((.W01, 0) :: (peelZeroR (g :: gs)).2)
    simp [rMeasure] at hpush ⊢; exact lex5_2 (by omega)
  · simp_wf
    rename_i _ hp1
    have hp_eq1 := rMeasure_peelZeroR_eq1 hp1
    have hpush := rMeasure_pushZerosR_le (3 * k_er + 2) ((.D011, 0) :: (peelZeroR (g :: gs)).2)
    simp [rMeasure] at hpush ⊢; exact lex5_2 (by omega)
  · simp_wf
    rename_i _ _ hp2
    have hp_eq2 := rMeasure_peelZeroR_eq2 hp2
    have hpush := rMeasure_pushZerosR_le (3 * k_er + 2) ((.T0111, 0) :: (peelZeroR (g :: gs)).2)
    simp [rMeasure] at hpush ⊢; exact lex5_2 (by omega)

private def okFr (k_fr c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  match R with
  | [] =>
      if 1 ≤ ar then okClXs c b (pushZerosR (3 * k_fr + 3) [(.W01, 0)]) (ar - 1)
      else false
  | f :: rs =>
      let p1 := peelZeroR (f :: rs)
      if p1.1 ≠ 0 then false
      else if p1.2 = [] then false
      else
        let p2 := peelZeroR p1.2
        if c = 1 || c = 3 then
          if 1 ≤ ar then
            if p2.1 = 0 then okClXs c b (pushZerosR (3 * k_fr + 3) ((.W01, 0) :: p2.2)) (ar - 1)
            else if p2.1 = 1 then okClXs c b (pushZerosR (3 * k_fr + 3) ((.D011, 0) :: p2.2))
              (ar - 1)
            else if p2.1 = 2 then okClXs c b (pushZerosR (3 * k_fr + 3) ((.T0111, 0) :: p2.2))
              (ar - 1)
            else false
          else false
        else if decide (5 ≤ c) && decide (2 * k_fr + 3 ≤ b) then
          if p2.1 = 0 then okEr 0 (c - 4) b (pushZerosR (3 * k_fr + 2) ((.W01, 0) :: p2.2)) ar
          else if p2.1 = 1 then okEr 0 (c - 4) b (pushZerosR (3 * k_fr + 2) ((.D011, 0) :: p2.2)) ar
          else if p2.1 = 2 then okEr 0 (c - 4) b (pushZerosR (3 * k_fr + 2)
            ((.T0111, 0) :: p2.2)) ar
          else false
        else false
termination_by (ar, 3 * k_fr + 2 + rMeasure R, c, 0, 4)
decreasing_by
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · simp_wf
    have h5 : (decide (5 ≤ c) && decide (2 * k_fr + 3 ≤ b)) = true := by assumption
    have hne1 : p1.2 ≠ [] := by assumption
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have h1 := rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h)
    have h2 := rMeasure_peelZeroR_lt (R := p1.2) hne1
    have hpush := rMeasure_pushZerosR_le (3 * k_fr + 2) ((.W01, 0) :: p2.2)
    have hrw : rMeasure ((.W01, 0) :: p2.2) = 2 + rMeasure p2.2 := rfl
    dsimp only [p1, p2] at hne1 h2 hpush hrw ⊢
    exact lex5_3 (by omega) (by omega)
  · simp_wf
    have h5 : (decide (5 ≤ c) && decide (2 * k_fr + 3 ≤ b)) = true := by assumption
    have hp2_1 : p2.1 = 1 := by assumption
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have h1 := rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h)
    have h2 := rMeasure_peelZeroR_eq1 hp2_1
    have hpush := rMeasure_pushZerosR_le (3 * k_fr + 2) ((.D011, 0) :: p2.2)
    have hrd : rMeasure ((.D011, 0) :: p2.2) = 3 + rMeasure p2.2 := rfl
    dsimp only [p1, p2] at h2 hpush hrd ⊢
    exact lex5_3 (by omega) (by omega)
  · simp_wf
    have h5 : (decide (5 ≤ c) && decide (2 * k_fr + 3 ≤ b)) = true := by assumption
    have hp2_2 : p2.1 = 2 := by assumption
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have h1 := rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h)
    have h2 := rMeasure_peelZeroR_eq2 hp2_2
    have hpush := rMeasure_pushZerosR_le (3 * k_fr + 2) ((.T0111, 0) :: p2.2)
    have hrt : rMeasure ((.T0111, 0) :: p2.2) = 4 + rMeasure p2.2 := rfl
    dsimp only [p1, p2] at h2 hpush hrt ⊢
    exact lex5_3 (by omega) (by omega)

private def okD0011 (k c b : ℕ) (rest : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  if k % 2 = 0 then
    okBrEp (3 * (k / 2) + 1) c b rest ar
  else
    okBrNormal ((2 ^ (3 * (k / 2) + 4)) * c + 1) (b + 3 * k + 5) rest ar
termination_by (ar, rMeasure rest, 0, 0, 4)
decreasing_by
  all_goals
    exact lex5_5 (by decide)

private def okT00111 (k c b : ℕ) (rest : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  if k % 2 = 0 then
    okErEp 0 (3 * (k / 2) + 1) c b rest ar
  else
    okEr 0 ((2 ^ (3 * (k / 2) + 4)) * c + 1) (b + 3 * k + 5) rest ar
termination_by (ar, 3 * k + 5 + rMeasure rest, 0, rest.length + 1, 4)
decreasing_by
  · simp_wf
    by_cases hk0 : k = 0
    · subst hk0; exact lex5_4 rfl (by omega)
    · exact lex5_2 (by omega)
  · simp_wf; exact lex5_2 (by omega)

private def okEr (k c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  match R with
  | [] => okAll2Core k c b []
  | (.W001, d0) :: rest => okEr (k + d0 + 1) c b rest ar
  | (.W01, _) :: rest => decide (1 ≤ c) && decide (2 * k + 3 ≤ b) && okFr k c b rest ar
  | (.D0011, _) :: rest => decide (1 ≤ c) && decide (2 * k + 3 ≤ b) && okD0011 k c b rest ar
  | (.T00111, _d0) :: rest => decide (1 ≤ c) && decide (2 * k + 3 ≤ b) && okT00111 k c b rest ar
  | (.D011, _) :: _ => true
  | (.T0111, _) :: _ => true
  | (.Z00, d0) :: rest =>
      match rest with
      | [] => false
      | g :: gs =>
          if all2R ((.Z00, d0) :: g :: gs) && decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c) then
            okAll2Core k c b ((.Z00, d0) :: g :: gs)
          else if c = 1 || c = 3 then
            if 1 ≤ ar then
              let p := peelZeroR (g :: gs)
              if p.1 = 0 then
                okClXs c b (pushZerosR (3 * k + 2) ((.W01, 0) :: p.2)) (ar - 1)
              else if p.1 = 1 then
                okClXs c b (pushZerosR (3 * k + 2) ((.D011, 0) :: p.2)) (ar - 1)
              else if p.1 = 2 then
                okClXs c b (pushZerosR (3 * k + 2) ((.T0111, 0) :: p.2)) (ar - 1)
              else false
            else false
          else if decide (5 ≤ c) && decide (2 * k + 3 ≤ b) then
            let p := peelZeroR (g :: gs)
            if p.1 = 0 then
              okEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((.W01, 0) :: p.2)) ar
            else if p.1 = 1 then
              okEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((.D011, 0) :: p.2)) ar
            else if p.1 = 2 then
              okEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((.T0111, 0) :: p.2)) ar
            else false
          else false
termination_by (ar, 3 * k + rMeasure R, c, R.length, 5)
decreasing_by
  · simp_wf; simp [rMeasure]; apply lex5_4 <;> omega
  · simp_wf; simp [rMeasure]; apply lex5_4 <;> omega
  · simp_wf; simp [rMeasure]; apply lex5_2; omega
  · simp_wf
    have hr : 3 * k + rMeasure ((.T00111, _d0) :: rest) = 3 * k + 5 + rMeasure rest := by
      simp [rMeasure]; omega
    rw [hr]
    exact lex5_3_or_4 (by omega) (by simp) (by decide)
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · simp_wf
    rename_i h_cond _hp0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_cond
    have hp_lt := rMeasure_peelZeroR_lt (R := g :: gs) (fun h => nomatch h)
    have hpush := rMeasure_pushZerosR_le (3 * k + 1) ((.W01, 0) :: (peelZeroR (g :: gs)).2)
    have hr0 : rMeasure ((.W01, 0) :: (peelZeroR (g :: gs)).2) = 2
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    have hrg : rMeasure ((.Z00, d0) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
    exact lex5_3 (by omega) (by omega)
  · simp_wf
    rename_i h_cond _ hp1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_cond
    have hp_eq1 := rMeasure_peelZeroR_eq1 hp1
    have hpush := rMeasure_pushZerosR_le (3 * k + 1) ((.D011, 0) :: (peelZeroR (g :: gs)).2)
    have hr1 : rMeasure ((.D011, 0) :: (peelZeroR (g :: gs)).2) = 3
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    have hrg : rMeasure ((.Z00, d0) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
    exact lex5_3 (by omega) (by omega)
  · simp_wf
    rename_i h_cond _ _ hp2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h_cond
    have hp_eq2 := rMeasure_peelZeroR_eq2 hp2
    have hpush := rMeasure_pushZerosR_le (3 * k + 1) ((.T0111, 0) :: (peelZeroR (g :: gs)).2)
    have hr2 : rMeasure ((.T0111, 0) :: (peelZeroR (g :: gs)).2) = 4
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    have hrg : rMeasure ((.Z00, d0) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
    exact lex5_3 (by omega) (by omega)

private def okClXs (c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ) : Bool :=
  match R with
  | [] => false
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      if p.1 ≠ 0 then false
      else if c = 1 then
        let j := (b - 3) / 2
        okEr 0 ((2 ^ (j + 1)) - 1) b (f :: rs) ar
      else if c = 3 then
        let j := (b - 5) / 2
        okBrNormal ((2 ^ (j + 3)) - 1) (b + 2) p.2 ar
      else if 5 ≤ c then
        okEr 0 (c - 4) b p.2 ar
      else false
termination_by (ar, rMeasure R + 1, 0, 0, 0)
decreasing_by
  all_goals
    simp_wf
    have hle := rMeasure_peelZeroR_le (f :: rs)
    exact lex5_2 (by omega)

end

private def compSl : List (TokL × ℕ) → ℕ
  | [] => 0
  | [(.O1, _)] => 0
  | (.O01, d) :: rest => (2 ^ (d + 1)) * (compSl rest + 1) - 1
  | (.O1, d) :: rest => (2 ^ ((d + 1) / 2)) * compSl rest

private def validSlTail : List (TokL × ℕ) → Bool
  | [(.O1, d)] => decide (d % 2 = 0)
  | (.O1, d) :: f2 :: rest => decide (d % 2 = 1) && validSlTail (f2 :: rest)
  | (.O01, _) :: f2 :: rest => validSlTail (f2 :: rest)
  | _ => false

private def validSlStruct (sl : List (TokL × ℕ)) : Bool :=
  match sl with
  | (.O01, _) :: f2 :: rest =>
      validSlTail (f2 :: rest) && decide (7 ≤ stackBitLen specL sl)
  | _ => false

private def isEpL : List (TokL × ℕ) → Bool
  | (.O01, 0) :: (.O1, d1) :: _ :: _ => decide (d1 % 2 = 0)
  | _ => false

private def validStateBool (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  match L with
  | [] => false
  | [_] => false
  | (.O1, d0) :: xs =>
      if isEpL xs then
        match xs with
        | (.O01, 0) :: (.O1, d1) :: f2 :: r2 =>
            let sl := f2 :: r2
            let j := d1 / 2
            if !validSlStruct sl || !decide (1 ≤ j) then false
            else
              match m with
              | .ER =>
                  decide (d0 % 3 = 0) && okErEp (d0 / 3) j (compSl sl) (stackBitLen specL sl) R 3
              | .BR =>
                  decide (d0 % 3 = 2) && decide (R = []) &&
                    okEr 0 ((2 ^ (j + 1)) * compSl sl - 1) (stackBitLen specL sl + 2 * j + 2)
                      (pushZerosR d0 [(.W01, 0)]) 3
              | _ => false
        | _ => false
      else if !validSlStruct xs then false
      else
        let c := compSl xs
        let b := stackBitLen specL xs
        match m with
        | .ER => decide (d0 % 3 = 0) && okEr (d0 / 3) c b R 3
        | .BR =>
            decide (d0 % 3 = 2) && decide (R = []) &&
              okClXs c b (pushZerosR d0 [(.W01, 0)]) 3
        | .FR => decide (d0 % 3 = 2) && okFr (d0 / 3) c b R 3
        | .CL => false
  | (.O01, d0) :: f1 :: rest =>
      match m with
      | .ER => false
      | .FR => false
      | m =>
          let xs := (.O01, d0) :: f1 :: rest
          if isEpL xs then
            match m, f1, rest with
            | .BR, (.O1, d1), f2 :: r2 =>
                let sl := f2 :: r2
                validSlStruct sl && okBrEp (d1 / 2) (compSl sl) (stackBitLen specL sl) R 3
            | .CL, (.O1, d1), f2 :: r2 =>
                let sl := f2 :: r2
                let j := d1 / 2
                validSlStruct sl && decide (1 ≤ j) &&
                  okEr 0 ((2 ^ (j + 1)) * compSl sl - 1) (stackBitLen specL sl + 2 * j + 2) R 3
            | _, _, _ => false
          else if !validSlStruct xs then false
          else
            let c := compSl xs
            let b := stackBitLen specL xs
            match m with
            | .BR =>
                if c = 1 then
                  match f1 with
                  | (.O1, d1) => okBrEp (d1 / 2) 1 1 R 3
                  | _ => false
                else okBrNormal c b R 3
            | .CL => okClXs c b R 3
            | _ => false

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  AnchoredFrames specR s.R ∧ validStateBool s.mode s.L s.R = true

-- 3. Encoding Lemmas & Raw TM Step Soundness
-- ============================================================================

private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

private theorem evalCfg_mk_cl (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.CL, rL, rR, L, R⟩ = (eL L) <{{2}} (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_mk_br (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.BR, rL, rR, L, R⟩ = (eL L) {{1}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_mk_er (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.ER, rL, rR, L, R⟩ = (eL L) {{4}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_mk_fr (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.FR, rL, rR, L, R⟩ = (eL L) {{0}}> (eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl
private theorem chkLR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> default))
    (hc : checkHeadRight true true target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound n q ls rs q' ls' rs' default default (fun _ => rfl) (fun _ =>
    rfl) hc

private theorem chk {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound (bL := false) (bR := false) n q ls rs q' ls' rs' l r
    (fun h => nomatch h) (fun h => nomatch h) hc

private theorem eL_O1 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.O1, d) :: L) = (([1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  simp [eL, specL]

private theorem eL_O01 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.O01, d) :: L) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  simp [eL, specL]

private theorem eL_pushO1 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushO1 n L) = (([1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eL_pushO01 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushO01 n L) = (([0, 1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eL_pushO01Cnt :
    ∀ (cnt : ℕ) (L : List (TokL × ℕ)),
      eL (pushO01Cnt cnt L) = (([0, 1] : List (Fin 2)) ^ cnt) +> eL L
  | 0, _L => rfl
  | k + 1, L => eL_pushO01 k L

private theorem eL_peelO1 :
    ∀ (d : ℕ) (r : List (TokL × ℕ)), [1] +> eL (peelO1 d r) = eL ((.O1, d) :: r)
  | 0, r => by simp [peelO1, eL, specL]
  | d + 1, r => by simp only [peelO1, eL_O1]; rfl

private theorem eL_peelO01 :
    ∀ (d : ℕ) (r : List (TokL × ℕ)), [0, 1] +> eL (peelO01 d r) = eL ((.O01, d) :: r)
  | 0, r => by simp [peelO01, eL, specL]
  | d + 1, r => by simp only [peelO01, eL_O01]; rfl

private theorem eL_pushZeroFromO1 (d : ℕ) (r : List (TokL × ℕ)) :
    eL (pushZeroFromO1 ((.O1, d) :: r)) = [0] +> eL ((.O1, d) :: r) := by
  dsimp only [pushZeroFromO1]
  rw [eL_pushO01 0 (peelO1 d r)]
  change [0, 1] +> eL (peelO1 d r) = [0] +> eL ((.O1, d) :: r)
  rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, append_assoc_blank, eL_peelO1]

private theorem eR_W001 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W001, d) :: R) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  simp [eR, specR]

private theorem eR_f {t : TokR} (d : ℕ) (R : List (TokR × ℕ)) (ht : specR.stride t = 0 := by
    decide) :
    eR ((t, d) :: R) = specR.word t +> eR R := by
  rw [eR, encHalf_cons, ht, Nat.zero_mul]
  cases t <;> first | contradiction | rfl

private theorem eR_pushW001 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushW001 n R) = (([0, 0, 1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eR_peelW001 :
    ∀ (d : ℕ) (r : List (TokR × ℕ)), [0, 0, 1] +> eR (peelW001 d r) = eR ((.W001, d) :: r)
  | 0, r => by simp [peelW001, eR, specR]
  | d + 1, r => by simp only [peelW001, eR_W001]; rfl

private theorem eR_bumpZeroR : ∀ R : List (TokR × ℕ), eR (bumpZeroR R) = [0] +> eR R
  | [] => by simp [bumpZeroR, eR, specR, ListBlank.cons_zero_default]
  | (.Z00, d) :: rest => by
      dsimp only [bumpZeroR]
      rw [eR_f, eR_bumpZeroR rest, eR_f]
      rfl
  | (.W01, d) :: rest => by
      dsimp only [bumpZeroR]
      rw [eR_pushW001 0 rest, eR_f]
      rfl
  | (.W001, d) :: rest => by
      dsimp only [bumpZeroR]
      rw [eR_f, eR_f, ← eR_peelW001 d rest]
      rfl
  | (.D011, d) :: rest => by
      dsimp only [bumpZeroR]
      rw [eR_f, eR_f]
      rfl
  | (.D0011, d) :: rest => by
      dsimp only [bumpZeroR]
      rw [eR_f, eR_f, eR_f]
      rfl
  | (.T0111, d) :: rest => by
      dsimp only [bumpZeroR]
      rw [eR_f, eR_f]
      rfl
  | (.T00111, d) :: rest => by
      dsimp only [bumpZeroR]
      rw [eR_f, eR_f, eR_f]
      rfl
private theorem eR_prependZ00 :
    ∀ (q : ℕ) (R : List (TokR × ℕ)),
      eR (prependZ00 q R) = (([0] : List (Fin 2)) ^ (2 * q)) +> eR R
  | 0, R => rfl
  | q + 1, R => by
      rw [prependZ00, eR_f, eR_prependZ00 q R, show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      rfl

private theorem eR_pushZerosR (cnt : ℕ) (R : List (TokR × ℕ)) :
    eR (pushZerosR cnt R) = (([0] : List (Fin 2)) ^ cnt) +> eR R := by
  dsimp only [pushZerosR]
  rw [eR_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd, eR_bumpZeroR, ← append_assoc_blank, list_pow_append_one,
      show 2 * (cnt / 2) + 1 = cnt by omega]
  · rw [ite_eq_right hodd, show 2 * (cnt / 2) = cnt by omega]

private theorem eR_peelZeroR :
    ∀ R : List (TokR × ℕ),
      eR R = [0] +> ((([1] : List (Fin 2)) ^ (peelZeroR R).1) +> eR (peelZeroR R).2)
  | [] => by
      change eR [] = [0] +> eR []
      exact ListBlank.cons_zero_default.symm
  | (.Z00, d) :: rest => by
      change eR ((.Z00, d) :: rest) = [0] +> eR (bumpZeroR rest)
      rw [eR_f, eR_bumpZeroR rest]
      rfl
  | (.W001, d) :: rest => by
      change eR ((.W001, d) :: rest) = [0] +> eR ((.W01, 0) :: peelW001 d rest)
      rw [eR_f (t := .W01),
        show ([0] : List (Fin 2)) +> (specR.word .W01 +> eR (peelW001 d rest)) =
          [0, 0, 1] +> eR (peelW001 d rest) from rfl,
        eR_peelW001]
  | (.D0011, d) :: rest => by
      dsimp only [peelZeroR]
      rw [eR_f, eR_f]
      rfl
  | (.W01, d) :: rest => by
      dsimp only [peelZeroR]
      rw [eR_f]
      rfl
  | (.D011, d) :: rest => by
      dsimp only [peelZeroR]
      rw [eR_f]
      rfl
  | (.T00111, d) :: rest => by
      dsimp only [peelZeroR]
      rw [eR_f, eR_f]
      rfl
  | (.T0111, d) :: rest => by
      dsimp only [peelZeroR]
      rw [eR_f]
      rfl
private theorem pow_one_snoc (w : List (Fin 2)) (k : ℕ) (r : ListBlank (Fin 2)) :
    (w ^ k) +> (w +> r) = (w ^ (k + 1)) +> r := by
  rw [← append_assoc_blank, list_pow_append_one]

private theorem walkOnesLeftC :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      ((([1] : List (Fin 2)) ^ k +> l) <{{2}} r) [target_tm]⊢^{k}
        (l <{{2}} (([0] : List (Fin 2)) ^ k +> r))
  | 0, l, r => rfl
  | k + 1, l, r => by
      have h1 : (([1] +> (([1] : List (Fin 2)) ^ k +> l)) <{{2}} r) [target_tm]⊢^{1}
          ((([1] : List (Fin 2)) ^ k +> l) <{{2}} ([0] +> r)) :=
        step_headLeft_left rfl _ r
      have h2 := walkOnesLeftC k l ([0] +> r)
      rw [pow_one_snoc [0] k r] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 1 + k = k + 1 by omega] at h12

private theorem shiftOnesLeftD :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      ((([1] : List (Fin 2)) ^ k +> l) <{{3}} ([0] +> r)) [target_tm]⊢^{3 * k}
        (l <{{3}} ([0] +> (([1] : List (Fin 2)) ^ k +> r)))
  | 0, l, r => rfl
  | k + 1, l, r => by
      set l' := ([1] : List (Fin 2)) ^ k +> l
      have s1 : (([1] +> l') <{{3}} ([0] +> r)) [target_tm]⊢^{1}
          (([0] +> l') {{1}}> ([0] +> r)) :=
        step_headLeft_right rfl l' ([0] +> r)
      have s2 : (([0] +> l') {{1}}> ([0] +> r)) [target_tm]⊢^{1}
          (([0] +> l') <{{2}} ([1] +> r)) :=
        step_headRight_left rfl ([0] +> l') r
      have s3 : (([0] +> l') <{{2}} ([1] +> r)) [target_tm]⊢^{1}
          (l' <{{3}} ([0] +> ([1] +> r))) :=
        step_headLeft_left rfl l' ([1] +> r)
      have h1 : (([1] +> l') <{{3}} ([0] +> r)) [target_tm]⊢^{3}
          (l' <{{3}} ([0] +> ([1] +> r))) :=
        multiStep_trans (multiStep_trans s1 s2) s3
      have h2 := shiftOnesLeftD k l ([1] +> r)
      rw [pow_one_snoc [1] k r] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 3 + 3 * k = 3 * (k + 1) by omega] at h12

private theorem walkPairsB :
    ∀ (q : ℕ) (l r : ListBlank (Fin 2)),
      (l {{1}}> (([1] : List (Fin 2)) ^ (2 * q) +> r)) [target_tm]⊢^{2 * q}
        ((([0, 1] : List (Fin 2)) ^ q +> l) {{1}}> r)
  | 0, l, r => rfl
  | q + 1, l, r => by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      change (l {{1}}> ([1, 1] +> (([1] : List (Fin 2)) ^ (2 * q) +> r)))
        [target_tm]⊢^{(2 * q + 1) + 1}
        ((([0, 1] : List (Fin 2)) ^ (q + 1) +> l) {{1}}> r)
      have h1 : (l {{1}}> ([1, 1] +> (([1] : List (Fin 2)) ^ (2 * q) +> r))) [target_tm]⊢^{2}
          (([0, 1] +> l) {{1}}> (([1] : List (Fin 2)) ^ (2 * q) +> r)) :=
        chk 2 1 1 [] [1, 1] [0, 1] [] l (([1] : List (Fin 2)) ^ (2 * q) +> r) rfl rfl (by decide)
      have h2 := walkPairsB q ([0, 1] +> l) r
      rw [pow_one_snoc [0, 1] q l] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 2 + 2 * q = (2 * q + 1) + 1 by omega] at h12

private theorem finishOnesB_raw (m : ℕ) (L_at_B : List (TokL × ℕ)) (Rs : List (TokR × ℕ)) :
    ((eL L_at_B) {{1}}> (([1] : List (Fin 2)) ^ m +> eR Rs)) [target_tm]⊢^{m}
      evalCfg (finishOnesB L_at_B m Rs) := by
  by_cases hm0 : m = 0
  · subst hm0; rfl
  · dsimp only [finishOnesB]
    rw [ite_eq_right hm0]
    by_cases heven : m % 2 = 0
    · rw [ite_eq_left heven, evalCfg_mk_br, eL_pushO01Cnt]
      have hm : m = 2 * (m / 2) := by omega
      have hw := walkPairsB (m / 2) (eL L_at_B) (eR Rs)
      rwa [← hm] at hw
    · rw [ite_eq_right heven, evalCfg_mk_er, eL_pushO1 0, eL_pushO01Cnt]
      have hm : m = 2 * (m / 2) + 1 := by omega
      have hsplit : (([1] : List (Fin 2)) ^ m) +> eR Rs =
          (([1] : List (Fin 2)) ^ (2 * (m / 2))) +> ([1] +> eR Rs) := by
        conv_lhs => rw [hm]
        rw [← pow_one_snoc [1] (2 * (m / 2)) (eR Rs)]
      rw [hsplit]
      have h1 := walkPairsB (m / 2) (eL L_at_B) ([1] +> eR Rs)
      have h2 : ((([0, 1] : List (Fin 2)) ^ (m / 2) +> eL L_at_B) {{1}}>
          ([1] +> eR Rs)) [target_tm]⊢^{1}
          ((([1] : List (Fin 2)) ^ 1 +> (([0, 1] : List (Fin 2)) ^ (m / 2) +> eL L_at_B)) {{4}}>
            eR Rs) :=
        chk 1 1 4 [] [1] [1] [] (([0, 1] : List (Fin 2)) ^ (m / 2) +> eL L_at_B) (eR Rs)
          rfl rfl (by decide)
      have h12 := multiStep_trans h1 h2
      rwa [← hm] at h12

private theorem bounceTailB_raw (tailL : List (TokL × ℕ)) (r_ones extra : ℕ)
    (Rs : List (TokR × ℕ)) {s' : Sys}
    (hr : 1 ≤ r_ones)
    (hb : bounceTailB tailL r_ones extra Rs = some s') :
    ((eL tailL) <{{3}} ([0] +> (([1] : List (Fin 2)) ^ (r_ones + extra) +> eR Rs)))
      [target_tm]⊢^{3 + (r_ones + extra - 1)} evalCfg s' := by
  have htot : r_ones + extra = (r_ones + extra - 1) + 1 := by omega
  cases tailL with
  | nil =>
      dsimp only [bounceTailB] at hb; injection hb with hs'; subst hs'
      rw [htot]
      have h0 : eL [] = [0] +> (default : ListBlank (Fin 2)) :=
        ListBlank.cons_zero_default.symm
      rw [h0]
      set r_rem := ([1] : List (Fin 2)) ^ (r_ones + extra - 1) +> eR Rs
      have h1 : (([0] +> (default : ListBlank (Fin 2))) <{{3}} ([0] +> ([1] +> r_rem)))
          [target_tm]⊢^{3}
          ((eL [(.O01, 0), (.O1, 0)]) {{1}}> r_rem) := by
        have s1 : (([0] +> (default : ListBlank (Fin 2))) <{{3}} ([0] +> ([1] +> r_rem)))
            [target_tm]⊢^{1}
            (([1] +> (default : ListBlank (Fin 2))) {{3}}> ([0] +> ([1] +> r_rem))) := by
          rw [multiStep_one]
          exact step_headLeft_right rfl (default : ListBlank (Fin 2)) ([0] +> ([1] +> r_rem))
        have s23 : (([1] +> (default : ListBlank (Fin 2))) {{3}}> ([0] +> ([1] +> r_rem)))
            [target_tm]⊢^{2}
            ((eL [(.O01, 0), (.O1, 0)]) {{1}}> r_rem) :=
          chk 2 3 1 [1] [0, 1] [0, 1, 1] [] default r_rem rfl
            (by simp [eL, specL]) (by decide)
        exact multiStep_trans s1 s23
      exact multiStep_trans h1 (finishOnesB_raw (r_ones + extra - 1) [(.O01, 0), (.O1, 0)] Rs)
  | cons f2 r2 =>
      rcases f2 with ⟨t2, d2⟩
      cases t2 with
      | O1 => nomatch hb
      | O01 =>
          dsimp only [bounceTailB] at hb; injection hb with hs'; subst hs'
          rw [← eL_peelO01 d2 r2, htot]
          set l_rem := eL (peelO01 d2 r2)
          set r_rem := ([1] : List (Fin 2)) ^ (r_ones + extra - 1) +> eR Rs
          have h1 : (([0, 1] +> l_rem) <{{3}} ([0] +> ([1] +> r_rem)))
              [target_tm]⊢^{3}
              (([0, 1, 1, 1] +> l_rem) {{1}}> r_rem) := by
            have s1 : (([0] +> ([1] +> l_rem)) <{{3}} ([0] +> ([1] +> r_rem)))
                [target_tm]⊢^{1}
                (([1] +> ([1] +> l_rem)) {{3}}> ([0] +> ([1] +> r_rem))) :=
              step_headLeft_right rfl ([1] +> l_rem) ([0] +> ([1] +> r_rem))
            have s23 : (([1] +> ([1] +> l_rem)) {{3}}> ([0] +> ([1] +> r_rem)))
                [target_tm]⊢^{2}
                (([0, 1, 1, 1] +> l_rem) {{1}}> r_rem) :=
              chk 2 3 1 [1, 1] [0, 1] [0, 1, 1, 1] [] l_rem r_rem rfl rfl (by decide)
            exact multiStep_trans s1 s23
          have heqL : eL (pushZeroFromO1 (pushO1 2 (peelO01 d2 r2))) = [0, 1, 1, 1] +> l_rem := by
            have hp : ∃ d3 r3, pushO1 2 (peelO01 d2 r2) = (.O1, d3) :: r3 := by
              cases peelO01 d2 r2 with
              | nil => exact ⟨2, [], rfl⟩
              | cons g gs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg <;> exact ⟨_, _, rfl⟩
            rcases hp with ⟨d3, r3, hpush⟩
            dsimp only [l_rem]
            rw [hpush, eL_pushZeroFromO1, ← hpush, eL_pushO1 2]
            rfl
          rw [← heqL] at h1
          exact multiStep_trans h1
            (finishOnesB_raw (r_ones + extra - 1) (pushZeroFromO1 (pushO1 2 (peelO01 d2 r2))) Rs)

private theorem stepClO01_h4 (l r : ListBlank (Fin 2)) :
    (([0, 1] +> l) <{{2}} r) [target_tm]⊢^{4}
      (l <{{3}} ([0] +> (([1] : List (Fin 2)) ^ 1 +> r))) := by
  have s1 : (([0, 1] +> l) <{{2}} r) [target_tm]⊢^{1} (([1] +> l) <{{3}} ([0] +> r)) :=
    step_headLeft_left rfl ([1] +> l) r
  have s2 : (([1] +> l) <{{3}} ([0] +> r)) [target_tm]⊢^{1} (([0] +> l) {{1}}> ([0] +> r)) :=
    step_headLeft_right rfl l ([0] +> r)
  have s3 : (([0] +> l) {{1}}> ([0] +> r)) [target_tm]⊢^{1} (([0] +> l) <{{2}} ([1] +> r)) :=
    step_headRight_left rfl ([0] +> l) r
  have s4 : (([0] +> l) <{{2}} ([1] +> r)) [target_tm]⊢^{1}
      (l <{{3}} ([0] +> (([1] : List (Fin 2)) ^ 1 +> r))) :=
    step_headLeft_left rfl l ([1] +> r)
  exact multiStep_trans (multiStep_trans (multiStep_trans s1 s2) s3) s4

private theorem stepClO01_raw (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s1 : Sys}
    (hs : stepClO01 L R = some s1) :
    ∃ n1, 7 ≤ n1 ∧ ((eL L) <{{2}} (eR R)) [target_tm]⊢^{n1} evalCfg s1 := by
  cases L with
  | nil => nomatch hs
  | cons f0 rest =>
      rcases f0 with ⟨t0, d⟩
      cases t0 with
      | O1 => nomatch hs
      | O01 =>
          dsimp only [stepClO01] at hs
          have h4 : ((eL ((.O01, d) :: rest)) <{{2}} (eR R)) [target_tm]⊢^{4}
              ((eL (peelO01 d rest)) <{{3}} ([0] +> (([1] : List (Fin 2)) ^ 1 +> eR R))) := by
            rw [← eL_peelO01 d rest]
            exact stepClO01_h4 (eL (peelO01 d rest)) (eR R)
          cases htail : peelO01 d rest with
          | nil =>
              rw [htail] at hs h4
              have hb := bounceTailB_raw [] 1 0 R (by omega) hs
              exact ⟨7, by omega, multiStep_trans h4 hb⟩
          | cons f2 r2 =>
              rw [htail] at hs h4
              rcases f2 with ⟨t2, d2⟩
              cases t2 with
              | O01 =>
                  have hb := bounceTailB_raw ((.O01, d2) :: r2) 1 0 R (by omega) hs
                  exact ⟨7, by omega, multiStep_trans h4 hb⟩
              | O1 =>
                  rw [eL_O1] at h4
                  have hsh := shiftOnesLeftD (d2 + 1) (eL r2) ([1] +> eR R)
                  rw [pow_one_snoc [1] (d2 + 1) (eR R),
                    show d2 + 1 + 1 = d2 + 2 + 0 by omega] at hsh
                  have hb := bounceTailB_raw r2 (d2 + 2) 0 R (by omega) hs
                  refine ⟨4 + 3 * (d2 + 1) + (3 + (d2 + 2 + 0 - 1)), by omega, ?_⟩
                  exact multiStep_trans (multiStep_trans h4 hsh) hb

private theorem stepBrO01_raw (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s2 : Sys}
    (hs : stepBrO01 L R = some s2) :
    ∃ n2, 8 ≤ n2 ∧ ((eL L) {{1}}> (eR R)) [target_tm]⊢^{n2} evalCfg s2 := by
  cases L with
  | nil => nomatch hs
  | cons f0 rest =>
      rcases f0 with ⟨t0, d⟩
      cases t0 with
      | O1 => nomatch hs
      | O01 =>
          dsimp only [stepBrO01] at hs
          have hpR := eR_peelZeroR R
          set extra := (peelZeroR R).1
          set Rs := (peelZeroR R).2
          by_cases hcase : d = 0 ∧ ∃ d2 r2, rest = (.O1, d2) :: r2
          · rcases hcase with ⟨rfl, d2, r2, rfl⟩
            set l_ones := (([1] : List (Fin 2)) ^ (d2 + 2)) +> eL r2
            set r_ones_tail := (([1] : List (Fin 2)) ^ extra) +> eR Rs
            have h2 : ((eL ((.O01, 0) :: (.O1, d2) :: r2)) {{1}}> (eR R)) [target_tm]⊢^{2}
                (l_ones <{{3}} ([0] +> ([1] +> r_ones_tail))) := by
              rw [hpR, eL_O01, eL_O1]
              have hl_eq : ([0, 1] : List (Fin 2)) ^ 1 +> (([1] : List (Fin 2)) ^ (d2 + 1) +> eL r2)
                =
                  [0] +> l_ones := rfl
              rw [hl_eq]
              have s1 : (([0] +> l_ones) {{1}}> ([0] +> r_ones_tail)) [target_tm]⊢^{1}
                  (([0] +> l_ones) <{{2}} ([1] +> r_ones_tail)) :=
                step_headRight_left rfl ([0] +> l_ones) r_ones_tail
              have s2 : (([0] +> l_ones) <{{2}} ([1] +> r_ones_tail)) [target_tm]⊢^{1}
                  (l_ones <{{3}} ([0] +> ([1] +> r_ones_tail))) :=
                step_headLeft_left rfl l_ones ([1] +> r_ones_tail)
              exact multiStep_trans s1 s2
            have hsh := shiftOnesLeftD (d2 + 2) (eL r2) ([1] +> r_ones_tail)
            have hr_eq : (([1] : List (Fin 2)) ^ (d2 + 2)) +> ([1] +> r_ones_tail) =
                (([1] : List (Fin 2)) ^ (d2 + 3 + extra)) +> eR Rs := by
              dsimp only [r_ones_tail]
              rw [pow_one_snoc [1] (d2 + 2) _, ← append_assoc_blank,
                ← list_pow_add, show d2 + 2 + 1 + extra = d2 + 3 + extra by omega]
            rw [hr_eq] at hsh
            have hb := bounceTailB_raw r2 (d2 + 3) extra Rs (by omega) hs
            refine ⟨2 + 3 * (d2 + 2) + (3 + (d2 + 3 + extra - 1)), by omega, ?_⟩
            exact multiStep_trans (multiStep_trans h2 hsh) hb
          · have hfall : bounceTailB (peelO01 d rest) 2 extra Rs = some s2 := by
              cases d with
              | succ d' => exact hs
              | zero =>
                  cases rest with
                  | nil => exact hs
                  | cons g gs =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | O01 => exact hs
                      | O1 => exact False.elim (hcase ⟨rfl, dg, gs, rfl⟩)
            set l_tail := eL (peelO01 d rest)
            set r_tail := (([1] : List (Fin 2)) ^ extra) +> eR Rs
            have h5 : ((eL ((.O01, d) :: rest)) {{1}}> (eR R)) [target_tm]⊢^{5}
                (l_tail <{{3}} ([0] +> (([1] : List (Fin 2)) ^ (2 + extra) +> eR Rs))) := by
              rw [hpR, ← eL_peelO01 d rest]
              have s1 : (([0, 1] +> l_tail) {{1}}> ([0] +> r_tail)) [target_tm]⊢^{1}
                  (([0, 1] +> l_tail) <{{2}} ([1] +> r_tail)) :=
                step_headRight_left rfl ([0, 1] +> l_tail) r_tail
              have s4 := stepClO01_h4 l_tail ([1] +> r_tail)
              have hr_eq : (([1] : List (Fin 2)) ^ 1) +> ([1] +> r_tail) =
                  (([1] : List (Fin 2)) ^ (2 + extra)) +> eR Rs := by
                dsimp only [r_tail]
                change [1, 1] +> (([1] : List (Fin 2)) ^ extra +> eR Rs) =
                  (([1] : List (Fin 2)) ^ (2 + extra)) +> eR Rs
                rw [show (2 + extra : ℕ) = (extra + 1) + 1 by omega]
                rfl
              rw [hr_eq] at s4
              exact multiStep_trans s1 s4
            have hb := bounceTailB_raw (peelO01 d rest) 2 extra Rs (by omega) hfall
            refine ⟨5 + (3 + (2 + extra - 1)), by omega, multiStep_trans h5 hb⟩

private theorem stepClChain_raw (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s' : Sys}
    (hs : stepClChain L R = some s') :
    ∃ n, 7 ≤ n ∧ ((eL L) <{{2}} (eR R)) [target_tm]⊢^{n} evalCfg s' := by
  dsimp only [stepClChain] at hs
  cases h1 : stepClO01 L R with
  | none => rw [h1] at hs; nomatch hs
  | some s1 =>
      rw [h1] at hs
      rcases stepClO01_raw L R h1 with ⟨n1, hn1, hr1⟩
      rcases s1 with ⟨m1, rL1, rR1, L1, R1⟩
      cases m1 with
      | ER | CL | FR =>
          dsimp only at hs; injection hs with hs'; subst hs'
          exact ⟨n1, hn1, hr1⟩
      | BR =>
          cases L1 with
          | nil =>
              dsimp only at hs; injection hs with hs'; subst hs'
              exact ⟨n1, hn1, hr1⟩
          | cons f1 rest1 =>
              rcases f1 with ⟨t1, d1⟩
              cases t1 with
              | O1 =>
                  dsimp only at hs; injection hs with hs'; subst hs'
                  exact ⟨n1, hn1, hr1⟩
              | O01 =>
                  dsimp only at hs
                  by_cases hp0 : (peelZeroR R1).1 = 0
                  · rw [ite_eq_left hp0] at hs
                    rw [evalCfg_mk_br] at hr1
                    rcases stepBrO01_raw ((.O01, d1) :: rest1) R1 hs with ⟨n2, hn2, hr2⟩
                    exact ⟨n1 + n2, by omega, multiStep_trans hr1 hr2⟩
                  · rw [ite_eq_right hp0] at hs
                    injection hs with hs'; subst hs'
                    exact ⟨n1, hn1, hr1⟩

private theorem sweepErW001 (L : List (TokL × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    (evalCfg (mkSys .ER L ((.W001, d) :: rest)))
      [target_tm]⊢^{5 * (d + 1)}
    evalCfg (mkSys .ER (pushO1 (3 * d + 2) L) rest) := by
  rw [evalCfg_mk_er, evalCfg_mk_er, eR_W001, eL_pushO1 (3 * d + 2) L]
  rw [show 3 * d + 2 + 1 = 3 * (d + 1) by omega]
  have hw := walkWordRightRatio (M := target_tm) 5 3 1 4 [] [1] [] [0, 0, 1] (by decide) (d + 1)
    (eL L) (eR rest)
  rwa [Nat.one_mul] at hw
-- ============================================================================
-- 4. Structural Frame & Progress Lemmas (`MergedRunFrames`, `AnchoredFrames`)
-- ============================================================================

private theorem anchoredL_all (L : List (TokL × ℕ)) : AnchoredFrames specL L :=
  anchoredFrames_of_all_nonzero specL (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) L

private theorem mrgL_nil : MergedRunFrames specL [] := trivial

private theorem mrgR_nil : MergedRunFrames specR [] := trivial

private theorem mrgL_pushO1 (n : ℕ) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL (pushO1 n L) :=
  mergedRunFrames_pushRun (by decide) n h

private theorem mrgL_pushO01 (n : ℕ) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL (pushO01 n L) :=
  mergedRunFrames_pushRun (by decide) n h

private theorem mrgR_pushW001 (n : ℕ) {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR (pushW001 n R) :=
  mergedRunFrames_pushRun (by decide) n h

private theorem mrgL_pushO01Cnt :
    ∀ (cnt : ℕ) {L : List (TokL × ℕ)}, MergedRunFrames specL L →
      MergedRunFrames specL (pushO01Cnt cnt L)
  | 0, _, h => h
  | k + 1, _, h => mrgL_pushO01 k h

private theorem mrgL_peelO1 (d : ℕ) {r : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.O1, d) :: r)) : MergedRunFrames specL (peelO1 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

private theorem mrgL_peelO01 (d : ℕ) {r : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.O01, d) :: r)) : MergedRunFrames specL (peelO01 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

private theorem mrgL_pushZeroFromO1 (d : ℕ) {r : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.O1, d) :: r)) :
    MergedRunFrames specL (pushZeroFromO1 ((.O1, d) :: r)) :=
  mrgL_pushO01 0 (mrgL_peelO1 d h)

private theorem mrgL_pushZeroFromO1_pushO1 (n : ℕ) {L : List (TokL × ℕ)}
    (h : MergedRunFrames specL L) :
    MergedRunFrames specL (pushZeroFromO1 (pushO1 n L)) := by
  have hp := mrgL_pushO1 n h
  cases hq : pushO1 n L with
  | nil =>
      cases L with
      | nil => nomatch hq
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> nomatch hq
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      have htf : tf = .O1 := by
        cases L with
        | nil => injection hq with h1 _; injection h1 with htf _; exact htf.symm
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg <;>
              (dsimp only [pushO1, pushRun] at hq; injection hq with h1 _; injection h1 with htf _;
                exact htf.symm)
      subst htf
      rw [hq] at hp
      exact mrgL_pushZeroFromO1 df hp

private theorem ancR_nz {t : TokR} (ht : t ≠ .Z00) (d : ℕ) {R : List (TokR × ℕ)}
    (h : AnchoredFrames specR R) : AnchoredFrames specR ((t, d) :: R) :=
  anchoredFrames_cons_nonzero
    (by cases t <;> first | exact absurd rfl ht | exact ⟨1, by decide, by decide⟩) d h

private theorem ancR_pushW001 (n : ℕ) {R : List (TokR × ℕ)}
    (h : AnchoredFrames specR R) : AnchoredFrames specR (pushW001 n R) :=
  anchoredFrames_pushRun ⟨1, by decide, by decide⟩ n h

private theorem z00_not_last {d : ℕ} (h : AnchoredFrames specR [(.Z00, d)]) : False := by
  rcases h with ⟨x, hx, hne⟩ | ⟨x, hx, _⟩
  · simp only [specR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hne rfl
  · nomatch hx

private theorem bumpZeroR_ne_nil : ∀ {R : List (TokR × ℕ)}, R ≠ [] → bumpZeroR R ≠ []
  | [], h => absurd rfl h
  | (t, d) :: r, _ => by
      cases t with
      | W01 => exact pushRun_ne_nil .W001 0 r
      | Z00 | W001 | D011 | D0011 | T0111 | T00111 => intro hc; nomatch hc
private theorem mrgR_peelW001 (d : ℕ) {r : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.W001, d) :: r)) : MergedRunFrames specR (peelW001 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

private theorem ancR_peelW001 (d : ℕ) {r : List (TokR × ℕ)}
    (h : AnchoredFrames specR ((.W001, d) :: r)) : AnchoredFrames specR (peelW001 d r) := by
  cases d with
  | zero => exact anchoredFrames_tail h
  | succ k => exact ancR_nz (by decide) k (anchoredFrames_tail h)

private theorem mrgR_bumpZeroR :
    ∀ {R : List (TokR × ℕ)}, MergedRunFrames specR R → MergedRunFrames specR (bumpZeroR R)
  | [], _ => trivial
  | (.Z00, _) :: r, h => mergedRunFrames_cons_fixed rfl (mrgR_bumpZeroR (mergedRunFrames_tail h))
  | (.W01, _) :: r, h => mergedRunFrames_pushRun (by decide) 0 (mergedRunFrames_tail h)
  | (.W001, d) :: r, h =>
      mergedRunFrames_cons_fixed rfl
        (mergedRunFrames_cons_fixed rfl (mrgR_peelW001 d h))
  | (.D011, _) :: r, h => mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h)
  | (.D0011, _) :: r, h =>
      mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h))
  | (.T0111, _) :: r, h => mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h)
  | (.T00111, _) :: r, h =>
      mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h))
private theorem ancR_bumpZeroR :
    ∀ {R : List (TokR × ℕ)}, AnchoredFrames specR R → AnchoredFrames specR (bumpZeroR R)
  | [], _ => trivial
  | [(.Z00, _)], h => False.elim (z00_not_last h)
  | (.Z00, _) :: f2 :: r2, h => by
      dsimp only [bumpZeroR]
      exact anchoredFrames_cons_of_ne_nil (TokR.Z00, 0)
        (bumpZeroR_ne_nil (R := f2 :: r2) (fun hc => nomatch hc))
        (ancR_bumpZeroR (anchoredFrames_tail h))
  | (.W01, _) :: r, h => ancR_pushW001 0 (anchoredFrames_tail h)
  | (.W001, d) :: r, h => by
      dsimp only [bumpZeroR]
      exact anchoredFrames_cons_of_ne_nil (TokR.Z00, 0)
        (xs := (TokR.W01, 0) :: peelW001 d r) (fun hc => nomatch hc)
        (ancR_nz (t := TokR.W01) (by decide) 0 (ancR_peelW001 d h))
  | (.D011, _) :: r, h => ancR_nz (t := TokR.D0011) (by decide) 0 (anchoredFrames_tail h)
  | (.D0011, _) :: r, h => by
      dsimp only [bumpZeroR]
      exact anchoredFrames_cons_of_ne_nil (TokR.Z00, 0)
        (xs := (TokR.D011, 0) :: r) (fun hc => nomatch hc)
        (ancR_nz (t := TokR.D011) (by decide) 0 (anchoredFrames_tail h))
  | (.T0111, _) :: r, h => ancR_nz (t := TokR.T00111) (by decide) 0 (anchoredFrames_tail h)
  | (.T00111, _) :: r, h => by
      dsimp only [bumpZeroR]
      exact anchoredFrames_cons_of_ne_nil (TokR.Z00, 0)
        (xs := (TokR.T0111, 0) :: r) (fun hc => nomatch hc)
        (ancR_nz (t := TokR.T0111) (by decide) 0 (anchoredFrames_tail h))
private theorem mrgR_prependZ00 :
    ∀ (q : ℕ) {R : List (TokR × ℕ)}, MergedRunFrames specR R →
      MergedRunFrames specR (prependZ00 q R)
  | 0, _, h => h
  | q + 1, _, h => mergedRunFrames_cons_fixed rfl (mrgR_prependZ00 q h)

private theorem prependZ00_ne_nil :
    ∀ (q : ℕ) {R : List (TokR × ℕ)}, R ≠ [] → prependZ00 q R ≠ []
  | 0, _, hne => hne
  | _ + 1, _, _ => fun hc => nomatch hc

private theorem ancR_prependZ00 :
    ∀ (q : ℕ) {R : List (TokR × ℕ)}, R ≠ [] → AnchoredFrames specR R →
      AnchoredFrames specR (prependZ00 q R)
  | 0, _, _, ha => ha
  | q + 1, _, hne, ha => by
      dsimp only [prependZ00]
      exact anchoredFrames_cons_of_ne_nil (TokR.Z00, 0)
        (prependZ00_ne_nil q hne) (ancR_prependZ00 q hne ha)

private theorem mrgR_pushZerosR (cnt : ℕ) {R : List (TokR × ℕ)}
    (hm : MergedRunFrames specR R) : MergedRunFrames specR (pushZerosR cnt R) := by
  dsimp only [pushZerosR]
  split_ifs
  · exact mrgR_prependZ00 (cnt / 2) (mrgR_bumpZeroR hm)
  · exact mrgR_prependZ00 (cnt / 2) hm

private theorem ancR_pushZerosR (cnt : ℕ) {R : List (TokR × ℕ)} (hne : R ≠ [])
    (ha : AnchoredFrames specR R) : AnchoredFrames specR (pushZerosR cnt R) := by
  dsimp only [pushZerosR]
  split_ifs
  · exact ancR_prependZ00 (cnt / 2) (bumpZeroR_ne_nil hne) (ancR_bumpZeroR ha)
  · exact ancR_prependZ00 (cnt / 2) hne ha

private theorem mrgR_peelZeroR :
    ∀ {R : List (TokR × ℕ)}, MergedRunFrames specR R → MergedRunFrames specR (peelZeroR R).2
  | [], _ => trivial
  | (.Z00, _) :: _r, h => mrgR_bumpZeroR (mergedRunFrames_tail h)
  | (.W001, d) :: _r, h => mergedRunFrames_cons_fixed rfl (mrgR_peelW001 d h)
  | (.D0011, _) :: _r, h => mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h)
  | (.W01, _) :: _r, h => mergedRunFrames_tail h
  | (.D011, _) :: _r, h => mergedRunFrames_tail h
  | (.T00111, _) :: _r, h => mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail h)
  | (.T0111, _) :: _r, h => mergedRunFrames_tail h
private theorem ancR_peelZeroR :
    ∀ {R : List (TokR × ℕ)}, AnchoredFrames specR R → AnchoredFrames specR (peelZeroR R).2
  | [], _ => trivial
  | (.Z00, _) :: r, h => ancR_bumpZeroR (anchoredFrames_tail h)
  | (.W001, d) :: r, h => ancR_nz (by decide) 0 (ancR_peelW001 d h)
  | (.D0011, _) :: r, h => ancR_nz (by decide) 0 (anchoredFrames_tail h)
  | (.W01, _) :: r, h => anchoredFrames_tail h
  | (.D011, _) :: r, h => anchoredFrames_tail h
  | (.T00111, _) :: r, h => ancR_nz (by decide) 0 (anchoredFrames_tail h)
  | (.T0111, _) :: r, h => anchoredFrames_tail h
private theorem bitLenL_O1 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.O1, d) :: r) = d + 1 + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

private theorem bitLenL_O01 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.O01, d) :: r) = 2 * d + 2 + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

private theorem bitLenL_pushO1 (n : ℕ) (L : List (TokL × ℕ)) :
    stackBitLen specL (pushO1 n L) = n + 1 + stackBitLen specL L := by
  have h := stackBitLen_pushRun_eq specL (t := .O1) rfl rfl n L
  simpa [specL] using h

private theorem bitLenL_pushO01 (n : ℕ) (L : List (TokL × ℕ)) :
    stackBitLen specL (pushO01 n L) = 2 * (n + 1) + stackBitLen specL L := by
  have h := stackBitLen_pushRun_eq specL (t := .O01) rfl rfl n L
  simpa [specL] using h

private theorem bitLenL_pushO01Cnt :
    ∀ (cnt : ℕ) (L : List (TokL × ℕ)),
      stackBitLen specL (pushO01Cnt cnt L) = 2 * cnt + stackBitLen specL L
  | 0, L => by simp [pushO01Cnt]
  | k + 1, L => by simp only [pushO01Cnt, bitLenL_pushO01]

private theorem bitLenL_peelO1 :
    ∀ (d : ℕ) (r : List (TokL × ℕ)),
      stackBitLen specL (peelO1 d r) = d + stackBitLen specL r
  | 0, r => by simp [peelO1]
  | d + 1, r => by simp only [peelO1, bitLenL_O1]

private theorem bitLenL_pushZeroFromO1 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL (pushZeroFromO1 ((.O1, d) :: r)) =
      1 + stackBitLen specL ((.O1, d) :: r) := by
  simp only [pushZeroFromO1, bitLenL_pushO01, bitLenL_peelO1, bitLenL_O1]; omega

private theorem bitLenR_Z00 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.Z00, d) :: r) = 2 + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega

private theorem bitLenR_W01 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.W01, d) :: r) = 2 + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega

private theorem bitLenR_D011 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.D011, d) :: r) = 3 + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega

private theorem bitLenR_D0011 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.D0011, d) :: r) = 4 + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega

private theorem bitLenR_T0111 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.T0111, d) :: r) = 4 + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega

private theorem bitLenR_T00111 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.T00111, d) :: r) = 5 + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega
private theorem bitLenR_W001 (d : ℕ) (r : List (TokR × ℕ)) :
    stackBitLen specR ((.W001, d) :: r) = 3 * (d + 1) + stackBitLen specR r := by
  simp only [stackBitLen, frameBitLen, specR, List.length]; omega

private theorem bitLenR_pushW001_zero (r : List (TokR × ℕ)) :
    stackBitLen specR (pushW001 0 r) = 3 + stackBitLen specR r := by
  have h := stackBitLen_pushRun_eq specR (t := .W001) rfl rfl 0 r
  simpa [specR] using h

private theorem bitLenR_peelW001 :
    ∀ (d : ℕ) (r : List (TokR × ℕ)),
      stackBitLen specR (peelW001 d r) = 3 * d + stackBitLen specR r
  | 0, r => by simp [peelW001]
  | d + 1, r => by simp only [peelW001, bitLenR_W001]

private theorem bitLenR_bumpZeroR_eq :
    ∀ {R : List (TokR × ℕ)}, MergedRunFrames specR R → AnchoredFrames specR R → R ≠ [] →
      stackBitLen specR (bumpZeroR R) = 1 + stackBitLen specR R
  | [], _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: f2 :: r2, hm, ha, _ => by
      have ih := bitLenR_bumpZeroR_eq (mergedRunFrames_tail hm) (anchoredFrames_tail ha)
        (fun hc => nomatch hc)
      simp only [bumpZeroR, bitLenR_Z00]; omega
  | (.W01, d) :: r, _, _, _ => by
      simp only [bumpZeroR, bitLenR_pushW001_zero, bitLenR_W01]; omega
  | (.W001, d) :: r, _, _, _ => by
      simp only [bumpZeroR, bitLenR_Z00, bitLenR_W01, bitLenR_W001, bitLenR_peelW001]; omega
  | (.D011, d) :: r, _, _, _ => by
      simp only [bumpZeroR, bitLenR_D0011, bitLenR_D011]; omega
  | (.D0011, d) :: r, _, _, _ => by
      simp only [bumpZeroR, bitLenR_Z00, bitLenR_D011, bitLenR_D0011]; omega
  | (.T0111, d) :: r, _, _, _ => by
      simp only [bumpZeroR, bitLenR_T00111, bitLenR_T0111]; omega
  | (.T00111, d) :: r, _, _, _ => by
      simp only [bumpZeroR, bitLenR_Z00, bitLenR_T0111, bitLenR_T00111]; omega
private theorem bitLenR_prependZ00 :
    ∀ (q : ℕ) (R : List (TokR × ℕ)),
      stackBitLen specR (prependZ00 q R) = 2 * q + stackBitLen specR R
  | 0, R => by simp [prependZ00]
  | q + 1, R => by
      have ih := bitLenR_prependZ00 q R
      simp only [prependZ00, bitLenR_Z00]; omega

private theorem bitLenR_pushZerosR_eq (cnt : ℕ) {R : List (TokR × ℕ)}
    (hm : MergedRunFrames specR R) (ha : AnchoredFrames specR R) (hne : R ≠ []) :
    stackBitLen specR (pushZerosR cnt R) = cnt + stackBitLen specR R := by
  dsimp only [pushZerosR]
  rw [bitLenR_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd, bitLenR_bumpZeroR_eq hm ha hne]; omega
  · rw [ite_eq_right hodd]; omega

private theorem bitLenR_peelZeroR_eq0 :
    ∀ {R : List (TokR × ℕ)}, MergedRunFrames specR R → AnchoredFrames specR R →
      R ≠ [] → (peelZeroR R).1 = 0 →
      stackBitLen specR R = 1 + stackBitLen specR (peelZeroR R).2
  | [], _, _, hne, _ => absurd rfl hne
  | [(.Z00, _)], _, ha, _, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: f2 :: r2, hm, ha, _, _ => by
      have hb := bitLenR_bumpZeroR_eq (mergedRunFrames_tail hm) (anchoredFrames_tail ha)
        (fun hc => nomatch hc)
      simp only [peelZeroR, bitLenR_Z00]; omega
  | (.W001, d) :: r, _, _, _, _ => by
      simp only [peelZeroR, bitLenR_W001, bitLenR_W01, bitLenR_peelW001]; omega
  | (.D0011, d) :: r, _, _, _, _ => by
      simp only [peelZeroR, bitLenR_D0011, bitLenR_D011]; omega
  | (.W01, _) :: _, _, _, _, hp => nomatch hp
  | (.D011, _) :: _, _, _, _, hp => nomatch hp
  | (.T00111, d) :: r, _, _, _, _ => by
      simp only [peelZeroR, bitLenR_T00111, bitLenR_T0111]; omega
  | (.T0111, _) :: _, _, _, _, hp => nomatch hp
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

private theorem popR_peelZeroR_le {R : List (TokR × ℕ)} (hmR : MergedRunFrames specR R)
    (hp : PopsTop R (peelZeroR R).2) : topFrameBitLen specR R ≤ 4 := by
  cases R with
  | nil => nomatch hp
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z00 | W01 | D011 | T0111 =>
          have hd0 : d = 0 := by
            cases r with
            | nil => exact hmR rfl
            | cons _ _ => exact hmR.1 rfl
          subst hd0; simp [topFrameBitLen, frameBitLen, specR]
      | D0011 | T00111 =>
          rcases hp with ⟨_, heq⟩
          dsimp only [peelZeroR] at heq
          have hl := congrArg List.length heq; simp at hl
      | W001 =>
          rcases hp with ⟨_, heq⟩
          dsimp only [peelZeroR] at heq
          have hl := congrArg List.length heq
          cases d <;> simp [peelW001] at hl

-- ============================================================================
-- 5. Algebraic L-Stack Lemmas (`compSl`, `validSlStruct`, `stepClO01`, `stepBrO01`)
-- ============================================================================

private theorem validSlTail_props :
    ∀ {xs : List (TokL × ℕ)}, MergedRunFrames specL xs → validSlTail xs = true →
      stackBitLen specL xs % 2 = 1 ∧
      (∀ d r, xs = (.O1, d) :: r → compSl xs % 2 = 0 ∧ compSl xs + 1
        ≤ 2 ^ ((stackBitLen specL xs - 1) / 2)) ∧
      (∀ d r, xs = (.O01, d) :: r → compSl xs % 2 = 1 ∧ 1 ≤ compSl xs ∧
        compSl xs < 2 ^ ((stackBitLen specL xs - 1) / 2))
  | [], _, hv => nomatch hv
  | [(.O01, _)], _, hv => nomatch hv
  | [(.O1, d)], _, hv => by
      simp only [validSlTail, decide_eq_true_eq] at hv
      refine ⟨by simp only [stackBitLen, frameBitLen, specL, List.length]; omega,
        ?_, fun _ _ hc => by cases hc⟩
      intro d' r' hc; injection hc with h1 h2; injection h1 with _ hd'; subst hd' h2
      change 0 % 2 = 0 ∧ 0 + 1 ≤ 2 ^ ((stackBitLen specL [(.O1, d)] - 1) / 2)
      exact ⟨rfl, Nat.one_le_pow _ 2 (by omega)⟩
  | (.O1, d) :: f2 :: rest, hm, hv => by
      simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨hodd, hv2⟩
      have hm2 := mergedRunFrames_tail hm
      rcases validSlTail_props hm2 hv2 with ⟨hb2, _, ho01⟩
      have hf2 : ∃ d2, f2 = (.O01, d2) := by
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | O1 => exact False.elim (hm.2.1 (by decide) rfl)
        | O01 => exact ⟨d2, rfl⟩
      rcases hf2 with ⟨d2, rfl⟩
      rcases ho01 d2 rest rfl with ⟨hc2_odd, hc2_pos, hc2_lt⟩
      refine ⟨by simp [bitLenL_O1]; omega, ?_, fun _ _ hc => by cases hc⟩
      intro d' r' hc; injection hc with h1 h2; injection h1 with _ hd'; subst hd' h2
      rw [bitLenL_O1]
      change ((2 ^ ((d + 1) / 2)) * compSl ((.O01, d2) :: rest)) % 2 = 0 ∧
        (2 ^ ((d + 1) / 2)) * compSl ((.O01, d2) :: rest) + 1 ≤
          2 ^ ((d + 1 + stackBitLen specL ((.O01, d2) :: rest) - 1) / 2)
      have hpow_pos : 2 ≤ 2 ^ ((d + 1) / 2) := by
        have hk : 1 ≤ (d + 1) / 2 := by omega
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ ((d + 1) / 2) := Nat.pow_le_pow_right (by omega) hk
      have heven : ((2 ^ ((d + 1) / 2)) * compSl ((.O01, d2) :: rest)) % 2 = 0 := by
        have hk : ∃ m, (d + 1) / 2 = m + 1 := ⟨(d + 1) / 2 - 1, by omega⟩
        rcases hk with ⟨m, hm_eq⟩
        rw [hm_eq, Nat.pow_succ,
          show (2 ^ m * 2) * compSl ((.O01, d2) :: rest) =
            2 * ((2 ^ m) * compSl ((.O01, d2) :: rest)) by ring]
        omega
      refine ⟨heven, ?_⟩
      have hb2_pos : 2 ≤ stackBitLen specL ((.O01, d2) :: rest) := by rw [bitLenL_O01]; omega
      have hexp : (d + 1 + stackBitLen specL ((.O01, d2) :: rest) - 1) / 2 =
          ((d + 1) / 2) + (stackBitLen specL ((.O01, d2) :: rest) - 1) / 2 := by omega
      rw [hexp, Nat.pow_add 2 ((d + 1) / 2) _]
      have hlt2 : compSl ((.O01, d2) :: rest) + 1 ≤
          2 ^ ((stackBitLen specL ((.O01, d2) :: rest) - 1) / 2) := by omega
      have hmul : (2 ^ ((d + 1) / 2)) * compSl ((.O01, d2) :: rest) + 2 ^ ((d + 1) / 2) ≤
          (2 ^ ((d + 1) / 2)) * (2 ^ ((stackBitLen specL ((.O01, d2) :: rest) - 1) / 2)) := by
        calc (2 ^ ((d + 1) / 2)) * compSl ((.O01, d2) :: rest) + 2 ^ ((d + 1) / 2)
            = (2 ^ ((d + 1) / 2)) * (compSl ((.O01, d2) :: rest) + 1) := by ring
          _ ≤ (2 ^ ((d + 1) / 2)) * (2 ^ ((stackBitLen specL ((.O01, d2) :: rest) - 1) / 2)) :=
              Nat.mul_le_mul_left _ hlt2
      omega
  | (.O01, d) :: f2 :: rest, hm, hv => by
      simp only [validSlTail] at hv
      have hm2 := mergedRunFrames_tail hm
      rcases validSlTail_props hm2 hv with ⟨hb2, ho1, _⟩
      have hf2 : ∃ d2, f2 = (.O1, d2) := by
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | O01 => exact False.elim (hm.2.1 (by decide) rfl)
        | O1 => exact ⟨d2, rfl⟩
      rcases hf2 with ⟨d2, rfl⟩
      rcases ho1 d2 rest rfl with ⟨hc2_even, hc2_le⟩
      refine ⟨by simp [bitLenL_O01]; omega, (fun _ _ hc => by cases hc), ?_⟩
      intro d' r' hc; injection hc with h1 h2; injection h1 with _ hd'; subst hd' h2
      rw [bitLenL_O01]
      change ((2 ^ (d + 1)) * (compSl ((.O1, d2) :: rest) + 1) - 1) % 2 = 1 ∧
        1 ≤ (2 ^ (d + 1)) * (compSl ((.O1, d2) :: rest) + 1) - 1 ∧
        (2 ^ (d + 1)) * (compSl ((.O1, d2) :: rest) + 1) - 1 <
          2 ^ ((2 * d + 2 + stackBitLen specL ((.O1, d2) :: rest) - 1) / 2)
      have hp2 : 2 ≤ 2 ^ (d + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      set prod := (2 ^ (d + 1)) * (compSl ((.O1, d2) :: rest) + 1)
      have hprod_ge : 2 ≤ prod := by
        calc 2 ≤ (2 ^ (d + 1)) * 1 := by omega
          _ ≤ prod := Nat.mul_le_mul_left _ (by omega)
      have heven_prod : prod % 2 = 0 := by
        dsimp [prod]
        rw [Nat.pow_succ,
          show (2 ^ d * 2) * (compSl ((.O1, d2) :: rest) + 1) =
            2 * ((2 ^ d) * (compSl ((.O1, d2) :: rest) + 1)) by ring]
        omega
      refine ⟨by omega, by omega, ?_⟩
      have hb2_pos : 1 ≤ stackBitLen specL ((.O1, d2) :: rest) := by rw [bitLenL_O1]; omega
      have hexp : (2 * d + 2 + stackBitLen specL ((.O1, d2) :: rest) - 1) / 2 =
          (d + 1) + (stackBitLen specL ((.O1, d2) :: rest) - 1) / 2 := by omega
      rw [hexp, Nat.pow_add 2 (d + 1) _]
      have hmul : prod ≤ (2 ^ (d + 1)) * (2 ^ ((stackBitLen specL ((.O1, d2) :: rest) - 1) / 2)) :=
        Nat.mul_le_mul_left (2 ^ (d + 1)) hc2_le
      omega

private theorem validSlStruct_props {xs : List (TokL × ℕ)}
    (hm : MergedRunFrames specL xs) (hv : validSlStruct xs = true) :
    stackBitLen specL xs % 2 = 1 ∧ 7 ≤ stackBitLen specL xs ∧
    compSl xs % 2 = 1 ∧ 1 ≤ compSl xs ∧
    compSl xs < 2 ^ ((stackBitLen specL xs - 1) / 2) := by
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
              simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq] at hv
              rcases validSlTail_props hm hv.1 with ⟨hb, _, ho01⟩
              rcases ho01 d1 (f2 :: r2) rfl with ⟨hodd, hpos, hlt⟩
              exact ⟨hb, hv.2, hodd, hpos, hlt⟩
-- ============================================================================
-- 5b. L-Stack Algebraic Transitions (`bounceTailB`, `stepBrO01`, `stepClChain`)
-- ============================================================================

private theorem pushO01Cnt_props :
    ∀ (q : ℕ) {X : List (TokL × ℕ)} {d0 : ℕ} {f1 : TokL × ℕ} {r1 : List (TokL × ℕ)},
      X = (.O01, d0) :: f1 :: r1 →
      MergedRunFrames specL X →
      validSlTail (f1 :: r1) = true →
      isEpL X = false →
      MergedRunFrames specL (pushO01Cnt q X) ∧
      isEpL (pushO01Cnt q X) = false ∧
      stackBitLen specL (pushO01Cnt q X) = 2 * q + stackBitLen specL X ∧
      compSl (pushO01Cnt q X) + 1 = (2 ^ q) * (compSl X + 1) ∧
      (∃ d' f' r', pushO01Cnt q X = (.O01, d') :: f' :: r' ∧ validSlTail (f' :: r') = true)
  | 0, X, d0, f1, r1, hX, hm, hvt, hep => by
      subst hX
      exact ⟨hm, hep, by simp [pushO01Cnt], by simp [pushO01Cnt], ⟨d0, f1, r1, rfl, hvt⟩⟩
  | q + 1, X, d0, f1, r1, hX, hm, hvt, _ => by
      subst hX
      have hpush : pushO01Cnt (q + 1) ((.O01, d0) :: f1 :: r1) = (.O01, d0 + q + 1) :: f1
        :: r1 := by
        simp [pushO01Cnt, pushO01, pushRun]
      refine ⟨mrgL_pushO01Cnt (q + 1) hm, ?_, bitLenL_pushO01Cnt (q + 1) _, ?_,
        ⟨d0 + q + 1, f1, r1, hpush, hvt⟩⟩
      · rw [hpush]; simp [isEpL]
      · rw [hpush]
        simp only [compSl]
        have hpos : 1 ≤ (2 ^ (d0 + 1)) * (compSl (f1 :: r1) + 1) := by
          have hp : 1 ≤ 2 ^ (d0 + 1) := Nat.one_le_pow _ 2 (by omega)
          exact Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
        have hpos2 : 1 ≤ (2 ^ (d0 + q + 1 + 1)) * (compSl (f1 :: r1) + 1) := by
          have hp : 1 ≤ 2 ^ (d0 + q + 1 + 1) := Nat.one_le_pow _ 2 (by omega)
          exact Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
        rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hpos2,
          show d0 + q + 1 + 1 = (q + 1) + (d0 + 1) by omega,
          Nat.pow_add 2 (q + 1) (d0 + 1), Nat.mul_assoc]

private theorem lAtB_props {d2 : ℕ} {r2 : List (TokL × ℕ)}
    (hm : MergedRunFrames specL ((.O01, d2) :: r2))
    (hvt : validSlTail r2 = true) :
    let L_at_B := pushZeroFromO1 (pushO1 2 (peelO01 d2 r2))
    MergedRunFrames specL L_at_B ∧
    isEpL L_at_B = false ∧
    stackBitLen specL L_at_B = stackBitLen specL ((.O01, d2) :: r2) + 2 ∧
    compSl L_at_B + 1 = 2 * compSl ((.O01, d2) :: r2) ∧
    (∃ d' f' r', L_at_B = (.O01, d') :: f' :: r' ∧ validSlTail (f' :: r') = true) := by
  intro L_at_B
  have hm_r2 := mergedRunFrames_tail hm
  cases r2 with
  | nil => nomatch hvt
  | cons f3 r3 =>
      have hf3 : ∃ d3, f3 = (.O1, d3) := by
        rcases f3 with ⟨t3, d3⟩
        cases t3 with
        | O01 => exact False.elim (hm.2.1 (by decide) rfl)
        | O1 => exact ⟨d3, rfl⟩
      rcases hf3 with ⟨d3, rfl⟩
      cases d2 with
      | zero =>
          have hLB : L_at_B = (.O01, 0) :: (.O1, d3 + 2) :: r3 := by
            simp [L_at_B, peelO01, pushO1, pushRun, pushZeroFromO1, peelO1, pushO01]
          have hmLB : MergedRunFrames specL L_at_B := mrgL_pushZeroFromO1_pushO1 2
            (mrgL_peelO01 0 hm)
          have hvt' : validSlTail ((.O1, d3 + 2) :: r3) = true := by
            cases r3 with
            | nil =>
                simp only [validSlTail, decide_eq_true_eq] at hvt ⊢
                omega
            | cons f4 r4 =>
                simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt ⊢
                exact ⟨by omega, hvt.2⟩
          have hep : isEpL L_at_B = false := by
            rw [hLB]
            cases r3 with
            | nil => rfl
            | cons f4 r4 =>
                simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt
                simp only [isEpL, decide_eq_false_iff_not]
                omega
          have hbl : stackBitLen specL L_at_B = stackBitLen specL ((.O01, 0) :: (.O1, d3) :: r3)
            + 2 := by
            rw [hLB]; simp [bitLenL_O01, bitLenL_O1]; omega
          have hcs : compSl L_at_B + 1 = 2 * compSl ((.O01, 0) :: (.O1, d3) :: r3) := by
            rw [hLB]
            cases r3 with
            | nil => simp [compSl]
            | cons f4 r4 =>
                simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt
                simp only [compSl]
                have hexp : (d3 + 2 + 1) / 2 = 1 + (d3 + 1) / 2 := by omega
                rw [hexp, Nat.pow_add 2 1 ((d3 + 1) / 2)]
                change (2 * ((2 * 2 ^ ((d3 + 1) / 2)) * compSl (f4 :: r4) + 1) - 1) + 1 =
                  2 * (2 * (2 ^ ((d3 + 1) / 2) * compSl (f4 :: r4) + 1) - 1)
                rw [Nat.mul_assoc 2 (2 ^ ((d3 + 1) / 2)) _]
                omega
          exact ⟨hmLB, hep, hbl, hcs, ⟨0, (.O1, d3 + 2), r3, hLB, hvt'⟩⟩
      | succ k =>
          have hLB : L_at_B = (.O01, 0) :: (.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3 := by
            simp [L_at_B, peelO01, pushO1, pushRun, pushZeroFromO1, peelO1, pushO01]
          have hmLB : MergedRunFrames specL L_at_B :=
            mrgL_pushZeroFromO1_pushO1 2 (mrgL_peelO01 (k + 1) hm)
          have hvt' : validSlTail ((.O1, 1) :: (.O01, k) :: (.O1, d3) :: r3) = true := by
            simp [validSlTail, hvt]
          have hep : isEpL L_at_B = false := by rw [hLB]; rfl
          have hbl : stackBitLen specL L_at_B =
              stackBitLen specL ((.O01, k + 1) :: (.O1, d3) :: r3) + 2 := by
            rw [hLB]; simp [bitLenL_O01, bitLenL_O1]; omega
          have hcs : compSl L_at_B + 1 = 2 * compSl ((.O01, k + 1) :: (.O1, d3) :: r3) := by
            rw [hLB]
            simp only [compSl]
            have hpos1 : 1 ≤ (2 ^ (k + 1)) * (compSl ((.O1, d3) :: r3) + 1) := by
              have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by omega)
              exact Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
            have hexp : k + 1 + 1 = 1 + (k + 1) := by omega
            rw [hexp, Nat.pow_add 2 1 (k + 1)]
            change (2 * (2 * (2 ^ (k + 1) * (compSl ((.O1, d3) :: r3) + 1) - 1) + 1) - 1) + 1 =
              2 * ((2 * 2 ^ (k + 1)) * (compSl ((.O1, d3) :: r3) + 1) - 1)
            rw [Nat.mul_assoc 2 (2 ^ (k + 1)) _]
            omega
          exact ⟨hmLB, hep, hbl, hcs, ⟨0, (.O1, 1), (.O01, k) :: (.O1, d3) :: r3, hLB, hvt'⟩⟩

private theorem bounceTailB_alg (tailL : List (TokL × ℕ)) (r_ones extra : ℕ)
    (Rs : List (TokR × ℕ)) (V B : ℕ)
    (_hr : 1 ≤ r_ones)
    (htail : (tailL = [] ∧ V = 1 ∧ B = 1) ∨
      (∃ d2 r2, tailL = (.O01, d2) :: r2 ∧ MergedRunFrames specL tailL ∧
        validSlTail r2 = true ∧ V = compSl tailL ∧ B = stackBitLen specL tailL ∧ 1 ≤ V)) :
    ∃ L_cur,
      MergedRunFrames specL L_cur ∧
      isEpL L_cur = false ∧
      stackBitLen specL L_cur = B + 2 + 2 * ((r_ones + extra - 1) / 2) ∧
      compSl L_cur = (2 ^ (((r_ones + extra - 1) / 2) + 1)) * V - 1 ∧
      (7 ≤ stackBitLen specL L_cur → validSlStruct L_cur = true) ∧
      ((r_ones + extra - 1) % 2 = 0 →
        bounceTailB tailL r_ones extra Rs = some (mkSys .BR L_cur Rs)) ∧
      ((r_ones + extra - 1) % 2 = 1 →
        bounceTailB tailL r_ones extra Rs = some (mkSys .ER ((.O1, 0) :: L_cur) Rs) ∧
        MergedRunFrames specL ((.O1, 0) :: L_cur) ∧
        stackBitLen specL ((.O1, 0) :: L_cur) = 1 + stackBitLen specL L_cur) := by
  set m := r_ones + extra - 1
  set q := m / 2
  have hLB_all : ∃ L_at_B d0 f1 r1,
      bounceTailB tailL r_ones extra Rs = some (finishOnesB L_at_B m Rs) ∧
      L_at_B = (.O01, d0) :: f1 :: r1 ∧
      MergedRunFrames specL L_at_B ∧
      validSlTail (f1 :: r1) = true ∧
      isEpL L_at_B = false ∧
      stackBitLen specL L_at_B = B + 2 ∧
      compSl L_at_B + 1 = 2 * V := by
    rcases htail with ⟨rfl, rfl, rfl⟩ | ⟨d2, r2, rfl, hmT, hvtT, rfl, rfl, _⟩
    · refine ⟨[(.O01, 0), (.O1, 0)], 0, (.O1, 0), [], rfl, rfl,
        mrgL_pushO01 0 (mrgL_pushO1 0 mrgL_nil), rfl, rfl, rfl, rfl⟩
    · rcases lAtB_props hmT hvtT with ⟨hmB, hepB, hblB, hcsB, d0, f1, r1, heqB, hvtB⟩
      exact ⟨_, d0, f1, r1, rfl, heqB, hmB, hvtB, hepB, hblB, hcsB⟩
  rcases hLB_all with ⟨L_at_B, d0, f1, r1, hbt, heqB, hmB, hvtB, hepB, hblB, hcsB⟩
  have hV_pos : 1 ≤ V := by
    rcases htail with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, _, _, hVp⟩
    · omega
    · exact hVp
  rcases pushO01Cnt_props q heqB hmB hvtB hepB with
    ⟨hmC, hepC, hblC, hcsC, d', f', r', heqC, hvtC⟩
  set L_cur := pushO01Cnt q L_at_B
  have hbl_eq : stackBitLen specL L_cur = B + 2 + 2 * q := by omega
  have hcs_eq : compSl L_cur = (2 ^ (q + 1)) * V - 1 := by
    rw [hcsB, show (2 ^ q) * (2 * V) = (2 ^ (q + 1)) * V by rw [Nat.pow_succ]; ring] at hcsC
    omega
  refine ⟨L_cur, hmC, hepC, hbl_eq, hcs_eq, ?_, ?_, ?_⟩
  · intro h7
    rw [heqC]
    simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq]
    rw [← heqC]
    exact ⟨hvtC, h7⟩
  · intro heven
    rw [hbt]
    by_cases hm0 : m = 0
    · have hq0 : q = 0 := by omega
      have hLC : L_cur = L_at_B := by simp [L_cur, hq0, pushO01Cnt]
      simp [finishOnesB, hm0, hLC]
    · simp [finishOnesB, hm0, heven, L_cur, q]
  · intro hodd
    have hm0 : m ≠ 0 := by omega
    have heven_f : ¬ (m % 2 = 0) := by omega
    have hpush0 : pushO1 0 L_cur = (.O1, 0) :: L_cur := by
      rw [heqC]; rfl
    refine ⟨?_, ?_, bitLenL_O1 0 L_cur⟩
    · rw [hbt]
      simp [finishOnesB, hm0, heven_f, L_cur, q, hpush0]
    · rw [← hpush0]
      exact mrgL_pushO1 0 hmC

private theorem compSl_eq_one_iff {xs : List (TokL × ℕ)}
    (hm : MergedRunFrames specL xs) (hv : validSlStruct xs = true) (hep : isEpL xs = false)
    (hc1 : compSl xs = 1) :
    ∃ j, 2 ≤ j ∧ xs = [(.O01, 0), (.O1, 2 * j)] ∧ stackBitLen specL xs = 2 * j + 3 := by
  cases xs with
  | nil => nomatch hv
  | cons f0 r0 =>
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | O1 => nomatch hv
      | O01 =>
          cases r0 with
          | nil => nomatch hv
          | cons f1 r1 =>
              simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq] at hv
              rcases hv with ⟨hvt1, h7⟩
              have hf1 : ∃ d1, f1 = (.O1, d1) := by
                rcases f1 with ⟨t1, d1⟩
                cases t1 with
                | O01 => exact False.elim (hm.2.1 (by decide) rfl)
                | O1 => exact ⟨d1, rfl⟩
              rcases hf1 with ⟨d1, rfl⟩
              change (2 ^ (d0 + 1)) * (compSl ((.O1, d1) :: r1) + 1) - 1 = 1 at hc1
              have hd0 : d0 = 0 ∧ compSl ((.O1, d1) :: r1) = 0 := by
                have hp2 : 2 ≤ 2 ^ (d0 + 1) := by
                  calc 2 = 2 ^ 1 := rfl
                    _ ≤ 2 ^ (d0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                by_cases hd0z : d0 = 0
                · subst hd0z
                  change 2 * (compSl ((.O1, d1) :: r1) + 1) - 1 = 1 at hc1
                  exact ⟨rfl, by omega⟩
                · have hp4 : 4 ≤ 2 ^ (d0 + 1) := by
                    calc 4 = 2 ^ 2 := rfl
                      _ ≤ 2 ^ (d0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                  have hge : 4 ≤ (2 ^ (d0 + 1)) * (compSl ((.O1, d1) :: r1) + 1) :=
                    Nat.le_trans hp4 (Nat.le_mul_of_pos_right _ (by omega))
                  omega
              rcases hd0 with ⟨rfl, hc_sub⟩
              cases r1 with
              | nil =>
                  simp only [validSlTail, decide_eq_true_eq] at hvt1
                  simp only [stackBitLen, frameBitLen, specL, List.length] at h7 ⊢
                  exact ⟨d1 / 2, by omega,
                    congrArg (fun x => [(TokL.O01, 0), (TokL.O1, x)]) (show d1 = 2 * (d1 / 2) by
                      omega),
                    by omega⟩
              | cons f2 r2 =>
                  simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt1
                  have hm2 := mergedRunFrames_tail (mergedRunFrames_tail hm)
                  rcases validSlTail_props hm2 hvt1.2 with ⟨_, _, ho01⟩
                  have hf2 : ∃ d2, f2 = (.O01, d2) := by
                    rcases f2 with ⟨t2, d2⟩
                    cases t2 with
                    | O1 => exact False.elim ((mergedRunFrames_tail hm).2.1 (by decide) rfl)
                    | O01 => exact ⟨d2, rfl⟩
                  rcases hf2 with ⟨d2, rfl⟩
                  rcases ho01 d2 r2 rfl with ⟨_, hc2_pos, _⟩
                  change (2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r2) = 0 at hc_sub
                  have hp : 1 ≤ 2 ^ ((d1 + 1) / 2) := Nat.one_le_pow _ 2 (by omega)
                  have hmul : 1 ≤ (2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r2) :=
                    Nat.mul_le_mul hp hc2_pos
                  omega

private theorem compSl_eq_three_iff {xs : List (TokL × ℕ)}
    (hm : MergedRunFrames specL xs) (hv : validSlStruct xs = true)
    (hc3 : compSl xs = 3) :
    ∃ j, 1 ≤ j ∧ xs = [(.O01, 1), (.O1, 2 * j)] ∧ stackBitLen specL xs = 2 * j + 5 := by
  cases xs with
  | nil => nomatch hv
  | cons f0 r0 =>
      rcases f0 with ⟨t0, d0⟩
      cases t0 with
      | O1 => nomatch hv
      | O01 =>
          cases r0 with
          | nil => nomatch hv
          | cons f1 r1 =>
              simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq] at hv
              rcases hv with ⟨hvt1, h7⟩
              have hf1 : ∃ d1, f1 = (.O1, d1) := by
                rcases f1 with ⟨t1, d1⟩
                cases t1 with
                | O01 => exact False.elim (hm.2.1 (by decide) rfl)
                | O1 => exact ⟨d1, rfl⟩
              rcases hf1 with ⟨d1, rfl⟩
              rcases (validSlTail_props (mergedRunFrames_tail hm) hvt1).2.1 d1 r1
                rfl with ⟨heven_sub, _⟩
              change (2 ^ (d0 + 1)) * (compSl ((.O1, d1) :: r1) + 1) - 1 = 3 at hc3
              have hd0_eq1 : d0 = 1 ∧ compSl ((.O1, d1) :: r1) = 0 := by
                cases d0 with
                | zero =>
                    change 2 * (compSl ((.O1, d1) :: r1) + 1) - 1 = 3 at hc3
                    omega
                | succ k =>
                    cases k with
                    | zero =>
                        change 4 * (compSl ((.O1, d1) :: r1) + 1) - 1 = 3 at hc3
                        exact ⟨rfl, by omega⟩
                    | succ k' =>
                        change (2 ^ (k' + 3)) * (compSl ((.O1, d1) :: r1) + 1) - 1 = 3 at hc3
                        have hp8 : 8 ≤ 2 ^ (k' + 3) := by
                          calc 8 = 2 ^ 3 := rfl
                            _ ≤ 2 ^ (k' + 3) := Nat.pow_le_pow_right (by omega) (by omega)
                        have hge : 8 ≤ (2 ^ (k' + 3)) * (compSl ((.O1, d1) :: r1) + 1) :=
                          Nat.le_trans hp8 (Nat.le_mul_of_pos_right _ (by omega))
                        omega
              rcases hd0_eq1 with ⟨rfl, hc_sub⟩
              cases r1 with
              | nil =>
                  simp only [validSlTail, decide_eq_true_eq] at hvt1
                  simp only [stackBitLen, frameBitLen, specL, List.length] at h7 ⊢
                  exact ⟨d1 / 2, by omega,
                    congrArg (fun x => [(TokL.O01, 1), (TokL.O1, x)]) (show d1 = 2 * (d1 / 2) by
                      omega),
                    by omega⟩
              | cons f2 r2 =>
                  simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt1
                  have hm2 := mergedRunFrames_tail (mergedRunFrames_tail hm)
                  rcases validSlTail_props hm2 hvt1.2 with ⟨_, _, ho01⟩
                  have hf2 : ∃ d2, f2 = (.O01, d2) := by
                    rcases f2 with ⟨t2, d2⟩
                    cases t2 with
                    | O1 => exact False.elim ((mergedRunFrames_tail hm).2.1 (by decide) rfl)
                    | O01 => exact ⟨d2, rfl⟩
                  rcases hf2 with ⟨d2, rfl⟩
                  rcases ho01 d2 r2 rfl with ⟨_, hc2_pos, _⟩
                  change (2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r2) = 0 at hc_sub
                  have hp : 1 ≤ 2 ^ ((d1 + 1) / 2) := Nat.one_le_pow _ 2 (by omega)
                  have hmul : 1 ≤ (2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r2) :=
                    Nat.mul_le_mul hp hc2_pos
                  omega

private theorem stepBrEp_alg {d1 : ℕ} {tailL : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {V B : ℕ}
    (hd1_even : d1 % 2 = 0)
    (htail : (tailL = [] ∧ V = 1 ∧ B = 1 ∧ 4 ≤ d1) ∨
      (∃ f2 r2, tailL = f2 :: r2 ∧ MergedRunFrames specL tailL ∧ validSlStruct tailL = true ∧
        V = compSl tailL ∧ B = stackBitLen specL tailL))
    (hmR : MergedRunFrames specR R) (haR : AnchoredFrames specR R)
    (hok : okBrEp (d1 / 2) V B R 3 = true) :
    ∃ s', stepBrO01 ((.O01, 0) :: (.O1, d1) :: tailL) R = some s' ∧
      s'.R = (peelZeroR R).2 ∧
      stackBitLen specL ((.O01, 0) :: (.O1, d1) :: tailL) ≤ stackBitLen specL s'.L ∧
      MergedRunFrames specL s'.L ∧
      MergedRunFrames specR s'.R ∧
      AnchoredFrames specR s'.R ∧
      validStateBool s'.mode s'.L s'.R = true := by
  set j := d1 / 2
  have hd1_eq : d1 = 2 * j := by omega
  have hbt_hyp : (tailL = [] ∧ V = 1 ∧ B = 1) ∨
      (∃ d2 r2, tailL = (.O01, d2) :: r2 ∧ MergedRunFrames specL tailL ∧
        validSlTail r2 = true ∧ V = compSl tailL ∧ B = stackBitLen specL tailL ∧ 1 ≤ V) := by
    rcases htail with ⟨rfl, rfl, rfl, _⟩ | ⟨f2, r2, htl, hmT, hvT, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · rcases validSlStruct_props hmT hvT with ⟨_, _, _, hVp, _⟩
      subst htl
      rcases f2 with ⟨t2, d2⟩
      cases t2 with
      | O1 => nomatch hvT
      | O01 =>
          cases r2 with
          | nil => nomatch hvT
          | cons f3 r3 =>
              simp only [validSlStruct, Bool.and_eq_true] at hvT
              exact Or.inr ⟨d2, f3 :: r3, rfl, hmT, hvT.1, rfl, rfl, hVp⟩
  have hB7 : 7 ≤ B + 2 * j + 4 ∧ 1 ≤ V ∧ stackBitLen specL tailL = B -
    (if tailL = [] then 1 else 0) := by
    rcases htail with ⟨rfl, rfl, rfl, hd4⟩ | ⟨f2, r2, htl, hmT, hvT, rfl, rfl⟩
    · simp [stackBitLen]; omega
    · rcases validSlStruct_props hmT hvT with ⟨_, h7, _, hVp, _⟩
      subst htl; simp; omega
  have hbl_in : stackBitLen specL ((.O01, 0) :: (.O1, d1) :: tailL) ≤ B + 2 * j + 4 := by
    simp only [bitLenL_O01, bitLenL_O1]
    rcases htail with ⟨rfl, rfl, rfl, _⟩ | ⟨f2, r2, htl, _, _, _, rfl⟩
    · simp [stackBitLen]; omega
    · omega
  set c_grow := (2 ^ (j + 2)) * V - 1
  set b_after := B + 2 * j + 4
  have hc_ne1 : c_grow ≠ 1 := by
    rcases htail with ⟨rfl, rfl, rfl, hd4⟩ | ⟨f2, r2, htl, hmT, hvT, rfl, rfl⟩
    · have hj2 : 2 ≤ j := by omega
      have hp16 : 16 ≤ 2 ^ (j + 2) := by
        calc 16 = 2 ^ 4 := rfl
          _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [c_grow]; omega
    · rcases validSlStruct_props hmT hvT with ⟨_, _, _, hVp, _⟩
      have hp4 : 4 ≤ 2 ^ (j + 2) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : 4 ≤ (2 ^ (j + 2)) * compSl tailL := Nat.le_trans hp4
        (Nat.le_mul_of_pos_right _ hVp)
      dsimp [c_grow]; omega
  unfold okBrEp at hok
  rcases R with _ | ⟨fR, rsR⟩
  · dsimp only at hok
    rcases bounceTailB_alg tailL (d1 + 3) 0 [] V B (by omega) hbt_hyp with
      ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, hev, _⟩
    have hq : (d1 + 3 + 0 - 1) / 2 = j + 1 := by omega
    have hbl_eq : stackBitLen specL L_cur = b_after := by rw [hblC, hq]; dsimp [b_after]; omega
    have hcs_eq : compSl L_cur = c_grow := by rw [hcsC, hq]
    have hv_ok : validSlStruct L_cur = true := hvC (by rw [hbl_eq]; exact hB7.1)
    have hstep : stepBrO01 ((.O01, 0) :: (.O1, d1) :: tailL) [] = some (mkSys .BR L_cur []) := by
      dsimp [stepBrO01, peelZeroR]
      exact hev (by omega)
    refine ⟨mkSys .BR L_cur [], hstep, rfl, by rw [hbl_eq]; exact hbl_in, hmC, trivial, trivial, ?_⟩
    cases hLC : L_cur with
    | nil => rw [hLC] at hv_ok; nomatch hv_ok
    | cons g0 gs =>
        rcases g0 with ⟨tg0, dg0⟩
        cases tg0 with
        | O1 => rw [hLC] at hv_ok; nomatch hv_ok
        | O01 =>
            cases gs with
            | nil => rw [hLC] at hv_ok; nomatch hv_ok
            | cons g1 gr =>
                dsimp [validStateBool]
                rw [← hLC, hepC, hv_ok, hcs_eq, hbl_eq]
                simpa [c_grow, b_after, hc_ne1] using hok
  · dsimp only at hok
    set extra := (peelZeroR (fR :: rsR)).1
    set Rs := (peelZeroR (fR :: rsR)).2
    by_cases hex0 : extra = 0
    · rw [ite_eq_left hex0] at hok
      rcases bounceTailB_alg tailL (d1 + 3) extra Rs V B (by omega) hbt_hyp with
        ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, hev, _⟩
      have hq : (d1 + 3 + extra - 1) / 2 = j + 1 := by omega
      have hbl_eq : stackBitLen specL L_cur = b_after := by rw [hblC, hq]; dsimp [b_after]; omega
      have hcs_eq : compSl L_cur = c_grow := by rw [hcsC, hq]
      have hv_ok : validSlStruct L_cur = true := hvC (by rw [hbl_eq]; exact hB7.1)
      have hstep : stepBrO01 ((.O01, 0) :: (.O1, d1) :: tailL) (fR :: rsR) =
          some (mkSys .BR L_cur Rs) := by
        dsimp [stepBrO01]
        exact hev (by omega)
      refine ⟨mkSys .BR L_cur Rs, hstep, rfl, by rw [hbl_eq]; exact hbl_in,
        hmC, mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
      cases hLC : L_cur with
      | nil => rw [hLC] at hv_ok; nomatch hv_ok
      | cons g0 gs =>
          rcases g0 with ⟨tg0, dg0⟩
          cases tg0 with
          | O1 => rw [hLC] at hv_ok; nomatch hv_ok
          | O01 =>
              cases gs with
              | nil => rw [hLC] at hv_ok; nomatch hv_ok
              | cons g1 gr =>
                  dsimp [validStateBool]
                  rw [← hLC, hepC, hv_ok, hcs_eq, hbl_eq]
                  simpa [c_grow, b_after, hc_ne1] using hok
    · rw [ite_eq_right hex0] at hok
      by_cases hex1 : extra = 1
      · rw [ite_eq_left hex1] at hok
        rcases bounceTailB_alg tailL (d1 + 3) extra Rs V B (by omega) hbt_hyp with
          ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, _, hodd⟩
        have hq : (d1 + 3 + extra - 1) / 2 = j + 1 := by omega
        have hbl_eq : stackBitLen specL L_cur = b_after := by rw [hblC, hq]; dsimp [b_after]; omega
        have hcs_eq : compSl L_cur = c_grow := by rw [hcsC, hq]
        have hv_ok : validSlStruct L_cur = true := hvC (by rw [hbl_eq]; exact hB7.1)
        rcases hodd (by omega) with ⟨hbt_eq, hm_er, hbl_er⟩
        have hstep : stepBrO01 ((.O01, 0) :: (.O1, d1) :: tailL) (fR :: rsR) =
            some (mkSys .ER ((.O1, 0) :: L_cur) Rs) := by
          dsimp [stepBrO01]; exact hbt_eq
        refine ⟨mkSys .ER ((.O1, 0) :: L_cur) Rs, hstep, rfl,
          by rw [hbl_er, hbl_eq]; omega,
          hm_er, mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
        cases hLC : L_cur with
        | nil => rw [hLC] at hv_ok; nomatch hv_ok
        | cons g0 gs =>
            dsimp [validStateBool]
            rw [← hLC, hepC, hv_ok, hcs_eq, hbl_eq]
            simpa [c_grow, b_after] using hok
      · rw [ite_eq_right hex1] at hok; nomatch hok

private theorem stepBrNormal_decomp {L : List (TokL × ℕ)}
    (hmL : MergedRunFrames specL L) (hvL : validSlStruct L = true)
    (hepL : isEpL L = false) (hc3 : 3 ≤ compSl L) :
    ∃ r_ones tailL d2 r2,
      1 ≤ r_ones ∧ r_ones % 2 = 0 ∧
      tailL = (.O01, d2) :: r2 ∧
      MergedRunFrames specL tailL ∧
      validSlTail r2 = true ∧
      1 ≤ compSl tailL ∧
      (∀ R, stepBrO01 L R = bounceTailB tailL r_ones (peelZeroR R).1 (peelZeroR R).2) ∧
      stackBitLen specL L = stackBitLen specL tailL + r_ones ∧
      compSl L = (2 ^ (r_ones / 2)) * compSl tailL + 1 := by
  cases L with
  | nil => nomatch hvL
  | cons f0 rest =>
      rcases f0 with ⟨t0, d⟩
      cases t0 with
      | O1 => nomatch hvL
      | O01 =>
          cases rest with
          | nil => nomatch hvL
          | cons f1 r1 =>
              simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq] at hvL
              rcases hvL with ⟨hvt1, h7⟩
              have hf1 : ∃ d1, f1 = (.O1, d1) := by
                rcases f1 with ⟨t1, d1⟩
                cases t1 with
                | O01 => exact False.elim (hmL.2.1 (by decide) rfl)
                | O1 => exact ⟨d1, rfl⟩
              rcases hf1 with ⟨d1, rfl⟩
              cases d with
              | zero =>
                  cases r1 with
                  | nil =>
                      simp [compSl] at hc3
                  | cons f2 r2 =>
                      simp only [isEpL, decide_eq_false_iff_not] at hepL
                      simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt1
                      have hf2 : ∃ d2, f2 = (.O01, d2) := by
                        rcases f2 with ⟨t2, d2⟩
                        cases t2 with
                        | O1 => exact False.elim ((mergedRunFrames_tail hmL).2.1 (by decide) rfl)
                        | O01 => exact ⟨d2, rfl⟩
                      rcases hf2 with ⟨d2, rfl⟩
                      have hmT := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                      rcases validSlTail_props hmT hvt1.2 with ⟨_, _, ho01⟩
                      rcases ho01 d2 r2 rfl with ⟨_, hc2_pos, _⟩
                      have hvt_r2 : validSlTail r2 = true := by
                        cases r2 with
                        | nil => nomatch hvt1.2
                        | cons _ _ => exact hvt1.2
                      refine ⟨d1 + 3, (.O01, d2) :: r2, d2, r2, by omega, by omega, rfl,
                        hmT, hvt_r2, hc2_pos, (fun R => rfl), ?_, ?_⟩
                      · simp [bitLenL_O01, bitLenL_O1]; omega
                      · simp only [compSl]
                        have hexp : (d1 + 3) / 2 = 1 + (d1 + 1) / 2 := by omega
                        rw [hexp, Nat.pow_add 2 1 ((d1 + 1) / 2)]
                        change 2 * (2 ^ ((d1 + 1) / 2) * compSl ((.O01, d2) :: r2) + 1) - 1 =
                          (2 * 2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2) :: r2) + 1
                        rw [Nat.mul_assoc]
                        omega
              | succ d' =>
                  have hmT : MergedRunFrames specL ((.O01, d') :: (.O1, d1) :: r1) :=
                    mrgL_peelO01 (d' + 1) hmL
                  rcases (validSlTail_props hmT (by simp [validSlTail, hvt1])).2.2 d'
                    ((.O1, d1) :: r1) rfl with
                    ⟨_, hcT_pos, _⟩
                  refine ⟨2, (.O01, d') :: (.O1, d1) :: r1, d', (.O1, d1) :: r1,
                    by omega, by omega, rfl, hmT, hvt1, hcT_pos, (fun R => rfl), ?_, ?_⟩
                  · simp [bitLenL_O01]; omega
                  · simp only [compSl]
                    have hpos : 1 ≤ (2 ^ (d' + 1)) * (compSl ((.O1, d1) :: r1) + 1) := by
                      have hp : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ 2 (by omega)
                      exact Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
                    have hexp : d' + 1 + 1 = 1 + (d' + 1) := by omega
                    rw [hexp, Nat.pow_add 2 1 (d' + 1)]
                    change (2 * 2 ^ (d' + 1)) * (compSl ((.O1, d1) :: r1) + 1) - 1 =
                      2 * (2 ^ (d' + 1) * (compSl ((.O1, d1) :: r1) + 1) - 1) + 1
                    rw [Nat.mul_assoc]
                    omega

private theorem stepBrNormal_zero_step {L : List (TokL × ℕ)} (R : List (TokR × ℕ))
    (hmL : MergedRunFrames specL L) (hvL : validSlStruct L = true)
    (hepL : isEpL L = false) (hc3 : 3 ≤ compSl L)
    (hex0 : (peelZeroR R).1 = 0) :
    ∃ L_cur,
      stepBrO01 L R = some (mkSys .ER ((.O1, 0) :: L_cur) (peelZeroR R).2) ∧
      MergedRunFrames specL ((.O1, 0) :: L_cur) ∧
      isEpL L_cur = false ∧
      validSlStruct L_cur = true ∧
      stackBitLen specL L_cur = stackBitLen specL L ∧
      compSl L_cur = compSl L - 2 := by
  rcases validSlStruct_props hmL hvL with ⟨_, h7, _, _, _⟩
  rcases stepBrNormal_decomp hmL hvL hepL hc3 with
    ⟨r_ones, tailL, d2, r2, hr1, hreven, htl, hmT, hvt, hcT_pos, hbr_eq, hblL, hcsL⟩
  rcases bounceTailB_alg tailL r_ones (peelZeroR R).1 (peelZeroR R).2
    (compSl tailL) (stackBitLen specL tailL) hr1
    (Or.inr ⟨d2, r2, htl, hmT, hvt, rfl, rfl, hcT_pos⟩) with
    ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, _, hodd⟩
  have hq : (r_ones + (peelZeroR R).1 - 1) / 2 + 1 = r_ones / 2 := by omega
  have hbl_eq : stackBitLen specL L_cur = stackBitLen specL L := by omega
  have hcs_eq : compSl L_cur = compSl L - 2 := by rw [hcsC, hq, hcsL]; omega
  rcases hodd (by omega) with ⟨hbt_eq, hm_er, _⟩
  exact ⟨L_cur, by rw [hbr_eq, hbt_eq], hm_er, hepC, hvC (by omega), hbl_eq, hcs_eq⟩

private theorem stepBrNormal_alg {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hmL : MergedRunFrames specL L) (hvL : validSlStruct L = true)
    (hepL : isEpL L = false)
    (hmR : MergedRunFrames specR R) (haR : AnchoredFrames specR R)
    (hok : okBrNormal (compSl L) (stackBitLen specL L) R 3 = true) :
    ∃ s', stepBrO01 L R = some s' ∧
      s'.R = (peelZeroR R).2 ∧
      stackBitLen specL L ≤ stackBitLen specL s'.L ∧
      MergedRunFrames specL s'.L ∧
      MergedRunFrames specR s'.R ∧
      AnchoredFrames specR s'.R ∧
      validStateBool s'.mode s'.L s'.R = true := by
  unfold okBrNormal at hok
  rcases R with _ | ⟨fR, rsR⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hc3, hcore⟩
    rcases stepBrNormal_zero_step [] hmL hvL hepL hc3 rfl with
      ⟨L_cur, hstep, hm_er, hepC, hvC, hblC, hcsC⟩
    refine ⟨mkSys .ER ((.O1, 0) :: L_cur) [], hstep, rfl,
      by rw [bitLenL_O1, hblC]; omega, hm_er, trivial, trivial, ?_⟩
    cases hLC : L_cur with
    | nil => rw [hLC] at hvC; nomatch hvC
    | cons g0 gs =>
        dsimp [validStateBool]
        rw [← hLC, hepC, hvC, hblC, hcsC]
        simpa [okEr] using hcore
  · have hc3 : 3 ≤ compSl L := by
      cases hdec : decide (3 ≤ compSl L) with
      | false => rw [hdec] at hok; nomatch hok
      | true => exact of_decide_eq_true hdec
    simp only [decide_eq_true hc3, Bool.true_and] at hok
    set extra := (peelZeroR (fR :: rsR)).1
    set Rs := (peelZeroR (fR :: rsR)).2
    by_cases hex0 : extra = 0
    · rw [ite_eq_left hex0] at hok
      rcases stepBrNormal_zero_step (fR :: rsR) hmL hvL hepL hc3 hex0 with
        ⟨L_cur, hstep, hm_er, hepC, hvC, hblC, hcsC⟩
      refine ⟨mkSys .ER ((.O1, 0) :: L_cur) Rs, hstep, rfl,
        by rw [bitLenL_O1, hblC]; omega,
        hm_er, mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
      cases hLC : L_cur with
      | nil => rw [hLC] at hvC; nomatch hvC
      | cons g0 gs =>
          dsimp [validStateBool]
          rw [← hLC, hepC, hvC, hblC, hcsC]
          simpa using hok
    · rw [ite_eq_right hex0] at hok
      by_cases hex1 : extra = 1
      · rw [ite_eq_left hex1] at hok
        rcases validSlStruct_props hmL hvL with ⟨_, h7, _, _, _⟩
        rcases stepBrNormal_decomp hmL hvL hepL hc3 with
          ⟨r_ones, tailL, d2, r2, hr1, hreven, htl, hmT, hvt, hcT_pos, hbr_eq, hblL, hcsL⟩
        rcases bounceTailB_alg tailL r_ones extra Rs (compSl tailL) (stackBitLen specL tailL) hr1
          (Or.inr ⟨d2, r2, htl, hmT, hvt, rfl, rfl, hcT_pos⟩) with
          ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, hev, _⟩
        have hq : (r_ones + extra - 1) / 2 + 1 = r_ones / 2 + 1 := by omega
        have hbl_eq : stackBitLen specL L_cur = stackBitLen specL L + 2 := by omega
        have hcs_eq : compSl L_cur = 2 * compSl L - 3 := by
          rw [hcsC, hq, Nat.pow_succ, hcsL]
          have hmul : (2 ^ (r_ones / 2)) * 2 * compSl tailL =
              2 * ((2 ^ (r_ones / 2)) * compSl tailL) := by ring
          omega
        have hv_ok : validSlStruct L_cur = true := hvC (by omega)
        have hc_ne1 : 2 * compSl L - 3 ≠ 1 := by omega
        have hstep : stepBrO01 L (fR :: rsR) = some (mkSys .BR L_cur Rs) := by
          rw [hbr_eq]; exact hev (by omega)
        refine ⟨mkSys .BR L_cur Rs, hstep, rfl, by dsimp [mkSys]; omega,
          hmC, mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
        cases hLC : L_cur with
        | nil => rw [hLC] at hv_ok; nomatch hv_ok
        | cons g0 gs =>
            rcases g0 with ⟨tg0, dg0⟩
            cases tg0 with
            | O1 => rw [hLC] at hv_ok; nomatch hv_ok
            | O01 =>
                cases gs with
                | nil => rw [hLC] at hv_ok; nomatch hv_ok
                | cons g1 gr =>
                    dsimp [validStateBool]
                    rw [← hLC, hepC, hv_ok, hcs_eq, hbl_eq]
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
                    rw [ite_eq_right hc_ne1]
                    exact hok
      · rw [ite_eq_right hex1] at hok; nomatch hok

private theorem stepClChain_alg {xs : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hmL : MergedRunFrames specL xs) (hvL : validSlStruct xs = true)
    (hepL : isEpL xs = false)
    (hmR : MergedRunFrames specR R) (haR : AnchoredFrames specR R)
    (hok : okClXs (compSl xs) (stackBitLen specL xs) R 3 = true) :
    ∃ s', stepClChain xs R = some s' ∧
      (s'.R = R ∨ s'.R = (peelZeroR R).2) ∧
      stackBitLen specR R ≤ 1 + stackBitLen specR s'.R ∧
      stackBitLen specL xs ≤ stackBitLen specL s'.L ∧
      MergedRunFrames specL s'.L ∧
      MergedRunFrames specR s'.R ∧
      AnchoredFrames specR s'.R ∧
      validStateBool s'.mode s'.L s'.R = true := by
  rcases validSlStruct_props hmL hvL with ⟨_, h7, hc_odd, hc_pos, _⟩
  unfold okClXs at hok
  cases R with
  | nil => nomatch hok
  | cons fR rsR =>
      dsimp only at hok
      have hex0 : (peelZeroR (fR :: rsR)).1 = 0 := by
        cases hdec : decide ((peelZeroR (fR :: rsR)).1 = 0) with
        | false =>
            have hne : (peelZeroR (fR :: rsR)).1 ≠ 0 := of_decide_eq_false hdec
            simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hok; nomatch hok
        | true => exact of_decide_eq_true hdec
      simp only [hex0, ne_eq, not_true_eq_false, ↓reduceIte] at hok
      have hblR_peel := bitLenR_peelZeroR_eq0 hmR haR (fun hc => nomatch hc) hex0
      by_cases hc1 : compSl xs = 1
      · rw [ite_eq_left hc1] at hok
        rcases compSl_eq_one_iff hmL hvL hepL hc1 with ⟨j, hj2, hxs_eq, hbl_xs⟩
        rw [hbl_xs] at hok
        have hj_eq : (2 * j + 3 - 3) / 2 = j := by omega
        rw [hj_eq] at hok
        subst hxs_eq
        rcases bounceTailB_alg [] (2 * j + 2) 0 (fR :: rsR) 1 1 (by omega)
          (Or.inl ⟨rfl, rfl, rfl⟩) with
          ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, _, hodd⟩
        have hq : (2 * j + 2 + 0 - 1) / 2 = j := by omega
        have hbl_eq : stackBitLen specL L_cur = 2 * j + 3 := by rw [hblC, hq]; omega
        have hcs_eq : compSl L_cur = (2 ^ (j + 1)) - 1 := by rw [hcsC, hq]; simp
        have hv_ok : validSlStruct L_cur = true := hvC (by omega)
        rcases hodd (by omega) with ⟨hbt_eq, hm_er, hbl_er⟩
        have hstep : stepClChain [(.O01, 0), (.O1, 2 * j)] (fR :: rsR) =
            some (mkSys .ER ((.O1, 0) :: L_cur) (fR :: rsR)) := by
          dsimp [stepClChain, stepClO01, peelO01]
          rw [hbt_eq]
        refine ⟨mkSys .ER ((.O1, 0) :: L_cur) (fR :: rsR), hstep, Or.inl rfl,
          by
            dsimp [mkSys]; omega, by dsimp [mkSys]; rw [hbl_er, hbl_eq, hbl_xs]; omega, hm_er, hmR,
              haR, ?_⟩
        cases hLC : L_cur with
        | nil => rw [hLC] at hv_ok; nomatch hv_ok
        | cons g0 gs =>
            dsimp [validStateBool]
            rw [← hLC, hepC, hv_ok, hcs_eq, hbl_eq]
            simp [hok]
      · rw [ite_eq_right hc1] at hok
        by_cases hc3 : compSl xs = 3
        · rw [ite_eq_left hc3] at hok
          rcases compSl_eq_three_iff hmL hvL hc3 with ⟨j, hj1, hxs_eq, hbl_xs⟩
          rw [hbl_xs] at hok
          have hj_eq : (2 * j + 5 - 5) / 2 = j := by omega
          rw [hj_eq] at hok
          subst hxs_eq
          have hcl1 : stepClO01 [(.O01, 1), (.O1, 2 * j)] (fR :: rsR) =
              some (mkSys .BR [(.O01, 0), (.O1, 2 * j + 2)] (fR :: rsR)) := by
            rfl
          have hok_ep : okBrEp ((2 * j + 2) / 2) 1 1 (fR :: rsR) 3 = true := by
            unfold okBrEp
            dsimp only
            have hj' : (2 * j + 2) / 2 = j + 1 := by omega
            rw [hj', ite_eq_left hex0]
            have hb' : 1 + 2 * (j + 1) + 4 = 2 * j + 5 + 2 := by omega
            have hc' : (2 ^ (j + 1 + 2)) * 1 - 1 = (2 ^ (j + 3)) - 1 := by simp
            rw [hb', hc']
            exact hok
          rcases stepBrEp_alg (d1 := 2 * j + 2) (tailL := []) (R := fR :: rsR)
            (by omega) (Or.inl ⟨rfl, rfl, rfl, by omega⟩) hmR haR hok_ep with
            ⟨s', hbr_step, hsR, hbl_le, hmLs', hmRs', haRs', hvs'⟩
          have hstep : stepClChain [(.O01, 1), (.O1, 2 * j)] (fR :: rsR) = some s' := by
            dsimp [stepClChain]
            rw [hcl1]
            dsimp
            rw [ite_eq_left hex0]
            exact hbr_step
          have hbl_eq_in : stackBitLen specL [(.O01, 0), (.O1, 2 * j + 2)] =
              stackBitLen specL [(.O01, 1), (.O1, 2 * j)] := by
            simp [bitLenL_O01, bitLenL_O1]; omega
          exact ⟨s', hstep, Or.inr hsR, by rw [hsR]; omega,
            by rw [← hbl_eq_in]; exact hbl_le, hmLs', hmRs', haRs', hvs'⟩
        · rw [ite_eq_right hc3] at hok
          have hc5 : 5 ≤ compSl xs := by omega
          rw [ite_eq_left hc5] at hok
          -- Step 1: stepClO01 xs (fR :: rsR) produces (.BR, L1, fR :: rsR) with compSl L1 = compSl
          -- xs - 2
          have hcl1 : ∃ L1 d0' g1 gr,
              stepClO01 xs (fR :: rsR) = some (mkSys .BR L1 (fR :: rsR)) ∧
              L1 = (.O01, d0') :: g1 :: gr ∧
              MergedRunFrames specL L1 ∧
              isEpL L1 = false ∧
              validSlStruct L1 = true ∧
              stackBitLen specL L1 = stackBitLen specL xs ∧
              compSl L1 = compSl xs - 2 := by
            cases xs with
            | nil => nomatch hvL
            | cons f0 rest =>
                rcases f0 with ⟨t0, d⟩
                cases t0 with
                | O1 => nomatch hvL
                | O01 =>
                    cases rest with
                    | nil => nomatch hvL
                    | cons f1 r1 =>
                        simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq] at hvL
                        have hf1 : ∃ d1, f1 = (.O1, d1) := by
                          rcases f1 with ⟨t1, d1⟩
                          cases t1 with
                          | O01 => exact False.elim (hmL.2.1 (by decide) rfl)
                          | O1 => exact ⟨d1, rfl⟩
                        rcases hf1 with ⟨d1, rfl⟩
                        cases d with
                        | zero =>
                            cases r1 with
                            | nil => simp [compSl] at hc5
                            | cons f2 r2' =>
                                simp only [isEpL, decide_eq_false_iff_not] at hepL
                                simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvL
                                have hf2 : ∃ d2', f2 = (.O01, d2') := by
                                  rcases f2 with ⟨t2, d2'⟩
                                  cases t2 with
                                  | O1 =>
                                      exact False.elim ((mergedRunFrames_tail hmL).2.1 (by
                                        decide) rfl)
                                  | O01 => exact ⟨d2', rfl⟩
                                rcases hf2 with ⟨d2', rfl⟩
                                have hmT' := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                                rcases validSlTail_props hmT' hvL.1.2 with ⟨_, _, ho01⟩
                                rcases ho01 d2' r2' rfl with ⟨_, hc2_pos, _⟩
                                have hvt_r2' : validSlTail r2' = true := by
                                  cases r2' with
                                  | nil => nomatch hvL.1.2
                                  | cons _ _ => exact hvL.1.2
                                rcases bounceTailB_alg ((.O01, d2') :: r2') (d1 + 2) 0 (fR :: rsR)
                                  (compSl ((.O01, d2') :: r2'))
                                  (stackBitLen specL ((.O01, d2') :: r2'))
                                  (by omega)
                                  (Or.inr ⟨d2', r2', rfl, hmT', hvt_r2', rfl, rfl, hc2_pos⟩) with
                                  ⟨L1, hm1, hep1, hbl1, hcs1, hv1, hev1, _⟩
                                have hbl_eq1 : stackBitLen specL L1 =
                                    stackBitLen specL ((.O01, 0) :: (.O1, d1) :: (.O01, d2')
                                      :: r2') := by
                                  rw [hbl1]; simp [bitLenL_O01, bitLenL_O1]; omega
                                have hcs_eq1 : compSl L1 =
                                    compSl ((.O01, 0) :: (.O1, d1) :: (.O01, d2') :: r2') - 2 := by
                                  rw [hcs1]
                                  simp only [compSl]
                                  have hexp : (d1 + 2 + 0 - 1) / 2 + 1 = 1 + (d1 + 1) / 2 := by
                                    omega
                                  rw [hexp, Nat.pow_add 2 1 ((d1 + 1) / 2)]
                                  change (2 * 2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2') :: r2') - 1
                                    =
                                    (2 * (2 ^ ((d1 + 1) / 2) * compSl ((.O01, d2') :: r2') + 1) - 1)
                                      - 2
                                  rw [Nat.mul_assoc]
                                  omega
                                have hv_ok1 : validSlStruct L1 = true := hv1 (by omega)
                                cases hL1 : L1 with
                                | nil => rw [hL1] at hv_ok1; nomatch hv_ok1
                                | cons g0 gs =>
                                    rcases g0 with ⟨tg0, dg0⟩
                                    cases tg0 with
                                    | O1 => rw [hL1] at hv_ok1; nomatch hv_ok1
                                    | O01 =>
                                        cases gs with
                                        | nil => rw [hL1] at hv_ok1; nomatch hv_ok1
                                        | cons g1 gr =>
                                            refine ⟨L1, dg0, g1, gr, ?_, hL1, hm1, hep1, hv_ok1,
                                              hbl_eq1, hcs_eq1⟩
                                            dsimp [stepClO01, peelO01]
                                            exact hev1 (by omega)
                        | succ d' =>
                            have hmT' : MergedRunFrames specL ((.O01, d') :: (.O1, d1) :: r1) :=
                              mrgL_peelO01 (d' + 1) hmL
                            rcases (validSlTail_props hmT' (by simp [validSlTail, hvL.1])).2.2
                              d' ((.O1, d1) :: r1) rfl with ⟨_, hcT_pos, _⟩
                            rcases bounceTailB_alg ((.O01, d') :: (.O1, d1) :: r1) 1 0 (fR :: rsR)
                              (compSl ((.O01, d') :: (.O1, d1) :: r1))
                              (stackBitLen specL ((.O01, d') :: (.O1, d1) :: r1))
                              (by omega)
                              (Or.inr ⟨d', (.O1, d1) :: r1, rfl, hmT', hvL.1, rfl, rfl,
                                hcT_pos⟩) with
                              ⟨L1, hm1, hep1, hbl1, hcs1, hv1, hev1, _⟩
                            have hbl_eq1 : stackBitLen specL L1 =
                                stackBitLen specL ((.O01, d' + 1) :: (.O1, d1) :: r1) := by
                              rw [hbl1]; simp [bitLenL_O01]; omega
                            have hcs_eq1 : compSl L1 =
                                compSl ((.O01, d' + 1) :: (.O1, d1) :: r1) - 2 := by
                              rw [hcs1]
                              simp only [compSl]
                              have hpos : 1 ≤ (2 ^ (d' + 1)) * (compSl ((.O1, d1) :: r1) + 1) := by
                                have hp : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ 2 (by omega)
                                exact Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
                              have hexp : d' + 1 + 1 = 1 + (d' + 1) := by omega
                              rw [hexp, Nat.pow_add 2 1 (d' + 1)]
                              change 2 * (2 ^ (d' + 1) * (compSl ((.O1, d1) :: r1) + 1) - 1) - 1 =
                                ((2 * 2 ^ (d' + 1)) * (compSl ((.O1, d1) :: r1) + 1) - 1) - 2
                              rw [Nat.mul_assoc]
                              omega
                            have hv_ok1 : validSlStruct L1 = true := hv1 (by omega)
                            cases hL1 : L1 with
                            | nil => rw [hL1] at hv_ok1; nomatch hv_ok1
                            | cons g0 gs =>
                                rcases g0 with ⟨tg0, dg0⟩
                                cases tg0 with
                                | O1 => rw [hL1] at hv_ok1; nomatch hv_ok1
                                | O01 =>
                                    cases gs with
                                    | nil => rw [hL1] at hv_ok1; nomatch hv_ok1
                                    | cons g1 gr =>
                                        refine ⟨L1, dg0, g1, gr, ?_, hL1, hm1, hep1, hv_ok1,
                                          hbl_eq1, hcs_eq1⟩
                                        dsimp [stepClO01, peelO01]
                                        exact hev1 (by omega)
          rcases hcl1 with ⟨L1, d0', g1, gr, hstep1, hL1_cons, hm1, hep1, hv1, hbl1, hcs1⟩
          have hok_br1 : okBrNormal (compSl L1) (stackBitLen specL L1) (fR :: rsR) 3 = true := by
            unfold okBrNormal
            dsimp only
            rw [ite_eq_left hex0, hcs1, hbl1]
            have hc3' : 3 ≤ compSl xs - 2 := by omega
            have hsub : compSl xs - 2 - 2 = compSl xs - 4 := by omega
            rw [decide_eq_true hc3', Bool.true_and, hsub]
            exact hok
          rcases stepBrNormal_alg hm1 hv1 hep1 hmR haR hok_br1 with
            ⟨s', hstep2, hsR, hbl_le, hmLs', hmRs', haRs', hvs'⟩
          have hstep : stepClChain xs (fR :: rsR) = some s' := by
            dsimp [stepClChain]
            rw [hstep1, hL1_cons]
            dsimp
            rw [ite_eq_left hex0, ← hL1_cons]
            exact hstep2
          exact ⟨s', hstep, Or.inr hsR, by rw [hsR]; omega,
            by rw [← hbl1]; exact hbl_le, hmLs', hmRs', haRs', hvs'⟩

private theorem d0011_L_alg {d0 : ℕ} {xs : List (TokL × ℕ)} {rest : List (TokR × ℕ)}
    (hd0 : d0 % 3 = 0)
    (hmL : MergedRunFrames specL ((.O1, d0) :: xs))
    (_hep : isEpL xs = false) (hv : validSlStruct xs = true)
    (hok : okD0011 (d0 / 3) (compSl xs) (stackBitLen specL xs) rest 3 = true) :
    validStateBool .BR (pushZeroFromO1 (pushO1 2 ((.O1, d0) :: xs))) rest = true := by
  set k := d0 / 3
  have hd0_eq : d0 = 3 * k := by omega
  have hL' : pushZeroFromO1 (pushO1 2 ((.O1, d0) :: xs)) = (.O01, 0) :: (.O1, 3 * k + 2) :: xs := by
    rw [hd0_eq]
    simp [pushO1, pushRun, pushZeroFromO1, peelO1, pushO01]
  rw [hL']
  rcases validSlStruct_props (mergedRunFrames_tail hmL) hv with ⟨_, h7, _, hc_pos, _⟩
  cases hxs : xs with
  | nil => rw [hxs] at hv; nomatch hv
  | cons f2 r2 =>
      rcases f2 with ⟨t2, d2⟩
      cases t2 with
      | O1 => rw [hxs] at hv; nomatch hv
      | O01 =>
          unfold okD0011 at hok
          by_cases hkeven : k % 2 = 0
          · rw [ite_eq_left hkeven] at hok
            have hep' : isEpL ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2) = true := by
              simp [isEpL]; omega
            dsimp [validStateBool]
            rw [hep']
            simp only [ite_true]
            rw [← hxs, hv, Bool.true_and]
            have hdiv : (3 * k + 2) / 2 = 3 * (k / 2) + 1 := by omega
            rwa [hdiv]
          · rw [ite_eq_right hkeven] at hok
            have hep' : isEpL ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2) = false := by
              simp [isEpL]; omega
            have hv' : validSlStruct ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2)
              = true := by
              rw [hxs] at hv
              cases r2 with
              | nil => nomatch hv
              | cons f3 r3 =>
                  simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
                  refine ⟨?_, ?_⟩
                  · simp [validSlTail, hv.1]; omega
                  · simp [bitLenL_O01, bitLenL_O1] at hv ⊢; omega
            have hbl' : stackBitLen specL ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2) =
                stackBitLen specL xs + 3 * k + 5 := by
              rw [hxs]; simp [bitLenL_O01, bitLenL_O1]; omega
            have hcs' : compSl ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2) =
                (2 ^ (3 * (k / 2) + 4)) * compSl xs + 1 := by
              conv_rhs => rw [hxs]
              simp only [compSl]
              have hexp : (3 * k + 2 + 1) / 2 = 3 * (k / 2) + 3 := by omega
              rw [hexp, show 3 * (k / 2) + 4 = 1 + (3 * (k / 2) + 3) by omega,
                Nat.pow_add 2 1 (3 * (k / 2) + 3)]
              change 2 * (2 ^ (3 * (k / 2) + 3) * compSl ((.O01, d2) :: r2) + 1) - 1 =
                (2 * 2 ^ (3 * (k / 2) + 3)) * compSl ((.O01, d2) :: r2) + 1
              rw [Nat.mul_assoc]
              omega
            have hc_ne1 : (2 ^ (3 * (k / 2) + 4)) * compSl xs + 1 ≠ 1 := by
              have hp : 1 ≤ 2 ^ (3 * (k / 2) + 4) := Nat.one_le_pow _ 2 (by omega)
              have hm : 1 ≤ (2 ^ (3 * (k / 2) + 4)) * compSl xs := Nat.mul_le_mul hp hc_pos
              omega
            dsimp [validStateBool]
            rw [hep', hv']
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            rw [hcs', hbl', ite_eq_right hc_ne1]
            exact hok

private theorem stepClChain_ep_alg {d1 : ℕ} {sl : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hd1 : d1 % 2 = 0)
    (hj1 : 1 ≤ d1 / 2)
    (hm_sl : MergedRunFrames specL sl)
    (hv_sl : validSlStruct sl = true)
    (hmR : MergedRunFrames specR R)
    (haR : AnchoredFrames specR R)
    (hok : okEr 0 ((2 ^ (d1 / 2 + 1)) * compSl sl - 1)
      (stackBitLen specL sl + 2 * (d1 / 2) + 2) R 3 = true) :
    ∃ s', stepClChain ((.O01, 0) :: (.O1, d1) :: sl) R = some s' ∧
      s'.R = R ∧
      stackBitLen specL ((.O01, 0) :: (.O1, d1) :: sl) ≤ stackBitLen specL s'.L ∧
      MergedRunFrames specL s'.L ∧
      MergedRunFrames specR s'.R ∧
      AnchoredFrames specR s'.R ∧
      validStateBool s'.mode s'.L s'.R = true := by
  set j := d1 / 2
  rcases validSlStruct_props hm_sl hv_sl with ⟨_, h7, _, hc_pos, _⟩
  obtain ⟨d2, r2, hsl, hvt2⟩ : ∃ d2 r2, sl = (.O01, d2) :: r2 ∧ validSlTail r2 = true := by
    cases hsl : sl with
    | nil => rw [hsl] at hv_sl; nomatch hv_sl
    | cons f2 r2 =>
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | O1 => rw [hsl] at hv_sl; nomatch hv_sl
        | O01 =>
            cases r2 with
            | nil => rw [hsl] at hv_sl; nomatch hv_sl
            | cons f3 r3 =>
                rw [hsl] at hv_sl
                simp only [validSlStruct, Bool.and_eq_true] at hv_sl
                exact ⟨d2, f3 :: r3, rfl, hv_sl.1⟩
  have hm_sl' : MergedRunFrames specL ((.O01, d2) :: r2) := by rwa [← hsl]
  have hc_pos' : 1 ≤ compSl ((.O01, d2) :: r2) := by rwa [← hsl]
  rcases bounceTailB_alg ((.O01, d2) :: r2) (d1 + 2) 0 R
    (compSl ((.O01, d2) :: r2)) (stackBitLen specL ((.O01, d2) :: r2))
    (by omega) (Or.inr ⟨d2, r2, rfl, hm_sl', hvt2, rfl, rfl, hc_pos'⟩) with
    ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, _, hodd⟩
  rw [← hsl] at hblC hcsC
  have hq_eq : (d1 + 2 + 0 - 1) / 2 = j := by omega
  have hbl_cur : stackBitLen specL L_cur = stackBitLen specL sl + 2 * j + 2 := by
    rw [hblC, hq_eq]; omega
  have hcs_cur : compSl L_cur = (2 ^ (j + 1)) * compSl sl - 1 := by
    rw [hcsC, hq_eq]
  have hv_cur : validSlStruct L_cur = true := hvC (by omega)
  rcases hodd (by omega) with ⟨hbt_eq, hm_er, hbl_er⟩
  have hstep : stepClChain ((.O01, 0) :: (.O1, d1) :: sl) R =
      some (mkSys .ER ((.O1, 0) :: L_cur) R) := by
    rw [hsl]
    dsimp [stepClChain, stepClO01, peelO01]
    rw [hbt_eq]
  refine ⟨mkSys .ER ((.O1, 0) :: L_cur) R, hstep, rfl,
    by dsimp [mkSys]; rw [hbl_er, hbl_cur]; simp [bitLenL_O01, bitLenL_O1]; omega,
    hm_er, hmR, haR, ?_⟩
  cases hLC : L_cur with
  | nil => rw [hLC] at hv_cur; nomatch hv_cur
  | cons g0 gs =>
      dsimp [validStateBool]
      rw [← hLC, hepC, hv_cur, hcs_cur, hbl_cur]
      simpa using hok

private theorem finishOnesB_R (L : List (TokL × ℕ)) (tot : ℕ) (Rs : List (TokR × ℕ)) :
    (finishOnesB L tot Rs).R = Rs := by
  cases tot with
  | zero => rfl
  | succ _ => dsimp [finishOnesB]; split_ifs <;> rfl

private theorem t00111_L_alg {d0 : ℕ} {xs : List (TokL × ℕ)} {rest : List (TokR × ℕ)}
    (hd0 : d0 % 3 = 0)
    (hmL : MergedRunFrames specL ((.O1, d0) :: xs))
    (_hep : isEpL xs = false) (hv : validSlStruct xs = true)
    (hok : okT00111 (d0 / 3) (compSl xs) (stackBitLen specL xs) rest 3 = true) :
    let s' := finishOnesB (pushO1 1 ((.O1, d0) :: xs)) 3 rest
    stackBitLen specL ((.O1, d0) :: xs) ≤ stackBitLen specL s'.L ∧
    MergedRunFrames specL s'.L ∧
    validStateBool s'.mode s'.L s'.R = true := by
  dsimp only
  set k := d0 / 3
  have hd0_eq : d0 = 3 * k := by omega
  have hm_xs : MergedRunFrames specL xs := mergedRunFrames_tail hmL
  have hpush1 : pushO1 1 ((.O1, d0) :: xs) = (.O1, 3 * k + 2) :: xs := by
    rw [hd0_eq]; rfl
  have hfin : finishOnesB (pushO1 1 ((.O1, d0) :: xs)) 3 rest =
      mkSys .ER ((.O1, 0) :: (.O01, 0) :: (.O1, 3 * k + 2) :: xs) rest := by
    rw [hpush1]; rfl
  rw [hfin]
  have hm_out : MergedRunFrames specL ((.O1, 0) :: (.O01, 0) :: (.O1, 3 * k + 2) :: xs) := by
    have hm1 := mrgL_pushO1 1 hmL
    rw [hpush1] at hm1
    exact mrgL_pushO1 0 (mrgL_pushO01 0 hm1)
  have hbl_le : stackBitLen specL ((.O1, d0) :: xs) ≤
      stackBitLen specL ((.O1, 0) :: (.O01, 0) :: (.O1, 3 * k + 2) :: xs) := by
    simp [bitLenL_O1, bitLenL_O01]; omega
  refine ⟨hbl_le, hm_out, ?_⟩
  unfold okT00111 at hok
  cases hxs : xs with
  | nil => rw [hxs] at hv; nomatch hv
  | cons f2 r2 =>
      rcases f2 with ⟨t2, d2⟩
      cases t2 with
      | O1 => rw [hxs] at hv; nomatch hv
      | O01 =>
          by_cases hkeven : k % 2 = 0
          · rw [ite_eq_left hkeven] at hok
            have hep' : isEpL ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2) = true := by
              simp [isEpL]; omega
            dsimp [validStateBool]
            rw [hep']; simp only [↓reduceIte]
            rw [← hxs, hv]
            have hdiv : (3 * k + 2) / 2 = 3 * (k / 2) + 1 := by omega
            rw [hdiv]
            simp only [Bool.not_true, decide_eq_true (show 1 ≤ 3 * (k / 2) + 1 by omega),
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨trivial, hok⟩
          · rw [ite_eq_right hkeven] at hok
            have hep' : isEpL ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2) = false := by
              simp [isEpL]; omega
            have hv' : validSlStruct ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2)
              = true := by
              rw [hxs] at hv
              cases r2 with
              | nil => nomatch hv
              | cons f3 r3 =>
                  simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
                  exact ⟨by simp [validSlTail, hv.1]; omega,
                    by simp [bitLenL_O01, bitLenL_O1] at hv ⊢; omega⟩
            have hcs' : compSl ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2) =
                (2 ^ (3 * (k / 2) + 4)) * compSl xs + 1 := by
              conv_rhs => rw [hxs]
              simp only [compSl]
              have hexp : (3 * k + 2 + 1) / 2 = 3 * (k / 2) + 3 := by omega
              rw [hexp, show 3 * (k / 2) + 4 = 1 + (3 * (k / 2) + 3) by omega,
                Nat.pow_add 2 1 (3 * (k / 2) + 3)]
              change 2 * (2 ^ (3 * (k / 2) + 3) * compSl ((.O01, d2) :: r2) + 1) - 1 =
                (2 * 2 ^ (3 * (k / 2) + 3)) * compSl ((.O01, d2) :: r2) + 1
              rw [Nat.mul_assoc]; omega
            have hbl' : stackBitLen specL ((.O01, 0) :: (.O1, 3 * k + 2) :: (.O01, d2) :: r2) =
                stackBitLen specL xs + 3 * k + 5 := by
              rw [hxs]; simp [bitLenL_O01, bitLenL_O1]; omega
            dsimp [validStateBool]
            rw [hep', hv', hcs', hbl']
            simpa using hok

-- ============================================================================
-- 6. R-Stack Unary Zero-Counter Identities & `ValidState` Closure
-- ============================================================================

private theorem pushW001_zero_peelW001 (d : ℕ) {r : List (TokR × ℕ)}
    (hm : MergedRunFrames specR ((.W001, d) :: r)) :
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
          | Z00 | W01 | D011 | D0011 | T0111 | T00111 => rfl
  | succ k =>
      simp [peelW001, pushW001, pushRun]

private theorem bumpZeroR_bumpZeroR :
    ∀ {R : List (TokR × ℕ)}, MergedRunFrames specR R → AnchoredFrames specR R → R ≠ [] →
      bumpZeroR (bumpZeroR R) = (.Z00, 0) :: R
  | [], _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: f2 :: r2, hm, ha, _ => by
      have hd0 : d = 0 := hm.1 rfl; subst hd0
      have ih := bumpZeroR_bumpZeroR (mergedRunFrames_tail hm) (anchoredFrames_tail ha)
        (fun hc => nomatch hc)
      simp [bumpZeroR, ih]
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
          cases tg <;> simp [bumpZeroR, pushW001, pushRun, peelW001]
  | (.W001, d) :: r, hm, _, _ => by
      dsimp [bumpZeroR]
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
  | (.T0111, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0; rfl
  | (.T00111, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0; rfl

private theorem peelZeroR_bumpZeroR :
    ∀ {R : List (TokR × ℕ)}, MergedRunFrames specR R → AnchoredFrames specR R → R ≠ [] →
      peelZeroR (bumpZeroR R) = (0, R)
  | [], _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: f2 :: r2, hm, ha, _ => by
      have hd0 : d = 0 := hm.1 rfl; subst hd0
      dsimp [bumpZeroR, peelZeroR]
      rw [bumpZeroR_bumpZeroR (mergedRunFrames_tail hm) (anchoredFrames_tail ha) (fun hc =>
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
          cases tg <;> simp [bumpZeroR, pushW001, pushRun, peelZeroR, peelW001]
  | (.W001, d) :: r, hm, _, _ => by
      dsimp [bumpZeroR, peelZeroR]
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
  | (.T0111, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0; rfl
  | (.T00111, d) :: r, hm, _, _ => by
      have hd0 : d = 0 := by
        cases r with
        | nil => exact hm rfl
        | cons _ _ => exact hm.1 rfl
      subst hd0; rfl

private theorem bumpZeroR_prependZ00 :
    ∀ (q : ℕ) (R : List (TokR × ℕ)),
      bumpZeroR (prependZ00 q R) = prependZ00 q (bumpZeroR R)
  | 0, _ => rfl
  | q + 1, R => by simp [prependZ00, bumpZeroR, bumpZeroR_prependZ00 q R]

private theorem prependZ00_snoc :
    ∀ (q : ℕ) (R : List (TokR × ℕ)),
      prependZ00 q ((.Z00, 0) :: R) = (.Z00, 0) :: prependZ00 q R
  | 0, _ => rfl
  | q + 1, R => by simp [prependZ00, prependZ00_snoc q R]

private theorem pushZerosR_ne_nil (cnt : ℕ) {R : List (TokR × ℕ)} (hne : R ≠ []) :
    pushZerosR cnt R ≠ [] := by
  dsimp [pushZerosR]
  split_ifs
  · exact prependZ00_ne_nil (cnt / 2) (bumpZeroR_ne_nil hne)
  · exact prependZ00_ne_nil (cnt / 2) hne

private theorem pushZerosR_succ (cnt : ℕ) {R : List (TokR × ℕ)}
    (hm : MergedRunFrames specR R) (ha : AnchoredFrames specR R) (hne : R ≠ []) :
    pushZerosR (cnt + 1) R = bumpZeroR (pushZerosR cnt R) := by
  dsimp [pushZerosR]
  by_cases hodd : cnt % 2 = 1
  · have hev : ¬ ((cnt + 1) % 2 = 1) := by omega
    have hq : (cnt + 1) / 2 = cnt / 2 + 1 := by omega
    rw [ite_eq_left hodd, ite_eq_right hev, hq, bumpZeroR_prependZ00, bumpZeroR_bumpZeroR hm ha hne,
      prependZ00_snoc]
    rfl
  · have hod2 : (cnt + 1) % 2 = 1 := by omega
    have hq : (cnt + 1) / 2 = cnt / 2 := by omega
    rw [ite_eq_right hodd, ite_eq_left hod2, hq, bumpZeroR_prependZ00]

private theorem peelZeroR_pushZerosR_succ (cnt : ℕ) {R : List (TokR × ℕ)}
    (hm : MergedRunFrames specR R) (ha : AnchoredFrames specR R) (hne : R ≠ []) :
    peelZeroR (pushZerosR (cnt + 1) R) = (0, pushZerosR cnt R) := by
  rw [pushZerosR_succ cnt hm ha hne]
  exact peelZeroR_bumpZeroR (mrgR_pushZerosR cnt hm) (ancR_pushZerosR cnt hne ha)
    (pushZerosR_ne_nil cnt hne)

private theorem pushZerosR_two_add (cnt : ℕ) {R : List (TokR × ℕ)}
    (hm : MergedRunFrames specR R) (ha : AnchoredFrames specR R) (hne : R ≠ []) :
    pushZerosR (cnt + 2) R = (.Z00, 0) :: pushZerosR cnt R := by
  rw [show cnt + 2 = (cnt + 1) + 1 by omega,
    pushZerosR_succ (cnt + 1) hm ha hne,
    pushZerosR_succ cnt hm ha hne,
    bumpZeroR_bumpZeroR (mrgR_pushZerosR cnt hm) (ancR_pushZerosR cnt hne ha)
      (pushZerosR_ne_nil cnt hne)]

mutual

private theorem okBrNormal_mono :
    ∀ (c b : ℕ) (R : List (TokR × ℕ)) {ar₁ ar₂ : ℕ},
      ar₁ ≤ ar₂ → okBrNormal c b R ar₁ = true → okBrNormal c b R ar₂ = true
  | c, b, [], _, _, _, h => by unfold okBrNormal at h ⊢; exact h
  | c, b, f :: rs, ar₁, ar₂, hle, h => by
      unfold okBrNormal at h ⊢
      cases h3 : decide (3 ≤ c) with
      | false => rw [h3, Bool.false_and] at h; nomatch h
      | true =>
          rw [h3] at h
          rw [Bool.true_and] at h ⊢
          dsimp only at h ⊢
          by_cases hp0 : (peelZeroR (f :: rs)).1 = 0
          · rw [ite_eq_left hp0] at h ⊢
            exact okEr_mono 0 (c - 2) b (peelZeroR (f :: rs)).2 hle h
          · rw [ite_eq_right hp0] at h ⊢
            by_cases hp1 : (peelZeroR (f :: rs)).1 = 1
            · rw [ite_eq_left hp1] at h ⊢
              exact okBrNormal_mono (2 * c - 3) (b + 2) (peelZeroR (f :: rs)).2 hle h
            · rw [ite_eq_right hp1] at h ⊢
              exact h
termination_by _c _b R ar₁ => (ar₁, rMeasure R, 0, 0, 1)
decreasing_by
  all_goals
    simp_wf
    exact lex5_2 (by simpa using rMeasure_peelZeroR_lt (R := f :: rs) (fun hc => nomatch hc))

private theorem okBrEp_mono :
    ∀ (j c_sub b_sub : ℕ) (R : List (TokR × ℕ)) {ar₁ ar₂ : ℕ},
      ar₁ ≤ ar₂ → okBrEp j c_sub b_sub R ar₁ = true → okBrEp j c_sub b_sub R ar₂ = true
  | j, c_sub, b_sub, [], _, _, hle, h => by
      unfold okBrEp at h ⊢
      exact okBrNormal_mono _ _ [] hle h
  | j, c_sub, b_sub, f :: rs, _, _, hle, h => by
      unfold okBrEp at h ⊢
      dsimp only at h ⊢
      by_cases hp0 : (peelZeroR (f :: rs)).1 = 0
      · rw [ite_eq_left hp0] at h ⊢
        exact okBrNormal_mono _ _ (peelZeroR (f :: rs)).2 hle h
      · rw [ite_eq_right hp0] at h ⊢
        by_cases hp1 : (peelZeroR (f :: rs)).1 = 1
        · rw [ite_eq_left hp1] at h ⊢
          exact okEr_mono 0 _ _ (peelZeroR (f :: rs)).2 hle h
        · rw [ite_eq_right hp1] at h ⊢
          exact h
termination_by _j _c_sub _b_sub R ar₁ => (ar₁, rMeasure R, 0, 0, 2)
decreasing_by
  · exact lex5_5 (by decide)
  · exact lex5_2 (rMeasure_peelZeroR_lt (R := f :: rs) (fun hc => nomatch hc))
  · simp_wf; exact lex5_2 (by
      simpa using rMeasure_peelZeroR_lt (R := f :: rs) (fun hc => nomatch hc))

private theorem okErEp_mono :
    ∀ (k_er j cs bs : ℕ) (R : List (TokR × ℕ)) {ar₁ ar₂ : ℕ},
      ar₁ ≤ ar₂ → okErEp k_er j cs bs R ar₁ = true → okErEp k_er j cs bs R ar₂ = true
  | k_er, j, cs, bs, [], _, _, hle, h => by
      unfold okErEp at h ⊢; exact okEr_mono 0 _ _ _ hle h
  | k_er, j, cs, bs, (.W001, d0) :: rest, _, _, hle, h => by
      unfold okErEp at h ⊢; exact okErEp_mono (k_er + d0 + 1) j cs bs rest hle h
  | k_er, j, cs, bs, (.D011, _) :: _, _, _, _, _ => by unfold okErEp; rfl
  | k_er, j, cs, bs, (.T0111, _) :: _, _, _, _, _ => by unfold okErEp; rfl
  | k_er, j, cs, bs, (.W01, _) :: _, _, _, _, h => by unfold okErEp at h; nomatch h
  | k_er, j, cs, bs, (.D0011, _) :: _, _, _, _, h => by unfold okErEp at h; nomatch h
  | k_er, j, cs, bs, (.T00111, _) :: _, _, _, _, h => by unfold okErEp at h; nomatch h
  | k_er, j, cs, bs, [(.Z00, _)], _, _, _, h => by unfold okErEp at h; nomatch h
  | k_er, j, cs, bs, (.Z00, _) :: g :: gs, _, _, hle, h => by
      unfold okErEp at h ⊢
      dsimp only at h ⊢
      by_cases hp0 : (peelZeroR (g :: gs)).1 = 0
      · rw [ite_eq_left hp0] at h ⊢; exact okEr_mono 0 _ _ _ hle h
      · rw [ite_eq_right hp0] at h ⊢
        by_cases hp1 : (peelZeroR (g :: gs)).1 = 1
        · rw [ite_eq_left hp1] at h ⊢; exact okEr_mono 0 _ _ _ hle h
        · rw [ite_eq_right hp1] at h ⊢
          by_cases hp2 : (peelZeroR (g :: gs)).1 = 2
          · rw [ite_eq_left hp2] at h ⊢; exact okEr_mono 0 _ _ _ hle h
          · rw [ite_eq_right hp2] at h ⊢; exact h
termination_by k_er _j _cs _bs R ar₁ => (ar₁, 3 * k_er + 5 + rMeasure R, 0, R.length, 3)
decreasing_by
  · have hpush := rMeasure_pushZerosR_le (3 * k_er + 2) [(.W01, 0)]
    simp [rMeasure] at hpush ⊢; exact lex5_2 (by omega)
  · simp [rMeasure]; apply lex5_4 <;> omega
  · have hp_lt := rMeasure_peelZeroR_lt (R := g :: gs) (fun hc => nomatch hc)
    have hpush := rMeasure_pushZerosR_le (3 * k_er + 2) ((.W01, 0) :: (peelZeroR (g :: gs)).2)
    simp [rMeasure] at hpush ⊢; exact lex5_2 (by omega)
  · have hp_eq1 := rMeasure_peelZeroR_eq1 hp1
    have hpush := rMeasure_pushZerosR_le (3 * k_er + 2) ((.D011, 0) :: (peelZeroR (g :: gs)).2)
    simp [rMeasure] at hpush ⊢; exact lex5_2 (by omega)
  · have hp_eq2 := rMeasure_peelZeroR_eq2 hp2
    have hpush := rMeasure_pushZerosR_le (3 * k_er + 2) ((.T0111, 0) :: (peelZeroR (g :: gs)).2)
    simp [rMeasure] at hpush ⊢; exact lex5_2 (by omega)

private theorem okFr_mono :
    ∀ (k_fr c b : ℕ) (R : List (TokR × ℕ)) {ar₁ ar₂ : ℕ},
      ar₁ ≤ ar₂ → okFr k_fr c b R ar₁ = true → okFr k_fr c b R ar₂ = true
  | k_fr, c, b, [], ar₁, ar₂, hle, h => by
      unfold okFr at h ⊢
      by_cases har : 1 ≤ ar₁
      · rw [ite_eq_left har] at h
        rw [ite_eq_left (show 1 ≤ ar₂ by omega)]
        exact okClXs_mono c b _ (by omega) h
      · rw [ite_eq_right har] at h; nomatch h
  | k_fr, c, b, f :: rs, ar₁, ar₂, hle, h => by
      unfold okFr at h ⊢
      dsimp only at h ⊢
      by_cases hp1 : (peelZeroR (f :: rs)).1 = 0
      · simp only [hp1, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢
        cases hp12 : (peelZeroR (f :: rs)).2 with
        | nil =>
            simp only [hp12, ↓reduceIte] at h; nomatch h
        | cons g gs =>
            simp only [hp12, reduceCtorEq, ↓reduceIte] at h ⊢
            by_cases hc13 : (c = 1 || c = 3) = true
            · simp only [hc13, ↓reduceIte] at h ⊢
              by_cases har : 1 ≤ ar₁
              · rw [ite_eq_left har] at h
                rw [ite_eq_left (show 1 ≤ ar₂ by omega)]
                by_cases h0 : (peelZeroR (g :: gs)).1 = 0
                · rw [ite_eq_left h0] at h ⊢; exact okClXs_mono c b _ (by omega) h
                · rw [ite_eq_right h0] at h ⊢
                  by_cases h1 : (peelZeroR (g :: gs)).1 = 1
                  · rw [ite_eq_left h1] at h ⊢; exact okClXs_mono c b _ (by omega) h
                  · rw [ite_eq_right h1] at h ⊢
                    by_cases h2 : (peelZeroR (g :: gs)).1 = 2
                    · rw [ite_eq_left h2] at h ⊢; exact okClXs_mono c b _ (by omega) h
                    · rw [ite_eq_right h2] at h; nomatch h
              · rw [ite_eq_right har] at h; nomatch h
            · rw [ite_eq_right hc13] at h ⊢
              by_cases h5 : (decide (5 ≤ c) && decide (2 * k_fr + 3 ≤ b)) = true
              · rw [ite_eq_left h5] at h ⊢
                by_cases h0 : (peelZeroR (g :: gs)).1 = 0
                · rw [ite_eq_left h0] at h ⊢; exact okEr_mono 0 (c - 4) b _ hle h
                · rw [ite_eq_right h0] at h ⊢
                  by_cases h1 : (peelZeroR (g :: gs)).1 = 1
                  · rw [ite_eq_left h1] at h ⊢; exact okEr_mono 0 (c - 4) b _ hle h
                  · rw [ite_eq_right h1] at h ⊢
                    by_cases h2 : (peelZeroR (g :: gs)).1 = 2
                    · rw [ite_eq_left h2] at h ⊢; exact okEr_mono 0 (c - 4) b _ hle h
                    · rw [ite_eq_right h2] at h; nomatch h
              · rw [ite_eq_right h5] at h; nomatch h
      · simp only [hp1, ne_eq, not_false_eq_true, ↓reduceIte] at h; nomatch h
termination_by k_fr c _b R ar₁ => (ar₁, 3 * k_fr + 2 + rMeasure R, c, 0, 4)
decreasing_by
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have h_lt1 := rMeasure_peelZeroR_lt (R := f :: rs) (fun hc => nomatch hc)
    rw [hp12] at h_lt1
    have h_lt2 := rMeasure_peelZeroR_lt (R := g :: gs) (fun hc => nomatch hc)
    have hpush := rMeasure_pushZerosR_le (3 * k_fr + 2) ((.W01, 0) :: (peelZeroR (g :: gs)).2)
    have hrw : rMeasure ((.W01, 0) :: (peelZeroR (g :: gs)).2) = 2
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    exact lex5_3 (by omega) (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have h_lt1 := rMeasure_peelZeroR_lt (R := f :: rs) (fun hc => nomatch hc)
    rw [hp12] at h_lt1
    have h_eq1 := rMeasure_peelZeroR_eq1 h1
    have hpush := rMeasure_pushZerosR_le (3 * k_fr + 2) ((.D011, 0) :: (peelZeroR (g :: gs)).2)
    have hrd : rMeasure ((.D011, 0) :: (peelZeroR (g :: gs)).2) = 3
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    exact lex5_3 (by omega) (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have h_lt1 := rMeasure_peelZeroR_lt (R := f :: rs) (fun hc => nomatch hc)
    rw [hp12] at h_lt1
    have h_eq2 := rMeasure_peelZeroR_eq2 h2
    have hpush := rMeasure_pushZerosR_le (3 * k_fr + 2) ((.T0111, 0) :: (peelZeroR (g :: gs)).2)
    have hrt : rMeasure ((.T0111, 0) :: (peelZeroR (g :: gs)).2) = 4
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    exact lex5_3 (by omega) (by omega)

private theorem okD0011_mono (k c b : ℕ) (rest : List (TokR × ℕ)) {ar₁ ar₂ : ℕ}
    (hle : ar₁ ≤ ar₂) (h : okD0011 k c b rest ar₁ = true) : okD0011 k c b rest ar₂ = true := by
  unfold okD0011 at h ⊢
  split_ifs at h ⊢
  · exact okBrEp_mono _ c b rest hle h
  · exact okBrNormal_mono _ _ rest hle h
termination_by (ar₁, rMeasure rest, 0, 0, 4)
decreasing_by
  all_goals exact lex5_5 (by decide)

private theorem okT00111_mono (k c b : ℕ) (rest : List (TokR × ℕ)) {ar₁ ar₂ : ℕ}
    (hle : ar₁ ≤ ar₂) (h : okT00111 k c b rest ar₁ = true) : okT00111 k c b rest ar₂ = true := by
  unfold okT00111 at h ⊢
  split_ifs at h ⊢
  · exact okErEp_mono 0 _ c b rest hle h
  · exact okEr_mono 0 _ _ rest hle h
termination_by (ar₁, 3 * k + 5 + rMeasure rest, 0, rest.length + 1, 4)
decreasing_by
  · by_cases hk0 : k = 0
    · subst hk0; exact lex5_4 rfl (by omega)
    · exact lex5_2 (by omega)
  · exact lex5_2 (by omega)

private theorem okEr_mono :
    ∀ (k c b : ℕ) (R : List (TokR × ℕ)) {ar₁ ar₂ : ℕ},
      ar₁ ≤ ar₂ → okEr k c b R ar₁ = true → okEr k c b R ar₂ = true
  | k, c, b, [], _, _, _, h => by unfold okEr at h ⊢; exact h
  | k, c, b, (.W001, d0) :: rest, _, _, hle, h => by
      unfold okEr at h ⊢
      exact okEr_mono (k + d0 + 1) c b rest hle h
  | k, c, b, (.W01, d0) :: rest, _, _, hle, h => by
      unfold okEr at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okFr_mono k c b rest hle h.2⟩
  | k, c, b, (.D0011, d0) :: rest, _, _, hle, h => by
      unfold okEr at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okD0011_mono k c b rest hle h.2⟩
  | k, c, b, (.T00111, d0) :: rest, _, _, hle, h => by
      unfold okEr at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, okT00111_mono k c b rest hle h.2⟩
  | k, c, b, (.D011, _) :: _, _, _, _, _ => by unfold okEr; rfl
  | k, c, b, (.T0111, _) :: _, _, _, _, _ => by unfold okEr; rfl
  | k, c, b, (.Z00, _) :: [], _, _, _, h => by unfold okEr at h; nomatch h
  | k, c, b, (.Z00, d0) :: g :: gs, ar₁, ar₂, hle, h =>
      if hall : (all2R ((.Z00, d0) :: g :: gs) &&
          decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c)) = true then by
        unfold okEr at h ⊢; dsimp only at h ⊢; rw [ite_eq_left hall] at h ⊢; exact h
      else if h13 : (c = 1 || c = 3) = true then
        if har : 1 ≤ ar₁ then
          if hp0 : (peelZeroR (g :: gs)).1 = 0 then by
            have hsub : okClXs c b (pushZerosR (3 * k + 2) ((.W01, 0) :: (peelZeroR (g :: gs)).2))
              (ar₁ - 1) = true := by
              unfold okEr at h; dsimp only at h
              rwa [ite_eq_right hall, ite_eq_left h13, ite_eq_left har, ite_eq_left hp0] at h
            have ih := okClXs_mono c b _ (show ar₁ - 1 ≤ ar₂ - 1 by omega) hsub
            unfold okEr; dsimp only
            rwa [ite_eq_right hall, ite_eq_left h13, ite_eq_left (show 1 ≤ ar₂ by omega),
              ite_eq_left hp0]
          else if hp1 : (peelZeroR (g :: gs)).1 = 1 then by
            have hsub : okClXs c b (pushZerosR (3 * k + 2) ((.D011, 0) :: (peelZeroR (g :: gs)).2))
              (ar₁ - 1) = true := by
              unfold okEr at h; dsimp only at h
              rwa [ite_eq_right hall, ite_eq_left h13, ite_eq_left har, ite_eq_right hp0,
                ite_eq_left hp1] at h
            have ih := okClXs_mono c b _ (show ar₁ - 1 ≤ ar₂ - 1 by omega) hsub
            unfold okEr; dsimp only
            rwa [ite_eq_right hall, ite_eq_left h13, ite_eq_left (show 1 ≤ ar₂ by omega),
              ite_eq_right hp0, ite_eq_left hp1]
          else if hp2 : (peelZeroR (g :: gs)).1 = 2 then by
            have hsub : okClXs c b (pushZerosR (3 * k + 2) ((.T0111, 0) :: (peelZeroR (g :: gs)).2))
              (ar₁ - 1) = true := by
              unfold okEr at h; dsimp only at h
              rwa [ite_eq_right hall, ite_eq_left h13, ite_eq_left har, ite_eq_right hp0,
                ite_eq_right hp1, ite_eq_left hp2] at h
            have ih := okClXs_mono c b _ (show ar₁ - 1 ≤ ar₂ - 1 by omega) hsub
            unfold okEr; dsimp only
            rwa [ite_eq_right hall, ite_eq_left h13, ite_eq_left (show 1 ≤ ar₂ by omega),
              ite_eq_right hp0, ite_eq_right hp1, ite_eq_left hp2]
          else by
            unfold okEr at h; dsimp only at h
            rw [ite_eq_right hall, ite_eq_left h13, ite_eq_left har, ite_eq_right hp0,
              ite_eq_right hp1, ite_eq_right hp2] at h;
            nomatch h
        else by
          unfold okEr at h; dsimp only at h
          rw [ite_eq_right hall, ite_eq_left h13, ite_eq_right har] at h; nomatch h
      else if h5 : (decide (5 ≤ c) && decide (2 * k + 3 ≤ b)) = true then
        if hp0 : (peelZeroR (g :: gs)).1 = 0 then by
          have hsub : okEr 0 (c - 4) b
              (pushZerosR (3 * k + 1) ((.W01, 0) :: (peelZeroR (g :: gs)).2)) ar₁ = true := by
            unfold okEr at h; dsimp only at h
            rwa [ite_eq_right hall, ite_eq_right h13, ite_eq_left h5, ite_eq_left hp0] at h
          have ih := okEr_mono 0 (c - 4) b _ hle hsub
          unfold okEr; dsimp only
          rwa [ite_eq_right hall, ite_eq_right h13, ite_eq_left h5, ite_eq_left hp0]
        else if hp1 : (peelZeroR (g :: gs)).1 = 1 then by
          have hsub : okEr 0 (c - 4) b
              (pushZerosR (3 * k + 1) ((.D011, 0) :: (peelZeroR (g :: gs)).2)) ar₁ = true := by
            unfold okEr at h; dsimp only at h
            rwa [ite_eq_right hall, ite_eq_right h13, ite_eq_left h5, ite_eq_right hp0,
              ite_eq_left hp1] at h
          have ih := okEr_mono 0 (c - 4) b _ hle hsub
          unfold okEr; dsimp only
          rwa [ite_eq_right hall, ite_eq_right h13, ite_eq_left h5, ite_eq_right hp0,
            ite_eq_left hp1]
        else if hp2 : (peelZeroR (g :: gs)).1 = 2 then by
          have hsub : okEr 0 (c - 4) b
              (pushZerosR (3 * k + 1) ((.T0111, 0) :: (peelZeroR (g :: gs)).2)) ar₁ = true := by
            unfold okEr at h; dsimp only at h
            rwa [ite_eq_right hall, ite_eq_right h13, ite_eq_left h5, ite_eq_right hp0,
              ite_eq_right hp1, ite_eq_left hp2] at h
          have ih := okEr_mono 0 (c - 4) b _ hle hsub
          unfold okEr; dsimp only
          rwa [ite_eq_right hall, ite_eq_right h13, ite_eq_left h5, ite_eq_right hp0,
            ite_eq_right hp1, ite_eq_left hp2]
        else by
          unfold okEr at h; dsimp only at h
          rw [ite_eq_right hall, ite_eq_right h13, ite_eq_left h5, ite_eq_right hp0,
            ite_eq_right hp1, ite_eq_right hp2] at h;
          nomatch h
      else by
        unfold okEr at h; dsimp only at h
        rw [ite_eq_right hall, ite_eq_right h13, ite_eq_right h5] at h; nomatch h
termination_by k c _b R ar₁ => (ar₁, 3 * k + rMeasure R, c, R.length, 5)
decreasing_by
  · have hr : rMeasure ((.W001, d0) :: rest) = 3 * (d0 + 1) + rMeasure rest := rfl
    exact lex5_4 (by omega) (by simp)
  · have hr : rMeasure ((.W01, d0) :: rest) = 2 + rMeasure rest := rfl
    exact lex5_4 (by omega) (by simp)
  · have hr : rMeasure ((.D0011, d0) :: rest) = 4 + rMeasure rest := rfl
    exact lex5_2 (by omega)
  · have hr : 3 * k + rMeasure ((.T00111, d0) :: rest) = 3 * k + 5 + rMeasure rest := by
      simp [rMeasure]; omega
    rw [hr]
    exact lex5_3_or_4 (by omega) (by simp) (by decide)
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · exact lex5_1 (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have hp_lt := rMeasure_peelZeroR_lt (R := g :: gs) (fun hc => nomatch hc)
    have hpush := rMeasure_pushZerosR_le (3 * k + 1) ((.W01, 0) :: (peelZeroR (g :: gs)).2)
    have hr0 : rMeasure ((.W01, 0) :: (peelZeroR (g :: gs)).2) = 2
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    have hrg : rMeasure ((.Z00, d0) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
    exact lex5_3 (by omega) (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have hp_eq1 := rMeasure_peelZeroR_eq1 hp1
    have hpush := rMeasure_pushZerosR_le (3 * k + 1) ((.D011, 0) :: (peelZeroR (g :: gs)).2)
    have hr1 : rMeasure ((.D011, 0) :: (peelZeroR (g :: gs)).2) = 3
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    have hrg : rMeasure ((.Z00, d0) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
    exact lex5_3 (by omega) (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have hp_eq2 := rMeasure_peelZeroR_eq2 hp2
    have hpush := rMeasure_pushZerosR_le (3 * k + 1) ((.T0111, 0) :: (peelZeroR (g :: gs)).2)
    have hr2 : rMeasure ((.T0111, 0) :: (peelZeroR (g :: gs)).2) = 4
      + rMeasure (peelZeroR (g :: gs)).2 := rfl
    have hrg : rMeasure ((.Z00, d0) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
    exact lex5_3 (by omega) (by omega)

private theorem okClXs_mono :
    ∀ (c b : ℕ) (R : List (TokR × ℕ)) {ar₁ ar₂ : ℕ},
      ar₁ ≤ ar₂ → okClXs c b R ar₁ = true → okClXs c b R ar₂ = true
  | c, b, [], _, _, _, h => by unfold okClXs at h ⊢; exact h
  | c, b, f :: rs, _, _, hle, h => by
      unfold okClXs at h ⊢
      dsimp at h ⊢
      by_cases hp : (peelZeroR (f :: rs)).1 ≠ 0
      · rw [ite_eq_left hp] at h; nomatch h
      · rw [ite_eq_right hp] at h ⊢
        by_cases hc1 : c = 1
        · rw [ite_eq_left hc1] at h ⊢
          exact okEr_mono 0 _ b (f :: rs) hle h
        · rw [ite_eq_right hc1] at h ⊢
          by_cases hc3 : c = 3
          · rw [ite_eq_left hc3] at h ⊢
            exact okBrNormal_mono _ (b + 2) _ hle h
          · rw [ite_eq_right hc3] at h ⊢
            by_cases hc5 : 5 ≤ c
            · rw [ite_eq_left hc5] at h ⊢
              exact okEr_mono 0 (c - 4) b _ hle h
            · rw [ite_eq_right hc5] at h ⊢; exact h
termination_by _c _b R ar₁ => (ar₁, rMeasure R + 1, 0, 0, 0)
decreasing_by
  all_goals
    simp_wf
    have hle_m := rMeasure_peelZeroR_le (f :: rs)
    exact lex5_2 (by omega)

end

private def qd (m d : ℕ) (T : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushZerosR (3 * m + 1) ((.W01, 0) :: peelW001 d T)

private theorem mrgR_peelW001_of_not_w001 :
    ∀ (d : ℕ) {T : List (TokR × ℕ)},
      MergedRunFrames specR T → (∀ d' r', T ≠ (.W001, d') :: r') →
      MergedRunFrames specR (peelW001 d T)
  | 0, _, hm, _ => hm
  | k + 1, T, hm, hnw => by
      have heq : peelW001 (k + 1) T = pushW001 k T := by
        cases T with
        | nil => rfl
        | cons f r' =>
            rcases f with ⟨t, d'⟩
            cases t with
            | W001 => exact False.elim (hnw d' r' rfl)
            | Z00 | W01 | D011 | D0011 | T0111 | T00111 => rfl
      rw [heq]
      exact mergedRunFrames_pushRun (by decide) k hm

private theorem ancR_peelW001_of_anc :
    ∀ (d : ℕ) {T : List (TokR × ℕ)}, AnchoredFrames specR T → AnchoredFrames specR (peelW001 d T)
  | 0, _, ha => ha
  | k + 1, _, ha => ancR_nz (t := .W001) (by decide) k ha

private theorem qd_zero (d : ℕ) {T : List (TokR × ℕ)} (hnw : ∀ d' r', T ≠ (.W001, d') :: r') :
    qd 0 d T = (.W001, d) :: T := by
  dsimp [qd, pushZerosR, prependZ00]
  cases d with
  | zero =>
      dsimp [peelW001, bumpZeroR, pushW001, pushRun]
      cases T with
      | nil => rfl
      | cons f r =>
          rcases f with ⟨t, d'⟩
          cases t with
          | W001 => exact False.elim (hnw d' r rfl)
          | Z00 | W01 | D011 | D0011 | T0111 | T00111 => rfl
  | succ k => rfl

private theorem qd_succ_head_z00 (m d : ℕ) {T : List (TokR × ℕ)}
    (hmT : MergedRunFrames specR T) (haT : AnchoredFrames specR T)
    (hnw : ∀ d' r', T ≠ (.W001, d') :: r') :
    qd (m + 1) d T = (.Z00, 0) :: pushZerosR (3 * m + 2) ((.W01, 0) :: peelW001 d T) := by
  dsimp [qd]
  rw [show 3 * (m + 1) + 1 = (3 * m + 2) + 2 by omega]
  exact pushZerosR_two_add (3 * m + 2)
    (mergedRunFrames_cons_fixed rfl (mrgR_peelW001_of_not_w001 d hmT hnw))
    (ancR_nz (by decide) 0 (ancR_peelW001_of_anc d haT))
    (fun hc => nomatch hc)

private theorem all2R_qd_eq :
    ∀ (m d : ℕ) {T : List (TokR × ℕ)},
      MergedRunFrames specR T → AnchoredFrames specR T →
      (∀ d' r', T ≠ (.W001, d') :: r') →
      all2R (qd m d T) = all2R T
  | 0, d, T, _, _, hnw => by rw [qd_zero d hnw]; rfl
  | 1, d, T, _, _, _ => by
      have h1 : qd 1 d T = (.Z00, 0) :: (.Z00, 0) :: (.W01, 0) :: peelW001 d T := rfl
      rw [h1]; cases d <;> rfl
  | 2, d, T, hmT, haT, hnw => by
      have h2 : qd 2 d T = (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: qd 0 d T := by
        dsimp [qd]
        have hm0 : MergedRunFrames specR ((.W01, 0) :: peelW001 d T) :=
          mergedRunFrames_cons_fixed rfl (mrgR_peelW001_of_not_w001 d hmT hnw)
        have ha0 : AnchoredFrames specR ((.W01, 0) :: peelW001 d T) :=
          ancR_nz (t := .W01) (by decide) 0 (ancR_peelW001_of_anc d haT)
        have hne0 : ((.W01, 0) :: peelW001 d T) ≠ [] := fun hc => nomatch hc
        rw [show (7 : ℕ) = ((1 + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      rw [h2, qd_zero d hnw]; rfl
  | m + 3, d, T, hmT, haT, hnw => by
      have hm0 : MergedRunFrames specR ((.W01, 0) :: peelW001 d T) :=
        mergedRunFrames_cons_fixed rfl (mrgR_peelW001_of_not_w001 d hmT hnw)
      have ha0 : AnchoredFrames specR ((.W01, 0) :: peelW001 d T) :=
        ancR_nz (t := .W01) (by decide) 0 (ancR_peelW001_of_anc d haT)
      have hne0 : ((.W01, 0) :: peelW001 d T) ≠ [] := fun hc => nomatch hc
      have h3 : qd (m + 3) d T = (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: qd (m + 1) d T := by
        dsimp [qd]
        rw [show 3 * (m + 3) + 1 = (((3 * (m + 1) + 1) + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      rw [h3, qd_succ_head_z00 m d hmT haT hnw]
      dsimp [all2R]
      rw [← qd_succ_head_z00 m d hmT haT hnw]
      exact all2R_qd_eq (m + 1) d hmT haT hnw

private theorem lex2_2 {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ < b₂) :
    Prod.Lex (· < ·) (· < ·) (a₁, b₁) (a₂, b₂) :=
  ha ▸ Prod.Lex.right _ hb

private theorem okEr_drain_qd (k0 m d c b : ℕ) (T : List (TokR × ℕ)) (ar : ℕ)
    (hmT : MergedRunFrames specR T)
    (haT : AnchoredFrames specR T)
    (hallF : all2R T = false)
    (hnw : ∀ d' r', T ≠ (.W001, d') :: r')
    (hc_ge : 4 * (2 ^ k0) * (2 ^ m - 1) + 1 ≤ c)
    (hc_odd : c % 2 = 1)
    (hb_ge : 2 * (k0 + m) + 3 ≤ b) :
    okEr k0 c b (qd m d T) ar =
      okEr (k0 + m + d + 1) (c - 4 * (2 ^ k0) * (2 ^ m - 1)) b T ar := by
  cases m with
  | zero =>
      rw [qd_zero d hnw]
      simp [okEr]
  | succ m0 =>
      have hm0_base : MergedRunFrames specR ((.W01, 0) :: peelW001 d T) :=
        mergedRunFrames_cons_fixed rfl (mrgR_peelW001_of_not_w001 d hmT hnw)
      have ha0_base : AnchoredFrames specR ((.W01, 0) :: peelW001 d T) :=
        ancR_nz (t := .W01) (by decide) 0 (ancR_peelW001_of_anc d haT)
      have hne0_base : ((.W01, 0) :: peelW001 d T) ≠ [] := fun hc => nomatch hc
      have hhead := qd_succ_head_z00 m0 d hmT haT hnw
      have hall_qd : all2R (qd (m0 + 1) d T) = false := by
        rw [all2R_qd_eq (m0 + 1) d hmT haT hnw, hallF]
      have hp_rest : peelZeroR (pushZerosR (3 * m0 + 2) ((.W01, 0) :: peelW001 d T)) =
          (0, qd m0 d T) := by
        rw [show 3 * m0 + 2 = (3 * m0 + 1) + 1 by omega]
        exact peelZeroR_pushZerosR_succ (3 * m0 + 1) hm0_base ha0_base hne0_base
      have hp_k0 : 1 ≤ 2 ^ k0 := Nat.one_le_pow _ 2 (by omega)
      have hp_m0 : 2 ≤ 2 ^ (m0 + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (m0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hc5 : 5 ≤ c := by
        have h1 : 4 ≤ 4 * (2 ^ k0) * (2 ^ (m0 + 1) - 1) := by
          calc 4 = 4 * 1 * 1 := rfl
            _ ≤ 4 * (2 ^ k0) * (2 ^ (m0 + 1) - 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 hp_k0) (by omega)
        omega
      have hc_not13 : (c = 1 || c = 3) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hcond5 : (decide (5 ≤ c) && decide (2 * k0 + 3 ≤ b)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc5, by omega⟩
      cases hrest_cons : pushZerosR (3 * m0 + 2) ((.W01, 0) :: peelW001 d T) with
      | nil =>
          exact False.elim (pushZerosR_ne_nil (3 * m0 + 2) hne0_base hrest_cons)
      | cons g gs =>
          have hstep1 : okEr k0 c b (qd (m0 + 1) d T) ar =
              okEr 0 (c - 4) b (pushZerosR (3 * k0 + 1) ((.W01, 0) :: qd m0 d T)) ar := by
            have hall_cons : all2R ((.Z00, 0) :: g :: gs) = false := by
              rw [← hrest_cons, ← hhead]; exact hall_qd
            conv_lhs =>
              rw [hhead, hrest_cons]
              unfold okEr
              dsimp only
              simp only [hall_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc_not13,
                hcond5]
              rw [← hrest_cons, hp_rest]
              dsimp
              simp only [↓reduceIte]
          rw [hstep1]
          cases m0 with
          | zero =>
              have hqd0 : pushZerosR (3 * k0 + 1) ((.W01, 0) :: qd 0 d T) = qd k0 (d + 1) T := by
                rw [qd_zero d hnw]; rfl
              rw [hqd0]
              have ih := okEr_drain_qd 0 k0 (d + 1) (c - 4) b T ar hmT haT hallF hnw
                (by simp at hc_ge ⊢; omega) (by omega) (by omega)
              rw [ih]
              congr 1 <;> simp <;> omega
          | succ m1 =>
              have hm_qdm : MergedRunFrames specR (qd (m1 + 1) d T) :=
                mrgR_pushZerosR (3 * (m1 + 1) + 1) hm0_base
              have ha_qdm : AnchoredFrames specR (qd (m1 + 1) d T) :=
                ancR_pushZerosR (3 * (m1 + 1) + 1) hne0_base ha0_base
              have hall_qdm : all2R (qd (m1 + 1) d T) = false := by
                rw [all2R_qd_eq (m1 + 1) d hmT haT hnw, hallF]
              have hnw_qdm : ∀ d' r', qd (m1 + 1) d T ≠ (.W001, d') :: r' := by
                intro d' r' hc
                rw [qd_succ_head_z00 m1 d hmT haT hnw] at hc
                nomatch hc
              have hqd_wrap : pushZerosR (3 * k0 + 1) ((.W01, 0) :: qd (m1 + 1) d T) =
                  qd k0 0 (qd (m1 + 1) d T) := rfl
              rw [hqd_wrap]
              have hc_k0 : 4 * (2 ^ 0) * (2 ^ k0 - 1) + 1 ≤ c - 4 := by
                have hp4 : 4 ≤ 2 ^ (m1 + 1 + 1) := by
                  calc 4 = 2 ^ 2 := rfl
                    _ ≤ 2 ^ (m1 + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                have h2 : 4 * (2 ^ k0) * 2 ≤ 4 * (2 ^ k0) * (2 ^ (m1 + 1 + 1) - 1) :=
                  Nat.mul_le_mul_left (4 * (2 ^ k0)) (by omega)
                simp only [Nat.pow_zero]; omega
              have ih1 := okEr_drain_qd 0 k0 0 (c - 4) b (qd (m1 + 1) d T) ar
                hm_qdm ha_qdm hall_qdm hnw_qdm hc_k0 (by omega) (by omega)
              rw [ih1]
              have hc_rem : c - 4 - 4 * (2 ^ 0) * (2 ^ k0 - 1) = c - 4 * (2 ^ k0) := by
                simp only [Nat.pow_zero]; omega
              have hk_rem : 0 + k0 + 0 + 1 = k0 + 1 := by omega
              rw [hk_rem, hc_rem]
              have hident : 4 * (2 ^ k0) + 4 * (2 ^ (k0 + 1)) * (2 ^ (m1 + 1) - 1) =
                  4 * (2 ^ k0) * (2 ^ (m1 + 1 + 1) - 1) := by
                rw [Nat.pow_succ 2 k0, Nat.pow_succ 2 (m1 + 1)]
                have hp_m1 : 1 ≤ 2 ^ (m1 + 1) := Nat.one_le_pow _ 2 (by omega)
                zify [hp_m1, show 1 ≤ 2 ^ (m1 + 1) * 2 by omega]
                ring
              have hc_next : 4 * (2 ^ (k0 + 1)) * (2 ^ (m1 + 1) - 1) + 1 ≤ c - 4 * (2 ^ k0) := by
                rw [← hident] at hc_ge; omega
              have ih2 := okEr_drain_qd (k0 + 1) (m1 + 1) d (c - 4 * (2 ^ k0)) b T ar
                hmT haT hallF hnw hc_next (by omega) (by omega)
              rw [ih2]
              have hc_sub_eq : c - 4 * (2 ^ k0) - 4 * (2 ^ (k0 + 1)) * (2 ^ (m1 + 1) - 1) =
                  c - 4 * (2 ^ k0) * (2 ^ (m1 + 1 + 1) - 1) := by
                rw [← hident]; omega
              have hk_add_eq : k0 + 1 + (m1 + 1) + d + 1 = k0 + (m1 + 1 + 1) + d + 1 := by omega
              rw [hk_add_eq, hc_sub_eq]
termination_by (k0 + m, m)
decreasing_by
  · simp_wf; exact Prod.Lex.left _ _ (by omega)
  · simp_wf; exact Prod.Lex.left _ _ (by omega)
  · exact lex2_2 (by omega) (by omega)

private theorem okEr_drain_3k :
    ∀ (k m c b : ℕ) (X : List (TokR × ℕ)) (ar : ℕ),
      MergedRunFrames specR X →
      AnchoredFrames specR X →
      X ≠ [] →
      (∀ n, all2R (pushZerosR (3 * n) X) = false) →
      (∀ d' r', X ≠ (.W001, d') :: r') →
      4 * (2 ^ m) * (2 ^ k - 1) + 1 ≤ c →
      c % 2 = 1 →
      2 * (m + k) + 3 ≤ b →
      okEr m c b (pushZerosR (3 * k) X) ar =
        okEr (m + k) (c - 4 * (2 ^ m) * (2 ^ k - 1)) b X ar
  | 0, m, c, b, X, ar, _, _, _, _, _, _, _, _ => by
      simp [pushZerosR, prependZ00]
  | k + 1, m, c, b, X, ar, hmX, haX, hneX, hallX, hnwX, hc_ge, hc_odd, hb_ge => by
      have hhead : pushZerosR (3 * (k + 1)) X = (.Z00, 0) :: pushZerosR (3 * k + 1) X := by
        rw [show 3 * (k + 1) = (3 * k + 1) + 2 by omega]
        exact pushZerosR_two_add (3 * k + 1) hmX haX hneX
      have hp_rest : peelZeroR (pushZerosR (3 * k + 1) X) = (0, pushZerosR (3 * k) X) := by
        rw [show 3 * k + 1 = (3 * k) + 1 by omega]
        exact peelZeroR_pushZerosR_succ (3 * k) hmX haX hneX
      have hp_m : 1 ≤ 2 ^ m := Nat.one_le_pow _ 2 (by omega)
      have hp_k : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hc5 : 5 ≤ c := by
        have h1 : 4 ≤ 4 * (2 ^ m) * (2 ^ (k + 1) - 1) := by
          calc 4 = 4 * 1 * 1 := rfl
            _ ≤ 4 * (2 ^ m) * (2 ^ (k + 1) - 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 hp_m) (by omega)
        omega
      have hc_not13 : (c = 1 || c = 3) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hcond5 : (decide (5 ≤ c) && decide (2 * m + 3 ≤ b)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc5, by omega⟩
      cases hrest : pushZerosR (3 * k + 1) X with
      | nil => exact False.elim (pushZerosR_ne_nil (3 * k + 1) hneX hrest)
      | cons g gs =>
          have hstep1 : okEr m c b (pushZerosR (3 * (k + 1)) X) ar =
              okEr 0 (c - 4) b (qd m 0 (pushZerosR (3 * k) X)) ar := by
            have hall_cons : all2R ((.Z00, 0) :: g :: gs) = false := by
              rw [← hrest, ← hhead]; exact hallX (k + 1)
            conv_lhs =>
              rw [hhead, hrest]
              unfold okEr
              dsimp only
              simp only [hall_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc_not13,
                hcond5]
              rw [← hrest, hp_rest]
              dsimp
              simp only [↓reduceIte]
            rfl
          rw [hstep1]
          have hnw_3k : ∀ d' r', pushZerosR (3 * k) X ≠ (.W001, d') :: r' := by
            cases k with
            | zero => simpa [pushZerosR, prependZ00] using hnwX
            | succ k' =>
                intro d' r' hc
                rw [show 3 * (k' + 1) = (3 * k' + 1) + 2 by omega,
                  pushZerosR_two_add (3 * k' + 1) hmX haX hneX] at hc
                nomatch hc
          have hc_m : 4 * (2 ^ 0) * (2 ^ m - 1) + 1 ≤ c - 4 := by
            have h2 : 4 * (2 ^ m) ≤ 4 * (2 ^ m) * (2 ^ (k + 1) - 1) :=
              Nat.le_mul_of_pos_right (4 * (2 ^ m)) (by omega)
            simp only [Nat.pow_zero]; omega
          have hqd_step := okEr_drain_qd 0 m 0 (c - 4) b (pushZerosR (3 * k) X) ar
            (mrgR_pushZerosR (3 * k) hmX) (ancR_pushZerosR (3 * k) hneX haX)
            (hallX k) hnw_3k hc_m (by omega) (by omega)
          rw [hqd_step]
          have hc_rem : c - 4 - 4 * (2 ^ 0) * (2 ^ m - 1) = c - 4 * (2 ^ m) := by
            simp only [Nat.pow_zero]; omega
          have hm_rem : 0 + m + 0 + 1 = m + 1 := by omega
          rw [hm_rem, hc_rem]
          have hident : 4 * (2 ^ m) + 4 * (2 ^ (m + 1)) * (2 ^ k - 1) =
              4 * (2 ^ m) * (2 ^ (k + 1) - 1) := by
            rw [Nat.pow_succ 2 m, Nat.pow_succ 2 k]
            have hp_k0 : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
            zify [hp_k0, show 1 ≤ 2 ^ k * 2 by omega]
            ring
          have ih := okEr_drain_3k k (m + 1) (c - 4 * (2 ^ m)) b X ar
            hmX haX hneX hallX hnwX (by omega) (by omega) (by omega)
          rw [ih]
          congr 1 <;> omega

private theorem all2R_3k_w01 (Rs : List (TokR × ℕ)) (hmRs : MergedRunFrames specR Rs)
    (haRs : AnchoredFrames specR Rs) :
    ∀ n, all2R (pushZerosR (3 * n) ((.W01, 0) :: Rs)) = false
  | 0 => rfl
  | 1 => by
      dsimp [pushZerosR, prependZ00, bumpZeroR, pushW001, pushRun]
      cases Rs with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
  | 2 => rfl
  | n + 3 => by
      have hm0 : MergedRunFrames specR ((.W01, 0) :: Rs) := mergedRunFrames_cons_fixed rfl hmRs
      have ha0 : AnchoredFrames specR ((.W01, 0) :: Rs) := ancR_nz (by decide) 0 haRs
      have hne0 : ((.W01, 0) :: Rs) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosR (3 * (n + 3)) ((.W01, 0) :: Rs) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosR (3 * (n + 1)) ((.W01, 0) :: Rs) := by
        rw [show 3 * (n + 3) = (((3 * (n + 1)) + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      have hz : pushZerosR (3 * (n + 1)) ((.W01, 0) :: Rs) =
          (.Z00, 0) :: pushZerosR (3 * n + 1) ((.W01, 0) :: Rs) := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega]
        exact pushZerosR_two_add _ hm0 ha0 hne0
      rw [hstep, hz]; dsimp [all2R]; rw [← hz]
      exact all2R_3k_w01 Rs hmRs haRs (n + 1)

private theorem all2R_3k_d0011 (Rs : List (TokR × ℕ)) (hmRs : MergedRunFrames specR Rs)
    (haRs : AnchoredFrames specR Rs) :
    ∀ n, all2R (pushZerosR (3 * n) ((.D0011, 0) :: Rs)) = false
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
      have hm0 : MergedRunFrames specR ((.D0011, 0) :: Rs) := mergedRunFrames_cons_fixed rfl hmRs
      have ha0 : AnchoredFrames specR ((.D0011, 0) :: Rs) := ancR_nz (by decide) 0 haRs
      have hne0 : ((.D0011, 0) :: Rs) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosR (3 * (n + 3)) ((.D0011, 0) :: Rs) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosR (3 * (n + 1)) ((.D0011, 0) :: Rs) := by
        rw [show 3 * (n + 3) = (((3 * (n + 1)) + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      have hz : pushZerosR (3 * (n + 1)) ((.D0011, 0) :: Rs) =
          (.Z00, 0) :: pushZerosR (3 * n + 1) ((.D0011, 0) :: Rs) := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega]
        exact pushZerosR_two_add _ hm0 ha0 hne0
      rw [hstep, hz]; dsimp [all2R]; rw [← hz]
      exact all2R_3k_d0011 Rs hmRs haRs (n + 1)

private theorem all2R_3k_t00111 (Rs : List (TokR × ℕ)) (hmRs : MergedRunFrames specR Rs)
    (haRs : AnchoredFrames specR Rs) :
    ∀ n, all2R (pushZerosR (3 * n) ((.T00111, 0) :: Rs)) = false
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
      have hm0 : MergedRunFrames specR ((.T00111, 0) :: Rs) := mergedRunFrames_cons_fixed rfl hmRs
      have ha0 : AnchoredFrames specR ((.T00111, 0) :: Rs) := ancR_nz (by decide) 0 haRs
      have hne0 : ((.T00111, 0) :: Rs) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosR (3 * (n + 3)) ((.T00111, 0) :: Rs) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosR (3 * (n + 1)) ((.T00111, 0) :: Rs) := by
        rw [show 3 * (n + 3) = (((3 * (n + 1)) + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      have hz : pushZerosR (3 * (n + 1)) ((.T00111, 0) :: Rs) =
          (.Z00, 0) :: pushZerosR (3 * n + 1) ((.T00111, 0) :: Rs) := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega]
        exact pushZerosR_two_add _ hm0 ha0 hne0
      rw [hstep, hz]; dsimp [all2R]; rw [← hz]
      exact all2R_3k_t00111 Rs hmRs haRs (n + 1)

private theorem all2R_3k_z00_w01 (Rs : List (TokR × ℕ)) (hmRs : MergedRunFrames specR Rs)
    (haRs : AnchoredFrames specR Rs) :
    ∀ n, all2R (pushZerosR (3 * n) ((.Z00, 0) :: (.W01, 0) :: Rs)) = false
  | 0 => rfl
  | 1 => by
      dsimp [pushZerosR, prependZ00, bumpZeroR, pushW001, pushRun]
      cases Rs with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
  | n + 2 => by
      have hm0 : MergedRunFrames specR ((.Z00, 0) :: (.W01, 0) :: Rs) :=
        mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl hmRs)
      have ha0 : AnchoredFrames specR ((.Z00, 0) :: (.W01, 0) :: Rs) :=
        anchoredFrames_cons_of_ne_nil (TokR.Z00, 0) (fun hc => by cases hc)
          (ancR_nz (t := .W01) (by decide) 0 haRs)
      have hne0 : ((.Z00, 0) :: (.W01, 0) :: Rs) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosR (3 * (n + 2)) ((.Z00, 0) :: (.W01, 0) :: Rs) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosR (3 * n)
            ((.Z00, 0) :: (.W01, 0) :: Rs) := by
        rw [show 3 * (n + 2) = (((3 * n) + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      have hz : ∃ d4 r4, pushZerosR (3 * n) ((.Z00, 0) :: (.W01, 0) :: Rs) = (.Z00, d4) :: r4 := by
        cases n with
        | zero => exact ⟨0, (.W01, 0) :: Rs, rfl⟩
        | succ n' =>
            refine ⟨0, pushZerosR (3 * n' + 1) ((.Z00, 0) :: (.W01, 0) :: Rs), ?_⟩
            rw [show 3 * (n' + 1) = (3 * n' + 1) + 2 by omega]
            exact pushZerosR_two_add _ hm0 ha0 hne0
      rcases hz with ⟨d4, r4, heqz⟩
      rw [hstep, heqz]; dsimp [all2R]; rw [← heqz]
      exact all2R_3k_z00_w01 Rs hmRs haRs n

private theorem all2R_3k_z00_d011 (Rs : List (TokR × ℕ)) (hmRs : MergedRunFrames specR Rs)
    (haRs : AnchoredFrames specR Rs) :
    ∀ n, all2R (pushZerosR (3 * n) ((.Z00, 0) :: (.D011, 0) :: Rs)) = false
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have hm0 : MergedRunFrames specR ((.Z00, 0) :: (.D011, 0) :: Rs) :=
        mergedRunFrames_cons_fixed rfl (mergedRunFrames_cons_fixed rfl hmRs)
      have ha0 : AnchoredFrames specR ((.Z00, 0) :: (.D011, 0) :: Rs) :=
        anchoredFrames_cons_of_ne_nil (TokR.Z00, 0) (fun hc => by cases hc)
          (ancR_nz (t := .D011) (by decide) 0 haRs)
      have hne0 : ((.Z00, 0) :: (.D011, 0) :: Rs) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosR (3 * (n + 2)) ((.Z00, 0) :: (.D011, 0) :: Rs) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosR (3 * n)
            ((.Z00, 0) :: (.D011, 0) :: Rs) := by
        rw [show 3 * (n + 2) = (((3 * n) + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      have hz : ∃ d4 r4, pushZerosR (3 * n) ((.Z00, 0) :: (.D011, 0) :: Rs) = (.Z00, d4) :: r4 := by
        cases n with
        | zero => exact ⟨0, (.D011, 0) :: Rs, rfl⟩
        | succ n' =>
            refine ⟨0, pushZerosR (3 * n' + 1) ((.Z00, 0) :: (.D011, 0) :: Rs), ?_⟩
            rw [show 3 * (n' + 1) = (3 * n' + 1) + 2 by omega]
            exact pushZerosR_two_add _ hm0 ha0 hne0
      rcases hz with ⟨d4, r4, heqz⟩
      rw [hstep, heqz]; dsimp [all2R]; rw [← heqz]
      exact all2R_3k_z00_d011 Rs hmRs haRs n

private theorem kAfterAll2_shift :
    ∀ (R : List (TokR × ℕ)), all2R R = true → ∀ a b : ℕ,
      kAfterAll2 (a + b) R = a + kAfterAll2 b R
  | [], _, a, b => by simp [kAfterAll2]
  | (.W001, d) :: r1, h, a, b => by
      dsimp [all2R] at h; dsimp [kAfterAll2]
      rw [show a + b + d + 1 = a + (b + d + 1) by omega, kAfterAll2_shift r1 h a (b + d + 1)]
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3, h, a, b => by
      dsimp [all2R] at h; dsimp [kAfterAll2]
      rw [show a + b + 2 = a + (b + 2) by omega, kAfterAll2_shift r3 h a (b + 2)]
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4, h, a, b => by
      dsimp [all2R] at h; dsimp [kAfterAll2]
      rw [show a + b + d3 + 3 = a + (b + d3 + 3) by omega, kAfterAll2_shift r4 h a (b + d3 + 3)]
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4, h, a, b => by
      dsimp [all2R] at h; dsimp [kAfterAll2]
      rw [show a + b + 2 = a + (b + 2) by omega, kAfterAll2_shift ((.Z00, d4) :: r4) h a (b + 2)]
  | [(.Z00, _)], h, _, _ => nomatch h
  | [(.Z00, _), (.Z00, _)], h, _, _ => nomatch h
  | (.Z00, _) :: (.W01, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.W001, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.T0111, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.T00111, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.T0111, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.T00111, _) :: _, h, _, _ => nomatch h
  | [(.Z00, _), (.Z00, _), (.Z00, _)], h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.T0111, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.T00111, _) :: _, h, _, _ => nomatch h
  | (.W01, _) :: _, h, _, _ => nomatch h
  | (.D011, _) :: _, h, _, _ => nomatch h
  | (.D0011, _) :: _, h, _, _ => nomatch h
  | (.T0111, _) :: _, h, _, _ => nomatch h
  | (.T00111, _) :: _, h, _, _ => nomatch h

private theorem kAfterAll2_zero_shift {R : List (TokR × ℕ)} (h : all2R R = true) (a : ℕ) :
    kAfterAll2 a R = a + kAfterAll2 0 R := by
  have heq := kAfterAll2_shift R h a 0
  rwa [Nat.add_zero] at heq

private theorem dropAll2_shift :
    ∀ (R : List (TokR × ℕ)), all2R R = true → ∀ a b : ℕ,
      dropAll2 (a + b) R = (2 ^ a) * dropAll2 b R
  | [], _, a, b => by simp [dropAll2]
  | (.W001, d) :: r1, h, a, b => by
      dsimp [all2R] at h; dsimp [dropAll2]
      rw [show a + b + d + 1 = a + (b + d + 1) by omega, dropAll2_shift r1 h a (b + d + 1)]
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3, h, a, b => by
      dsimp [all2R] at h; dsimp [dropAll2]
      rw [show a + b + 2 = a + (b + 2) by omega, dropAll2_shift r3 h a (b + 2), Nat.pow_add 2 a b]
      ring
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4, h, a, b => by
      dsimp [all2R] at h; dsimp [dropAll2]
      rw [show a + b + d3 + 3 = a + (b + d3 + 3) by omega, dropAll2_shift r4 h a (b + d3 + 3),
        Nat.pow_add 2 a b]
      ring
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4, h, a, b => by
      dsimp [all2R] at h; dsimp [dropAll2]
      rw [show a + b + 2 = a + (b + 2) by omega, dropAll2_shift ((.Z00, d4) :: r4) h a (b + 2),
        Nat.pow_add 2 a b]
      ring
  | [(.Z00, _)], h, _, _ => nomatch h
  | [(.Z00, _), (.Z00, _)], h, _, _ => nomatch h
  | (.Z00, _) :: (.W01, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.W001, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.T0111, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.T00111, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.T0111, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.T00111, _) :: _, h, _, _ => nomatch h
  | [(.Z00, _), (.Z00, _), (.Z00, _)], h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.T0111, _) :: _, h, _, _ => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.T00111, _) :: _, h, _, _ => nomatch h
  | (.W01, _) :: _, h, _, _ => nomatch h
  | (.D011, _) :: _, h, _, _ => nomatch h
  | (.D0011, _) :: _, h, _, _ => nomatch h
  | (.T0111, _) :: _, h, _, _ => nomatch h
  | (.T00111, _) :: _, h, _, _ => nomatch h

private theorem dropAll2_zero_shift {R : List (TokR × ℕ)} (h : all2R R = true) (a : ℕ) :
    dropAll2 a R = (2 ^ a) * dropAll2 0 R := by
  have heq := dropAll2_shift R h a 0
  rwa [Nat.add_zero] at heq

private theorem dropAll2_lt_bound :
    ∀ (R : List (TokR × ℕ)), all2R R = true →
      dropAll2 0 R + (if R = [] then 2 else 4) ≤ 2 * (2 ^ kAfterAll2 0 R)
  | [], _ => by simp [dropAll2, kAfterAll2]
  | (.W001, d) :: r1, h => by
      dsimp [all2R] at h
      have ih := dropAll2_lt_bound r1 h
      have ih2 : dropAll2 0 r1 + 2 ≤ 2 * (2 ^ kAfterAll2 0 r1) := by split_ifs at ih <;> omega
      dsimp [dropAll2, kAfterAll2]
      rw [dropAll2_zero_shift h (0 + d + 1), kAfterAll2_zero_shift h (0 + d + 1),
        Nat.pow_add 2 (0 + d + 1) (kAfterAll2 0 r1)]
      have hp : 2 ≤ 2 ^ (0 + d + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (0 + d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul := Nat.mul_le_mul_left (2 ^ (0 + d + 1)) ih2
      nlinarith
  | (.Z00, _) :: (.Z00, _) :: (.W01, _) :: r3, h => by
      dsimp [all2R] at h
      have ih := dropAll2_lt_bound r3 h
      have ih2 : dropAll2 0 r3 + 2 ≤ 2 * (2 ^ kAfterAll2 0 r3) := by split_ifs at ih <;> omega
      dsimp [dropAll2, kAfterAll2]
      rw [dropAll2_zero_shift h 2, kAfterAll2_zero_shift h 2, Nat.pow_add 2 2 (kAfterAll2 0 r3)]
      nlinarith
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W001, d3) :: r4, h => by
      dsimp [all2R] at h
      have ih := dropAll2_lt_bound r4 h
      have ih2 : dropAll2 0 r4 + 2 ≤ 2 * (2 ^ kAfterAll2 0 r4) := by split_ifs at ih <;> omega
      dsimp [dropAll2, kAfterAll2]
      rw [dropAll2_zero_shift h (0 + d3 + 3), kAfterAll2_zero_shift h (0 + d3 + 3),
        Nat.pow_add 2 (0 + d3 + 3) (kAfterAll2 0 r4)]
      have hp : 8 ≤ 2 ^ (0 + d3 + 3) := by
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ (0 + d3 + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul := Nat.mul_le_mul_left (2 ^ (0 + d3 + 3)) ih2
      nlinarith
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.Z00, d4) :: r4, h => by
      dsimp [all2R] at h
      have ih := dropAll2_lt_bound ((.Z00, d4) :: r4) h
      simp only [reduceCtorEq, ↓reduceIte] at ih
      dsimp [dropAll2, kAfterAll2]
      rw [dropAll2_zero_shift h 2, kAfterAll2_zero_shift h 2,
        Nat.pow_add 2 2 (kAfterAll2 0 ((.Z00, d4) :: r4))]
      nlinarith
  | [(.Z00, _)], h => nomatch h
  | [(.Z00, _), (.Z00, _)], h => nomatch h
  | (.Z00, _) :: (.W01, _) :: _, h => nomatch h
  | (.Z00, _) :: (.W001, _) :: _, h => nomatch h
  | (.Z00, _) :: (.D011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.D0011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.T0111, _) :: _, h => nomatch h
  | (.Z00, _) :: (.T00111, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.T0111, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.T00111, _) :: _, h => nomatch h
  | [(.Z00, _), (.Z00, _), (.Z00, _)], h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.T0111, _) :: _, h => nomatch h
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.T00111, _) :: _, h => nomatch h
  | (.W01, _) :: _, h => nomatch h
  | (.D011, _) :: _, h => nomatch h
  | (.D0011, _) :: _, h => nomatch h
  | (.T0111, _) :: _, h => nomatch h
  | (.T00111, _) :: _, h => nomatch h

private theorem all2R_push3m1 :
    ∀ (m : ℕ) {sub : List (TokR × ℕ)},
      MergedRunFrames specR sub → AnchoredFrames specR sub → all2R sub = true →
      let R := pushZerosR (3 * m + 1) ((.W01, 0) :: sub)
      all2R R = true ∧
      kAfterAll2 0 R = m + 1 + kAfterAll2 0 sub ∧
      dropAll2 0 R = 4 * (2 ^ m - 1) + (2 ^ (m + 1)) * dropAll2 0 sub
  | 0, sub, _, _, hall => by
      dsimp [pushZerosR, prependZ00, bumpZeroR]
      cases sub with
      | nil => simp [pushW001, pushRun, all2R, kAfterAll2, dropAll2]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | W001 =>
              dsimp [all2R] at hall
              dsimp [pushW001, pushRun, all2R, kAfterAll2, dropAll2]
              refine ⟨hall, ?_, ?_⟩
              · rw [show 0 + (d + 1) + 1 = 1 + (0 + d + 1) by omega,
                  kAfterAll2_shift r hall 1 (0 + d + 1)]
              · rw [show 0 + (d + 1) + 1 = 1 + (0 + d + 1) by omega,
                  dropAll2_shift r hall 1 (0 + d + 1)]; simp
          | Z00 =>
              dsimp [pushW001, pushRun, all2R, kAfterAll2, dropAll2]
              refine ⟨hall, ?_, ?_⟩
              · rw [kAfterAll2_zero_shift hall 1]
              · rw [dropAll2_zero_shift hall 1]; simp
          | W01 | D011 | D0011 | T0111 | T00111 => nomatch hall
  | 1, sub, _, _, hall => by
      have hR : pushZerosR 4 ((.W01, 0) :: sub) = (.Z00, 0) :: (.Z00, 0) :: (.W01, 0) :: sub := rfl
      dsimp; rw [hR]
      dsimp [all2R, kAfterAll2, dropAll2]
      refine ⟨hall, ?_, ?_⟩
      · rw [kAfterAll2_zero_shift hall 2]
      · rw [dropAll2_zero_shift hall 2]; simp
  | 2, sub, hm, ha, hall => by
      have hm0 : MergedRunFrames specR ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
      have ha0 : AnchoredFrames specR ((.W01, 0) :: sub) := ancR_nz (t := .W01) (by decide) 0 ha
      have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
      have hR : pushZerosR 7 ((.W01, 0) :: sub) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushW001 0 sub := by
        rw [show (7 : ℕ) = ((1 + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
        rfl
      dsimp; rw [hR]
      cases sub with
      | nil => simp [pushW001, pushRun, all2R, kAfterAll2, dropAll2]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | W001 =>
              dsimp [all2R] at hall
              dsimp [pushW001, pushRun, all2R, kAfterAll2, dropAll2]
              refine ⟨hall, ?_, ?_⟩
              · rw [show 0 + (d + 1) + 3 = 3 + (0 + d + 1) by omega,
                  kAfterAll2_shift r hall 3 (0 + d + 1)]
              · rw [show 0 + (d + 1) + 3 = 3 + (0 + d + 1) by omega,
                  dropAll2_shift r hall 3 (0 + d + 1)]; simp
          | Z00 =>
              dsimp [pushW001, pushRun, all2R, kAfterAll2, dropAll2]
              refine ⟨hall, ?_, ?_⟩
              · rw [kAfterAll2_zero_shift hall 3]
              · rw [dropAll2_zero_shift hall 3]; simp
          | W01 | D011 | D0011 | T0111 | T00111 => nomatch hall
  | m + 3, sub, hm, ha, hall => by
      have hm0 : MergedRunFrames specR ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
      have ha0 : AnchoredFrames specR ((.W01, 0) :: sub) := ancR_nz (t := .W01) (by decide) 0 ha
      have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
      have ih := all2R_push3m1 (m + 1) hm ha hall
      dsimp at ih ⊢
      have hstep : pushZerosR (3 * (m + 3) + 1) ((.W01, 0) :: sub) =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosR (3 * (m + 1) + 1)
            ((.W01, 0) :: sub) := by
        rw [show 3 * (m + 3) + 1 = (((3 * (m + 1) + 1) + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      have hz : pushZerosR (3 * (m + 1) + 1) ((.W01, 0) :: sub) =
          (.Z00, 0) :: pushZerosR (3 * m + 2) ((.W01, 0) :: sub) := by
        rw [show 3 * (m + 1) + 1 = (3 * m + 2) + 2 by omega]
        exact pushZerosR_two_add _ hm0 ha0 hne0
      rw [hstep, hz]
      dsimp [all2R, kAfterAll2, dropAll2]
      rw [← hz]
      refine ⟨ih.1, ?_, ?_⟩
      · rw [kAfterAll2_zero_shift ih.1 2, ih.2.1]; omega
      · rw [dropAll2_zero_shift ih.1 2, ih.2.2]
        have hp1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by omega)
        have hp3 : 1 ≤ 2 ^ (m + 3) := Nat.one_le_pow _ 2 (by omega)
        rw [show m + 3 + 1 = 2 + (m + 1 + 1) by omega, show m + 3 = 2 + (m + 1) by omega,
          Nat.pow_add 2 2 (m + 1), Nat.pow_add 2 2 (m + 1 + 1)]
        change 12 * 1 + 4 * (4 * (2 ^ (m + 1) - 1) + 2 ^ (m + 1 + 1) * dropAll2 0 sub) =
          4 * (4 * 2 ^ (m + 1) - 1) + (4 * 2 ^ (m + 1 + 1)) * dropAll2 0 sub
        rw [Nat.mul_assoc 4 (2 ^ (m + 1 + 1)) (dropAll2 0 sub)]
        omega

private theorem all2R_peelW001 (d : ℕ) (r : List (TokR × ℕ)) :
    all2R (peelW001 d r) = all2R r := by
  cases d <;> rfl

private theorem all2R_decomp :
    ∀ {R : List (TokR × ℕ)},
      MergedRunFrames specR R → AnchoredFrames specR R → all2R R = true → R ≠ [] →
      ∃ m sub,
        MergedRunFrames specR sub ∧
        AnchoredFrames specR sub ∧
        all2R sub = true ∧
        rMeasure sub + 3 ≤ rMeasure R ∧
        R = pushZerosR (3 * m + 1) ((.W01, 0) :: sub)
  | [], _, _, _, hne => absurd rfl hne
  | (.W001, d) :: r1, hm, ha, hall, _ => by
      dsimp [all2R] at hall
      refine ⟨0, peelW001 d r1, mrgR_peelW001 d hm, ancR_peelW001 d ha,
        (all2R_peelW001 d r1).symm ▸ hall, ?_, ?_⟩
      · simp [rMeasure, rMeasure_peelW001]; omega
      · dsimp [pushZerosR, prependZ00, bumpZeroR]
        exact (pushW001_zero_peelW001 d hm).symm
  | (.Z00, d0) :: (.Z00, d1) :: (.W01, d2) :: r3, hm, ha, hall, _ => by
      dsimp [all2R] at hall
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
        hall, by simp [rMeasure]; omega, rfl⟩
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.W001, d3) :: r4, hm, ha, hall, _ => by
      dsimp [all2R] at hall
      have hd0 : d0 = 0 := hm.1 rfl
      have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
      have hd2 : d2 = 0 := (mergedRunFrames_tail (mergedRunFrames_tail hm)).1 rfl
      have hm3 := mergedRunFrames_tail (mergedRunFrames_tail (mergedRunFrames_tail hm))
      have ha3 := anchoredFrames_tail (anchoredFrames_tail (anchoredFrames_tail ha))
      subst hd0 hd1 hd2
      have hm_sub := mrgR_peelW001 d3 hm3
      have ha_sub := ancR_peelW001 d3 ha3
      refine ⟨2, peelW001 d3 r4, hm_sub, ha_sub, (all2R_peelW001 d3 r4).symm ▸ hall,
        by simp [rMeasure, rMeasure_peelW001]; omega, ?_⟩
      have hm0 : MergedRunFrames specR ((.W01, 0) :: peelW001 d3 r4) :=
        mergedRunFrames_cons_fixed rfl hm_sub
      have ha0 : AnchoredFrames specR ((.W01, 0) :: peelW001 d3 r4) :=
        ancR_nz (t := .W01) (by decide) 0 ha_sub
      have hne0 : ((.W01, 0) :: peelW001 d3 r4) ≠ [] := fun hc => nomatch hc
      rw [show (3 * 2 + 1 : ℕ) = ((1 + 2) + 2) + 2 by omega,
        pushZerosR_two_add _ hm0 ha0 hne0,
        pushZerosR_two_add _ hm0 ha0 hne0,
        pushZerosR_two_add _ hm0 ha0 hne0]
      dsimp [pushZerosR, prependZ00, bumpZeroR]
      rw [pushW001_zero_peelW001 d3 hm3]
  | (.Z00, d0) :: (.Z00, d1) :: (.Z00, d2) :: (.Z00, d3) :: r4, hm, ha, hall, _ => by
      dsimp [all2R] at hall
      have hd0 : d0 = 0 := hm.1 rfl
      have hd1 : d1 = 0 := (mergedRunFrames_tail hm).1 rfl
      have hd2 : d2 = 0 := (mergedRunFrames_tail (mergedRunFrames_tail hm)).1 rfl
      have hm3 := mergedRunFrames_tail (mergedRunFrames_tail (mergedRunFrames_tail hm))
      have ha3 := anchoredFrames_tail (anchoredFrames_tail (anchoredFrames_tail ha))
      subst hd0 hd1 hd2
      rcases all2R_decomp hm3 ha3 hall (fun hc => nomatch hc) with
        ⟨m, sub, hm_sub, ha_sub, hall_sub, hlt_sub, heq_sub⟩
      have hm0 : MergedRunFrames specR ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_sub
      have ha0 : AnchoredFrames specR ((.W01, 0) :: sub) := ancR_nz (t := .W01) (by decide) 0 ha_sub
      have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
      refine ⟨m + 2, sub, hm_sub, ha_sub, hall_sub, by simp [rMeasure] at hlt_sub ⊢; omega, ?_⟩
      rw [show 3 * (m + 2) + 1 = (((3 * m + 1) + 2) + 2) + 2 by omega,
        pushZerosR_two_add _ hm0 ha0 hne0,
        pushZerosR_two_add _ hm0 ha0 hne0,
        pushZerosR_two_add _ hm0 ha0 hne0, ← heq_sub]
  | [(.Z00, _)], _, _, hall, _ => nomatch hall
  | [(.Z00, _), (.Z00, _)], _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.W01, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.W001, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.D011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.D0011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.T0111, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.T00111, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.W001, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.T0111, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.T00111, _) :: _, _, _, hall, _ => nomatch hall
  | [(.Z00, _), (.Z00, _), (.Z00, _)], _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.W01, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.D0011, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.T0111, _) :: _, _, _, hall, _ => nomatch hall
  | (.Z00, _) :: (.Z00, _) :: (.Z00, _) :: (.T00111, _) :: _, _, _, hall, _ => nomatch hall
  | (.W01, _) :: _, _, _, hall, _ => nomatch hall
  | (.D011, _) :: _, _, _, hall, _ => nomatch hall
  | (.D0011, _) :: _, _, _, hall, _ => nomatch hall
  | (.T0111, _) :: _, _, _, hall, _ => nomatch hall
  | (.T00111, _) :: _, _, _, hall, _ => nomatch hall

private theorem all2R_z00_peel_props {d0 : ℕ} {rest : List (TokR × ℕ)} (k : ℕ)
    (hm : MergedRunFrames specR ((.Z00, d0) :: rest))
    (ha : AnchoredFrames specR ((.Z00, d0) :: rest))
    (hall : all2R ((.Z00, d0) :: rest) = true) :
    let Rs1 := (peelZeroR rest).2
    let R_after := pushZerosR (3 * k + 1) ((.W01, 0) :: Rs1)
    rest ≠ [] ∧
    (peelZeroR rest).1 = 0 ∧
    MergedRunFrames specR Rs1 ∧
    AnchoredFrames specR Rs1 ∧
    all2R Rs1 = true ∧
    1 ≤ kAfterAll2 0 Rs1 ∧
    all2R R_after = true ∧
    kAfterAll2 0 R_after = kAfterAll2 k ((.Z00, d0) :: rest) ∧
    dropAll2 0 R_after + 4 = dropAll2 k ((.Z00, d0) :: rest) := by
  rcases all2R_decomp hm ha hall (fun hc => nomatch hc) with
    ⟨m, sub, hm_sub, ha_sub, hall_sub, _, heq⟩
  have hm_ge1 : 1 ≤ m := by
    cases m with
    | zero =>
        dsimp [pushZerosR, prependZ00, bumpZeroR, pushW001, pushRun] at heq
        cases sub with
        | nil => nomatch heq
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> nomatch heq
    | succ _ => omega
  rcases Nat.exists_eq_add_of_le hm_ge1 with ⟨m', rfl⟩
  rw [Nat.one_add] at heq
  have hm0 : MergedRunFrames specR ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm_sub
  have ha0 : AnchoredFrames specR ((.W01, 0) :: sub) := ancR_nz (t := .W01) (by decide) 0 ha_sub
  have hne0 : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
  have hhead : pushZerosR (3 * (m' + 1) + 1) ((.W01, 0) :: sub) =
      (.Z00, 0) :: pushZerosR (3 * m' + 2) ((.W01, 0) :: sub) := by
    rw [show 3 * (m' + 1) + 1 = (3 * m' + 2) + 2 by omega]
    exact pushZerosR_two_add _ hm0 ha0 hne0
  rw [hhead] at heq
  injection heq with hhead_eq hrest
  injection hhead_eq with _ hd0_z
  subst hd0_z hrest
  have hp : peelZeroR (pushZerosR (3 * m' + 2) ((.W01, 0) :: sub)) =
      (0, pushZerosR (3 * m' + 1) ((.W01, 0) :: sub)) := by
    rw [show 3 * m' + 2 = (3 * m' + 1) + 1 by omega]
    exact peelZeroR_pushZerosR_succ (3 * m' + 1) hm0 ha0 hne0
  dsimp only
  rw [hp]
  dsimp only
  set Rs1 := pushZerosR (3 * m' + 1) ((.W01, 0) :: sub)
  rcases all2R_push3m1 m' hm_sub ha_sub hall_sub with ⟨hall_Rs1, hke_Rs1, hdr_Rs1⟩
  have hm_Rs1 := mrgR_pushZerosR (3 * m' + 1) hm0
  have ha_Rs1 := ancR_pushZerosR (3 * m' + 1) hne0 ha0
  rcases all2R_push3m1 k hm_Rs1 ha_Rs1 hall_Rs1 with ⟨hall_af, hke_af, hdr_af⟩
  rcases all2R_push3m1 (m' + 1) hm_sub ha_sub hall_sub with ⟨hall_in, hke_in, hdr_in⟩
  refine ⟨pushZerosR_ne_nil (3 * m' + 2) hne0, rfl, hm_Rs1, ha_Rs1, hall_Rs1,
    by rw [hke_Rs1]; omega, hall_af, ?_, ?_⟩
  · dsimp only [Rs1]
    rw [← hhead, kAfterAll2_zero_shift hall_in k, hke_af, hke_Rs1, hke_in]; omega
  · dsimp only [Rs1]
    rw [← hhead, dropAll2_zero_shift hall_in k, hdr_af, hdr_Rs1, hdr_in]
    have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
    have hp_m' : 1 ≤ 2 ^ m' := Nat.one_le_pow _ 2 (by omega)
    rw [Nat.pow_succ 2 k, Nat.pow_succ 2 (m' + 1), Nat.pow_succ 2 m']
    zify [hp_k, hp_m', show 1 ≤ 2 ^ m' * 2 by omega]
    ring

private theorem okEr_all2R_shortcut :
    ∀ (k c b : ℕ) (R : List (TokR × ℕ)) (ar : ℕ),
      all2R R = true → okAll2Core k c b R = true → okEr k c b R ar = true
  | k, c, b, [], _, _, hcore => by unfold okEr; exact hcore
  | k, c, b, (.W001, d0) :: rest, ar, hall, hcore => by
      dsimp [all2R] at hall
      unfold okEr
      exact okEr_all2R_shortcut (k + d0 + 1) c b rest ar hall hcore
  | k, c, b, (.Z00, d0) :: rest, ar, hall, hcore => by
      cases rest with
      | nil => nomatch hall
      | cons g gs =>
          have hdr : decide (dropAll2 k ((.Z00, d0) :: g :: gs) < c) = true := by
            rw [okAll2Core_iff] at hcore
            exact decide_eq_true hcore.1.2
          unfold okEr; dsimp; rw [hall, hdr]; simp [hcore]
  | _, _, _, (.W01, _) :: _, _, hall, _ => nomatch hall
  | _, _, _, (.D011, _) :: _, _, hall, _ => nomatch hall
  | _, _, _, (.D0011, _) :: _, _, hall, _ => nomatch hall
  | _, _, _, (.T0111, _) :: _, _, hall, _ => nomatch hall
  | _, _, _, (.T00111, _) :: _, _, hall, _ => nomatch hall

private theorem pow2_succ_mul_even (n x : ℕ) : (2 ^ (n + 1) * x) % 2 = 0 := by
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 x, ← Nat.mul_assoc]; omega

private theorem pow2_succ_even (n : ℕ) : (2 ^ (n + 1)) % 2 = 0 := by
  have h := pow2_succ_mul_even n 1
  rwa [Nat.mul_one] at h

private theorem mul_le_two_mul {P c X B : ℕ} (h : c + X ≤ 2 * B) :
    P * c + X * P ≤ 2 * (P * B) := by
  calc P * c + X * P = P * (c + X) := by ring
    _ ≤ P * (2 * B) := Nat.mul_le_mul_left P h
    _ = 2 * (P * B) := by ring

private theorem mul_le_two_mul3 {P c X Y B : ℕ} (h : c + X + Y ≤ 2 * B) :
    P * c + P * X + Y * P ≤ 2 * (P * B) := by
  calc P * c + P * X + Y * P = P * (c + X + Y) := by ring
    _ ≤ P * (2 * B) := Nat.mul_le_mul_left P h
    _ = 2 * (P * B) := by ring

private theorem all2R_3k_d011 :
    ∀ n, all2R (pushZerosR (3 * n) [(.D011, 0)]) = false
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
      have hm0 : MergedRunFrames specR [(.D011, 0)] := fun _ => rfl
      have ha0 : AnchoredFrames specR [(.D011, 0)] := ancR_nz (t := .D011) (by decide) 0 trivial
      have hne0 : ([(.D011, 0)] : List (TokR × ℕ)) ≠ [] := fun hc => nomatch hc
      have hstep : pushZerosR (3 * (n + 3)) [(.D011, 0)] =
          (.Z00, 0) :: (.Z00, 0) :: (.Z00, 0) :: pushZerosR (3 * (n + 1)) [(.D011, 0)] := by
        rw [show 3 * (n + 3) = (((3 * (n + 1)) + 2) + 2) + 2 by omega,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0,
          pushZerosR_two_add _ hm0 ha0 hne0]
      have hz : pushZerosR (3 * (n + 1)) [(.D011, 0)] =
          (.Z00, 0) :: pushZerosR (3 * n + 1) [(.D011, 0)] := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega]
        exact pushZerosR_two_add _ hm0 ha0 hne0
      rw [hstep, hz]; dsimp [all2R]; rw [← hz]
      exact all2R_3k_d011 (n + 1)

private theorem okEr_3k2_w01_to_d0011 (k c_in M ar : ℕ) (sub : List (TokR × ℕ))
    (hm : MergedRunFrames specR sub)
    (ha : AnchoredFrames specR sub)
    (hkM : k + 1 ≤ M)
    (hc_odd : c_in % 2 = 1)
    (hc_lo : 8 * (2 ^ k) ≤ c_in + 3) :
    okEr 0 c_in (2 * M + 1) (pushZerosR (3 * k + 2) ((.W01, 0) :: sub)) ar =
      okD0011 k (c_in + 4 - 8 * (2 ^ k)) (2 * M + 1) sub ar := by
  have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
  have hm0_w : MergedRunFrames specR ((.W01, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
  have ha0_w : AnchoredFrames specR ((.W01, 0) :: sub) := ancR_nz (t := .W01) (by decide) 0 ha
  have hne0_w : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
  have hrew1 : pushZerosR (3 * k + 2) ((.W01, 0) :: sub) =
      pushZerosR (3 * k) ((.Z00, 0) :: (.W01, 0) :: sub) := by
    dsimp [pushZerosR]
    have hq : (3 * k + 2) / 2 = (3 * k) / 2 + 1 := by omega
    have hmod : (3 * k + 2) % 2 = (3 * k) % 2 := by omega
    rw [hq, hmod]
    by_cases hodd : (3 * k) % 2 = 1
    · rw [ite_eq_left hodd, ite_eq_left hodd]; dsimp [bumpZeroR]; rw [prependZ00_snoc]; rfl
    · rw [ite_eq_right hodd, ite_eq_right hodd]; rw [prependZ00_snoc]; rfl
  rw [hrew1]
  have hm_zw : MergedRunFrames specR ((.Z00, 0) :: (.W01, 0) :: sub) :=
    mergedRunFrames_cons_fixed rfl hm0_w
  have ha_zw : AnchoredFrames specR ((.Z00, 0) :: (.W01, 0) :: sub) :=
    anchoredFrames_cons_of_ne_nil (TokR.Z00, 0) hne0_w ha0_w
  have hdr1 := okEr_drain_3k k 0 c_in (2 * M + 1)
    ((.Z00, 0) :: (.W01, 0) :: sub) ar
    hm_zw ha_zw (fun hc => nomatch hc) (all2R_3k_z00_w01 sub hm ha)
    (fun _ _ hc => nomatch hc)
    (by simp only [Nat.pow_zero]; omega)
    hc_odd (by omega)
  rw [hdr1]
  have hc_mid : c_in - 4 * (2 ^ 0) * (2 ^ k - 1) = c_in + 4 - 4 * (2 ^ k) := by
    simp only [Nat.pow_zero]; omega
  rw [Nat.zero_add, hc_mid]
  have hmid5 : 5 ≤ c_in + 4 - 4 * (2 ^ k) := by omega
  have hstep_zw : okEr k (c_in + 4 - 4 * (2 ^ k)) (2 * M + 1)
      ((.Z00, 0) :: (.W01, 0) :: sub) ar =
      okEr 0 (c_in + 4 - 4 * (2 ^ k) - 4) (2 * M + 1)
        (pushZerosR (3 * k + 1) ((.D011, 0) :: sub)) ar := by
    have hc_not13 : (c_in + 4 - 4 * (2 ^ k) = 1 || c_in + 4 - 4 * (2 ^ k) = 3) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcond : (decide (5 ≤ c_in + 4 - 4 * (2 ^ k)) && decide (2 * k + 3 ≤ 2 * M + 1))
      = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hmid5, by omega⟩
    conv_lhs =>
      unfold okEr; dsimp only
      simp only [all2R, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc_not13, hcond]
      dsimp [peelZeroR]
      simp only [↓reduceIte, one_ne_zero]
  rw [hstep_zw]
  have hrew2 : pushZerosR (3 * k + 1) ((.D011, 0) :: sub) =
      pushZerosR (3 * k) ((.D0011, 0) :: sub) := by
    dsimp [pushZerosR]
    by_cases hodd : (3 * k) % 2 = 1
    · have hev2 : ¬ ((3 * k + 1) % 2 = 1) := by omega
      have hq2 : (3 * k + 1) / 2 = (3 * k) / 2 + 1 := by omega
      rw [ite_eq_left hodd, ite_eq_right hev2, hq2]; dsimp [bumpZeroR]; rw [prependZ00_snoc]; rfl
    · have hod2 : (3 * k + 1) % 2 = 1 := by omega
      have hq2 : (3 * k + 1) / 2 = (3 * k) / 2 := by omega
      rw [ite_eq_right hodd, ite_eq_left hod2, hq2]; rfl
  rw [hrew2]
  have hm_d00 : MergedRunFrames specR ((.D0011, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
  have ha_d00 : AnchoredFrames specR ((.D0011, 0) :: sub) := ancR_nz (t := .D0011) (by decide) 0 ha
  have hdr2 := okEr_drain_3k k 0 (c_in + 4 - 4 * (2 ^ k) - 4) (2 * M + 1)
    ((.D0011, 0) :: sub) ar hm_d00 ha_d00 (fun hc => nomatch hc)
    (all2R_3k_d0011 sub hm ha) (fun _ _ hc => nomatch hc)
    (by simp only [Nat.pow_zero]; omega)
    (by omega) (by omega)
  rw [hdr2]
  have hc_end : c_in + 4 - 4 * (2 ^ k) - 4 - 4 * (2 ^ 0) * (2 ^ k - 1) =
      c_in + 4 - 8 * (2 ^ k) := by
    simp only [Nat.pow_zero]; omega
  rw [Nat.zero_add, hc_end]
  unfold okEr
  have hc_cond : (decide (1 ≤ c_in + 4 - 8 * (2 ^ k)) && decide (2 * k + 3 ≤ 2 * M + 1))
    = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩
  rw [hc_cond, Bool.true_and]

private theorem okEr_3k2_d011_to_t00111 (k c_in M ar : ℕ) (sub : List (TokR × ℕ))
    (hm : MergedRunFrames specR sub)
    (ha : AnchoredFrames specR sub)
    (hkM : k + 1 ≤ M)
    (hc_odd : c_in % 2 = 1)
    (hc_lo : 8 * (2 ^ k) ≤ c_in + 3) :
    okEr 0 c_in (2 * M + 1) (pushZerosR (3 * k + 2) ((.D011, 0) :: sub)) ar =
      okT00111 k (c_in + 4 - 8 * (2 ^ k)) (2 * M + 1) sub ar := by
  have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
  have hm0_d : MergedRunFrames specR ((.D011, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
  have ha0_d : AnchoredFrames specR ((.D011, 0) :: sub) := ancR_nz (t := .D011) (by decide) 0 ha
  have hne0_d : ((.D011, 0) :: sub) ≠ [] := fun hc => nomatch hc
  have hrew1 : pushZerosR (3 * k + 2) ((.D011, 0) :: sub) =
      pushZerosR (3 * k) ((.Z00, 0) :: (.D011, 0) :: sub) := by
    dsimp [pushZerosR]
    have hq : (3 * k + 2) / 2 = (3 * k) / 2 + 1 := by omega
    have hmod : (3 * k + 2) % 2 = (3 * k) % 2 := by omega
    rw [hq, hmod]
    by_cases hodd : (3 * k) % 2 = 1
    · rw [ite_eq_left hodd, ite_eq_left hodd]; dsimp [bumpZeroR]; rw [prependZ00_snoc]; rfl
    · rw [ite_eq_right hodd, ite_eq_right hodd]; rw [prependZ00_snoc]; rfl
  rw [hrew1]
  have hm_zd : MergedRunFrames specR ((.Z00, 0) :: (.D011, 0) :: sub) :=
    mergedRunFrames_cons_fixed rfl hm0_d
  have ha_zd : AnchoredFrames specR ((.Z00, 0) :: (.D011, 0) :: sub) :=
    anchoredFrames_cons_of_ne_nil (TokR.Z00, 0) hne0_d ha0_d
  have hdr1 := okEr_drain_3k k 0 c_in (2 * M + 1)
    ((.Z00, 0) :: (.D011, 0) :: sub) ar
    hm_zd ha_zd (fun hc => nomatch hc) (all2R_3k_z00_d011 sub hm ha)
    (fun _ _ hc => nomatch hc)
    (by simp only [Nat.pow_zero]; omega)
    hc_odd (by omega)
  rw [hdr1]
  have hc_mid : c_in - 4 * (2 ^ 0) * (2 ^ k - 1) = c_in + 4 - 4 * (2 ^ k) := by
    simp only [Nat.pow_zero]; omega
  rw [Nat.zero_add, hc_mid]
  have hmid5 : 5 ≤ c_in + 4 - 4 * (2 ^ k) := by omega
  have hstep_zd : okEr k (c_in + 4 - 4 * (2 ^ k)) (2 * M + 1)
      ((.Z00, 0) :: (.D011, 0) :: sub) ar =
      okEr 0 (c_in + 4 - 4 * (2 ^ k) - 4) (2 * M + 1)
        (pushZerosR (3 * k + 1) ((.T0111, 0) :: sub)) ar := by
    have hc_not13 : (c_in + 4 - 4 * (2 ^ k) = 1 || c_in + 4 - 4 * (2 ^ k) = 3) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcond : (decide (5 ≤ c_in + 4 - 4 * (2 ^ k)) && decide (2 * k + 3 ≤ 2 * M + 1))
      = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hmid5, by omega⟩
    conv_lhs =>
      unfold okEr; dsimp only
      simp only [all2R, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc_not13, hcond]
      dsimp [peelZeroR]
      simp only [↓reduceIte, OfNat.ofNat_ne_zero, show (2 = 1) = False by decide]
  rw [hstep_zd]
  have hrew2 : pushZerosR (3 * k + 1) ((.T0111, 0) :: sub) =
      pushZerosR (3 * k) ((.T00111, 0) :: sub) := by
    dsimp [pushZerosR]
    by_cases hodd : (3 * k) % 2 = 1
    · have hev2 : ¬ ((3 * k + 1) % 2 = 1) := by omega
      have hq2 : (3 * k + 1) / 2 = (3 * k) / 2 + 1 := by omega
      rw [ite_eq_left hodd, ite_eq_right hev2, hq2]; dsimp [bumpZeroR]; rw [prependZ00_snoc]; rfl
    · have hod2 : (3 * k + 1) % 2 = 1 := by omega
      have hq2 : (3 * k + 1) / 2 = (3 * k) / 2 := by omega
      rw [ite_eq_right hodd, ite_eq_left hod2, hq2]; rfl
  rw [hrew2]
  have hm_t00 : MergedRunFrames specR ((.T00111, 0) :: sub) := mergedRunFrames_cons_fixed rfl hm
  have ha_t00 : AnchoredFrames specR ((.T00111, 0) :: sub) := ancR_nz (t := .T00111) (by
    decide) 0 ha
  have hdr2 := okEr_drain_3k k 0 (c_in + 4 - 4 * (2 ^ k) - 4) (2 * M + 1)
    ((.T00111, 0) :: sub) ar hm_t00 ha_t00 (fun hc => nomatch hc)
    (all2R_3k_t00111 sub hm ha) (fun _ _ hc => nomatch hc)
    (by simp only [Nat.pow_zero]; omega)
    (by omega) (by omega)
  rw [hdr2]
  have hc_end : c_in + 4 - 4 * (2 ^ k) - 4 - 4 * (2 ^ 0) * (2 ^ k - 1) =
      c_in + 4 - 8 * (2 ^ k) := by
    simp only [Nat.pow_zero]; omega
  rw [Nat.zero_add, hc_end]
  unfold okEr
  have hc_cond : (decide (1 ≤ c_in + 4 - 8 * (2 ^ k)) && decide (2 * k + 3 ≤ 2 * M + 1))
    = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, by omega⟩
  rw [hc_cond, Bool.true_and]

private theorem okErEp_drain_to_d0011 :
    ∀ (R_cur : List (TokR × ℕ)) (k_er j cs M ar : ℕ),
      MergedRunFrames specR R_cur →
      AnchoredFrames specR R_cur →
      all2R R_cur = true →
      kAfterAll2 k_er R_cur ≤ M + j →
      8 * (2 ^ kAfterAll2 k_er R_cur) ≤ (2 ^ (j + 1)) * cs + 2 →
      ∃ k_end R_end,
        MergedRunFrames specR R_end ∧
        AnchoredFrames specR R_end ∧
        all2R R_end = true ∧
        rMeasure R_end + (if R_cur = [] then 0 else 1) ≤ rMeasure R_cur ∧
        k_end + kAfterAll2 0 R_end ≤ kAfterAll2 k_er R_cur ∧
        okErEp k_er j cs (2 * M + 1) R_cur ar =
          okD0011 k_end ((2 ^ (j + 1)) * cs + 3 - 8 * (2 ^ k_end)) (2 * (M + j + 1) + 1) R_end ar
  | [], k_er, j, cs, M, ar, _, _, _, hkeM, h8 => by
      dsimp only [kAfterAll2] at hkeM h8
      have hp_ker : 1 ≤ 2 ^ k_er := Nat.one_le_pow _ 2 (by omega)
      refine ⟨k_er, [], trivial, trivial, rfl, le_rfl, by simp [kAfterAll2], ?_⟩
      unfold okErEp; dsimp only
      rw [show 2 * M + 1 + 2 * j + 2 = 2 * (M + j + 1) + 1 by omega]
      have hev := pow2_succ_mul_even j cs
      have h1 := okEr_3k2_w01_to_d0011 k_er ((2 ^ (j + 1)) * cs - 1) (M + j + 1) ar []
        trivial trivial (by omega) (by omega) (by omega)
      rw [h1, show (2 ^ (j + 1)) * cs - 1 + 4 = (2 ^ (j + 1)) * cs + 3 by omega]
  | (.W001, d0) :: rest, k_er, j, cs, M, ar, hm, ha, hall, hkeM, h8 => by
      dsimp only [all2R] at hall
      dsimp only [kAfterAll2] at hkeM h8
      rcases okErEp_drain_to_d0011 rest (k_er + d0 + 1) j cs M ar
        (mergedRunFrames_tail hm) (anchoredFrames_tail ha) hall hkeM h8 with
        ⟨k_end, R_end, hm_e, ha_e, hall_e, hmeas_e, hke_e, hd_eq⟩
      refine ⟨k_end, R_end, hm_e, ha_e, hall_e, ?_, hke_e, ?_⟩
      · simp [rMeasure] at *; split_ifs at hmeas_e <;> omega
      · unfold okErEp; exact hd_eq
  | (.Z00, d0) :: rest, k_er, j, cs, M, ar, hm, ha, hall, hkeM, h8 => by
      rcases all2R_z00_peel_props k_er hm ha hall with
        ⟨hne_rest, hp0, hm_Rs1, ha_Rs1, hall_Rs1, _, _, hke_af, _⟩
      rcases all2R_push3m1 k_er hm_Rs1 ha_Rs1 hall_Rs1 with ⟨_, hke_split, _⟩
      have hke_in : kAfterAll2 k_er ((.Z00, d0) :: rest) = k_er + 1
        + kAfterAll2 0 (peelZeroR rest).2 := by
        rw [← hke_af]; exact hke_split
      have hk_le : 2 ^ k_er ≤ 2 ^ kAfterAll2 k_er ((.Z00, d0) :: rest) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp_ker : 1 ≤ 2 ^ k_er := Nat.one_le_pow _ 2 (by omega)
      have hmeas_lt := rMeasure_peelZeroR_lt hne_rest
      cases hrest : rest with
      | nil => exact absurd hrest hne_rest
      | cons g gs =>
          refine ⟨k_er, (peelZeroR (g :: gs)).2,
            by rwa [← hrest], by rwa [← hrest], by rwa [← hrest],
            by rw [← hrest]; simp [rMeasure] at *; omega,
            by rw [← hrest]; omega, ?_⟩
          unfold okErEp; dsimp only
          rw [← hrest, ite_eq_left hp0, show 2 * M + 1 + 2 * j + 2 = 2 * (M + j + 1) + 1 by omega]
          have hev := pow2_succ_mul_even j cs
          have h1 := okEr_3k2_w01_to_d0011 k_er ((2 ^ (j + 1)) * cs - 1) (M + j + 1) ar
            (peelZeroR rest).2 hm_Rs1 ha_Rs1 (by omega) (by omega) (by omega)
          rw [h1, show (2 ^ (j + 1)) * cs - 1 + 4 = (2 ^ (j + 1)) * cs + 3 by omega]
  | (.W01, _) :: _, _, _, _, _, _, _, _, hall, _, _ => nomatch hall
  | (.D011, _) :: _, _, _, _, _, _, _, _, hall, _, _ => nomatch hall
  | (.D0011, _) :: _, _, _, _, _, _, _, _, hall, _, _ => nomatch hall
  | (.T0111, _) :: _, _, _, _, _, _, _, _, hall, _, _ => nomatch hall
  | (.T00111, _) :: _, _, _, _, _, _, _, _, hall, _, _ => nomatch hall

private theorem okD0011_nil_ok (k c M ar : ℕ)
    (hM3 : 3 ≤ M) (hkM : k + 1 ≤ M) (hcodd : c % 2 = 1) (hc1 : 1 ≤ c)
    (hhi : c + 4 * (2 ^ k) ≤ 2 * (2 ^ M)) :
    okD0011 k c (2 * M + 1) [] ar = true := by
  have hA0 : ∀ c' M' : ℕ, 3 ≤ M' → 4 ≤ c' + 1 → c' + 4 ≤ 2 + 2 * (2 ^ M') →
      okBrNormal c' (2 * M' + 1) [] ar = true := by
    intro c' M' _ hlo' hhi'
    unfold okBrNormal
    simp only [Bool.and_eq_true, decide_eq_true_eq, okAll2Core_iff, kAfterAll2, dropAll2,
      Nat.pow_zero]
    rw [show (2 * M' + 1 - 1) / 2 = M' by omega]
    omega
  unfold okD0011
  by_cases hkeven : k % 2 = 0
  · rw [ite_eq_left hkeven]
    unfold okBrEp; dsimp
    set q := k / 2
    rw [show 2 * M + 1 + 2 * (3 * q + 1) + 4 = 2 * (M + 3 * q + 3) + 1 by omega]
    have hp8 : 8 ≤ 2 ^ (3 * q + 1 + 2) := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ (3 * q + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hge8 : 8 ≤ (2 ^ (3 * q + 1 + 2)) * c := Nat.le_trans hp8 (Nat.le_mul_of_pos_right _ hc1)
    have hp_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
    have hc_le : c + 4 ≤ 2 * (2 ^ M) := by omega
    apply hA0 ((2 ^ (3 * q + 1 + 2)) * c - 1) (M + 3 * q + 3) (by omega) (by omega)
    rw [show M + 3 * q + 3 = (3 * q + 1 + 2) + M by omega, Nat.pow_add 2 (3 * q + 1 + 2) M]
    have hmul := mul_le_two_mul (P := 2 ^ (3 * q + 1 + 2)) hc_le
    omega
  · rw [ite_eq_right hkeven]
    set q := k / 2
    rw [show 2 * M + 1 + 3 * k + 5 = 2 * (M + 3 * q + 4) + 1 by omega]
    have hp16 : 16 ≤ 2 ^ (3 * q + 4) := by
      calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ (3 * q + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hge : 16 ≤ (2 ^ (3 * q + 4)) * c := Nat.le_trans hp16 (Nat.le_mul_of_pos_right _ hc1)
    have hp_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
    have hc_le : c + 4 ≤ 2 * (2 ^ M) := by omega
    apply hA0 ((2 ^ (3 * q + 4)) * c + 1) (M + 3 * q + 4) (by omega) (by omega)
    rw [show M + 3 * q + 4 = (3 * q + 4) + M by omega, Nat.pow_add 2 (3 * q + 4) M]
    have hmul := mul_le_two_mul (P := 2 ^ (3 * q + 4)) hc_le
    omega

private theorem okT00111_nil_ok (k c M ar : ℕ)
    (hM3 : 3 ≤ M) (hkM : k + 1 ≤ M) (hcodd : c % 2 = 1) (hc3 : 3 ≤ c)
    (hhi : c + 4 * (2 ^ k) ≤ 2 * (2 ^ M)) :
    okT00111 k c (2 * M + 1) [] ar = true := by
  have hp_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
  have hc_le : c + 4 ≤ 2 * (2 ^ M) := by omega
  unfold okT00111
  by_cases hkeven : k % 2 = 0
  · rw [ite_eq_left hkeven]
    set q := k / 2
    set j := 3 * q + 1
    have hj_ge : k + 2 ≤ j + 1 := by omega
    have hp_j : 4 * (2 ^ k) ≤ 2 ^ (j + 1) := by
      calc 4 * (2 ^ k) = 2 ^ (k + 2) := by rw [show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) hj_ge
    have h8_le : 8 * (2 ^ k) ≤ (2 ^ (j + 1)) * c + 2 := by
      have hmul3 : 12 * (2 ^ k) ≤ (2 ^ (j + 1)) * c := by
        calc 12 * (2 ^ k) = (4 * (2 ^ k)) * 3 := by ring
          _ ≤ (2 ^ (j + 1)) * c := Nat.mul_le_mul hp_j hc3
      omega
    have hp4 : 4 ≤ 2 ^ (j + 1) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4c : 4 * c ≤ (2 ^ (j + 1)) * c := Nat.mul_le_mul_right c hp4
    rcases okErEp_drain_to_d0011 [] 0 j c M ar trivial trivial rfl
      (by simp [kAfterAll2]) (by simp [kAfterAll2]; omega) with
      ⟨k_end, R_end, _, _, _, hmeas_e, hke_e, hd_eq⟩
    have hR_nil : R_end = [] := by
      cases R_end with
      | nil => rfl
      | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> simp [rMeasure] at hmeas_e
    subst hR_nil
    simp only [kAfterAll2, Nat.add_zero] at hke_e
    have hk0 : k_end = 0 := by omega
    subst hk0
    rw [hd_eq]
    have hev := pow2_succ_mul_even j c
    apply okD0011_nil_ok 0 ((2 ^ (j + 1)) * c + 3 - 8 * (2 ^ 0)) (M + j + 1) ar
      (by omega) (by omega) (by simp only [Nat.pow_zero]; omega) (by
        simp only [Nat.pow_zero]; omega)
    rw [show M + j + 1 = (j + 1) + M by omega, Nat.pow_add 2 (j + 1) M]
    have hmul := mul_le_two_mul (P := 2 ^ (j + 1)) hhi
    have hleP : 16 ≤ (4 * (2 ^ k)) * (2 ^ (j + 1)) := by
      have := Nat.mul_le_mul_left (4 * (2 ^ k)) hp4; omega
    simp only [Nat.pow_zero]; omega
  · rw [ite_eq_right hkeven]
    set q_odd := 3 * (k / 2) + 4
    have h16 : 16 ≤ 2 ^ q_odd := by
      calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ q_odd := Nat.pow_le_pow_right (by omega) (by omega)
    have h16c : 16 * c ≤ (2 ^ q_odd) * c := Nat.mul_le_mul_right c h16
    unfold okEr
    rw [okAll2Core_iff]
    simp only [kAfterAll2, dropAll2, Nat.pow_zero]
    rw [show (2 * M + 1 + 3 * k + 5 - 1) / 2 = q_odd + M by omega, Nat.pow_add 2 q_odd M]
    have hmul := mul_le_two_mul (P := 2 ^ q_odd) hc_le
    exact ⟨⟨by omega, by omega⟩, by omega⟩

private theorem all2R_grow_ok :
    ∀ (N : ℕ) {sub : List (TokR × ℕ)},
      rMeasure sub ≤ N →
      MergedRunFrames specR sub →
      AnchoredFrames specR sub →
      all2R sub = true →
      let ke := kAfterAll2 0 sub
      let dr := dropAll2 0 sub
      (∀ c M ar : ℕ,
        2 ≤ ar → 3 ≤ M → ke + 2 ≤ M → c % 2 = 1 →
        (c + 1 = 4 * (2 ^ ke) ∨ 6 * (2 ^ ke) ≤ c + 1) →
        c + 4 * (2 ^ ke) ≤ dr + 2 + 2 * (2 ^ M) →
        okBrNormal c (2 * M + 1) sub ar = true) ∧
      (∀ k c M ar : ℕ,
        2 ≤ ar → 3 ≤ M → k + ke + 1 ≤ M → c % 2 = 1 → 1 ≤ c →
        2 * (2 ^ ke) ≤ c + 3 →
        c + 4 * (2 ^ (k + ke)) ≤ 2 * (2 ^ M) →
        okD0011 k c (2 * M + 1) sub ar = true) ∧
      (∀ k c M ar : ℕ,
        2 ≤ ar → 3 ≤ M → k + ke + 1 ≤ M → c % 2 = 1 →
        4 * (2 ^ ke) ≤ c →
        c + 4 * (2 ^ (k + ke)) + 8 ≤ 2 * (2 ^ M) →
        okT00111 k c (2 * M + 1) sub ar = true) ∧
      (∀ m c M ar : ℕ,
        2 ≤ ar → 3 ≤ M → m + ke + 2 ≤ M → c % 2 = 1 →
        6 * (2 ^ (m + ke)) ≤ c + 1 →
        c + 4 * (2 ^ (m + ke)) ≤ 2 * (2 ^ M) + 2 →
        okBrNormal c (2 * M + 1) (pushZerosR (3 * m) ((.W01, 0) :: sub)) ar = true)
  | 0, sub, hN, hm, ha, hall => by
      have hnil : sub = [] := by
        cases sub with
        | nil => rfl
        | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [rMeasure] at hN
      subst hnil
      dsimp only [kAfterAll2, dropAll2]
      have hA : ∀ c M ar : ℕ,
          2 ≤ ar → 3 ≤ M → 0 + 2 ≤ M → c % 2 = 1 →
          (c + 1 = 4 * (2 ^ 0) ∨ 6 * (2 ^ 0) ≤ c + 1) →
          c + 4 * (2 ^ 0) ≤ 0 + 2 + 2 * (2 ^ M) →
          okBrNormal c (2 * M + 1) [] ar = true := by
        intro c M ar _ _ _ _ hlo hhi
        unfold okBrNormal
        simp only [Bool.and_eq_true, decide_eq_true_eq, okAll2Core_iff, kAfterAll2, dropAll2,
          Nat.pow_zero] at hlo hhi ⊢
        rw [show (2 * M + 1 - 1) / 2 = M by omega]
        omega
      have hB : ∀ k c M ar : ℕ,
          2 ≤ ar → 3 ≤ M → k + 0 + 1 ≤ M → c % 2 = 1 → 1 ≤ c →
          2 * (2 ^ 0) ≤ c + 3 →
          c + 4 * (2 ^ (k + 0)) ≤ 2 * (2 ^ M) →
          okD0011 k c (2 * M + 1) [] ar = true := by
        intro k c M ar _ hM3 hkM hcodd hc1 _ hhi
        exact okD0011_nil_ok k c M ar hM3 (by omega) hcodd hc1 (by simpa using hhi)
      have hT : ∀ k c M ar : ℕ,
          2 ≤ ar → 3 ≤ M → k + 0 + 1 ≤ M → c % 2 = 1 →
          4 * (2 ^ 0) ≤ c →
          c + 4 * (2 ^ (k + 0)) + 8 ≤ 2 * (2 ^ M) →
          okT00111 k c (2 * M + 1) [] ar = true := by
        intro k c M ar _ hM3 hkM hcodd hlo hhi
        simp only [Nat.pow_zero, Nat.add_zero] at hlo hhi
        exact okT00111_nil_ok k c M ar hM3 (by omega) hcodd (by omega) (by omega)
      refine ⟨hA, hB, hT, ?_⟩
      intro m c M ar har2 hM3 hmM hcodd hlo hhi
      cases m with
      | zero =>
          simp only [Nat.mul_zero, pushZerosR, Nat.zero_add, Nat.pow_zero] at hlo hhi ⊢
          unfold okBrNormal
          rw [decide_eq_true (show 3 ≤ c by omega), Bool.true_and]
          dsimp [peelZeroR]
          rw [show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by omega]
          apply hA (2 * c - 3) (M + 1) ar har2 (by omega) (by omega) (by omega)
          · simp only [Nat.pow_zero]; exact Or.inr (by omega)
          · rw [Nat.pow_succ]; simp only [Nat.pow_zero]; omega
      | succ m' =>
          simp only [Nat.add_zero] at hmM hlo hhi
          have hp_m' : 1 ≤ 2 ^ m' := Nat.one_le_pow _ 2 (by omega)
          have hp_m1 : 2 ^ (m' + 1) = 2 * (2 ^ m') := by rw [Nat.pow_succ]; ring
          have hm0_w : MergedRunFrames specR [(.W01, 0)] := fun _ => rfl
          have ha0_w : AnchoredFrames specR [(.W01, 0)] := ancR_nz (t := .W01) (by decide) 0 trivial
          have hne0_w : ([(.W01, 0)] : List (TokR × ℕ)) ≠ [] := fun hc => nomatch hc
          have hp_top : peelZeroR (pushZerosR (3 * (m' + 1)) [(.W01, 0)]) =
              (0, pushZerosR (3 * m' + 2) [(.W01, 0)]) := by
            rw [show 3 * (m' + 1) = (3 * m' + 2) + 1 by omega]
            exact peelZeroR_pushZerosR_succ (3 * m' + 2) hm0_w ha0_w hne0_w
          cases htop : pushZerosR (3 * (m' + 1)) [(.W01, 0)] with
          | nil => exact False.elim (pushZerosR_ne_nil _ hne0_w htop)
          | cons f0 rs0 =>
              unfold okBrNormal
              rw [decide_eq_true (show 3 ≤ c by omega), Bool.true_and]
              dsimp only
              rw [← htop, hp_top, ite_eq_left rfl]
              have hd := okEr_3k2_w01_to_d0011 m' (c - 2) M ar [] trivial trivial
                (by omega) (by omega) (by omega)
              rw [hd, show c - 2 + 4 = c + 2 by omega]
              exact okD0011_nil_ok m' (c + 2 - 8 * (2 ^ m')) M ar hM3 (by omega)
                (by omega) (by omega) (by omega)
  | N + 1, sub, hN, hm, ha, hall => by
      by_cases hsub_nil : sub = []
      · subst hsub_nil
        exact all2R_grow_ok 0 (by simp [rMeasure]) hm ha hall
      · dsimp only
        set ke := kAfterAll2 0 sub
        set dr := dropAll2 0 sub
        have hA : ∀ c M ar : ℕ,
            2 ≤ ar → 3 ≤ M → ke + 2 ≤ M → c % 2 = 1 →
            (c + 1 = 4 * (2 ^ ke) ∨ 6 * (2 ^ ke) ≤ c + 1) →
            c + 4 * (2 ^ ke) ≤ dr + 2 + 2 * (2 ^ M) →
            okBrNormal c (2 * M + 1) sub ar = true := by
          intro c M ar har2 hM3 hkeM hcodd hlo hhi
          rcases all2R_decomp hm ha hall hsub_nil with
            ⟨m, sub1, hm1, ha1, hall1, hmeas1, hsub_eq⟩
          rcases all2R_push3m1 m hm1 ha1 hall1 with ⟨_, hke_eq, hdr_eq⟩
          have hke_def : ke = m + 1 + kAfterAll2 0 sub1 := by rw [← hke_eq, ← hsub_eq]
          have hdr_def : dr = 4 * (2 ^ m - 1) + (2 ^ (m + 1)) * dropAll2 0 sub1 := by
            rw [← hdr_eq, ← hsub_eq]
          set ke1 := kAfterAll2 0 sub1
          set dr1 := dropAll2 0 sub1
          have hp_m : 1 ≤ 2 ^ m := Nat.one_le_pow _ 2 (by omega)
          have hp_ke1 : 1 ≤ 2 ^ ke1 := Nat.one_le_pow _ 2 (by omega)
          have hpow_ke : 2 ^ ke = 2 * (2 ^ m) * (2 ^ ke1) := by
            rw [hke_def, show m + 1 + ke1 = 1 + m + ke1 by omega,
              Nat.pow_add 2 (1 + m) ke1, Nat.pow_add 2 1 m]
          have h2m_le_ke : 2 * (2 ^ m) ≤ 2 ^ ke := by
            rw [hpow_ke]; exact Nat.le_mul_of_pos_right _ hp_ke1
          have h4ke_le : 4 * (2 ^ ke) ≤ c + 1 := by omega
          have hm0_1 : MergedRunFrames specR ((.W01, 0) :: sub1) :=
            mergedRunFrames_cons_fixed rfl hm1
          have ha0_1 : AnchoredFrames specR ((.W01, 0) :: sub1) := ancR_nz (t := .W01) (by
            decide) 0 ha1
          have hne0_1 : ((.W01, 0) :: sub1) ≠ [] := fun hc => nomatch hc
          have hp_sub : peelZeroR (pushZerosR (3 * m + 1) ((.W01, 0) :: sub1)) =
              (0, pushZerosR (3 * m) ((.W01, 0) :: sub1)) :=
            peelZeroR_pushZerosR_succ (3 * m) hm0_1 ha0_1 hne0_1
          rw [hsub_eq]
          cases htop : pushZerosR (3 * m + 1) ((.W01, 0) :: sub1) with
          | nil => exact False.elim (pushZerosR_ne_nil _ hne0_1 htop)
          | cons f0 rs0 =>
              unfold okBrNormal
              rw [decide_eq_true (show 3 ≤ c by omega), Bool.true_and]
              dsimp only
              rw [← htop, hp_sub, ite_eq_left rfl]
              have hdr_3k := okEr_drain_3k m 0 (c - 2) (2 * M + 1) ((.W01, 0) :: sub1) ar
                hm0_1 ha0_1 hne0_1 (all2R_3k_w01 sub1 hm1 ha1) (fun _ _ hc => nomatch hc)
                (by simp only [Nat.pow_zero]; omega)
                (by omega) (by omega)
              rw [hdr_3k]
              have hc_fr_eq : c - 2 - 4 * (2 ^ 0) * (2 ^ m - 1) = c + 2 - 4 * (2 ^ m) := by
                simp only [Nat.pow_zero]; omega
              rw [Nat.zero_add, hc_fr_eq]
              set c_fr := c + 2 - 4 * (2 ^ m)
              have hc_fr_2ke : 2 * (2 ^ ke) + 1 ≤ c_fr := by dsimp [c_fr]; omega
              have hc_fr_pos : 5 ≤ c_fr := by omega
              have hc_fr_odd : c_fr % 2 = 1 := by omega
              unfold okEr
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              by_cases hsub1_nil : sub1 = []
              · subst hsub1_nil
                simp only [ke1, dr1, kAfterAll2, dropAll2, Nat.pow_zero, Nat.mul_one,
                  Nat.mul_zero, Nat.add_zero] at hpow_ke hdr_def hke_def
                unfold okFr
                rw [ite_eq_left (show 1 ≤ ar by omega)]
                have hp_cl : peelZeroR (pushZerosR (3 * m + 3) [(.W01, 0)]) =
                    (0, pushZerosR (3 * m + 2) [(.W01, 0)]) := by
                  rw [show 3 * m + 3 = (3 * m + 2) + 1 by omega]
                  exact peelZeroR_pushZerosR_succ (3 * m + 2) hm0_1 ha0_1 hne0_1
                cases hcl : pushZerosR (3 * m + 3) [(.W01, 0)] with
                | nil => exact False.elim (pushZerosR_ne_nil _ hne0_1 hcl)
                | cons fcl rscl =>
                    unfold okClXs; dsimp only
                    rw [← hcl, hp_cl]
                    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc_fr_pos]
                    rcases hlo with hc_eq4 | hc_ge6
                    · have hc_fr_val : c_fr - 4 = 4 * (2 ^ m) - 3 := by dsimp [c_fr]; omega
                      rw [hc_fr_val]
                      have hrew1 : pushZerosR (3 * m + 2) [(.W01, 0)] =
                          pushZerosR (3 * m) [(.Z00, 0), (.W01, 0)] := by
                        dsimp [pushZerosR]
                        have hq : (3 * m + 2) / 2 = (3 * m) / 2 + 1 := by omega
                        have hmod : (3 * m + 2) % 2 = (3 * m) % 2 := by omega
                        rw [hq, hmod]
                        by_cases hodd : (3 * m) % 2 = 1
                        · rw [ite_eq_left hodd, ite_eq_left hodd]; dsimp [bumpZeroR];
                          rw [prependZ00_snoc]; rfl
                        · rw [ite_eq_right hodd, ite_eq_right hodd]; rw [prependZ00_snoc]; rfl
                      rw [hrew1]
                      have hm_zw : MergedRunFrames specR [(.Z00, 0), (.W01, 0)] :=
                        mergedRunFrames_cons_fixed rfl hm0_1
                      have ha_zw : AnchoredFrames specR [(.Z00, 0), (.W01, 0)] :=
                        anchoredFrames_cons_of_ne_nil (TokR.Z00, 0) hne0_1 ha0_1
                      have hdr1 := okEr_drain_3k m 0 (4 * (2 ^ m) - 3) (2 * M + 1)
                        [(.Z00, 0), (.W01, 0)] (ar - 1) hm_zw ha_zw (fun hc => nomatch hc)
                        (all2R_3k_z00_w01 [] trivial trivial) (fun _ _ hc => nomatch hc)
                        (by simp only [Nat.pow_zero]; omega)
                        (by omega) (by omega)
                      rw [hdr1]
                      have hc_one : 4 * (2 ^ m) - 3 - 4 * (2 ^ 0) * (2 ^ m - 1) = 1 := by
                        simp only [Nat.pow_zero]; omega
                      rw [Nat.zero_add, hc_one]
                      unfold okEr; dsimp only
                      simp only [all2R, peelZeroR, Bool.false_and, Bool.false_eq_true,
                        ↓reduceIte, one_ne_zero]
                      rw [ite_eq_left (show 1 ≤ ar - 1 by omega)]
                      have hm_d011 : MergedRunFrames specR [(.D011, 0)] := fun _ => rfl
                      have ha_d011 : AnchoredFrames specR [(.D011, 0)] :=
                        ancR_nz (t := .D011) (by decide) 0 trivial
                      have hne_d011 : ([(.D011, 0)] : List (TokR × ℕ)) ≠ [] := fun hc => nomatch hc
                      have hp_d1 : peelZeroR (pushZerosR (3 * m + 2) [(.D011, 0)]) =
                          (0, pushZerosR (3 * m + 1) [(.D011, 0)]) := by
                        rw [show 3 * m + 2 = (3 * m + 1) + 1 by omega]
                        exact peelZeroR_pushZerosR_succ (3 * m + 1) hm_d011 ha_d011 hne_d011
                      cases hd1 : pushZerosR (3 * m + 2) [(.D011, 0)] with
                      | nil => exact False.elim (pushZerosR_ne_nil _ hne_d011 hd1)
                      | cons fd1 rsd1 =>
                          unfold okClXs; dsimp only
                          rw [← hd1, hp_d1]
                          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                          rw [show (2 * M + 1 - 3) / 2 + 1 = M by omega]
                          have h2M_8m : 8 * (2 ^ m) ≤ 2 ^ M := by
                            calc 8 * (2 ^ m) = 2 ^ (m + 3) := by
                                  rw [show m + 3 = 3 + m by omega, Nat.pow_add 2 3 m]
                              _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
                          have hevM := pow2_succ_even (M - 1)
                          rw [show M - 1 + 1 = M by omega] at hevM
                          have hdt := okEr_3k2_d011_to_t00111 m (2 ^ M - 1) M (ar - 1 - 1) []
                            trivial trivial (by omega) (by omega) (by omega)
                          rw [hdt, show 2 ^ M - 1 + 4 = 2 ^ M + 3 by omega]
                          exact okT00111_nil_ok m (2 ^ M + 3 - 8 * (2 ^ m)) M (ar - 1 - 1)
                            hM3 (by omega) (by omega) (by omega) (by omega)
                    · have h8m : 8 * (2 ^ m) ≤ (c_fr - 4) + 3 := by dsimp [c_fr]; omega
                      have hd := okEr_3k2_w01_to_d0011 m (c_fr - 4) M (ar - 1) []
                        trivial trivial (by omega) (by omega) h8m
                      rw [hd, show c_fr - 4 + 4 = c_fr by omega]
                      exact okD0011_nil_ok m (c_fr - 8 * (2 ^ m)) M (ar - 1)
                        hM3 (by omega) (by omega) (by omega) (by dsimp [c_fr]; omega)
              · have hdr1_bound := dropAll2_lt_bound sub1 hall1
                rw [ite_eq_right hsub1_nil] at hdr1_bound
                have hdr_tight : dr + 4 * (2 ^ m) + 4 ≤ 2 * (2 ^ ke) := by
                  have hpow_m1 : 2 ^ (m + 1) = 2 * (2 ^ m) := by rw [Nat.pow_succ]; ring
                  have hmul := mul_le_two_mul (P := 2 ^ (m + 1)) hdr1_bound
                  have h1 : 4 * (2 ^ (m + 1)) = 8 * (2 ^ m) := by rw [hpow_m1]; ring
                  have h2 : (2 ^ (m + 1)) * (2 ^ ke1) = 2 ^ ke := by rw [hpow_ke, hpow_m1]
                  rw [h1, h2] at hmul
                  dsimp only [ke1, dr1] at *; omega
                have hc_fr_tight : c_fr + 2 * (2 ^ ke) + 8 * (2 ^ m) ≤ 2 * (2 ^ M) := by
                  dsimp [c_fr]; omega
                rcases all2R_decomp hm1 ha1 hall1 hsub1_nil with
                  ⟨m2, sub2, hm2, ha2, hall2, hmeas2, hsub1_eq⟩
                rcases all2R_push3m1 m2 hm2 ha2 hall2 with ⟨_, hke1_eq, _⟩
                have hke1_def : ke1 = m2 + 1 + kAfterAll2 0 sub2 := by rw [← hke1_eq, ← hsub1_eq]
                set ke2 := kAfterAll2 0 sub2
                have hm0_2 : MergedRunFrames specR ((.W01, 0) :: sub2) :=
                  mergedRunFrames_cons_fixed rfl hm2
                have ha0_2 : AnchoredFrames specR ((.W01, 0) :: sub2) := ancR_nz (t := .W01) (by
                  decide) 0 ha2
                have hne0_2 : ((.W01, 0) :: sub2) ≠ [] := fun hc => nomatch hc
                have hp_sub1 : peelZeroR (pushZerosR (3 * m2 + 1) ((.W01, 0) :: sub2)) =
                    (0, pushZerosR (3 * m2) ((.W01, 0) :: sub2)) :=
                  peelZeroR_pushZerosR_succ (3 * m2) hm0_2 ha0_2 hne0_2
                rw [hsub1_eq]
                cases htop1 : pushZerosR (3 * m2 + 1) ((.W01, 0) :: sub2) with
                | nil => exact False.elim (pushZerosR_ne_nil _ hne0_2 htop1)
                | cons f1 rs1 =>
                    cases hp12 : pushZerosR (3 * m2) ((.W01, 0) :: sub2) with
                    | nil => exact False.elim (pushZerosR_ne_nil _ hne0_2 hp12)
                    | cons g1 gs1 =>
                        have hc_not13 : (c_fr = 1 || c_fr = 3) = false := by
                          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
                        have hcond5 : (decide (5 ≤ c_fr) && decide (2 * m + 3 ≤ 2 * M + 1))
                          = true := by
                          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc_fr_pos, by
                            omega⟩
                        have hp1_f : (peelZeroR (f1 :: rs1)).1 = 0 := by rw [← htop1, hp_sub1]
                        have hne12 : (peelZeroR (f1 :: rs1)).2 ≠ [] := by
                          rw [← htop1, hp_sub1, hp12]; intro hc; nomatch hc
                        unfold okFr; dsimp only
                        simp only [hp1_f, ne_eq, not_true_eq_false, ↓reduceIte, hne12, hc_not13,
                          Bool.false_eq_true, hcond5]
                        rw [← htop1, hp_sub1]
                        cases m2 with
                        | zero =>
                            have hp_z0 : peelZeroR (pushZerosR (3 * 0) ((.W01, 0) :: sub2)) = (1,
                              sub2) := rfl
                            rw [hp_z0]; dsimp only
                            simp only [one_ne_zero, ↓reduceIte]
                            have hp_ke2 : 1 ≤ 2 ^ ke2 := Nat.one_le_pow _ 2 (by omega)
                            set P2 := (2 ^ m) * (2 ^ ke2)
                            have hP2_pos : 1 ≤ P2 := Nat.mul_le_mul hp_m hp_ke2
                            have hm_le_P2 : 2 ^ m ≤ P2 := Nat.le_mul_of_pos_right _ hp_ke2
                            have hke2_le_P2 : 2 ^ ke2 ≤ P2 := Nat.le_mul_of_pos_left _ hp_m
                            have hpow_ke2 : 2 ^ ke = 4 * P2 := by
                              dsimp [P2]
                              rw [hpow_ke, hke1_def, show 0 + 1 + ke2 = 1 + ke2 by omega,
                                Nat.pow_add 2 1 ke2]; ring
                            have hc_fr_lo : 12 * P2 + 1 ≤ c_fr := by
                              rw [hpow_ke2] at h4ke_le; dsimp [c_fr]; omega
                            have h8m_le : 8 * (2 ^ m) ≤ (c_fr - 4) + 3 := by omega
                            have hdt := okEr_3k2_d011_to_t00111 m (c_fr - 4) M ar sub2
                              hm2 ha2 (by omega) (by omega) h8m_le
                            rw [hdt, show c_fr - 4 + 4 = c_fr by omega]
                            have hmeas_sub2 : rMeasure sub2 ≤ N := by
                              have hp_lt := rMeasure_peelZeroR_lt hsub1_nil
                              rw [hsub1_eq, hp_sub1] at hp_lt
                              simp [pushZerosR, prependZ00, rMeasure] at hp_lt
                              omega
                            rcases all2R_grow_ok N (sub := sub2) hmeas_sub2 hm2 ha2 hall2 with
                              ⟨_, _, hT_2, _⟩
                            apply hT_2 m (c_fr - 8 * (2 ^ m)) M ar har2 hM3
                              (by dsimp only [ke2] at *; omega) (by omega)
                            · dsimp only [ke2] at *; omega
                            · have h4mke2 : 4 * (2 ^ (m + kAfterAll2 0 sub2)) = 2 ^ ke := by
                                rw [hpow_ke2, Nat.pow_add 2 m (kAfterAll2 0 sub2)]
                              have h2ke_ge : 2 ^ ke + 4 ≤ 2 * (2 ^ ke) := by
                                rw [hpow_ke2]; omega
                              rw [h4mke2]; omega
                        | succ m2' =>
                            have hp_m2 : peelZeroR (pushZerosR (3 * (m2' + 1)) ((.W01, 0) :: sub2))
                              =
                                (0, pushZerosR (3 * m2' + 2) ((.W01, 0) :: sub2)) := by
                              rw [show 3 * (m2' + 1) = (3 * m2' + 2) + 1 by omega]
                              exact peelZeroR_pushZerosR_succ (3 * m2' + 2) hm0_2 ha0_2 hne0_2
                            rw [hp_m2, ite_eq_left rfl]
                            set rs2 := pushZerosR (3 * m2' + 2) ((.W01, 0) :: sub2)
                            set R_s := pushZerosR (3 * m2' + 1) ((.W01, 0) :: sub2)
                            have hp_m2_next : peelZeroR rs2 = (0, R_s) := by
                              dsimp [rs2, R_s]
                              rw [show 3 * m2' + 2 = (3 * m2' + 1) + 1 by omega]
                              exact peelZeroR_pushZerosR_succ (3 * m2' + 1) hm0_2 ha0_2 hne0_2
                            rcases all2R_push3m1 m2' hm2 ha2 hall2 with ⟨hall_s, hke_s, _⟩
                            have hke_s_eq : kAfterAll2 0 R_s = m2' + 1 + ke2 := hke_s
                            have hp_kes : 1 ≤ 2 ^ (m2' + 1 + ke2) := Nat.one_le_pow _ 2 (by omega)
                            set Ps := (2 ^ m) * (2 ^ (m2' + 1 + ke2))
                            have hPs_pos : 1 ≤ Ps := Nat.mul_le_mul hp_m hp_kes
                            have hm_le_Ps : 2 ^ m ≤ Ps := Nat.le_mul_of_pos_right _ hp_kes
                            have hkes_le_Ps : 2 ^ (m2' + 1 + ke2) ≤ Ps :=
                              Nat.le_mul_of_pos_left _ hp_m
                            have hpow_kes : 2 ^ ke = 4 * Ps := by
                              dsimp [Ps]
                              rw [hpow_ke, hke1_def,
                                show m2' + 1 + 1 + ke2 = 1 + (m2' + 1 + ke2) by omega,
                                Nat.pow_add 2 1 (m2' + 1 + ke2)]; ring
                            have hc_fr_lo : 12 * Ps + 1 ≤ c_fr := by
                              rw [hpow_kes] at h4ke_le; dsimp [c_fr]; omega
                            have h8m_le : 8 * (2 ^ m) ≤ (c_fr - 4) + 3 := by omega
                            have hm_rs2 := mrgR_pushZerosR (3 * m2' + 2) hm0_2
                            have ha_rs2 := ancR_pushZerosR (3 * m2' + 2) hne0_2 ha0_2
                            have hd := okEr_3k2_w01_to_d0011 m (c_fr - 4) M ar rs2
                              hm_rs2 ha_rs2 (by omega) (by omega) h8m_le
                            rw [hd, show c_fr - 4 + 4 = c_fr by omega]
                            set c_end := c_fr - 8 * (2 ^ m)
                            have hc_end_ge : 4 * (2 ^ (m2' + 1 + ke2)) + 1 ≤ c_end := by
                              dsimp [c_end]; omega
                            have h_sum_s : c_end + 4 * (2 ^ (m2' + 1 + ke2)) + 8 ≤ 2 * (2 ^ M) := by
                              dsimp [c_end]
                              have : 4 * (2 ^ (m2' + 1 + ke2)) ≤ 2 * (2 ^ ke) := by
                                rw [hpow_kes]; omega
                              omega
                            have hmeas_Rs : rMeasure R_s ≤ N := by
                              have hsub1_le : rMeasure sub1 ≤ N := by omega
                              have hl1 := rMeasure_peelZeroR_lt hsub1_nil
                              rw [hsub1_eq] at hsub1_le hl1
                              rw [hp_sub1] at hl1
                              have hl2 := rMeasure_peelZeroR_le (pushZerosR (3 * (m2' + 1))
                                ((.W01, 0) :: sub2))
                              rw [hp_m2] at hl2
                              have hl3 := rMeasure_peelZeroR_le rs2
                              rw [hp_m2_next] at hl3
                              dsimp only [rs2, R_s] at hl1 hl2 hl3 ⊢; omega
                            cases htop_d : rs2 with
                            | nil => exact False.elim (pushZerosR_ne_nil _ hne0_2 htop_d)
                            | cons fd rsd =>
                                unfold okD0011
                                by_cases hmeven : m % 2 = 0
                                · rw [ite_eq_left hmeven]
                                  set j := 3 * (m / 2) + 1
                                  have hp8 : 8 ≤ 2 ^ (j + 2) := by
                                    calc 8 = 2 ^ 3 := rfl
                                      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
                                  have h8c : 8 * c_end ≤ (2 ^ (j + 2)) * c_end :=
                                    Nat.mul_le_mul_right c_end hp8
                                  unfold okBrEp; dsimp only
                                  rw [← htop_d, hp_m2_next, ite_eq_left rfl]
                                  rw [show 2 * M + 1 + 2 * j + 4 = 2 * (M + (j + 2)) + 1 by omega]
                                  rcases all2R_grow_ok N (sub := R_s) hmeas_Rs
                                    (mrgR_pushZerosR _ hm0_2) (ancR_pushZerosR _ hne0_2 ha0_2)
                                      hall_s with
                                    ⟨hA_s, _, _, _⟩
                                  have hev := pow2_succ_mul_even (j + 1) c_end
                                  rw [show j + 1 + 1 = j + 2 by omega] at hev
                                  apply hA_s ((2 ^ (j + 2)) * c_end - 1) (M + (j + 2)) ar har2
                                    (by omega) (by rw [hke_s_eq]; omega) (by omega)
                                    (Or.inr (by rw [hke_s_eq]; omega))
                                  rw [hke_s_eq, show M + (j + 2) = (j + 2) + M by omega,
                                    Nat.pow_add 2 (j + 2) M]
                                  have hmul := mul_le_two_mul3 (P := 2 ^ (j + 2)) h_sum_s
                                  have hleP : 32 * (2 ^ (m2' + 1 + ke2))
                                    ≤ (2 ^ (j + 2)) * (4 * (2 ^ (m2' + 1 + ke2))) := by
                                    have := Nat.mul_le_mul_right (4 * (2 ^ (m2' + 1 + ke2))) hp8;
                                    omega
                                  omega
                                · rw [ite_eq_right hmeven]
                                  set q_odd := 3 * (m / 2) + 4
                                  have h16 : 16 ≤ 2 ^ q_odd := by
                                    calc 16 = 2 ^ 4 := rfl
                                      _ ≤ 2 ^ q_odd := Nat.pow_le_pow_right (by omega) (by omega)
                                  have h16c : 16 * c_end ≤ (2 ^ q_odd) * c_end :=
                                    Nat.mul_le_mul_right c_end h16
                                  rw [show 2 * M + 1 + 3 * m + 5 = 2 * (M + q_odd) + 1 by omega]
                                  unfold okBrNormal
                                  rw [decide_eq_true (by omega), Bool.true_and]
                                  dsimp only
                                  rw [← htop_d, hp_m2_next, ite_eq_left rfl]
                                  have hdr_s_b := dropAll2_lt_bound R_s hall_s
                                  have hdr_s_le : dropAll2 0 R_s + 2
                                    ≤ 2 * (2 ^ (m2' + 1 + ke2)) := by
                                    rw [← hke_s_eq]; split_ifs at hdr_s_b <;> omega
                                  apply okEr_all2R_shortcut 0 ((2 ^ q_odd) * c_end + 1 - 2)
                                    (2 * (M + q_odd) + 1) R_s ar hall_s
                                  rw [okAll2Core_iff]
                                  rw [show (2 * (M + q_odd) + 1 - 1) / 2 = M + q_odd by
                                    omega, hke_s_eq]
                                  refine ⟨⟨by omega, by omega⟩, ?_⟩
                                  rw [show M + q_odd = q_odd + M by omega, Nat.pow_add 2 q_odd M]
                                  have hmul := mul_le_two_mul3 (P := 2 ^ q_odd) h_sum_s
                                  have hleP : 64 * (2 ^ (m2' + 1 + ke2))
                                    ≤ (2 ^ q_odd) * (4 * (2 ^ (m2' + 1 + ke2))) := by
                                    have := Nat.mul_le_mul_right (4 * (2 ^ (m2' + 1 + ke2))) h16;
                                    omega
                                  omega
        have hB : ∀ k c M ar : ℕ,
            2 ≤ ar → 3 ≤ M → k + ke + 1 ≤ M → c % 2 = 1 → 1 ≤ c →
            2 * (2 ^ ke) ≤ c + 3 →
            c + 4 * (2 ^ (k + ke)) ≤ 2 * (2 ^ M) →
            okD0011 k c (2 * M + 1) sub ar = true := by
          intro k c M ar har2 hM3 hkM hcodd hc1 hke_c hhi
          have h3ke_8c : 3 * (2 ^ ke) ≤ 8 * c := by
            by_cases hke1 : ke ≤ 1
            · have hp2 : 2 ^ ke ≤ 2 :=
                calc 2 ^ ke ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hke1
                  _ = 2 := rfl
              omega
            · have hp4 : 4 ≤ 2 ^ ke :=
                calc 4 = 2 ^ 2 := rfl
                  _ ≤ 2 ^ ke := Nat.pow_le_pow_right (by omega) (by omega)
              omega
          unfold okD0011
          by_cases hkeven : k % 2 = 0
          · rw [ite_eq_left hkeven]
            rcases all2R_decomp hm ha hall hsub_nil with
              ⟨m1, sub1, hm1, ha1, hall1, hmeas1, hsub_eq⟩
            rcases all2R_push3m1 m1 hm1 ha1 hall1 with ⟨_, hke_eq, _⟩
            have hke_def : ke = m1 + 1 + kAfterAll2 0 sub1 := by rw [← hke_eq, ← hsub_eq]
            have hm0_1 : MergedRunFrames specR ((.W01, 0) :: sub1) :=
              mergedRunFrames_cons_fixed rfl hm1
            have ha0_1 : AnchoredFrames specR ((.W01, 0) :: sub1) := ancR_nz (t := .W01) (by
              decide) 0 ha1
            have hne0_1 : ((.W01, 0) :: sub1) ≠ [] := fun hc => nomatch hc
            have hp_sub : peelZeroR (pushZerosR (3 * m1 + 1) ((.W01, 0) :: sub1)) =
                (0, pushZerosR (3 * m1) ((.W01, 0) :: sub1)) :=
              peelZeroR_pushZerosR_succ (3 * m1) hm0_1 ha0_1 hne0_1
            rw [hsub_eq]
            cases htop : pushZerosR (3 * m1 + 1) ((.W01, 0) :: sub1) with
            | nil => exact False.elim (pushZerosR_ne_nil _ hne0_1 htop)
            | cons f0 rs0 =>
                unfold okBrEp; dsimp only
                rw [← htop, hp_sub, ite_eq_left rfl]
                set q := k / 2
                rw [show 2 * M + 1 + 2 * (3 * q + 1) + 4 = 2 * (M + 3 * q + 3) + 1 by omega]
                rcases all2R_grow_ok N (sub := sub1) (by omega) hm1 ha1 hall1 with ⟨_, _, _, hC1⟩
                have hp8 : 8 ≤ 2 ^ (3 * q + 1 + 2) := by
                  calc 8 = 2 ^ 3 := rfl
                    _ ≤ 2 ^ (3 * q + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
                have hge8 : 8 ≤ (2 ^ (3 * q + 1 + 2)) * c :=
                  Nat.le_trans hp8 (Nat.le_mul_of_pos_right _ hc1)
                have h8c_le : 8 * c ≤ (2 ^ (3 * q + 1 + 2)) * c := Nat.mul_le_mul_right c hp8
                have h3ke_eq : 3 * (2 ^ ke) = 6 * (2 ^ (m1 + kAfterAll2 0 sub1)) := by
                  rw [hke_def, show m1 + 1 + kAfterAll2 0 sub1 = 1 + (m1 + kAfterAll2 0 sub1) by
                    omega,
                    Nat.pow_add 2 1 (m1 + kAfterAll2 0 sub1)]; ring
                have hc_hi2 : c + 8 * (2 ^ (m1 + kAfterAll2 0 sub1)) ≤ 2 * (2 ^ M) := by
                  have hexp : m1 + 1 + kAfterAll2 0 sub1 ≤ k + ke := by omega
                  have hp_le : 2 ^ (m1 + 1 + kAfterAll2 0 sub1) ≤ 2 ^ (k + ke) :=
                    Nat.pow_le_pow_right (by omega) hexp
                  rw [show m1 + 1 + kAfterAll2 0 sub1 = 1 + (m1 + kAfterAll2 0 sub1) by omega,
                    Nat.pow_add 2 1 (m1 + kAfterAll2 0 sub1)] at hp_le
                  change 2 * (2 ^ (m1 + kAfterAll2 0 sub1)) ≤ 2 ^ (k + ke) at hp_le
                  omega
                apply hC1 m1 ((2 ^ (3 * q + 1 + 2)) * c - 1) (M + 3 * q + 3) ar har2
                  (by omega) (by omega)
                · have hev := pow2_succ_mul_even (3 * q + 2) c
                  rw [show 3 * q + 2 + 1 = 3 * q + 1 + 2 by omega] at hev
                  omega
                · omega
                · rw [show M + 3 * q + 3 = (3 * q + 1 + 2) + M by omega,
                    Nat.pow_add 2 (3 * q + 1 + 2) M]
                  have hp_m1k : 1 ≤ 2 ^ (m1 + kAfterAll2 0 sub1) := Nat.one_le_pow _ 2 (by omega)
                  have h_sum : c + 4 * (2 ^ (m1 + kAfterAll2 0 sub1)) + 4 ≤ 2 * (2 ^ M) := by omega
                  have hmul := mul_le_two_mul3 (P := 2 ^ (3 * q + 1 + 2)) h_sum
                  have hleP : 4 * (2 ^ (m1 + kAfterAll2 0 sub1)) ≤
                      (2 ^ (3 * q + 1 + 2)) * (4 * (2 ^ (m1 + kAfterAll2 0 sub1))) :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  omega
          · rw [ite_eq_right hkeven]
            set q := k / 2
            rw [show 2 * M + 1 + 3 * k + 5 = 2 * (M + 3 * q + 4) + 1 by omega]
            have hp16 : 16 ≤ 2 ^ (3 * q + 4) := by
              calc 16 = 2 ^ 4 := rfl
                _ ≤ 2 ^ (3 * q + 4) := Nat.pow_le_pow_right (by omega) (by omega)
            have h16c_le : 16 * c ≤ (2 ^ (3 * q + 4)) * c := Nat.mul_le_mul_right c hp16
            have hc_hi2 : c + 8 * (2 ^ ke) ≤ 2 * (2 ^ M) := by
              have hexp : 1 + ke ≤ k + ke := by omega
              have hp_le : 2 ^ (1 + ke) ≤ 2 ^ (k + ke) := Nat.pow_le_pow_right (by omega) hexp
              rw [Nat.pow_add 2 1 ke] at hp_le
              change 2 * (2 ^ ke) ≤ 2 ^ (k + ke) at hp_le
              omega
            apply hA ((2 ^ (3 * q + 4)) * c + 1) (M + 3 * q + 4) ar har2 (by omega) (by omega)
            · have hev := pow2_succ_mul_even (3 * q + 3) c
              rw [show 3 * q + 3 + 1 = 3 * q + 4 by omega] at hev
              omega
            · exact Or.inr (by omega)
            · rw [show M + 3 * q + 4 = (3 * q + 4) + M by omega, Nat.pow_add 2 (3 * q + 4) M]
              have hp_ke : 1 ≤ 2 ^ ke := Nat.one_le_pow _ 2 (by omega)
              have h_sum : c + 4 * (2 ^ ke) + 4 ≤ 2 * (2 ^ M) := by omega
              have hmul := mul_le_two_mul3 (P := 2 ^ (3 * q + 4)) h_sum
              have hleP : 4 * (2 ^ ke) ≤ (2 ^ (3 * q + 4)) * (4 * (2 ^ ke)) :=
                Nat.le_mul_of_pos_left _ (by omega)
              omega
        have hT : ∀ k c M ar : ℕ,
            2 ≤ ar → 3 ≤ M → k + ke + 1 ≤ M → c % 2 = 1 →
            4 * (2 ^ ke) ≤ c →
            c + 4 * (2 ^ (k + ke)) + 8 ≤ 2 * (2 ^ M) →
            okT00111 k c (2 * M + 1) sub ar = true := by
          intro k c M ar har2 hM3 hkM hcodd hlo hhi
          have hp_ke : 1 ≤ 2 ^ ke := Nat.one_le_pow _ 2 (by omega)
          have hp_kke : 2 ^ ke ≤ 2 ^ (k + ke) := Nat.pow_le_pow_right (by omega) (by omega)
          have h_sum : c + 4 * (2 ^ ke) + 8 ≤ 2 * (2 ^ M) := by omega
          unfold okT00111
          by_cases hkeven : k % 2 = 0
          · rw [ite_eq_left hkeven]
            set j := 3 * (k / 2) + 1
            have hp4 : 4 ≤ 2 ^ (j + 1) := by
              calc 4 = 2 ^ 2 := rfl
                _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h4c : 4 * c ≤ (2 ^ (j + 1)) * c := Nat.mul_le_mul_right c hp4
            rcases okErEp_drain_to_d0011 sub 0 j c M ar hm ha hall
              (by dsimp only [ke] at *; omega) (by dsimp only [ke] at *; omega) with
              ⟨k_end, R_end, hm_e, ha_e, hall_e, hmeas_e, hke_e, hd_eq⟩
            rw [ite_eq_right hsub_nil] at hmeas_e
            rw [hd_eq]
            rcases all2R_grow_ok N (sub := R_end) (by omega) hm_e ha_e hall_e with
              ⟨_, hB_e, _, _⟩
            have hpow_end : 2 ^ (k_end + kAfterAll2 0 R_end) ≤ 2 ^ ke :=
              Nat.pow_le_pow_right (by omega) hke_e
            have hk_le : 2 ^ k_end ≤ 2 ^ ke :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hke_r_le : 2 ^ kAfterAll2 0 R_end ≤ 2 ^ ke :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hev := pow2_succ_mul_even j c
            apply hB_e k_end ((2 ^ (j + 1)) * c + 3 - 8 * (2 ^ k_end)) (M + j + 1) ar har2
              (by omega) (by dsimp only [ke] at *; omega) (by omega) (by omega) (by omega)
            rw [show M + j + 1 = (j + 1) + M by omega, Nat.pow_add 2 (j + 1) M]
            have hmul := mul_le_two_mul3 (P := 2 ^ (j + 1)) h_sum
            have hleP : 16 * (2 ^ ke) ≤ (2 ^ (j + 1)) * (4 * (2 ^ ke)) := by
              have := Nat.mul_le_mul_right (4 * (2 ^ ke)) hp4; omega
            omega
          · rw [ite_eq_right hkeven]
            set q_odd := 3 * (k / 2) + 4
            have h16 : 16 ≤ 2 ^ q_odd := by
              calc 16 = 2 ^ 4 := rfl
                _ ≤ 2 ^ q_odd := Nat.pow_le_pow_right (by omega) (by omega)
            have h16c : 16 * c ≤ (2 ^ q_odd) * c := Nat.mul_le_mul_right c h16
            have hdr_b := dropAll2_lt_bound sub hall
            have hdr_le : dr + 2 ≤ 2 * (2 ^ ke) := by
              rw [ite_eq_right hsub_nil] at hdr_b; dsimp only [dr, ke]; omega
            rw [show 2 * M + 1 + 3 * k + 5 = 2 * (M + q_odd) + 1 by omega]
            apply okEr_all2R_shortcut 0 ((2 ^ q_odd) * c + 1) (2 * (M + q_odd) + 1) sub ar hall
            rw [okAll2Core_iff]
            rw [show (2 * (M + q_odd) + 1 - 1) / 2 = M + q_odd by omega]
            refine ⟨⟨by dsimp only [ke] at *; omega, by dsimp only [dr] at *; omega⟩, ?_⟩
            rw [show M + q_odd = q_odd + M by omega, Nat.pow_add 2 q_odd M]
            have hmul := mul_le_two_mul3 (P := 2 ^ q_odd) h_sum
            have hleP : 64 * (2 ^ ke) ≤ (2 ^ q_odd) * (4 * (2 ^ ke)) := by
              have := Nat.mul_le_mul_right (4 * (2 ^ ke)) h16; omega
            dsimp only [ke, dr] at *; omega
        refine ⟨hA, hB, hT, ?_⟩
        intro m c M ar har2 hM3 hmM hcodd hlo hhi
        cases m with
        | zero =>
            simp only [Nat.mul_zero, pushZerosR, Nat.zero_add] at hlo hhi ⊢
            unfold okBrNormal
            have hp_ke : 1 ≤ 2 ^ ke := Nat.one_le_pow _ 2 (by omega)
            rw [decide_eq_true (show 3 ≤ c by omega), Bool.true_and]
            dsimp [peelZeroR]
            rw [show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by omega]
            apply hA (2 * c - 3) (M + 1) ar har2 (by omega) (by omega) (by omega)
              (Or.inr (by omega))
            rw [Nat.pow_succ]; omega
        | succ m' =>
            have hp_m' : 1 ≤ 2 ^ m' := Nat.one_le_pow _ 2 (by omega)
            have hp_ke : 1 ≤ 2 ^ ke := Nat.one_le_pow _ 2 (by omega)
            have hpow_mk : 2 ^ (m' + 1 + ke) = 2 * (2 ^ m') * (2 ^ ke) := by
              rw [show m' + 1 + ke = 1 + m' + ke by omega,
                Nat.pow_add 2 (1 + m') ke, Nat.pow_add 2 1 m']
            have hpow_mk0 : 2 ^ (m' + ke) = (2 ^ m') * (2 ^ ke) := Nat.pow_add 2 m' ke
            have hm'_le_p : 2 ^ m' ≤ (2 ^ m') * (2 ^ ke) := Nat.le_mul_of_pos_right _ hp_ke
            have hke_le_p : 2 ^ ke ≤ (2 ^ m') * (2 ^ ke) := Nat.le_mul_of_pos_left _ hp_m'
            have h12m_le : 12 * (2 ^ m') ≤ 6 * (2 ^ (m' + 1 + ke)) := by
              rw [hpow_mk, mul_assoc 2]; omega
            have h2mk_eq : 2 * (2 ^ (m' + ke)) = 2 ^ (m' + 1 + ke) := by
              rw [hpow_mk, hpow_mk0]; ring
            have hke_sum : 8 * (2 ^ m') + 2 * (2 ^ ke) ≤ 6 * (2 ^ (m' + 1 + ke)) + 4 := by
              rw [hpow_mk, mul_assoc 2]; omega
            have hm0_w : MergedRunFrames specR ((.W01, 0) :: sub) :=
              mergedRunFrames_cons_fixed rfl hm
            have ha0_w : AnchoredFrames specR ((.W01, 0) :: sub) := ancR_nz (t := .W01) (by
              decide) 0 ha
            have hne0_w : ((.W01, 0) :: sub) ≠ [] := fun hc => nomatch hc
            have hp_top : peelZeroR (pushZerosR (3 * (m' + 1)) ((.W01, 0) :: sub)) =
                (0, pushZerosR (3 * m' + 2) ((.W01, 0) :: sub)) := by
              rw [show 3 * (m' + 1) = (3 * m' + 2) + 1 by omega]
              exact peelZeroR_pushZerosR_succ (3 * m' + 2) hm0_w ha0_w hne0_w
            cases htop : pushZerosR (3 * (m' + 1)) ((.W01, 0) :: sub) with
            | nil => exact False.elim (pushZerosR_ne_nil _ hne0_w htop)
            | cons f0 rs0 =>
                unfold okBrNormal
                rw [decide_eq_true (show 3 ≤ c by omega), Bool.true_and]
                dsimp only
                rw [← htop, hp_top, ite_eq_left rfl]
                have hd := okEr_3k2_w01_to_d0011 m' (c - 2) M ar sub hm ha
                  (by omega) (by omega) (by omega)
                rw [hd, show c - 2 + 4 = c + 2 by omega]
                exact hB m' (c + 2 - 8 * (2 ^ m')) M ar har2 hM3 (by omega) (by omega)
                  (by omega) (by omega) (by omega)

private theorem all2R_hit_ok {d0 : ℕ} {rest : List (TokR × ℕ)} (k c M : ℕ)
    (hm : MergedRunFrames specR ((.Z00, d0) :: rest))
    (ha : AnchoredFrames specR ((.Z00, d0) :: rest))
    (hall : all2R ((.Z00, d0) :: rest) = true)
    (hM3 : 3 ≤ M)
    (hkeM : kAfterAll2 k ((.Z00, d0) :: rest) + 1 ≤ M)
    (hc13 : c = 1 ∨ c = 3) :
    let Rs1 := (peelZeroR rest).2
    okClXs c (2 * M + 1) (pushZerosR (3 * k + 2) ((.W01, 0) :: Rs1)) 2 = true := by
  rcases all2R_z00_peel_props k hm ha hall with
    ⟨_, _, hm_Rs1, ha_Rs1, hall_Rs1, hke1_pos, hall_af, hke_af, _⟩
  set Rs1 := (peelZeroR rest).2
  set R_af := pushZerosR (3 * k + 1) ((.W01, 0) :: Rs1)
  rcases all2R_push3m1 k hm_Rs1 ha_Rs1 hall_Rs1 with ⟨_, hke_af_split, _⟩
  have hm0 : MergedRunFrames specR ((.W01, 0) :: Rs1) := mergedRunFrames_cons_fixed rfl hm_Rs1
  have ha0 : AnchoredFrames specR ((.W01, 0) :: Rs1) := ancR_nz (t := .W01) (by decide) 0 ha_Rs1
  have hne0 : ((.W01, 0) :: Rs1) ≠ [] := fun hc => nomatch hc
  have hp_cl : peelZeroR (pushZerosR (3 * k + 2) ((.W01, 0) :: Rs1)) = (0, R_af) := by
    rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
    exact peelZeroR_pushZerosR_succ (3 * k + 1) hm0 ha0 hne0
  dsimp only
  cases hcl : pushZerosR (3 * k + 2) ((.W01, 0) :: Rs1) with
  | nil => exact False.elim (pushZerosR_ne_nil _ hne0 hcl)
  | cons f_cl rs_cl =>
      unfold okClXs; dsimp only
      rw [← hcl, hp_cl]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      rcases hc13 with rfl | rfl
      · simp only [↓reduceIte]
        rw [show (2 * M + 1 - 3) / 2 + 1 = M by omega]
        set ke1 := kAfterAll2 0 Rs1
        have hke_in_eq : kAfterAll2 k ((.Z00, d0) :: rest) = k + 1 + ke1 := by
          rw [← hke_af]; exact hke_af_split
        rw [hke_in_eq] at hkeM
        have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
        have hp_ke1 : 2 ≤ 2 ^ ke1 := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ ke1 := Nat.pow_le_pow_right (by omega) hke1_pos
        have h2M_ge : 4 * (2 ^ k) * (2 ^ ke1) ≤ 2 ^ M := by
          have hexp : 2 + k + ke1 ≤ M := by omega
          calc 4 * (2 ^ k) * (2 ^ ke1) = 2 ^ (2 + k + ke1) := by
                rw [Nat.pow_add 2 (2 + k) ke1, Nat.pow_add 2 2 k]
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hexp
        have h8k_le : 8 * (2 ^ k) ≤ 2 ^ M := by nlinarith
        have h_ke1_sum : 8 * (2 ^ k) + 2 * (2 ^ ke1) ≤ 4 * (2 ^ k) * (2 ^ ke1) + 6 := by nlinarith
        have hevM := pow2_succ_even (M - 1)
        rw [show M - 1 + 1 = M by omega] at hevM
        have hd := okEr_3k2_w01_to_d0011 k (2 ^ M - 1) M 2 Rs1 hm_Rs1 ha_Rs1
          (by omega) (by omega) (by omega)
        rw [hd, show 2 ^ M - 1 + 4 = 2 ^ M + 3 by omega]
        rcases all2R_grow_ok (rMeasure Rs1) le_rfl hm_Rs1 ha_Rs1 hall_Rs1 with ⟨_, hB_Rs1, _, _⟩
        dsimp only [ke1] at *
        have hpow_kke1 : 2 ^ (k + kAfterAll2 0 Rs1) = (2 ^ k) * (2 ^ kAfterAll2 0 Rs1) :=
          Nat.pow_add 2 k (kAfterAll2 0 Rs1)
        have h4kke1_le : 4 * (2 ^ (k + kAfterAll2 0 Rs1)) ≤ 2 ^ M := by rw [hpow_kke1]; nlinarith
        exact hB_Rs1 k (2 ^ M + 3 - 8 * (2 ^ k)) M 2 le_rfl hM3 (by omega)
          (by omega) (by omega) (by omega) (by omega)
      · simp only [show (3 = 1) = False by decide, ↓reduceIte]
        rw [show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega,
          show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by omega]
        have hm_af := mrgR_pushZerosR (3 * k + 1) hm0
        have ha_af := ancR_pushZerosR (3 * k + 1) hne0 ha0
        rcases all2R_grow_ok (rMeasure R_af) le_rfl hm_af ha_af hall_af with ⟨hA_af, _, _, _⟩
        have h2M_ge : 2 * (2 ^ kAfterAll2 0 R_af) ≤ 2 ^ M := by
          have hexp : 1 + kAfterAll2 0 R_af ≤ M := by omega
          calc 2 * (2 ^ kAfterAll2 0 R_af) = 2 ^ (1 + kAfterAll2 0 R_af) := by
                rw [Nat.pow_add 2 1 (kAfterAll2 0 R_af)]
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hexp
        have hp_af : 1 ≤ 2 ^ kAfterAll2 0 R_af := Nat.one_le_pow _ 2 (by omega)
        have hev := pow2_succ_even M
        apply hA_af (2 ^ (M + 1) - 1) (M + 1) 2 le_rfl (by omega) (by omega) (by omega)
        · by_cases hMeq : M = 1 + kAfterAll2 0 R_af
          · left
            rw [hMeq, show 1 + kAfterAll2 0 R_af + 1 = 2 + kAfterAll2 0 R_af by omega,
              Nat.pow_add 2 2 (kAfterAll2 0 R_af)]
            omega
          · right
            have hMge : 2 + kAfterAll2 0 R_af ≤ M := by omega
            have h4M : 4 * (2 ^ kAfterAll2 0 R_af) ≤ 2 ^ M := by
              calc 4 * (2 ^ kAfterAll2 0 R_af) = 2 ^ (2 + kAfterAll2 0 R_af) := by
                    rw [Nat.pow_add 2 2 (kAfterAll2 0 R_af)]
                _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hMge
            rw [Nat.pow_succ]; omega
        · rw [Nat.pow_succ]; omega

private theorem all2R_descent_ok :
    ∀ (c : ℕ) (R : List (TokR × ℕ)) {k M : ℕ},
      MergedRunFrames specR R →
      AnchoredFrames specR R →
      all2R R = true →
      3 ≤ M →
      kAfterAll2 k R + 1 ≤ M →
      c % 2 = 1 →
      1 ≤ c →
      c ≤ dropAll2 k R →
      okEr k c (2 * M + 1) R 3 = true
  | c, [], _, _, _, _, _, _, _, _, hc1, hc_le => by
      simp [dropAll2] at hc_le; omega
  | c, (.W001, d0) :: rest, k, M, hm, ha, hall, hM3, hkeM, hcodd, hc1, hc_le => by
      dsimp [all2R] at hall
      dsimp [kAfterAll2] at hkeM
      dsimp [dropAll2] at hc_le
      unfold okEr
      exact all2R_descent_ok c rest (mergedRunFrames_tail hm) (anchoredFrames_tail ha)
        hall hM3 hkeM hcodd hc1 hc_le
  | c, (.Z00, d0) :: rest, k, M, hm, ha, hall, hM3, hkeM, hcodd, hc1, hc_le => by
      rcases all2R_z00_peel_props k hm ha hall with
        ⟨hne_rest, hp0_rest, hm_Rs1, ha_Rs1, hall_Rs1, _, hall_af, hke_af, hdr_af⟩
      have hke_ge : k + 2 ≤ kAfterAll2 k ((.Z00, d0) :: rest) := by
        rcases all2R_push3m1 k hm_Rs1 ha_Rs1 hall_Rs1 with ⟨_, hke_split, _⟩
        omega
      cases hrest : rest with
      | nil => exact absurd hrest hne_rest
      | cons g gs =>
          have hdr_not_lt : ¬(dropAll2 k ((.Z00, d0) :: g :: gs) < c) := by
            rw [← hrest]; omega
          by_cases hc13 : c = 1 ∨ c = 3
          · have hhit := all2R_hit_ok k c M hm ha hall hM3 hkeM hc13
            dsimp only at hhit
            unfold okEr; dsimp only
            have h13_b : (c = 1 || c = 3) = true := by
              rcases hc13 with rfl | rfl <;> rfl
            simp only [decide_eq_false hdr_not_lt, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              h13_b]
            rw [ite_eq_left (by decide), ← hrest, hp0_rest, ite_eq_left rfl]
            exact hhit
          · have hc5 : 5 ≤ c := by omega
            unfold okEr; dsimp only
            have h13_f : (c = 1 || c = 3) = false := by simp; omega
            have hcond : (decide (5 ≤ c) && decide (2 * k + 3 ≤ 2 * M + 1)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc5, by omega⟩
            simp only [decide_eq_false hdr_not_lt, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              h13_f, hcond]
            rw [← hrest, hp0_rest, ite_eq_left rfl]
            have hm0 : MergedRunFrames specR ((.W01, 0) :: (peelZeroR rest).2) :=
              mergedRunFrames_cons_fixed rfl hm_Rs1
            have ha0 : AnchoredFrames specR ((.W01, 0) :: (peelZeroR rest).2) :=
              ancR_nz (t := .W01) (by decide) 0 ha_Rs1
            have hne0 : ((.W01, 0) :: (peelZeroR rest).2) ≠ [] := fun hc => nomatch hc
            exact all2R_descent_ok (c - 4) (pushZerosR (3 * k + 1)
              ((.W01, 0) :: (peelZeroR rest).2))
              (mrgR_pushZerosR _ hm0) (ancR_pushZerosR _ hne0 ha0) hall_af hM3
              (by omega) (by omega) (by omega) (by omega)
  | _, (.W01, _) :: _, _, _, _, _, hall, _, _, _, _, _ => nomatch hall
  | _, (.D011, _) :: _, _, _, _, _, hall, _, _, _, _, _ => nomatch hall
  | _, (.D0011, _) :: _, _, _, _, _, hall, _, _, _, _, _ => nomatch hall
  | _, (.T0111, _) :: _, _, _, _, _, hall, _, _, _, _, _ => nomatch hall
  | _, (.T00111, _) :: _, _, _, _, _, hall, _, _, _, _, _ => nomatch hall
termination_by c R => (c, R.length)
decreasing_by
  · simp_wf; exact Prod.Lex.right _ (by omega)
  · simp_wf; exact Prod.Lex.left _ _ (by omega)

private theorem empty_R_bounce {k c b : ℕ}
    (hb_odd : b % 2 = 1) (hb7 : 7 ≤ b)
    (hc_odd : c % 2 = 1) (_hc1 : 1 ≤ c)
    (hok : okAll2Core k c b [] = true) :
    okClXs c b (pushZerosR (3 * k + 2) [(.W01, 0)]) 3 = true := by
  set M := (b - 1) / 2
  have hb_eq : b = 2 * M + 1 := by omega
  have hM3 : 3 ≤ M := by omega
  rw [okAll2Core_iff] at hok
  simp only [kAfterAll2, dropAll2] at hok
  rcases hok with ⟨⟨hk_b, _⟩, hc_hi⟩
  have hk2_M : k + 2 ≤ M := by
    by_cases hkM1 : M ≤ k + 1
    · have hMeq : M = k + 1 := by omega
      rw [show (b - 1) / 2 = M from rfl, hMeq, Nat.pow_succ] at hc_hi
      omega
    · omega
  have hp_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by omega)
  have hm0_w : MergedRunFrames specR [(.W01, 0)] := fun _ => rfl
  have ha0_w : AnchoredFrames specR [(.W01, 0)] := ancR_nz (t := .W01) (by decide) 0 trivial
  have hne0_w : ([(.W01, 0)] : List (TokR × ℕ)) ≠ [] := fun hc => nomatch hc
  set Rp := pushZerosR (3 * k + 1) [(.W01, 0)]
  have hp_cl : peelZeroR (pushZerosR (3 * k + 2) [(.W01, 0)]) = (0, Rp) := by
    rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
    exact peelZeroR_pushZerosR_succ (3 * k + 1) hm0_w ha0_w hne0_w
  rw [hb_eq]
  cases hcl : pushZerosR (3 * k + 2) [(.W01, 0)] with
  | nil => exact False.elim (pushZerosR_ne_nil _ hne0_w hcl)
  | cons f_cl rs_cl =>
      unfold okClXs; dsimp only
      rw [← hcl, hp_cl]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hc_eq1 : c = 1
      · rw [ite_eq_left hc_eq1]
        rw [show (2 * M + 1 - 3) / 2 + 1 = M by omega]
        by_cases hMk2 : M = k + 2
        · have hrew1 : pushZerosR (3 * k + 2) [(.W01, 0)] =
              pushZerosR (3 * k) [(.Z00, 0), (.W01, 0)] := by
            dsimp [pushZerosR]
            have hq : (3 * k + 2) / 2 = (3 * k) / 2 + 1 := by omega
            have hmod : (3 * k + 2) % 2 = (3 * k) % 2 := by omega
            rw [hq, hmod]
            by_cases hodd : (3 * k) % 2 = 1
            · rw [ite_eq_left hodd, ite_eq_left hodd]; dsimp [bumpZeroR]; rw [prependZ00_snoc]; rfl
            · rw [ite_eq_right hodd, ite_eq_right hodd]; rw [prependZ00_snoc]; rfl
          rw [hrew1]
          have hm_zw : MergedRunFrames specR [(.Z00, 0), (.W01, 0)] :=
            mergedRunFrames_cons_fixed rfl hm0_w
          have ha_zw : AnchoredFrames specR [(.Z00, 0), (.W01, 0)] :=
            anchoredFrames_cons_of_ne_nil (TokR.Z00, 0) hne0_w ha0_w
          have h2M_eq : 2 ^ M = 4 * (2 ^ k) := by
            rw [hMk2, show k + 2 = 2 + k by omega, Nat.pow_add 2 2 k]
          have hevM := pow2_succ_even (M - 1)
          rw [show M - 1 + 1 = M by omega] at hevM
          have hdr1 := okEr_drain_3k k 0 (2 ^ M - 1) (2 * M + 1)
            [(.Z00, 0), (.W01, 0)] 3 hm_zw ha_zw (fun hc => nomatch hc)
            (all2R_3k_z00_w01 [] trivial trivial) (fun _ _ hc => nomatch hc)
            (by simp only [Nat.pow_zero]; omega) (by omega) (by omega)
          rw [hdr1, Nat.zero_add, show 2 ^ M - 1 - 4 * (2 ^ 0) * (2 ^ k - 1) = 3 by
            simp only [Nat.pow_zero]; omega]
          unfold okEr; dsimp only
          simp only [all2R, peelZeroR, Bool.false_and, Bool.false_eq_true, Bool.or_true,
            decide_true, ↓reduceIte, one_ne_zero]
          have hm_d011 : MergedRunFrames specR [(.D011, 0)] := fun _ => rfl
          have ha_d011 : AnchoredFrames specR [(.D011, 0)] := ancR_nz (t := .D011) (by
            decide) 0 trivial
          have hne_d011 : ([(.D011, 0)] : List (TokR × ℕ)) ≠ [] := fun hc => nomatch hc
          have hp_d1 : peelZeroR (pushZerosR (3 * k + 2) [(.D011, 0)]) =
              (0, pushZerosR (3 * k + 1) [(.D011, 0)]) := by
            rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
            exact peelZeroR_pushZerosR_succ (3 * k + 1) hm_d011 ha_d011 hne_d011
          have hp_d2 : peelZeroR (pushZerosR (3 * k + 1) [(.D011, 0)]) =
              (0, pushZerosR (3 * k) [(.D011, 0)]) := by
            rw [show 3 * k + 1 = (3 * k) + 1 by omega]
            exact peelZeroR_pushZerosR_succ (3 * k) hm_d011 ha_d011 hne_d011
          cases hd1 : pushZerosR (3 * k + 2) [(.D011, 0)] with
          | nil => exact False.elim (pushZerosR_ne_nil _ hne_d011 hd1)
          | cons fd1 rsd1 =>
              unfold okClXs; dsimp only
              rw [← hd1, hp_d1]
              simp only [ne_eq, not_true_eq_false, ↓reduceIte, show (3 = 1) = False by decide]
              rw [show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega]
              cases hd2 : pushZerosR (3 * k + 1) [(.D011, 0)] with
              | nil => exact False.elim (pushZerosR_ne_nil _ hne_d011 hd2)
              | cons fd2 rsd2 =>
                  unfold okBrNormal
                  rw [decide_eq_true (show 3 ≤ 2 ^ (M + 1) - 1 by rw [Nat.pow_succ]; omega),
                    Bool.true_and]
                  dsimp only
                  rw [← hd2, hp_d2, ite_eq_left rfl]
                  have h2M1 : 2 ^ (M + 1) = 8 * (2 ^ k) := by rw [Nat.pow_succ, h2M_eq]; ring
                  have hevM1 := pow2_succ_even M
                  have hdr_d := okEr_drain_3k k 0 (2 ^ (M + 1) - 1 - 2) (2 * M + 1 + 2)
                    [(.D011, 0)] 2 hm_d011 ha_d011 hne_d011 all2R_3k_d011
                    (fun _ _ hc => nomatch hc)
                    (by simp only [Nat.pow_zero]; omega) (by omega) (by omega)
                  rw [hdr_d]; unfold okEr; rfl
        · have hk3_M : k + 3 ≤ M := by omega
          have h2M_8k : 8 * (2 ^ k) ≤ 2 ^ M := by
            calc 8 * (2 ^ k) = 2 ^ (k + 3) := by rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k]
              _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hk3_M
          have hevM := pow2_succ_even (M - 1)
          rw [show M - 1 + 1 = M by omega] at hevM
          have hd := okEr_3k2_w01_to_d0011 k (2 ^ M - 1) M 3 [] trivial trivial
            (by omega) (by omega) (by omega)
          rw [hd, show 2 ^ M - 1 + 4 = 2 ^ M + 3 by omega]
          exact okD0011_nil_ok k (2 ^ M + 3 - 8 * (2 ^ k)) M 3 hM3 (by omega)
            (by omega) (by omega) (by omega)
      · rw [ite_eq_right hc_eq1]
        rcases all2R_push3m1 k (sub := []) trivial trivial rfl with ⟨hall_Rp, hke_Rp, hdr_Rp⟩
        have hke_Rp_eq : kAfterAll2 0 Rp = k + 1 := by simpa [kAfterAll2] using hke_Rp
        have hdr_Rp_eq : dropAll2 0 Rp = 4 * (2 ^ k - 1) := by simpa [dropAll2] using hdr_Rp
        have hm_Rp := mrgR_pushZerosR (3 * k + 1) hm0_w
        have ha_Rp := ancR_pushZerosR (3 * k + 1) hne0_w ha0_w
        by_cases hc_eq3 : c = 3
        · rw [ite_eq_left hc_eq3]
          rw [show (2 * M + 1 - 5) / 2 + 3 = M + 1 by omega,
            show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by omega]
          rcases all2R_grow_ok (rMeasure Rp) le_rfl hm_Rp ha_Rp hall_Rp with ⟨hA_Rp, _, _, _⟩
          have hev := pow2_succ_even M
          have hpM1 : 2 ≤ 2 ^ (M + 1) := by
            rw [Nat.pow_succ]
            have : 1 ≤ 2 ^ M := Nat.one_le_pow _ 2 (by omega)
            omega
          have h8k_M1 : 8 * (2 ^ k) ≤ 2 ^ (M + 1) := by
            calc 8 * (2 ^ k) = 2 ^ (k + 3) := by rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k]
              _ ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          apply hA_Rp (2 ^ (M + 1) - 1) (M + 1) 3 (by decide) (by omega) (by omega) (by omega)
          · by_cases hMk2 : M = k + 2
            · left
              rw [hke_Rp_eq, hMk2, show k + 2 + 1 = 2 + (k + 1) by omega, Nat.pow_add 2 2 (k + 1)]
              omega
            · right
              have hk3 : k + 3 ≤ M := by omega
              have h8k : 8 * (2 ^ k) ≤ 2 ^ M := by
                calc
                  8 * (2 ^ k) = 2 ^ (k + 3) := by
                    rw [show k + 3 = 3 + k by omega, Nat.pow_add 2 3 k]
                  _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hk3
              rw [hke_Rp_eq, Nat.pow_succ, Nat.pow_succ]; omega
          · rw [hke_Rp_eq, hdr_Rp_eq, show k + 1 = 1 + k by omega, Nat.pow_add 2 1 k]; omega
        · rw [ite_eq_right hc_eq3]
          have hc5 : 5 ≤ c := by omega
          rw [ite_eq_left hc5]
          by_cases hdr_lt : dropAll2 0 Rp < c - 4
          · apply okEr_all2R_shortcut 0 (c - 4) (2 * M + 1) Rp 3 hall_Rp
            rw [okAll2Core_iff, show (2 * M + 1 - 1) / 2 = M by omega]
            rw [hdr_Rp_eq] at hdr_lt
            rw [hke_Rp_eq, hdr_Rp_eq]
            refine ⟨⟨by omega, hdr_lt⟩, ?_⟩
            rw [show (b - 1) / 2 = M from rfl] at hc_hi
            rw [Nat.pow_succ]; omega
          · exact all2R_descent_ok (c - 4) Rp hm_Rp ha_Rp hall_Rp hM3
              (by omega) (by omega) (by omega) (by omega)

private theorem fr_617_alg {d0 : ℕ} {xs : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hd0 : d0 % 3 = 2)
    (hm_xs : MergedRunFrames specL xs)
    (hv_xs : validSlStruct xs = true)
    (hmR : MergedRunFrames specR R)
    (haR : AnchoredFrames specR R)
    (hok : okFr (d0 / 3) (compSl xs) (stackBitLen specL xs) R 3 = true) :
    (peelZeroR R).1 = 0 ∧
    (((peelZeroR (peelZeroR R).2).1 = 0 ∧
        okClXs (compSl xs) (stackBitLen specL xs) (pushZerosR (d0 + 1)
          ((.W01, 0) :: (peelZeroR (peelZeroR R).2).2)) 3 = true) ∨
     ((peelZeroR (peelZeroR R).2).1 = 1 ∧
        okClXs (compSl xs) (stackBitLen specL xs) (pushZerosR (d0 + 1)
          ((.D011, 0) :: (peelZeroR (peelZeroR R).2).2)) 3 = true) ∨
     ((peelZeroR (peelZeroR R).2).1 = 2 ∧
        okClXs (compSl xs) (stackBitLen specL xs) (pushZerosR (d0 + 1)
          ((.T0111, 0) :: (peelZeroR (peelZeroR R).2).2)) 3 = true)) := by
  set k := d0 / 3
  have hd0_eq : 3 * k + 2 = d0 := by omega
  have hd0_1 : 3 * k + 3 = d0 + 1 := by omega
  rcases validSlStruct_props hm_xs hv_xs with ⟨_, _, hc_odd, hc1, _⟩
  unfold okFr at hok
  cases R with
  | nil =>
      rw [ite_eq_left (by decide), hd0_1] at hok
      exact ⟨rfl, Or.inl ⟨rfl, okClXs_mono _ _ _ (by omega) hok⟩⟩
  | cons f rs =>
      dsimp only at hok
      by_cases hp1 : (peelZeroR (f :: rs)).1 = 0
      · simp only [hp1, ne_eq, not_true_eq_false, ↓reduceIte] at hok
        refine ⟨hp1, ?_⟩
        cases hp12 : (peelZeroR (f :: rs)).2 with
        | nil => simp only [hp12, ↓reduceIte] at hok; nomatch hok
        | cons g gs =>
            simp only [hp12, reduceCtorEq, ↓reduceIte] at hok ⊢
            have hm_gs : MergedRunFrames specR (g :: gs) := by
              rw [← hp12]; exact mrgR_peelZeroR hmR
            have ha_gs : AnchoredFrames specR (g :: gs) := by
              rw [← hp12]; exact ancR_peelZeroR haR
            have hm_rs2 := mrgR_peelZeroR hm_gs
            have ha_rs2 := ancR_peelZeroR ha_gs
            by_cases hc13 : (compSl xs = 1 || compSl xs = 3) = true
            · simp only [hc13, ↓reduceIte, show (1 ≤ 3) = True by decide] at hok
              rw [hd0_1] at hok
              by_cases h0 : (peelZeroR (g :: gs)).1 = 0
              · rw [ite_eq_left h0] at hok; exact Or.inl ⟨h0, okClXs_mono _ _ _ (by omega) hok⟩
              · rw [ite_eq_right h0] at hok
                by_cases h1 : (peelZeroR (g :: gs)).1 = 1
                · rw [ite_eq_left h1] at hok; exact Or.inr (Or.inl ⟨h1, okClXs_mono _ _ _ (by
                    omega) hok⟩)
                · rw [ite_eq_right h1] at hok
                  by_cases h2 : (peelZeroR (g :: gs)).1 = 2
                  · rw [ite_eq_left h2] at hok; exact Or.inr (Or.inr ⟨h2, okClXs_mono _ _ _ (by
                      omega) hok⟩)
                  · rw [ite_eq_right h2] at hok; nomatch hok
            · rw [ite_eq_right hc13] at hok
              have hc5 : 5 ≤ compSl xs := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc13; omega
              by_cases h5 : (decide (5 ≤ compSl xs) && decide (2 * k + 3 ≤ stackBitLen specL xs))
                = true
              · rw [ite_eq_left h5] at hok
                rw [hd0_eq] at hok
                have wrap_cl : ∀ tok : TokR, tok ≠ .Z00 → specR.stride tok = 0 →
                    okEr 0 (compSl xs - 4) (stackBitLen specL xs)
                      (pushZerosR d0 ((tok, 0) :: (peelZeroR (g :: gs)).2)) 3 = true →
                    okClXs (compSl xs) (stackBitLen specL xs)
                      (pushZerosR (d0 + 1) ((tok, 0) :: (peelZeroR (g :: gs)).2)) 3 = true := by
                  intro tok hnz hst her
                  have hm0 : MergedRunFrames specR ((tok, 0) :: (peelZeroR (g :: gs)).2) :=
                    mergedRunFrames_cons_fixed hst hm_rs2
                  have ha0 : AnchoredFrames specR ((tok, 0) :: (peelZeroR (g :: gs)).2) :=
                    ancR_nz hnz 0 ha_rs2
                  have hne0 : ((tok, 0) :: (peelZeroR (g :: gs)).2) ≠ [] := fun hc => nomatch hc
                  have hp_cl := peelZeroR_pushZerosR_succ d0 hm0 ha0 hne0
                  cases hcl : pushZerosR (d0 + 1) ((tok, 0) :: (peelZeroR (g :: gs)).2) with
                  | nil => exact False.elim (pushZerosR_ne_nil _ hne0 hcl)
                  | cons _ _ =>
                      unfold okClXs; dsimp only
                      rw [← hcl, hp_cl]
                      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc5]
                      exact her
                by_cases h0 : (peelZeroR (g :: gs)).1 = 0
                · rw [ite_eq_left h0] at hok
                  exact Or.inl ⟨h0, wrap_cl .W01 (by decide) rfl hok⟩
                · rw [ite_eq_right h0] at hok
                  by_cases h1 : (peelZeroR (g :: gs)).1 = 1
                  · rw [ite_eq_left h1] at hok
                    exact Or.inr (Or.inl ⟨h1, wrap_cl .D011 (by decide) rfl hok⟩)
                  · rw [ite_eq_right h1] at hok
                    by_cases h2 : (peelZeroR (g :: gs)).1 = 2
                    · rw [ite_eq_left h2] at hok
                      exact Or.inr (Or.inr ⟨h2, wrap_cl .T0111 (by decide) rfl hok⟩)
                    · rw [ite_eq_right h2] at hok; nomatch hok
              · rw [ite_eq_right h5] at hok; nomatch hok
      · simp only [hp1, ne_eq, not_false_eq_true, ↓reduceIte] at hok; nomatch hok

private theorem z00_step_ok {k c b d0 : ℕ} {rest : List (TokR × ℕ)}
    (hm : MergedRunFrames specR ((.Z00, d0) :: rest))
    (ha : AnchoredFrames specR ((.Z00, d0) :: rest))
    (hb_odd : b % 2 = 1) (hb7 : 7 ≤ b)
    (hc_odd : c % 2 = 1) (_hc1 : 1 ≤ c)
    (hok : okEr k c b ((.Z00, d0) :: rest) 3 = true) :
    rest ≠ [] ∧
    (((peelZeroR rest).1 = 0 ∧
        okClXs c b (pushZerosR (3 * k + 2) ((.W01, 0) :: (peelZeroR rest).2)) 3 = true) ∨
     ((peelZeroR rest).1 = 1 ∧
        okClXs c b (pushZerosR (3 * k + 2) ((.D011, 0) :: (peelZeroR rest).2)) 3 = true) ∨
     ((peelZeroR rest).1 = 2 ∧
        okClXs c b (pushZerosR (3 * k + 2) ((.T0111, 0) :: (peelZeroR rest).2)) 3 = true)) := by
  set M := (b - 1) / 2
  have hb_eq : b = 2 * M + 1 := by omega
  have hM3 : 3 ≤ M := by omega
  cases rest with
  | nil => unfold okEr at hok; nomatch hok
  | cons g gs =>
      refine ⟨(fun hc => nomatch hc), ?_⟩
      unfold okEr at hok; dsimp only at hok
      by_cases hshort : (all2R ((.Z00, d0) :: g :: gs) && decide (dropAll2 k ((.Z00, d0) :: g :: gs)
        < c)) = true
      · rw [ite_eq_left hshort] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hshort
        rcases hshort with ⟨hall, _⟩
        rw [okAll2Core_iff] at hok
        rcases hok with ⟨⟨hke_b, _⟩, hc_hi⟩
        rcases all2R_z00_peel_props k hm ha hall with
          ⟨_, hp0, hm_Rs1, ha_Rs1, _, _, hall_af, hke_af, hdr_af⟩
        refine Or.inl ⟨hp0, ?_⟩
        rw [hb_eq]
        by_cases hc13 : c = 1 ∨ c = 3
        · exact okClXs_mono _ _ _ (by omega) (all2R_hit_ok k c M hm ha hall hM3 (by omega) hc13)
        · have hc5 : 5 ≤ c := by omega
          have hm0 : MergedRunFrames specR ((.W01, 0) :: (peelZeroR (g :: gs)).2) :=
            mergedRunFrames_cons_fixed rfl hm_Rs1
          have ha0 : AnchoredFrames specR ((.W01, 0) :: (peelZeroR (g :: gs)).2) :=
            ancR_nz (t := .W01) (by decide) 0 ha_Rs1
          have hne0 : ((.W01, 0) :: (peelZeroR (g :: gs)).2) ≠ [] := fun hc => nomatch hc
          have hp_cl : peelZeroR (pushZerosR (3 * k + 2) ((.W01, 0) :: (peelZeroR (g :: gs)).2)) =
              (0, pushZerosR (3 * k + 1) ((.W01, 0) :: (peelZeroR (g :: gs)).2)) := by
            rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
            exact peelZeroR_pushZerosR_succ (3 * k + 1) hm0 ha0 hne0
          cases hcl : pushZerosR (3 * k + 2) ((.W01, 0) :: (peelZeroR (g :: gs)).2) with
          | nil => exact False.elim (pushZerosR_ne_nil _ hne0 hcl)
          | cons _ _ =>
              unfold okClXs; dsimp only
              rw [← hcl, hp_cl]
              simp only [ne_eq, not_true_eq_false, ↓reduceIte]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc5]
              apply okEr_all2R_shortcut 0 (c - 4) (2 * M + 1) _ 3 hall_af
              rw [okAll2Core_iff, show (2 * M + 1 - 1) / 2 = M by omega, hke_af]
              rw [show (b - 1) / 2 = M from rfl] at hc_hi
              exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rw [ite_eq_right hshort] at hok
        by_cases hc13 : (c = 1 || c = 3) = true
        · simp only [hc13, ↓reduceIte, show (1 ≤ 3) = True by decide] at hok
          by_cases hp0 : (peelZeroR (g :: gs)).1 = 0
          · rw [ite_eq_left hp0] at hok; exact Or.inl ⟨hp0, okClXs_mono _ _ _ (by omega) hok⟩
          · rw [ite_eq_right hp0] at hok
            by_cases hp1 : (peelZeroR (g :: gs)).1 = 1
            · rw [ite_eq_left hp1] at hok; exact Or.inr (Or.inl ⟨hp1, okClXs_mono _ _ _ (by
                omega) hok⟩)
            · rw [ite_eq_right hp1] at hok
              by_cases hp2 : (peelZeroR (g :: gs)).1 = 2
              · rw [ite_eq_left hp2] at hok; exact Or.inr (Or.inr ⟨hp2, okClXs_mono _ _ _ (by
                  omega) hok⟩)
              · rw [ite_eq_right hp2] at hok; nomatch hok
        · rw [ite_eq_right hc13] at hok
          have hc5 : 5 ≤ c := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc13; omega
          by_cases hcond5 : (decide (5 ≤ c) && decide (2 * k + 3 ≤ b)) = true
          · rw [ite_eq_left hcond5] at hok
            have hm_Rs1 := mrgR_peelZeroR (mergedRunFrames_tail hm)
            have ha_Rs1 := ancR_peelZeroR (anchoredFrames_tail ha)
            have wrap_cl : ∀ tok : TokR, tok ≠ .Z00 → specR.stride tok = 0 →
                okEr 0 (c - 4) b (pushZerosR (3 * k + 1) ((tok, 0) :: (peelZeroR (g :: gs)).2)) 3
                  = true →
                okClXs c b (pushZerosR (3 * k + 2) ((tok, 0) :: (peelZeroR (g :: gs)).2)) 3
                  = true := by
              intro tok hnz hst her
              have hm0 : MergedRunFrames specR ((tok, 0) :: (peelZeroR (g :: gs)).2) :=
                mergedRunFrames_cons_fixed hst hm_Rs1
              have ha0 : AnchoredFrames specR ((tok, 0) :: (peelZeroR (g :: gs)).2) :=
                ancR_nz hnz 0 ha_Rs1
              have hne0 : ((tok, 0) :: (peelZeroR (g :: gs)).2) ≠ [] := fun hc => nomatch hc
              have hp_cl : peelZeroR (pushZerosR (3 * k + 2) ((tok, 0) :: (peelZeroR (g :: gs)).2))
                =
                  (0, pushZerosR (3 * k + 1) ((tok, 0) :: (peelZeroR (g :: gs)).2)) := by
                rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
                exact peelZeroR_pushZerosR_succ (3 * k + 1) hm0 ha0 hne0
              cases hcl : pushZerosR (3 * k + 2) ((tok, 0) :: (peelZeroR (g :: gs)).2) with
              | nil => exact False.elim (pushZerosR_ne_nil _ hne0 hcl)
              | cons _ _ =>
                  unfold okClXs; dsimp only
                  rw [← hcl, hp_cl]
                  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc5]
                  exact her
            by_cases hp0 : (peelZeroR (g :: gs)).1 = 0
            · rw [ite_eq_left hp0] at hok; exact Or.inl ⟨hp0, wrap_cl .W01 (by decide) rfl hok⟩
            · rw [ite_eq_right hp0] at hok
              by_cases hp1 : (peelZeroR (g :: gs)).1 = 1
              · rw [ite_eq_left hp1] at hok; exact Or.inr (Or.inl ⟨hp1, wrap_cl .D011 (by
                  decide) rfl hok⟩)
              · rw [ite_eq_right hp1] at hok
                by_cases hp2 : (peelZeroR (g :: gs)).1 = 2
                · rw [ite_eq_left hp2] at hok; exact Or.inr (Or.inr ⟨hp2, wrap_cl .T0111 (by
                    decide) rfl hok⟩)
                · rw [ite_eq_right hp2] at hok; nomatch hok
          · rw [ite_eq_right hcond5] at hok; nomatch hok

-- ============================================================================
-- 7. Main Macro-Step Soundness (`word_run_step_sound`) & Halting Branch
-- ============================================================================

private theorem vsb_o1_not_cl (d0 : ℕ) (xs : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    validStateBool .CL ((.O1, d0) :: xs) R = false := by
  cases xs with
  | nil => rfl
  | cons a as =>
      dsimp [validStateBool]
      cases hep : isEpL (a :: as) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [ite_self]
      · rcases a with ⟨ta, da⟩
        cases ta <;> cases da <;> cases as <;> try rfl
        rename_i b bs; rcases b with ⟨tb, db⟩
        cases tb <;> cases bs <;> simp only [ite_self]

private theorem tok_word_eq_ones {tok : TokR} {ex : ℕ}
    (h : (ex = 0 ∧ tok = .W01) ∨ (ex = 1 ∧ tok = .D011) ∨ (ex = 2 ∧ tok = .T0111)) :
    specR.word tok = [0] ++ (([1] : List (Fin 2)) ^ (ex + 1)) ∧
    tok ≠ .Z00 ∧ specR.stride tok = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide, rfl⟩

private theorem er_z00_to_cl_raw {tok : TokR} (d0 : ℕ) (xs : List (TokL × ℕ))
    (restR : List (TokR × ℕ))
    (htok : ((peelZeroR restR).1 = 0 ∧ tok = .W01) ∨
      ((peelZeroR restR).1 = 1 ∧ tok = .D011) ∨
      ((peelZeroR restR).1 = 2 ∧ tok = .T0111)) :
    ((eL ((.O1, d0) :: xs)) {{4}}> (eR ((.Z00, 0) :: restR)))
      [target_tm]⊢^{5 + (d0 + 3)}
      ((eL xs) <{{2}} eR (pushZerosR (d0 + 2) ((tok, 0) :: (peelZeroR restR).2))) := by
  rcases tok_word_eq_ones htok with ⟨hw, _, hst⟩
  set ex1 := (peelZeroR restR).1
  set Rs1 := (peelZeroR restR).2
  rw [eL_O1, eR_f (t := .Z00), eR_peelZeroR restR]
  change (((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs) {{4}}>
    ([0, 0] +> ([0] +> ((([1] : List (Fin 2)) ^ ex1) +> eR Rs1))))
    [target_tm]⊢^{5 + (d0 + 3)}
    ((eL xs) <{{2}} eR (pushZerosR (d0 + 2) ((tok, 0) :: Rs1)))
  have h5 : (((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs) {{4}}>
      ([0, 0] +> ([0] +> ((([1] : List (Fin 2)) ^ ex1) +> eR Rs1))))
      [target_tm]⊢^{5}
      (((([1] : List (Fin 2)) ^ (d0 + 3)) +> eL xs) <{{2}}
        ((([1] : List (Fin 2)) ^ (ex1 + 1)) +> eR Rs1)) := by
    rw [show d0 + 3 = 2 + (d0 + 1) by omega,
      list_pow_split ([1] : List (Fin 2)) 2 (d0 + 1), append_assoc_blank]
    have s14 : (((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs) {{4}}>
        ([0, 0] +> ([0] +> ((([1] : List (Fin 2)) ^ ex1) +> eR Rs1))))
        [target_tm]⊢^{4}
        ((([1, 1] : List (Fin 2)) +> ((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs)) {{1}}>
          ([0] +> ((([1] : List (Fin 2)) ^ ex1) +> eR Rs1))) :=
      chk 4 4 1 [] [0, 0] [1, 1] [] _ _ rfl rfl (by decide)
    have s5 : ((([1, 1] : List (Fin 2)) +> ((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs)) {{1}}>
        ([0] +> ((([1] : List (Fin 2)) ^ ex1) +> eR Rs1)))
        [target_tm]⊢^{1}
        ((([1, 1] : List (Fin 2)) +> ((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs)) <{{2}}
          ([1] +> ((([1] : List (Fin 2)) ^ ex1) +> eR Rs1))) :=
      step_headRight_left rfl _ _
    have h15 := multiStep_trans s14 s5
    rwa [show ex1 + 1 = 1 + ex1 by omega, list_pow_split ([1] : List (Fin 2)) 1 ex1,
      append_assoc_blank]
  have hw_walk := walkOnesLeftC (d0 + 3) (eL xs) ((([1] : List (Fin 2)) ^ (ex1 + 1)) +> eR Rs1)
  have hR_eq : (([0] : List (Fin 2)) ^ (d0 + 3)) +>
      ((([1] : List (Fin 2)) ^ (ex1 + 1)) +> eR Rs1) =
      eR (pushZerosR (d0 + 2) ((tok, 0) :: Rs1)) := by
    rw [eR_pushZerosR, eR_f (t := tok) 0 Rs1 hst, hw, append_assoc_blank]
    exact (pow_one_snoc [0] (d0 + 2) ((([1] : List (Fin 2)) ^ (ex1 + 1)) +> eR Rs1)).symm
  rw [hR_eq] at hw_walk
  exact multiStep_trans h5 hw_walk

private theorem bitLenR_peel_plus_tok {tok : TokR} {R : List (TokR × ℕ)} (cnt : ℕ)
    (hm : MergedRunFrames specR R) (ha : AnchoredFrames specR R) (hne : R ≠ [])
    (htok : ((peelZeroR R).1 = 0 ∧ tok = .W01) ∨
      ((peelZeroR R).1 = 1 ∧ tok = .D011) ∨
      ((peelZeroR R).1 = 2 ∧ tok = .T0111)) :
    stackBitLen specR (pushZerosR cnt ((tok, 0) :: (peelZeroR R).2)) =
      cnt + 1 + stackBitLen specR R := by
  rcases tok_word_eq_ones htok with ⟨_, hnz, hst⟩
  have hm_Rs := mrgR_peelZeroR hm
  have ha_Rs := ancR_peelZeroR ha
  have hm0 : MergedRunFrames specR ((tok, 0) :: (peelZeroR R).2) :=
    mergedRunFrames_cons_fixed hst hm_Rs
  have ha0 : AnchoredFrames specR ((tok, 0) :: (peelZeroR R).2) := ancR_nz hnz 0 ha_Rs
  have hne0 : ((tok, 0) :: (peelZeroR R).2) ≠ [] := fun hc => nomatch hc
  rw [bitLenR_pushZerosR_eq cnt hm0 ha0 hne0]
  rcases htok with ⟨hp0, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hp2, rfl⟩
  · have hpeel := bitLenR_peelZeroR_eq0 hm ha hne hp0
    rw [bitLenR_W01]; omega
  · cases R with
    | nil => exact absurd rfl hne
    | cons gr gsr =>
        rcases gr with ⟨tgr, dgr⟩
        cases tgr with
        | Z00 | W001 | D0011 | D011 | T00111 | T0111 => nomatch hp1
        | W01 =>
            have hd0 : dgr = 0 := by cases gsr with
              | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
            subst hd0; dsimp [peelZeroR]; rw [bitLenR_W01, bitLenR_D011]; omega
  · cases R with
    | nil => exact absurd rfl hne
    | cons gr gsr =>
        rcases gr with ⟨tgr, dgr⟩
        cases tgr with
        | Z00 | W001 | D0011 | W01 | T00111 | T0111 => nomatch hp2
        | D011 =>
            have hd0 : dgr = 0 := by cases gsr with
              | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
            subst hd0; dsimp [peelZeroR]; rw [bitLenR_D011, bitLenR_T0111]; omega

private theorem er_ep_step_sound (rL : Fin 0 → ℕ) (rR : Fin 0 → ℕ)
    (d0 : ℕ) (xs : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s' : Sys}
    (hmL : MergedRunFrames specL ((.O1, d0) :: xs))
    (hmR : MergedRunFrames specR R)
    (haR : AnchoredFrames specR R)
    (hvB : validStateBool .ER ((.O1, d0) :: xs) R = true)
    (hep : isEpL xs = true)
    (hsm : stepMacro ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩ = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩ s' n ∧
      ((evalCfg ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩) [target_tm]⊢^{n} evalCfg s') := by
  obtain ⟨d1, f2, r2, rfl, hd1_ev⟩ : ∃ d1 f2 r2, xs = (.O01, 0) :: (.O1, d1) :: f2 :: r2 ∧ d1 % 2
    = 0 := by
    cases xs with
    | nil => nomatch hep
    | cons a as =>
        rcases a with ⟨ta, da⟩; cases ta with
        | O1 => nomatch hep
        | O01 =>
            cases da with
            | succ _ => nomatch hep
            | zero =>
                cases as with
                | nil => nomatch hep
                | cons b bs =>
                    rcases b with ⟨tb, db⟩; cases tb with
                    | O01 => nomatch hep
                    | O1 =>
                        cases bs with
                        | nil => dsimp [validStateBool] at hvB; rw [hep] at hvB; nomatch hvB
                        | cons f2 r2 => exact ⟨db, f2, r2, rfl, by simpa [isEpL] using hep⟩
  have hv_unpack : validSlStruct (f2 :: r2) = true ∧ 1 ≤ d1 / 2 ∧ d0 % 3 = 0 ∧
      okErEp (d0 / 3) (d1 / 2) (compSl (f2 :: r2)) (stackBitLen specL (f2 :: r2)) R 3 = true := by
    dsimp [validStateBool] at hvB; rw [hep] at hvB; simp only [↓reduceIte] at hvB
    cases hvS : validSlStruct (f2 :: r2) <;> rw [hvS] at hvB
    · nomatch hvB
    · cases hj : decide (1 ≤ d1 / 2) <;> rw [hj] at hvB
      · nomatch hvB
      · simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hvB
        exact ⟨rfl, of_decide_eq_true hj, hvB.1, hvB.2⟩
  rcases hv_unpack with ⟨hv_sl, hj1, hd0_mod, hok_ep⟩
  have hj_dec : decide (1 ≤ d1 / 2) = true := decide_eq_true hj1
  cases R with
  | nil =>
      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
      unfold okErEp at hok_ep
      rw [show 3 * (d0 / 3) + 2 = d0 + 2 by omega] at hok_ep
      have hvs' : validStateBool .BR (pushO1 1 ((.O1, d0) :: (.O01, 0) :: (.O1, d1) :: f2 :: r2)) []
        = true := by
        change validStateBool .BR ((.O1, d0 + 2) :: (.O01, 0) :: (.O1, d1) :: f2 :: r2) [] = true
        dsimp [validStateBool]; rw [hep]; simp only [↓reduceIte]
        rw [hv_sl, hj_dec]
        simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, trivial⟩, hok_ep⟩
      refine ⟨⟨mrgL_pushO1 1 hmL, trivial, trivial, hvs'⟩, 4, ?_, ?_⟩
      · apply progL (by omega) (by dsimp; rw [bitLenL_pushO1]; omega) (fun ⟨_, hc⟩ => nomatch hc)
      · have heR0 : eR [] = [0] +> eR [] := ListBlank.cons_zero_default.symm
        have heR2 : eR [] = [0, 0] +> eR [] := by
          rw [show ([0, 0] : List (Fin 2)) = [0] ++ [0] from rfl, append_assoc_blank, ← heR0,
            ← heR0]
        rw [evalCfg_mk_er, evalCfg_mk_br, eL_pushO1 1]; conv_lhs => rw [heR2]
        exact chk 4 4 1 [] [0, 0] [1, 1] [] _ (eR []) rfl rfl (by decide)
  | cons fR restR =>
      rcases fR with ⟨tR, dR⟩
      cases tR with
      | W001 =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          unfold okErEp at hok_ep
          have hvs' : validStateBool .ER (pushO1 (3 * dR + 2) ((.O1, d0) :: (.O01, 0) :: (.O1, d1)
            :: f2 :: r2)) restR = true := by
            change validStateBool .ER ((.O1, d0 + 3 * dR + 3) :: (.O01, 0) :: (.O1, d1) :: f2
              :: r2) restR = true
            dsimp [validStateBool]; rw [hep]; simp only [↓reduceIte]
            rw [hv_sl, hj_dec, show (d0 + 3 * dR + 3) / 3 = d0 / 3 + dR + 1 by omega]
            simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, hok_ep⟩
          refine ⟨⟨mrgL_pushO1 _ hmL, mergedRunFrames_tail hmR, anchoredFrames_tail haR, hvs'⟩,
            5 * (dR + 1), ?_, ?_⟩
          · apply progL (by omega) (by dsimp; rw [bitLenL_pushO1]; omega)
            intro _; simp [topFrameBitLen, frameBitLen, specR]
          · rw [evalCfg_mk_er]
            have hsw := sweepErW001 ((.O1, d0) :: (.O01, 0) :: (.O1, d1) :: f2 :: r2) dR restR
            rwa [evalCfg_mk_er] at hsw
      | D0011 | T00111 | W01 => unfold okErEp at hok_ep; nomatch hok_ep
      | D011 | T0111 => dsimp [stepMacro] at hsm; nomatch hsm
      | Z00 =>
          have hdR0 : dR = 0 := by cases restR with
            | nil => exact hmR rfl | cons _ _ => exact hmR.1 rfl
          subst hdR0
          obtain ⟨g, gs, hrest⟩ : ∃ g gs, restR = g :: gs := by
            cases restR with
            | nil => unfold okErEp at hok_ep; nomatch hok_ep
            | cons g gs => exact ⟨g, gs, rfl⟩
          rw [hrest] at hok_ep; unfold okErEp at hok_ep; dsimp only at hok_ep
          rw [← hrest] at hok_ep
          have hne_rest : restR ≠ [] := by rw [hrest]; intro hc; nomatch hc
          have hm_rest := mergedRunFrames_tail hmR
          have ha_rest := anchoredFrames_tail haR
          have hm_Rs1 := mrgR_peelZeroR hm_rest
          have ha_Rs1 := ancR_peelZeroR ha_rest
          have hm_sl : MergedRunFrames specL (f2 :: r2) :=
            mergedRunFrames_tail (mergedRunFrames_tail (mergedRunFrames_tail hmL))
          have hd0_eq : 3 * (d0 / 3) + 2 = d0 + 2 := by omega
          set xs_ep := (.O01, 0) :: (.O1, d1) :: f2 :: r2
          by_cases hp0 : (peelZeroR restR).1 = 0
          · rw [ite_eq_left hp0, hd0_eq] at hok_ep
            have hm0 : MergedRunFrames specR ((.W01, 0) :: (peelZeroR restR).2) :=
              mergedRunFrames_cons_fixed rfl hm_Rs1
            have ha0 : AnchoredFrames specR ((.W01, 0) :: (peelZeroR restR).2) :=
              ancR_nz (by decide) 0 ha_Rs1
            have hne0 : ((.W01, 0) :: (peelZeroR restR).2) ≠ [] := fun hc => nomatch hc
            set R_cl := pushZerosR (d0 + 2) ((.W01, 0) :: (peelZeroR restR).2)
            have hsm_cl : stepClChain xs_ep R_cl = some s' := by
              dsimp [stepMacro] at hsm; rw [ite_eq_left hp0] at hsm; exact hsm
            rcases stepClChain_ep_alg hd1_ev hj1 hm_sl hv_sl
              (mrgR_pushZerosR _ hm0) (ancR_pushZerosR _ hne0 ha0) hok_ep with
              ⟨s'', hs'', hsR, _, hmLs', hmRs', haRs', hvs'⟩
            rw [hsm_cl] at hs''; injection hs'' with heq; subst heq
            rcases stepClChain_raw xs_ep R_cl hsm_cl with ⟨n_cl, hn7, hraw_cl⟩
            have hbl_R_le : stackBitLen specR ((.Z00, 0) :: restR) ≤ stackBitLen specR s'.R := by
              rw [hsR, bitLenR_Z00]
              have hb := bitLenR_peel_plus_tok (tok := .W01) (d0 + 2) hm_rest ha_rest hne_rest
                (Or.inl ⟨hp0, rfl⟩)
              dsimp only [R_cl] at *; omega
            refine ⟨⟨hmLs', hmRs', haRs', hvs'⟩, 5 + (d0 + 3) + n_cl, ?_, ?_⟩
            · apply progR (by omega) hbl_R_le; intro _; simp [topFrameBitLen, frameBitLen,
                specL]; omega
            · rw [evalCfg_mk_er]
              exact multiStep_trans (er_z00_to_cl_raw d0 xs_ep restR (Or.inl ⟨hp0, rfl⟩)) hraw_cl
          · rw [ite_eq_right hp0] at hok_ep
            have close_ep_cl : ∀ tok : TokR,
                (((peelZeroR restR).1 = 1 ∧ tok = .D011) ∨ ((peelZeroR restR).1 = 2 ∧ tok = .T0111))
                  →
                mkSys .CL xs_ep (pushZerosR (d0 + 2) ((tok, 0) :: (peelZeroR restR).2)) = s' →
                okEr 0 ((2 ^ (d1 / 2 + 1)) * compSl (f2 :: r2) - 1)
                  (stackBitLen specL (f2 :: r2) + 2 * (d1 / 2) + 2)
                  (pushZerosR (d0 + 2) ((tok, 0) :: (peelZeroR restR).2)) 3 = true →
                ValidState s' ∧ ∃ n,
                  StrictFrameProgress specL specR ⟨.ER, rL, rR, (.O1, d0) :: xs_ep,
                    (.Z00, 0) :: restR⟩ s' n ∧
                  ((evalCfg ⟨.ER, rL, rR, (.O1, d0) :: xs_ep, (.Z00, 0) :: restR⟩)
                    [target_tm]⊢^{n} evalCfg s') := by
              intro tok htok12 hs'_eq hok_cl
              subst hs'_eq
              rcases tok_word_eq_ones (Or.inr htok12) with ⟨_, hnz, hst⟩
              have hm0 : MergedRunFrames specR ((tok, 0) :: (peelZeroR restR).2) :=
                mergedRunFrames_cons_fixed hst hm_Rs1
              have ha0 : AnchoredFrames specR ((tok, 0) :: (peelZeroR restR).2) :=
                ancR_nz hnz 0 ha_Rs1
              have hne0 : ((tok, 0) :: (peelZeroR restR).2) ≠ [] := fun hc => nomatch hc
              set R_cl := pushZerosR (d0 + 2) ((tok, 0) :: (peelZeroR restR).2)
              have hvs_cl : validStateBool .CL xs_ep R_cl = true := by
                dsimp [validStateBool, xs_ep]; rw [hep]; simp only [↓reduceIte]
                rw [hv_sl, hj_dec]; simpa using hok_cl
              have hbl_R_le : stackBitLen specR ((.Z00, 0) :: restR) ≤ stackBitLen specR R_cl := by
                rw [bitLenR_Z00]
                have hb := bitLenR_peel_plus_tok (tok := tok) (d0 + 2) hm_rest ha_rest hne_rest
                  (Or.inr htok12)
                dsimp only [R_cl] at *; omega
              refine ⟨⟨mergedRunFrames_tail hmL, mrgR_pushZerosR _ hm0, ancR_pushZerosR _ hne0 ha0,
                hvs_cl⟩,
                5 + (d0 + 3), ?_, ?_⟩
              · apply progR (by omega) hbl_R_le; intro _; simp [topFrameBitLen, frameBitLen,
                  specL]; omega
              · rw [evalCfg_mk_er, evalCfg_mk_cl]
                exact er_z00_to_cl_raw d0 xs_ep restR (Or.inr htok12)
            by_cases hp1 : (peelZeroR restR).1 = 1
            · rw [ite_eq_left hp1, hd0_eq] at hok_ep
              dsimp [stepMacro] at hsm; rw [ite_eq_right hp0, ite_eq_left hp1] at hsm
              exact close_ep_cl .D011 (Or.inl ⟨hp1, rfl⟩) (Option.some.inj hsm) hok_ep
            · rw [ite_eq_right hp1] at hok_ep
              by_cases hp2 : (peelZeroR restR).1 = 2
              · rw [ite_eq_left hp2, hd0_eq] at hok_ep
                dsimp [stepMacro] at hsm;
                rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_left hp2] at hsm
                exact close_ep_cl .T0111 (Or.inr ⟨hp2, rfl⟩) (Option.some.inj hsm) hok_ep
              · rw [ite_eq_right hp2] at hok_ep; nomatch hok_ep
private theorem fr_to_cl_raw {tok : TokR} (d0 : ℕ) (xs : List (TokL × ℕ))
    (R : List (TokR × ℕ)) (hp0 : (peelZeroR R).1 = 0)
    (htok : ((peelZeroR (peelZeroR R).2).1 = 0 ∧ tok = .W01) ∨
      ((peelZeroR (peelZeroR R).2).1 = 1 ∧ tok = .D011) ∨
      ((peelZeroR (peelZeroR R).2).1 = 2 ∧ tok = .T0111)) :
    ((eL ((.O1, d0) :: xs)) {{0}}> (eR R))
      [target_tm]⊢^{d0 + 4}
      ((eL xs) <{{2}} eR (pushZerosR (d0 + 1) ((tok, 0) :: (peelZeroR (peelZeroR R).2).2))) := by
  rcases tok_word_eq_ones htok with ⟨hw, _, hst⟩
  set Rs1 := (peelZeroR R).2
  set ex2 := (peelZeroR Rs1).1
  set Rs2 := (peelZeroR Rs1).2
  have hpR := eR_peelZeroR R
  rw [hp0] at hpR
  change eR R = [0] +> eR Rs1 at hpR
  rw [eL_O1, hpR, eR_peelZeroR Rs1]
  have h2 : (((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs) {{0}}>
      ([0] +> ([0] +> ((([1] : List (Fin 2)) ^ ex2) +> eR Rs2))))
      [target_tm]⊢^{2}
      (((([1] : List (Fin 2)) ^ (d0 + 2)) +> eL xs) <{{2}}
        ((([1] : List (Fin 2)) ^ (ex2 + 1)) +> eR Rs2)) := by
    rw [show d0 + 2 = 1 + (d0 + 1) by omega,
      list_pow_split ([1] : List (Fin 2)) 1 (d0 + 1), append_assoc_blank]
    have s1 : (((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs) {{0}}>
        ([0] +> ([0] +> ((([1] : List (Fin 2)) ^ ex2) +> eR Rs2))))
        [target_tm]⊢^{1}
        ((([1] : List (Fin 2)) +> ((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs)) {{1}}>
          ([0] +> ((([1] : List (Fin 2)) ^ ex2) +> eR Rs2))) :=
      chk 1 0 1 [] [0] [1] [] _ _ rfl rfl (by decide)
    have s2 : ((([1] : List (Fin 2)) +> ((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs)) {{1}}>
        ([0] +> ((([1] : List (Fin 2)) ^ ex2) +> eR Rs2)))
        [target_tm]⊢^{1}
        ((([1] : List (Fin 2)) +> ((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL xs)) <{{2}}
          ([1] +> ((([1] : List (Fin 2)) ^ ex2) +> eR Rs2))) :=
      step_headRight_left rfl _ _
    have h12 := multiStep_trans s1 s2
    rwa [show ex2 + 1 = 1 + ex2 by omega, list_pow_split ([1] : List (Fin 2)) 1 ex2,
      append_assoc_blank]
  have hw_walk := walkOnesLeftC (d0 + 2) (eL xs) ((([1] : List (Fin 2)) ^ (ex2 + 1)) +> eR Rs2)
  have hR_eq : (([0] : List (Fin 2)) ^ (d0 + 2)) +>
      ((([1] : List (Fin 2)) ^ (ex2 + 1)) +> eR Rs2) =
      eR (pushZerosR (d0 + 1) ((tok, 0) :: Rs2)) := by
    rw [eR_pushZerosR, eR_f (t := tok) 0 Rs2 hst, hw, append_assoc_blank]
    exact (pow_one_snoc [0] (d0 + 1) ((([1] : List (Fin 2)) ^ (ex2 + 1)) +> eR Rs2)).symm
  rw [hR_eq] at hw_walk
  have h2w := multiStep_trans h2 hw_walk
  rwa [show 2 + (d0 + 2) = d0 + 4 by omega] at h2w

private theorem word_run_step_sound :
    ∀ s s', ValidState s → stepMacro s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  intro s s' hv hsm
  rcases s with ⟨m, rL, rR, L, R⟩
  rcases hv with ⟨hmL, hmR, haR, hvB⟩
  cases m with
  | CL =>
      cases L with
      | nil => nomatch hvB
      | cons f0 restL =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 => rw [vsb_o1_not_cl] at hvB; nomatch hvB
          | O01 =>
              cases restL with
              | nil => nomatch hvB
              | cons f1 r1 =>
                  dsimp [validStateBool] at hvB
                  by_cases hep : isEpL ((.O01, d0) :: f1 :: r1) = true
                  · rw [hep, ite_eq_left rfl] at hvB
                    rcases f1 with ⟨t1, d1⟩
                    cases t1 with
                    | O01 => exact False.elim (hmL.2.1 (by decide) rfl)
                    | O1 =>
                        cases r1 with
                        | nil => nomatch hvB
                        | cons f2 r2 =>
                            have hd01 : d0 = 0 ∧ d1 % 2 = 0 := by
                              cases d0 with
                              | zero =>
                                  simp only [isEpL, decide_eq_true_eq] at hep; exact ⟨rfl, hep⟩
                              | succ _ => nomatch hep
                            rcases hd01 with ⟨rfl, hd1_ev⟩
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                            dsimp [stepMacro] at hsm
                            rcases stepClChain_ep_alg hd1_ev hvB.1.2
                              (mergedRunFrames_tail (mergedRunFrames_tail hmL)) hvB.1.1 hmR haR
                                hvB.2 with
                              ⟨s'', hs'', hsR, hblL, hmLs', hmRs', haRs', hvs'⟩
                            rw [hsm] at hs''; injection hs'' with heq; subst heq
                            rcases stepClChain_raw ((.O01, 0) :: (.O1, d1) :: f2
                              :: r2) R hsm with ⟨n, hn7, hraw⟩
                            rw [← evalCfg_mk_cl rL rR] at hraw
                            refine ⟨⟨hmLs', hmRs', haRs', hvs'⟩, n, ?_, hraw⟩
                            apply progL (by omega) hblL
                            intro hp; rcases hp with ⟨_, heqR⟩
                            have hl := congrArg List.length heqR; rw [hsR] at hl; simp at hl
                  · have hepF : isEpL ((.O01, d0) :: f1 :: r1) = false := Bool.eq_false_iff.mpr hep
                    rw [hepF] at hvB
                    by_cases hvS : validSlStruct ((.O01, d0) :: f1 :: r1) = true
                    · rw [hvS] at hvB; dsimp at hvB; dsimp [stepMacro] at hsm
                      rcases stepClChain_alg hmL hvS hepF hmR haR hvB with
                        ⟨s'', hs'', hsR, _, hblL, hmLs', hmRs', haRs', hvs'⟩
                      rw [hsm] at hs''; injection hs'' with heq; subst heq
                      rcases stepClChain_raw ((.O01, d0) :: f1 :: r1) R hsm with ⟨n, hn7, hraw⟩
                      rw [← evalCfg_mk_cl rL rR] at hraw
                      refine ⟨⟨hmLs', hmRs', haRs', hvs'⟩, n, ?_, hraw⟩
                      apply progL (by omega) hblL
                      intro hp
                      rcases hsR with hR_eq | hR_peel
                      · rcases hp with ⟨_, heqR⟩
                        have hl := congrArg List.length heqR; rw [hR_eq] at hl; simp at hl
                      · rw [hR_peel] at hp
                        have hle4 := popR_peelZeroR_le hmR hp; omega
                    · rw [Bool.eq_false_iff.mpr hvS] at hvB; nomatch hvB
  | FR =>
      cases L with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O01 => cases xs <;> nomatch hvB
          | O1 =>
              cases hxs : xs with
              | nil => rw [hxs] at hvB; nomatch hvB
              | cons f1 r1 =>
                  rw [← hxs]
                  rw [hxs] at hvB
                  dsimp [validStateBool] at hvB
                  cases hep : isEpL (f1 :: r1) <;> rw [hep] at hvB
                  · cases hvS : validSlStruct (f1 :: r1) <;> rw [hvS] at hvB
                    · nomatch hvB
                    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        Bool.and_eq_true, decide_eq_true_eq] at hvB
                      rw [← hxs] at hep hvS hvB
                      have hm_xs := mergedRunFrames_tail hmL
                      rcases fr_617_alg hvB.1 hm_xs hvS hmR haR hvB.2 with ⟨hp0, hcases⟩
                      have hf1_o01 : ∃ df1, f1 = (.O01, df1) := by
                        rcases f1 with ⟨tf1, df1⟩
                        cases tf1 with
                        | O1 => rw [hxs] at hvS; nomatch hvS
                        | O01 => exact ⟨df1, rfl⟩
                      rcases hf1_o01 with ⟨df1, hf1_eq⟩
                      have close_fr : ∀ tok : TokR,
                          (((peelZeroR (peelZeroR R).2).1 = 0 ∧ tok = .W01) ∨
                           ((peelZeroR (peelZeroR R).2).1 = 1 ∧ tok = .D011) ∨
                           ((peelZeroR (peelZeroR R).2).1 = 2 ∧ tok = .T0111)) →
                          mkSys .CL xs (pushZerosR (d0 + 1) ((tok, 0)
                            :: (peelZeroR (peelZeroR R).2).2)) = s' →
                          okClXs (compSl xs) (stackBitLen specL xs)
                            (pushZerosR (d0 + 1) ((tok, 0) :: (peelZeroR (peelZeroR R).2).2)) 3
                              = true →
                          ValidState s' ∧ ∃ n,
                            StrictFrameProgress specL specR ⟨.FR, rL, rR, (.O1, d0) :: xs, R⟩ s' n ∧
                            ((evalCfg ⟨.FR, rL, rR, (.O1, d0) :: xs, R⟩)
                              [target_tm]⊢^{n} evalCfg s') := by
                        intro tok htok hs'_eq hok_cl
                        subst hs'_eq
                        rcases tok_word_eq_ones htok with ⟨_, hnz, hst⟩
                        set Rs1 := (peelZeroR R).2
                        set Rs2 := (peelZeroR Rs1).2
                        have hm_Rs2 := mrgR_peelZeroR (mrgR_peelZeroR hmR)
                        have ha_Rs2 := ancR_peelZeroR (ancR_peelZeroR haR)
                        have hm0 : MergedRunFrames specR ((tok, 0) :: Rs2) :=
                          mergedRunFrames_cons_fixed hst hm_Rs2
                        have ha0 : AnchoredFrames specR ((tok, 0) :: Rs2) := ancR_nz hnz 0 ha_Rs2
                        have hne0 : ((tok, 0) :: Rs2) ≠ [] := fun hc => nomatch hc
                        set R_cl := pushZerosR (d0 + 1) ((tok, 0) :: Rs2)
                        have hvs_cl : validStateBool .CL xs R_cl = true := by
                          rw [hxs, hf1_eq] at hep hvS hok_cl ⊢
                          cases r1 with
                          | nil => nomatch hvS
                          | cons _ _ => dsimp [validStateBool]; rw [hep, hvS]; simpa using hok_cl
                        have hbl_R_le : stackBitLen specR R ≤ stackBitLen specR R_cl := by
                          cases R with
                          | nil => simp [stackBitLen]
                          | cons fr rsr =>
                              have hpeelR := bitLenR_peelZeroR_eq0 hmR haR (fun hc =>
                                nomatch hc) hp0
                              cases hRs1 : (peelZeroR (fr :: rsr)).2 with
                              | nil =>
                                  have h2 := hvB.2
                                  unfold okFr at h2; dsimp only at h2
                                  simp only [hp0, ne_eq, not_true_eq_false, ↓reduceIte, hRs1] at h2;
                                  nomatch h2
                              | cons gr gsr =>
                                  have hm_gs : MergedRunFrames specR (gr :: gsr) := by
                                    rw [← hRs1]; exact mrgR_peelZeroR hmR
                                  have ha_gs : AnchoredFrames specR (gr :: gsr) := by
                                    rw [← hRs1]; exact ancR_peelZeroR haR
                                  have htok' := htok
                                  dsimp only [Rs1] at htok'
                                  rw [hRs1] at htok'
                                  have hb2 := bitLenR_peel_plus_tok (tok := tok)
                                    (d0 + 1) hm_gs ha_gs
                                    (fun hc => nomatch hc) htok'
                                  dsimp only [R_cl, Rs2, Rs1] at *
                                  rw [hRs1] at hpeelR ⊢; omega
                        refine ⟨⟨hm_xs, mrgR_pushZerosR _ hm0, ancR_pushZerosR _ hne0 ha0, hvs_cl⟩,
                          d0 + 4, ?_, ?_⟩
                        · apply progR (by omega) hbl_R_le
                          intro _; simp [topFrameBitLen, frameBitLen, specL]
                        · rw [evalCfg_mk_fr, evalCfg_mk_cl]
                          exact fr_to_cl_raw d0 xs R hp0 htok
                      rw [hxs, hf1_eq] at hsm
                      dsimp [stepMacro] at hsm
                      rw [ite_eq_left hp0] at hsm
                      rcases hcases with ⟨hex0, hok_cl⟩ | ⟨hex1, hok_cl⟩ | ⟨hex2, hok_cl⟩
                      · rw [hex0] at hsm; dsimp at hsm
                        exact close_fr .W01 (Or.inl ⟨hex0, rfl⟩)
                          (by rw [hxs, hf1_eq]; exact Option.some.inj hsm) hok_cl
                      · rw [hex1] at hsm; dsimp at hsm
                        exact close_fr .D011 (Or.inr (Or.inl ⟨hex1, rfl⟩))
                          (by rw [hxs, hf1_eq]; exact Option.some.inj hsm) hok_cl
                      · rw [hex2] at hsm; dsimp at hsm
                        exact close_fr .T0111 (Or.inr (Or.inr ⟨hex2, rfl⟩))
                          (by rw [hxs, hf1_eq]; exact Option.some.inj hsm) hok_cl
                  · simp only [↓reduceIte] at hvB
                    rcases f1 with ⟨tf1, df1⟩
                    cases tf1 with
                    | O1 => nomatch hep
                    | O01 =>
                        cases df1 with
                        | succ _ => nomatch hep
                        | zero =>
                            cases r1 with
                            | nil => nomatch hep
                            | cons b bs =>
                                rcases b with ⟨tb, db⟩
                                cases tb with
                                | O01 => nomatch hep
                                | O1 =>
                                    cases bs with
                                    | nil => nomatch hvB
                                    | cons _ _ => simp only [ite_self] at hvB; nomatch hvB
  | BR =>
      cases L with
      | nil => nomatch hvB
      | cons f0 restL =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 =>
              cases hxs : restL with
              | nil => rw [hxs] at hvB; nomatch hvB
              | cons f1 r1 =>
                  rw [← hxs]
                  have hbr_o1 : R = [] ∧ validStateBool .CL restL (pushZerosR d0 [(.W01, 0)])
                    = true := by
                    rw [hxs] at hvB ⊢
                    dsimp [validStateBool] at hvB
                    cases hep : isEpL (f1 :: r1) <;> rw [hep] at hvB
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hvB
                      cases hvS : validSlStruct (f1 :: r1) <;> rw [hvS] at hvB
                      · nomatch hvB
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          Bool.and_eq_true, decide_eq_true_eq] at hvB
                        refine ⟨hvB.1.2, ?_⟩
                        rcases f1 with ⟨tf1, df1⟩
                        cases tf1 with
                        | O1 => nomatch hvS
                        | O01 =>
                            cases r1 with
                            | nil => nomatch hvS
                            | cons g1 gr1 =>
                                dsimp [validStateBool]; rw [hep, hvS]; simpa using hvB.2
                    · simp only [↓reduceIte] at hvB
                      rcases f1 with ⟨tf1, df1⟩
                      cases tf1 with
                      | O1 => nomatch hep
                      | O01 =>
                          cases df1 with
                          | succ _ => nomatch hep
                          | zero =>
                              cases r1 with
                              | nil => nomatch hep
                              | cons f2 r2 =>
                                  rcases f2 with ⟨tf2, df2⟩
                                  cases tf2 with
                                  | O01 => nomatch hep
                                  | O1 =>
                                      cases r2 with
                                      | nil => nomatch hvB
                                      | cons f3 r3 =>
                                          simp only at hvB
                                          cases hvS3 : validSlStruct (f3 :: r3) <;> rw [hvS3] at hvB
                                          · nomatch hvB
                                          · cases hj3 : decide (1 ≤ df2 / 2) <;> rw [hj3] at hvB
                                            · nomatch hvB
                                            · simp only [Bool.not_true, Bool.or_self,
                                                Bool.false_eq_true,
                                                ↓reduceIte, Bool.and_eq_true,
                                                  decide_eq_true_eq] at hvB
                                              refine ⟨hvB.1.2, ?_⟩
                                              dsimp [validStateBool]
                                              rw [hep]; simp only [↓reduceIte]
                                              rw [hvS3, hj3]
                                              simpa using hvB.2
                  rcases hbr_o1 with ⟨rfl, hvs_cl⟩
                  dsimp [stepMacro, peelZeroR] at hsm
                  injection hsm with hs'; subst hs'
                  have hm0_w : MergedRunFrames specR [(.W01, 0)] := fun _ => rfl
                  have ha0_w : AnchoredFrames specR [(.W01, 0)] := ancR_nz (by decide) 0 trivial
                  refine ⟨⟨mergedRunFrames_tail hmL, mrgR_pushZerosR d0 hm0_w,
                    ancR_pushZerosR d0 (fun hc => nomatch hc) ha0_w, hvs_cl⟩,
                    d0 + 2, ?_, ?_⟩
                  · apply progR (by omega) (by simp [stackBitLen])
                    intro _; simp [topFrameBitLen, frameBitLen, specL]
                  · have heR_nil : eR [] = [0] +> eR [] := ListBlank.cons_zero_default.symm
                    rw [evalCfg_mk_br, evalCfg_mk_cl, eL_O1]
                    conv_lhs => rw [heR_nil]
                    have h1 : (((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL restL) {{1}}>
                      ([0] +> eR []))
                        [target_tm]⊢^{1}
                        (((([1] : List (Fin 2)) ^ (d0 + 1)) +> eL restL) <{{2}}
                          ([1] +> eR [])) := by
                      rw [multiStep_one]
                      exact step_headRight_left rfl _ (eR [])
                    have h2 := walkOnesLeftC (d0 + 1) (eL restL) ([1] +> eR [])
                    have hR_eq : (([0] : List (Fin 2)) ^ (d0 + 1)) +> ([1] +> eR []) =
                        eR (pushZerosR d0 [(.W01, 0)]) := by
                      rw [eR_pushZerosR, eR_f (t := .W01) 0 []]
                      change (([0] : List (Fin 2)) ^ (d0 + 1)) +> ([1] +> eR []) =
                        (([0] : List (Fin 2)) ^ d0) +> ([0] +> ([1] +> eR []))
                      exact (pow_one_snoc [0] d0 ([1] +> eR [])).symm
                    rw [hR_eq] at h2
                    have h12 := multiStep_trans h1 h2
                    rwa [show 1 + (d0 + 1) = d0 + 2 by omega] at h12
          | O01 =>
              cases restL with
              | nil => nomatch hvB
              | cons f1 r1 =>
                  dsimp [stepMacro] at hsm
                  dsimp [validStateBool] at hvB
                  by_cases hep : isEpL ((.O01, d0) :: f1 :: r1) = true
                  · simp only [hep, ↓reduceIte] at hvB
                    rcases f1 with ⟨t1, d1⟩
                    cases t1 with
                    | O01 => exact False.elim (hmL.2.1 (by decide) rfl)
                    | O1 =>
                        cases r1 with
                        | nil => nomatch hvB
                        | cons f2 r2 =>
                            have hd0_z : d0 = 0 ∧ d1 % 2 = 0 := by
                              cases d0 with
                              | zero =>
                                  simp only [isEpL, decide_eq_true_eq] at hep; exact ⟨rfl, hep⟩
                              | succ _ => nomatch hep
                            rcases hd0_z with ⟨rfl, hd1_ev⟩
                            simp only [Bool.and_eq_true] at hvB
                            rcases stepBrEp_alg hd1_ev
                              (Or.inr ⟨f2, r2, rfl,
                                mergedRunFrames_tail (mergedRunFrames_tail hmL),
                                hvB.1, rfl, rfl⟩)
                              hmR haR hvB.2 with
                              ⟨s'', hs'', hsR, hblL, hmLs', hmRs', haRs', hvs'⟩
                            rw [hsm] at hs''; injection hs'' with heq; subst heq
                            rcases stepBrO01_raw _ R hsm with ⟨n, hn8, hraw⟩
                            rw [← evalCfg_mk_br rL rR] at hraw
                            refine ⟨⟨hmLs', hmRs', haRs', hvs'⟩, n, ?_, hraw⟩
                            apply progL (by omega) hblL
                            intro hp; rw [hsR] at hp
                            have hle4 := popR_peelZeroR_le hmR hp; omega
                  · have hepF : isEpL ((.O01, d0) :: f1 :: r1) = false := Bool.eq_false_iff.mpr hep
                    rw [hepF] at hvB
                    by_cases hvS : validSlStruct ((.O01, d0) :: f1 :: r1) = true
                    · rw [hvS] at hvB
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hvB
                      by_cases hc1 : compSl ((.O01, d0) :: f1 :: r1) = 1
                      · rw [ite_eq_left hc1] at hvB
                        rcases compSl_eq_one_iff hmL hvS hepF hc1 with ⟨j, hj2, hL_eq, _⟩
                        injection hL_eq with hd0_eq htl_eq
                        injection hd0_eq with _ hd0_z; subst hd0_z
                        injection htl_eq with hf1_eq hr1_eq; subst hf1_eq hr1_eq
                        dsimp at hvB
                        rcases stepBrEp_alg (d1 := 2 * j) (tailL := []) (by omega)
                          (Or.inl ⟨rfl, rfl, rfl, by omega⟩) hmR haR hvB with
                          ⟨s'', hs'', hsR, hblL, hmLs', hmRs', haRs', hvs'⟩
                        rw [hsm] at hs''; injection hs'' with heq; subst heq
                        rcases stepBrO01_raw _ R hsm with ⟨n, hn8, hraw⟩
                        rw [← evalCfg_mk_br rL rR] at hraw
                        refine ⟨⟨hmLs', hmRs', haRs', hvs'⟩, n, ?_, hraw⟩
                        apply progL (by omega) hblL
                        intro hp; rw [hsR] at hp
                        have hle4 := popR_peelZeroR_le hmR hp; omega
                      · rw [ite_eq_right hc1] at hvB
                        rcases stepBrNormal_alg hmL hvS hepF hmR haR hvB with
                          ⟨s'', hs'', hsR, hblL, hmLs', hmRs', haRs', hvs'⟩
                        rw [hsm] at hs''; injection hs'' with heq; subst heq
                        rcases stepBrO01_raw _ R hsm with ⟨n, hn8, hraw⟩
                        rw [← evalCfg_mk_br rL rR] at hraw
                        refine ⟨⟨hmLs', hmRs', haRs', hvs'⟩, n, ?_, hraw⟩
                        apply progL (by omega) hblL
                        intro hp; rw [hsR] at hp
                        have hle4 := popR_peelZeroR_le hmR hp; omega
                    · rw [Bool.eq_false_iff.mpr hvS] at hvB; nomatch hvB
  | ER =>
      cases L with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O01 => cases xs <;> nomatch hvB
          | O1 =>
              cases hxs : xs with
              | nil => rw [hxs] at hvB; nomatch hvB
              | cons f1 r1 =>
                  rw [← hxs]
                  suffices h_not_ep : isEpL xs = false → ValidState s' ∧ ∃ n,
                      StrictFrameProgress specL specR ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩ s' n ∧
                      ((evalCfg ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩) [target_tm]⊢^{n} evalCfg s') by
                    cases hep_xs : isEpL xs
                    · exact h_not_ep hep_xs
                    · exact er_ep_step_sound rL rR d0 xs R hmL hmR haR hvB hep_xs hsm
                  intro hep_xs
                  have hvB_ex : isEpL xs = false ∧ validSlStruct xs = true ∧
                      d0 % 3 = 0 ∧ okEr (d0 / 3) (compSl xs) (stackBitLen specL xs) R 3 = true := by
                    rw [hxs] at hvB hep_xs
                    dsimp [validStateBool] at hvB
                    rw [hep_xs] at hvB
                    simp only [Bool.false_eq_true, ↓reduceIte] at hvB
                    cases hvs : validSlStruct (f1 :: r1) <;> rw [hvs] at hvB
                    · nomatch hvB
                    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        Bool.and_eq_true, decide_eq_true_eq] at hvB
                      rw [← hxs] at hep_xs hvs hvB
                      exact ⟨hep_xs, hvs, hvB.1, hvB.2⟩
                  rcases hvB_ex with ⟨hep, hvS, hd0_mod, hok_er⟩
                  have hm_xs := mergedRunFrames_tail hmL
                  rcases validSlStruct_props hm_xs hvS with ⟨hb_odd, hb7, hc_odd, hc1, _⟩
                  cases R with
                  | nil =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      unfold okEr at hok_er
                      have hpush_eq : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs := rfl
                      have hd0_eq : d0 = 3 * (d0 / 3) := by omega
                      have hcl_ok := empty_R_bounce hb_odd hb7 hc_odd hc1 hok_er
                      rw [← hd0_eq] at hcl_ok
                      have hvs' : validStateBool .BR (pushO1 1 ((.O1, d0) :: xs)) [] = true := by
                        rw [hpush_eq, hxs] at *
                        dsimp [validStateBool]; rw [hep, hvS]
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨⟨by omega, trivial⟩, hcl_ok⟩
                      refine ⟨⟨mrgL_pushO1 1 hmL, trivial, trivial, hvs'⟩, 4, ?_, ?_⟩
                      · apply progL (by omega) (by dsimp; rw [bitLenL_pushO1]; omega)
                          (fun ⟨_, hc⟩ => nomatch hc)
                      · have heR0 : eR [] = [0] +> eR [] := ListBlank.cons_zero_default.symm
                        have heR_nil2 : eR [] = [0, 0] +> eR [] := by
                          rw [show ([0, 0] : List (Fin 2)) = [0] ++ [0] from rfl,
                            append_assoc_blank, ← heR0, ← heR0]
                        rw [evalCfg_mk_er, evalCfg_mk_br, eL_pushO1 1]
                        conv_lhs => rw [heR_nil2]
                        exact chk 4 4 1 [] [0, 0] [1, 1] [] (eL ((.O1, d0) :: xs)) (eR [])
                          rfl rfl (by decide)
                  | cons fR restR =>
                      rcases fR with ⟨tR, dR⟩
                      cases tR with
                      | W001 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          unfold okEr at hok_er
                          have hpush_eq : pushO1 (3 * dR + 2) ((.O1, d0) :: xs) =
                              (.O1, d0 + 3 * dR + 3) :: xs := rfl
                          have hdiv : (d0 + 3 * dR + 3) / 3 = d0 / 3 + dR + 1 := by omega
                          have hvs' : validStateBool .ER (pushO1 (3 * dR + 2) ((.O1, d0) :: xs))
                              restR = true := by
                            rw [hpush_eq, hxs] at *
                            dsimp [validStateBool]; rw [hep, hvS, hdiv]
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              Bool.and_eq_true, decide_eq_true_eq]
                            exact ⟨by omega, hok_er⟩
                          refine ⟨⟨mrgL_pushO1 _ hmL, mergedRunFrames_tail hmR,
                            anchoredFrames_tail haR, hvs'⟩, 5 * (dR + 1), ?_, ?_⟩
                          · apply progL (by omega) (by dsimp; rw [bitLenL_pushO1]; omega)
                            intro _; simp [topFrameBitLen, frameBitLen, specR]
                          · rw [evalCfg_mk_er]
                            have hsw := sweepErW001 ((.O1, d0) :: xs) dR restR
                            rwa [evalCfg_mk_er] at hsw
                      | D0011 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          have hdR0 : dR = 0 := by cases restR with
                            | nil => exact hmR rfl | cons _ _ => exact hmR.1 rfl
                          subst hdR0
                          unfold okEr at hok_er; simp only [Bool.and_eq_true] at hok_er
                          refine ⟨⟨mrgL_pushZeroFromO1_pushO1 2 hmL,
                            mergedRunFrames_tail hmR, anchoredFrames_tail haR,
                            d0011_L_alg hd0_mod hmL hep hvS hok_er.2⟩, 6, ?_, ?_⟩
                          · apply progL (by omega)
                            · dsimp
                              have hp_eq : pushO1 2 ((.O1, d0) :: xs) = (.O1, d0 + 3) :: xs := rfl
                              rw [hp_eq, bitLenL_pushZeroFromO1, ← hp_eq, bitLenL_pushO1]; omega
                            · intro _; simp [topFrameBitLen, frameBitLen, specR]
                          · rw [evalCfg_mk_er, evalCfg_mk_br, eR_f]
                            have hp_eq : pushO1 2 ((.O1, d0) :: xs) = (.O1, d0 + 3) :: xs := rfl
                            rw [hp_eq, eL_pushZeroFromO1, ← hp_eq, eL_pushO1 2]
                            exact chk 6 4 1 [] [0, 0, 1, 1] [0, 1, 1, 1] []
                              (eL ((.O1, d0) :: xs)) (eR restR) rfl rfl (by decide)
                      | T00111 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          have hdR0 : dR = 0 := by cases restR with
                            | nil => exact hmR rfl | cons _ _ => exact hmR.1 rfl
                          subst hdR0
                          unfold okEr at hok_er; simp only [Bool.and_eq_true] at hok_er
                          rcases t00111_L_alg hd0_mod hmL hep hvS hok_er.2 with ⟨hblL, hmLs', hvs'⟩
                          have hR_eq := finishOnesB_R (pushO1 1 ((.O1, d0) :: xs)) 3 restR
                          refine ⟨⟨hmLs', by rw [hR_eq]; exact mergedRunFrames_tail hmR,
                            by rw [hR_eq]; exact anchoredFrames_tail haR, hvs'⟩, 7, ?_, ?_⟩
                          · apply progL (by omega) hblL
                            intro _; simp [topFrameBitLen, frameBitLen, specR]
                          · rw [evalCfg_mk_er, eR_f (t := .T00111)]
                            have hsplit : specR.word .T00111 +> eR restR =
                                [0, 0] +> ((([1] : List (Fin 2)) ^ 3) +> eR restR) := rfl
                            rw [hsplit]
                            have h4 : ((eL ((.O1, d0) :: xs)) {{4}}>
                                ([0, 0] +> ((([1] : List (Fin 2)) ^ 3) +> eR restR)))
                                [target_tm]⊢^{4}
                                ((eL (pushO1 1 ((.O1, d0) :: xs))) {{1}}>
                                  ((([1] : List (Fin 2)) ^ 3) +> eR restR)) := by
                              rw [eL_pushO1 1]
                              exact chk 4 4 1 [] [0, 0] [1, 1] [] _ _ rfl rfl (by decide)
                            exact multiStep_trans h4 (finishOnesB_raw 3
                              (pushO1 1 ((.O1, d0) :: xs)) restR)
                      | W01 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          have hdR0 : dR = 0 := by cases restR with
                            | nil => exact hmR rfl | cons _ _ => exact hmR.1 rfl
                          subst hdR0
                          unfold okEr at hok_er; simp only [Bool.and_eq_true] at hok_er
                          have hpush_eq : pushO1 1 ((.O1, d0) :: xs) = (.O1, d0 + 2) :: xs := rfl
                          have hdiv : (d0 + 2) / 3 = d0 / 3 := by omega
                          have hvs' : validStateBool .FR (pushO1 1 ((.O1, d0) :: xs)) restR
                            = true := by
                            rw [hpush_eq, hxs] at *
                            dsimp [validStateBool]; rw [hep, hvS, hdiv]
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              Bool.and_eq_true, decide_eq_true_eq]
                            exact ⟨by omega, hok_er.2⟩
                          refine ⟨⟨mrgL_pushO1 1 hmL, mergedRunFrames_tail hmR,
                            anchoredFrames_tail haR, hvs'⟩, 2, ?_, ?_⟩
                          · apply progL (by omega) (by dsimp; rw [bitLenL_pushO1]; omega)
                            intro _; simp [topFrameBitLen, frameBitLen, specR]
                          · rw [evalCfg_mk_er, evalCfg_mk_fr, eR_f, eL_pushO1 1]
                            exact chk 2 4 0 [] [0, 1] [1, 1] []
                              (eL ((.O1, d0) :: xs)) (eR restR) rfl rfl (by decide)
                      | D011 | T0111 => dsimp [stepMacro] at hsm; nomatch hsm
                      | Z00 =>
                          have hdR0 : dR = 0 := by cases restR with
                            | nil => exact hmR rfl | cons _ _ => exact hmR.1 rfl
                          subst hdR0
                          have hd0_eq : 3 * (d0 / 3) + 2 = d0 + 2 := by omega
                          have hm_rest := mergedRunFrames_tail hmR
                          have ha_rest := anchoredFrames_tail haR
                          have hm_Rs1 := mrgR_peelZeroR hm_rest
                          have ha_Rs1 := ancR_peelZeroR ha_rest
                          have hf1_o01 : ∃ df1, f1 = (.O01, df1) := by
                            rcases f1 with ⟨tf1, df1⟩
                            cases tf1 with
                            | O1 => rw [hxs] at hvS; nomatch hvS
                            | O01 => exact ⟨df1, rfl⟩
                          rcases hf1_o01 with ⟨df1, hf1_eq⟩
                          rcases z00_step_ok hmR haR hb_odd hb7 hc_odd hc1 hok_er with
                            ⟨hne_rest, ⟨hp0, hok_cl⟩ | h12⟩
                          · rw [hd0_eq] at hok_cl
                            have hm0 : MergedRunFrames specR ((.W01, 0) :: (peelZeroR restR).2) :=
                              mergedRunFrames_cons_fixed rfl hm_Rs1
                            have ha0 : AnchoredFrames specR ((.W01, 0) :: (peelZeroR restR).2) :=
                              ancR_nz (by decide) 0 ha_Rs1
                            have hne0 : ((.W01, 0) :: (peelZeroR restR).2) ≠ [] := fun hc =>
                              nomatch hc
                            set R_cl := pushZerosR (d0 + 2) ((.W01, 0) :: (peelZeroR restR).2)
                            have hsm_cl : stepClChain xs R_cl = some s' := by
                              rw [hxs, hf1_eq] at hsm
                              dsimp [stepMacro] at hsm; rw [ite_eq_left hp0] at hsm
                              rw [hxs, hf1_eq]; exact hsm
                            rcases stepClChain_alg hm_xs hvS hep
                              (mrgR_pushZerosR _ hm0) (ancR_pushZerosR _ hne0 ha0) hok_cl with
                              ⟨s'', hs'', _, hblR_cl, _, hmLs', hmRs', haRs', hvs'⟩
                            rw [hsm_cl] at hs''; injection hs'' with heq; subst heq
                            rcases stepClChain_raw xs R_cl hsm_cl with ⟨n_cl, hn7, hraw_cl⟩
                            have hbl_R_le : stackBitLen specR ((.Z00, 0) :: restR)
                              ≤ stackBitLen specR s'.R := by
                              rw [bitLenR_Z00]
                              have hb := bitLenR_peel_plus_tok (tok := .W01)
                                (d0 + 2) hm_rest ha_rest hne_rest
                                (Or.inl ⟨hp0, rfl⟩)
                              dsimp only [R_cl] at *; omega
                            refine ⟨⟨hmLs', hmRs', haRs', hvs'⟩, 5 + (d0 + 3) + n_cl, ?_, ?_⟩
                            · apply progR (by omega) hbl_R_le
                              intro _; simp [topFrameBitLen, frameBitLen, specL]; omega
                            · rw [evalCfg_mk_er]
                              exact multiStep_trans (er_z00_to_cl_raw d0 xs restR
                                (Or.inl ⟨hp0, rfl⟩)) hraw_cl
                          · have close_z00_cl : ∀ tok : TokR,
                                (((peelZeroR restR).1 = 1 ∧ tok = .D011) ∨
                                 ((peelZeroR restR).1 = 2 ∧ tok = .T0111)) →
                                mkSys .CL xs (pushZerosR (d0 + 2) ((tok, 0) :: (peelZeroR restR).2))
                                  = s' →
                                okClXs (compSl xs) (stackBitLen specL xs)
                                  (pushZerosR (d0 + 2) ((tok, 0) :: (peelZeroR restR).2)) 3 = true →
                                ValidState s' ∧ ∃ n,
                                  StrictFrameProgress specL specR ⟨.ER, rL, rR, (.O1, d0) :: xs,
                                    (.Z00, 0) :: restR⟩ s' n ∧
                                  ((evalCfg ⟨.ER, rL, rR, (.O1, d0) :: xs, (.Z00, 0) :: restR⟩)
                                    [target_tm]⊢^{n} evalCfg s') := by
                              intro tok htok12 hs'_eq hok_cl
                              subst hs'_eq
                              rcases tok_word_eq_ones (Or.inr htok12) with ⟨_, hnz, hst⟩
                              have hm0 : MergedRunFrames specR ((tok, 0) :: (peelZeroR restR).2) :=
                                mergedRunFrames_cons_fixed hst hm_Rs1
                              have ha0 : AnchoredFrames specR ((tok, 0) :: (peelZeroR restR).2) :=
                                ancR_nz hnz 0 ha_Rs1
                              have hne0 : ((tok, 0) :: (peelZeroR restR).2) ≠ [] := fun hc =>
                                nomatch hc
                              set R_cl := pushZerosR (d0 + 2) ((tok, 0) :: (peelZeroR restR).2)
                              have hvs_cl : validStateBool .CL xs R_cl = true := by
                                rw [hxs, hf1_eq] at hep hvS hok_cl ⊢
                                cases r1 with
                                | nil => nomatch hvS
                                | cons _ _ =>
                                    dsimp [validStateBool]; rw [hep, hvS]; simpa using hok_cl
                              have hbl_R_le : stackBitLen specR ((.Z00, 0) :: restR)
                                ≤ stackBitLen specR R_cl := by
                                rw [bitLenR_Z00]
                                have hb := bitLenR_peel_plus_tok (tok := tok)
                                  (d0 + 2) hm_rest ha_rest hne_rest
                                  (Or.inr htok12)
                                dsimp only [R_cl] at *; omega
                              refine ⟨⟨hm_xs, mrgR_pushZerosR _ hm0, ancR_pushZerosR _ hne0 ha0,
                                hvs_cl⟩,
                                5 + (d0 + 3), ?_, ?_⟩
                              · apply progR (by omega) hbl_R_le
                                intro _; simp [topFrameBitLen, frameBitLen, specL]; omega
                              · rw [evalCfg_mk_er, evalCfg_mk_cl]
                                exact er_z00_to_cl_raw d0 xs restR (Or.inr htok12)
                            rcases h12 with ⟨hp1, hok_cl⟩ | ⟨hp2, hok_cl⟩
                            · rw [hd0_eq] at hok_cl
                              rw [hxs, hf1_eq] at hsm; dsimp [stepMacro] at hsm
                              rw [ite_eq_right (by omega), ite_eq_left hp1] at hsm
                              exact close_z00_cl .D011 (Or.inl ⟨hp1, rfl⟩)
                                (by rw [hxs, hf1_eq]; exact Option.some.inj hsm) hok_cl
                            · rw [hd0_eq] at hok_cl
                              rw [hxs, hf1_eq] at hsm; dsimp [stepMacro] at hsm
                              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                                ite_eq_left hp2] at hsm
                              exact close_z00_cl .T0111 (Or.inr ⟨hp2, rfl⟩)
                                (by rw [hxs, hf1_eq]; exact Option.some.inj hsm) hok_cl

private theorem stepMacro_none_halts :
    ∀ s, ValidState s → stepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
          ∧ (step target_tm cfg_h).isNone := by
  intro s hv hsm
  rcases s with ⟨m, rL, rR, L, R⟩
  rcases hv with ⟨hmL, hmR, haR, hvB⟩
  cases m with
  | CL =>
      cases L with
      | nil => nomatch hvB
      | cons f0 restL =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 => rw [vsb_o1_not_cl] at hvB; nomatch hvB
          | O01 =>
              cases restL with
              | nil => nomatch hvB
              | cons f1 r1 =>
                  dsimp [validStateBool] at hvB
                  cases hep : isEpL ((.O01, d0) :: f1 :: r1) <;> rw [hep] at hvB
                  · cases hvS : validSlStruct ((.O01, d0) :: f1 :: r1) <;> rw [hvS] at hvB
                    · nomatch hvB
                    · rcases stepClChain_alg hmL hvS hep hmR haR hvB with ⟨s', hs', _⟩
                      dsimp [stepMacro] at hsm; rw [hs'] at hsm; nomatch hsm
                  · simp only [↓reduceIte] at hvB
                    rcases f1 with ⟨t1, d1⟩
                    cases t1 with
                    | O01 => exact False.elim (hmL.2.1 (by decide) rfl)
                    | O1 =>
                        cases r1 with
                        | nil => nomatch hvB
                        | cons f2 r2 =>
                            have hd01 : d0 = 0 ∧ d1 % 2 = 0 := by
                              cases d0 with
                              | zero =>
                                  simp only [isEpL, decide_eq_true_eq] at hep; exact ⟨rfl, hep⟩
                              | succ _ => nomatch hep
                            rcases hd01 with ⟨rfl, hd1_ev⟩
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hvB
                            rcases stepClChain_ep_alg hd1_ev hvB.1.2
                              (mergedRunFrames_tail (mergedRunFrames_tail hmL)) hvB.1.1 hmR haR
                                hvB.2 with
                              ⟨s', hs', _⟩
                            dsimp [stepMacro] at hsm; rw [hs'] at hsm; nomatch hsm
  | FR =>
      cases L with
      | nil => nomatch hvB
      | cons f0 xs =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O01 => cases xs <;> nomatch hvB
          | O1 =>
              cases hxs : xs with
              | nil => rw [hxs] at hvB; nomatch hvB
              | cons f1 r1 =>
                  rw [hxs] at hvB; dsimp [validStateBool] at hvB
                  cases hep : isEpL (f1 :: r1) <;> rw [hep] at hvB
                  · cases hvS : validSlStruct (f1 :: r1) <;> rw [hvS] at hvB
                    · nomatch hvB
                    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        Bool.and_eq_true, decide_eq_true_eq] at hvB
                      rw [← hxs] at hep hvS hvB
                      rcases fr_617_alg hvB.1 (mergedRunFrames_tail hmL) hvS hmR haR
                        hvB.2 with ⟨hp0, hcases⟩
                      rcases f1 with ⟨tf1, df1⟩
                      cases tf1 with
                      | O1 => rw [hxs] at hvS; nomatch hvS
                      | O01 =>
                          rw [hxs] at hsm; dsimp [stepMacro] at hsm; rw [ite_eq_left hp0] at hsm
                          rcases hcases with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                          · rw [h0] at hsm; dsimp at hsm; nomatch hsm
                          · rw [h1] at hsm; dsimp at hsm; nomatch hsm
                          · rw [h2] at hsm; dsimp at hsm; nomatch hsm
                  · simp only [↓reduceIte] at hvB
                    rcases f1 with ⟨tf1, df1⟩
                    cases tf1 with
                    | O1 => nomatch hep
                    | O01 =>
                        cases df1 with
                        | succ _ => nomatch hep
                        | zero =>
                            cases r1 with
                            | nil => nomatch hep
                            | cons b bs =>
                                rcases b with ⟨tb, db⟩
                                cases tb with
                                | O01 => nomatch hep
                                | O1 =>
                                    cases bs with
                                    | nil => nomatch hvB
                                    | cons _ _ => simp only [ite_self] at hvB; nomatch hvB
  | BR =>
      cases L with
      | nil => nomatch hvB
      | cons f0 restL =>
          rcases f0 with ⟨t0, d0⟩
          cases t0 with
          | O1 =>
              cases restL with
              | nil => nomatch hvB
              | cons f1 r1 =>
                  dsimp [validStateBool] at hvB
                  cases hep : isEpL (f1 :: r1) <;> rw [hep] at hvB
                  · cases hvS : validSlStruct (f1 :: r1) <;> rw [hvS] at hvB
                    · nomatch hvB
                    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        Bool.and_eq_true, decide_eq_true_eq] at hvB
                      rcases hvB with ⟨⟨_, rfl⟩, _⟩
                      dsimp [stepMacro, peelZeroR] at hsm; nomatch hsm
                  · simp only [↓reduceIte] at hvB
                    rcases f1 with ⟨tf1, df1⟩
                    cases tf1 with
                    | O1 => nomatch hep
                    | O01 =>
                        cases df1 with
                        | succ _ => nomatch hep
                        | zero =>
                            cases r1 with
                            | nil => nomatch hep
                            | cons f2 r2 =>
                                rcases f2 with ⟨tf2, df2⟩
                                cases tf2 with
                                | O01 => nomatch hep
                                | O1 =>
                                    cases r2 with
                                    | nil => nomatch hvB
                                    | cons f3 r3 =>
                                        simp only at hvB
                                        cases hvS3 : validSlStruct (f3 :: r3) <;> rw [hvS3] at hvB
                                        · nomatch hvB
                                        · cases hj3 : decide (1 ≤ df2 / 2) <;> rw [hj3] at hvB
                                          · nomatch hvB
                                          · simp only [Bool.not_true, Bool.or_self,
                                              Bool.false_eq_true,
                                              ↓reduceIte, Bool.and_eq_true,
                                                decide_eq_true_eq] at hvB
                                            rcases hvB with ⟨⟨_, rfl⟩, _⟩
                                            dsimp [stepMacro, peelZeroR] at hsm; nomatch hsm
          | O01 =>
              cases restL with
              | nil => nomatch hvB
              | cons f1 r1 =>
                  dsimp [stepMacro] at hsm; dsimp [validStateBool] at hvB
                  cases hep : isEpL ((.O01, d0) :: f1 :: r1) <;> rw [hep] at hvB
                  · cases hvS : validSlStruct ((.O01, d0) :: f1 :: r1) <;> rw [hvS] at hvB
                    · nomatch hvB
                    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hvB
                      by_cases hc1 : compSl ((.O01, d0) :: f1 :: r1) = 1
                      · rw [ite_eq_left hc1] at hvB
                        rcases compSl_eq_one_iff hmL hvS hep hc1 with ⟨j, hj2, hL_eq, _⟩
                        injection hL_eq with hd0_eq htl_eq
                        injection hd0_eq with _ hd0_z; subst hd0_z
                        injection htl_eq with hf1_eq hr1_eq; subst hf1_eq hr1_eq
                        dsimp at hvB
                        rcases stepBrEp_alg (d1 := 2 * j) (tailL := []) (by omega)
                          (Or.inl ⟨rfl, rfl, rfl, by omega⟩) hmR haR hvB with ⟨s', hs', _⟩
                        rw [hs'] at hsm; nomatch hsm
                      · rw [ite_eq_right hc1] at hvB
                        rcases stepBrNormal_alg hmL hvS hep hmR haR hvB with ⟨s', hs', _⟩
                        rw [hs'] at hsm; nomatch hsm
                  · simp only [↓reduceIte] at hvB
                    rcases f1 with ⟨t1, d1⟩
                    cases t1 with
                    | O01 => exact False.elim (hmL.2.1 (by decide) rfl)
                    | O1 =>
                        cases r1 with
                        | nil => nomatch hvB
                        | cons f2 r2 =>
                            have hd0_z : d0 = 0 ∧ d1 % 2 = 0 := by
                              cases d0 with
                              | zero =>
                                  simp only [isEpL, decide_eq_true_eq] at hep; exact ⟨rfl, hep⟩
                              | succ _ => nomatch hep
                            rcases hd0_z with ⟨rfl, hd1_ev⟩
                            simp only [Bool.and_eq_true] at hvB
                            rcases stepBrEp_alg hd1_ev
                              (Or.inr ⟨f2, r2, rfl,
                                mergedRunFrames_tail (mergedRunFrames_tail hmL),
                                hvB.1, rfl, rfl⟩)
                              hmR haR hvB.2 with ⟨s', hs', _⟩
                            rw [hs'] at hsm; nomatch hsm
  | ER =>
      cases R with
      | nil => dsimp [stepMacro] at hsm; nomatch hsm
      | cons fR restR =>
          rcases fR with ⟨tR, dR⟩
          cases tR with
          | W001 | D0011 | T00111 | W01 => dsimp [stepMacro] at hsm; nomatch hsm
          | D011 =>
              have hdR0 : dR = 0 := by cases restR with
                | nil => exact hmR rfl | cons _ _ => exact hmR.1 rfl
              subst hdR0
              refine ⟨2, ([1, 1] +> eL L) {{0}}> ([1] +> eR restR), by decide, by decide, ?_, ?_⟩
              · rw [evalCfg_mk_er, eR_f]
                exact chk 2 4 0 [] [0, 1, 1] [1, 1] [1] (eL L) (eR restR) rfl rfl (by decide)
              · have hnone : step target_tm (([1, 1] +> eL L) {{0}}> ([1] +> eR restR)) = none :=
                  step_headRight_none rfl ([1, 1] +> eL L) (eR restR)
                rw [hnone]; rfl
          | T0111 =>
              have hdR0 : dR = 0 := by cases restR with
                | nil => exact hmR rfl | cons _ _ => exact hmR.1 rfl
              subst hdR0
              refine ⟨2, ([1, 1] +> eL L) {{0}}> ([1, 1] +> eR restR), by decide, by decide, ?_, ?_⟩
              · rw [evalCfg_mk_er, eR_f]
                exact chk 2 4 0 [] [0, 1, 1, 1] [1, 1] [1, 1] (eL L) (eR restR) rfl rfl (by decide)
              · have hnone : step target_tm (([1, 1] +> eL L) {{0}}> ([1, 1] +> eR restR)) = none :=
                  step_headRight_none rfl ([1, 1] +> eL L) ([1] +> eR restR)
                rw [hnone]; rfl
          | Z00 =>
              cases L with
              | nil => nomatch hvB
              | cons f0 xs =>
                  rcases f0 with ⟨t0, d0⟩
                  cases t0 with
                  | O01 => cases xs <;> nomatch hvB
                  | O1 =>
                      cases hxs : xs with
                      | nil => rw [hxs] at hvB; nomatch hvB
                      | cons f1 r1 =>
                          rw [hxs] at hvB; dsimp [validStateBool] at hvB
                          cases hep : isEpL (f1 :: r1) <;> rw [hep] at hvB
                          · cases hvS : validSlStruct (f1 :: r1) <;> rw [hvS] at hvB
                            · nomatch hvB
                            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                Bool.and_eq_true, decide_eq_true_eq] at hvB
                              rw [← hxs] at hep hvS hvB
                              have hm_xs := mergedRunFrames_tail hmL
                              rcases validSlStruct_props hm_xs hvS with ⟨hb_odd, hb7, hc_odd, hc1,
                                _⟩
                              have hd0_eq : 3 * (d0 / 3) + 2 = d0 + 2 := by omega
                              rcases f1 with ⟨tf1, df1⟩
                              cases tf1 with
                              | O1 => rw [hxs] at hvS; nomatch hvS
                              | O01 =>
                                  rcases z00_step_ok hmR haR hb_odd hb7 hc_odd hc1 hvB.2 with
                                    ⟨_, ⟨hp0, hok_cl⟩ | ⟨hp1, _⟩ | ⟨hp2, _⟩⟩
                                  · rw [hd0_eq] at hok_cl
                                    have hm_Rs1 := mrgR_peelZeroR (mergedRunFrames_tail hmR)
                                    have ha_Rs1 := ancR_peelZeroR (anchoredFrames_tail haR)
                                    have hm0 : MergedRunFrames specR
                                      ((.W01, 0) :: (peelZeroR restR).2) :=
                                      mergedRunFrames_cons_fixed rfl hm_Rs1
                                    have ha0 : AnchoredFrames specR
                                      ((.W01, 0) :: (peelZeroR restR).2) :=
                                      ancR_nz (by decide) 0 ha_Rs1
                                    rcases stepClChain_alg hm_xs hvS hep
                                      (mrgR_pushZerosR _ hm0) (ancR_pushZerosR _ (fun hc =>
                                        nomatch hc) ha0)
                                      hok_cl with ⟨s', hs', _⟩
                                    rw [hxs] at hsm hs'; dsimp [stepMacro] at hsm
                                    rw [ite_eq_left hp0, hs'] at hsm; nomatch hsm
                                  · rw [hxs] at hsm; dsimp [stepMacro] at hsm
                                    rw [ite_eq_right (by omega), ite_eq_left hp1] at hsm; nomatch
                                      hsm
                                  · rw [hxs] at hsm; dsimp [stepMacro] at hsm
                                    rw [ite_eq_right (by omega), ite_eq_right (by omega),
                                      ite_eq_left hp2] at hsm; nomatch hsm
                          · simp only [↓reduceIte] at hvB
                            rcases f1 with ⟨tf1, df1⟩
                            cases tf1 with
                            | O1 => nomatch hep
                            | O01 =>
                                cases df1 with
                                | succ _ => nomatch hep
                                | zero =>
                                    cases r1 with
                                    | nil => nomatch hep
                                    | cons f2 r2 =>
                                        rcases f2 with ⟨tf2, df2⟩
                                        cases tf2 with
                                        | O01 => nomatch hep
                                        | O1 =>
                                            cases r2 with
                                            | nil => nomatch hvB
                                            | cons f3 r3 =>
                                                simp only at hvB
                                                have hdf2_ev : df2 % 2 = 0 := by
                                                  simpa [isEpL] using hep
                                                cases hvS3 : validSlStruct (f3 :: r3) <;> rw
                                                  [hvS3] at hvB
                                                · nomatch hvB
                                                · cases hj3 : decide (1 ≤ df2 / 2) <;> rw
                                                    [hj3] at hvB
                                                  · nomatch hvB
                                                  · simp only [Bool.not_true, Bool.or_self,
                                                      Bool.false_eq_true,
                                                      ↓reduceIte, Bool.and_eq_true,
                                                        decide_eq_true_eq] at hvB
                                                    rcases hvB with ⟨_, hok_ep⟩
                                                    cases restR with
                                                    | nil => unfold okErEp at hok_ep; nomatch hok_ep
                                                    | cons g gs =>
                                                        unfold okErEp at hok_ep;
                                                        dsimp only at hok_ep
                                                        have hd0_eq : 3 * (d0 / 3) + 2 = d0
                                                          + 2 := by omega
                                                        by_cases hp0 : (peelZeroR (g :: gs)).1 = 0
                                                        · rw [ite_eq_left hp0, hd0_eq] at hok_ep
                                                          have hm_Rs1 :=
                                                            mrgR_peelZeroR
                                                              (mergedRunFrames_tail hmR)
                                                          have ha_Rs1 :=
                                                            ancR_peelZeroR (anchoredFrames_tail haR)
                                                          have hm0 : MergedRunFrames specR
                                                            ((.W01, 0)
                                                              :: (peelZeroR (g :: gs)).2) :=
                                                            mergedRunFrames_cons_fixed rfl hm_Rs1
                                                          have ha0 : AnchoredFrames specR
                                                            ((.W01, 0)
                                                              :: (peelZeroR (g :: gs)).2) :=
                                                            ancR_nz (by decide) 0 ha_Rs1
                                                          have hm_sl : MergedRunFrames specL
                                                            (f3 :: r3) := by
                                                            dsimp at hmL; rw [hxs] at hmL
                                                            exact mergedRunFrames_tail
                                                              (mergedRunFrames_tail
                                                                (mergedRunFrames_tail hmL))
                                                          rcases stepClChain_ep_alg hdf2_ev
                                                            (of_decide_eq_true hj3) hm_sl hvS3
                                                            (mrgR_pushZerosR _ hm0)
                                                              (ancR_pushZerosR _ (fun hc =>
                                                                nomatch hc) ha0)
                                                            hok_ep with ⟨s', hs', _⟩
                                                          rw [hxs] at hsm; dsimp [stepMacro] at hsm
                                                          rw [ite_eq_left hp0, hs'] at hsm;
                                                          nomatch hsm
                                                        · rw [ite_eq_right hp0] at hok_ep
                                                          by_cases hp1 : (peelZeroR (g :: gs)).1 = 1
                                                          · rw [hxs] at hsm;
                                                            dsimp [stepMacro] at hsm
                                                            rw [ite_eq_right hp0,
                                                              ite_eq_left hp1] at hsm;
                                                            nomatch hsm
                                                          · rw [ite_eq_right hp1] at hok_ep
                                                            by_cases hp2 : (peelZeroR (g :: gs)).1
                                                              = 2
                                                            · rw [hxs] at hsm;
                                                              dsimp [stepMacro] at hsm
                                                              rw [ite_eq_right hp0,
                                                                ite_eq_right hp1,
                                                                  ite_eq_left hp2] at hsm;
                                                              nomatch hsm
                                                            · rw [ite_eq_right hp2] at hok_ep;
                                                              nomatch hok_ep

-- ============================================================================
-- 8. Unbounded Depth, Orbit Checkpoints, and Goal Theorem
-- ============================================================================

private def s0 : Sys := mkSys .BR [(.O01, 2), (.O1, 0)] [(.W001, 0)]
private def s64 : Sys := mkSys .CL [(.O01, 1), (.O1, 1), (.O01, 1), (.O1, 3), (.O01, 0), (.O1, 3),
    (.O01, 3), (.O1, 0)] [(.Z00, 0), (.D011, 0)]
private theorem reach_s64 : iterWordMacro stepMacro 64 s0 = some s64 := rfl
private def s128 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 1),
    (.O1, 7), (.O01, 0), (.O1, 3), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
private theorem reach_s128 : iterWordMacro stepMacro 128 s0 = some s128 := by
  change iterWordMacro stepMacro (64 + 64) s0 = some s128
  rw [iterWordMacro_add, reach_s64]; rfl
private def s192 : Sys := mkSys .ER [(.O1, 3), (.O01, 0), (.O1, 5), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 5), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 0)]
private theorem reach_s192 : iterWordMacro stepMacro 192 s0 = some s192 := by
  change iterWordMacro stepMacro (128 + 64) s0 = some s192
  rw [iterWordMacro_add, reach_s128]; rfl
private def s256 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 3), (.O01, 2),
    (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]
private theorem reach_s256 : iterWordMacro stepMacro 256 s0 = some s256 := by
  change iterWordMacro stepMacro (192 + 64) s0 = some s256
  rw [iterWordMacro_add, reach_s192]; rfl
private def s320 : Sys := mkSys .ER [(.O1, 3), (.O01, 0), (.O1, 9), (.O01, 0), (.O1, 3), (.O01, 0),
    (.O1, 5), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 0)]
private theorem reach_s320 : iterWordMacro stepMacro 320 s0 = some s320 := by
  change iterWordMacro stepMacro (256 + 64) s0 = some s320
  rw [iterWordMacro_add, reach_s256]; rfl
private def s384 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 1), (.O1, 7), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]
private theorem reach_s384 : iterWordMacro stepMacro 384 s0 = some s384 := by
  change iterWordMacro stepMacro (320 + 64) s0 = some s384
  rw [iterWordMacro_add, reach_s320]; rfl
private def s448 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 2),
    (.O1, 9), (.O01, 3), (.O1, 0)] [(.W001, 1), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 3)]
private theorem reach_s448 : iterWordMacro stepMacro 448 s0 = some s448 := by
  change iterWordMacro stepMacro (384 + 64) s0 = some s448
  rw [iterWordMacro_add, reach_s384]; rfl
private def s512 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 11), (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 2), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
private theorem reach_s512 : iterWordMacro stepMacro 512 s0 = some s512 := by
  change iterWordMacro stepMacro (448 + 64) s0 = some s512
  rw [iterWordMacro_add, reach_s448]; rfl
private def s576 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 3), (.O01, 5),
    (.O1, 1), (.O01, 2), (.O1, 0)] [(.W001, 2), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.W01, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
private theorem reach_s576 : iterWordMacro stepMacro 576 s0 = some s576 := by
  change iterWordMacro stepMacro (512 + 64) s0 = some s576
  rw [iterWordMacro_add, reach_s512]; rfl
private def s640 : Sys := mkSys .ER [(.O1, 3), (.O01, 0), (.O1, 5), (.O01, 3), (.O1, 1), (.O01, 3),
    (.O1, 1), (.O01, 2), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.W001, 1), (.Z00, 0), (.Z00, 0), (.W01, 0)]
private theorem reach_s640 : iterWordMacro stepMacro 640 s0 = some s640 := by
  change iterWordMacro stepMacro (576 + 64) s0 = some s640
  rw [iterWordMacro_add, reach_s576]; rfl
private def s704 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 5), (.O01, 0),
    (.O1, 3), (.O01, 3), (.O1, 1), (.O01, 2), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W001, 2), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W001, 1)]
private theorem reach_s704 : iterWordMacro stepMacro 704 s0 = some s704 := by
  change iterWordMacro stepMacro (640 + 64) s0 = some s704
  rw [iterWordMacro_add, reach_s640]; rfl
private def s768 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 1), (.O1, 3), (.O01, 1),
    (.O1, 1), (.O01, 2), (.O1, 1), (.O01, 2), (.O1, 0)] [(.W001, 2), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0), (.W001, 1)]
private theorem reach_s768 : iterWordMacro stepMacro 768 s0 = some s768 := by
  change iterWordMacro stepMacro (704 + 64) s0 = some s768
  rw [iterWordMacro_add, reach_s704]; rfl
private def s832 : Sys := mkSys .ER [(.O1, 3), (.O01, 0), (.O1, 5), (.O01, 3), (.O1, 3), (.O01, 2),
    (.O1, 1), (.O01, 2), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.W01, 0), (.W001, 3)]
private theorem reach_s832 : iterWordMacro stepMacro 832 s0 = some s832 := by
  change iterWordMacro stepMacro (768 + 64) s0 = some s832
  rw [iterWordMacro_add, reach_s768]; rfl
private def s1 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.W01, 0)]
private theorem reach_s1 : iterWordMacro stepMacro 1 s0 = some s1 := rfl
private def s2 : Sys := mkSys .FR [(.O1, 2), (.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] []
private theorem reach_s2 : iterWordMacro stepMacro 2 s0 = some s2 := rfl
private def s3 : Sys := mkSys .CL [(.O01, 0), (.O1, 1), (.O01, 0), (.O1, 0)] [(.Z00, 0), (.W001, 0)]
private theorem reach_s3 : iterWordMacro stepMacro 3 s0 = some s3 := rfl
private def s5 : Sys := mkSys .CL [(.O01, 0), (.O1, 4)] [(.Z00, 0), (.D011, 0)]
private theorem reach_s5 : iterWordMacro stepMacro 5 s0 = some s5 := rfl
private def s7 : Sys := mkSys .CL [(.O01, 2), (.O1, 0)] [(.Z00, 0), (.T0111, 0)]
private theorem reach_s7 : iterWordMacro stepMacro 7 s0 = some s7 := rfl
private def s8 : Sys := mkSys .ER [(.O1, 0), (.O01, 1), (.O1, 2)] [(.T00111, 0)]
private theorem reach_s8 : iterWordMacro stepMacro 8 s0 = some s8 := rfl
private def s14 : Sys := mkSys .ER [(.O1, 0), (.O01, 2), (.O1, 4)] [(.D0011, 0)]
private theorem reach_s14 : iterWordMacro stepMacro 14 s0 = some s14 := rfl
private def s25 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 0), (.O1, 1), (.O01, 0),
    (.O1, 4)] [(.W001, 1)]
private theorem reach_s25 : iterWordMacro stepMacro 25 s0 = some s25 := rfl
private def s126 : Sys := mkSys .BR [(.O1, 17), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 7), (.O01, 0),
    (.O1, 3), (.O01, 3), (.O1, 0)] []
private theorem reach_s126 : iterWordMacro stepMacro 126 s0 = some s126 := by
  change iterWordMacro stepMacro (64 + 62) s0 = some s126
  rw [iterWordMacro_add, reach_s64]; rfl
private def s127 : Sys := mkSys .CL [(.O01, 0), (.O1, 3), (.O01, 2), (.O1, 7), (.O01, 0), (.O1, 3),
    (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.W001, 0)]
private def s174 : Sys := mkSys .ER [(.O1, 0), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 2),
    (.O1, 5), (.O01, 3), (.O1, 0)] [(.W001, 5)]
private theorem reach_s174 : iterWordMacro stepMacro 174 s0 = some s174 := by
  change iterWordMacro stepMacro (128 + 46) s0 = some s174
  rw [iterWordMacro_add, reach_s128]; rfl
private def s175 : Sys := mkSys .ER [(.O1, 18), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 2),
    (.O1, 5), (.O01, 3), (.O1, 0)] []
private def s468 : Sys := mkSys .BR [(.O1, 26), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 9), (.O01, 3), (.O1, 0)] []
private theorem reach_s468 : iterWordMacro stepMacro 468 s0 = some s468 := by
  change iterWordMacro stepMacro (448 + 20) s0 = some s468
  rw [iterWordMacro_add, reach_s448]; rfl
private def s469 : Sys := mkSys .CL [(.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0), (.O1, 9),
    (.O01, 3), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.W01, 0)]
private def s854 : Sys := mkSys .BR [(.O1, 29), (.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0),
    (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 2), (.O1, 0)] []
private theorem reach_s854 : iterWordMacro stepMacro 854 s0 = some s854 := by
  change iterWordMacro stepMacro (832 + 22) s0 = some s854
  rw [iterWordMacro_add, reach_s832]; rfl
private def s855 : Sys := mkSys .CL [(.O01, 0), (.O1, 3), (.O01, 2), (.O1, 1), (.O01, 0), (.O1, 3),
    (.O01, 2), (.O1, 1), (.O01, 2), (.O1, 0)] [(.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
      (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0), (.Z00, 0),
        (.Z00, 0), (.Z00, 0), (.W001, 0)]
private theorem reach_s855 : iterWordMacro stepMacro 855 s0 = some s855 := by
  change iterWordMacro stepMacro (832 + 23) s0 = some s855
  rw [iterWordMacro_add, reach_s832]; rfl

private def altFrames : ℕ → List (TokL × ℕ)
  | 0 => [(.O01, 2), (.O1, 0)]
  | D + 1 => (.O01, 1) :: (.O1, 1) :: altFrames D

private theorem altFrames_props :
    ∀ D : ℕ,
      (∃ d0 f1 r1, altFrames D = (.O01, d0) :: f1 :: r1) ∧
      MergedRunFrames specL (altFrames D) ∧
      isEpL (altFrames D) = false ∧
      validSlStruct (altFrames D) = true ∧
      D ≤ (altFrames D).length
  | 0 => ⟨⟨2, (.O1, 0), [], rfl⟩,
      mrgL_pushO01 2 (mrgL_pushO1 0 mrgL_nil),
      rfl, by decide, by simp [altFrames]⟩
  | D + 1 => by
      rcases altFrames_props D with ⟨⟨d0, f1, r1, heq⟩, hm, _, hvs, hlen⟩
      have hvs_in : validSlTail (f1 :: r1) = true ∧ 7 ≤ stackBitLen specL (altFrames D) := by
        simpa [validSlStruct, heq] using hvs
      refine ⟨⟨1, (.O1, 1), altFrames D, rfl⟩, ?_, rfl, ?_, by simp [altFrames]; omega⟩
      · dsimp [altFrames]
        have hm1 : MergedRunFrames specL ((.O1, 1) :: altFrames D) := by
          rw [heq] at hm ⊢
          exact mrgL_pushO1 1 hm
        exact mrgL_pushO01 1 hm1
      · dsimp [altFrames]
        rw [heq]
        simp only [validSlStruct, validSlTail, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by decide, hvs_in.1⟩, ?_⟩
        rw [← heq]; simp [bitLenL_O01, bitLenL_O1]; omega

private theorem valid_s_depth (D : ℕ) :
    ValidState (mkSys .ER ((.O1, 0) :: altFrames D) []) ∧
    D ≤ (mkSys .ER ((.O1, 0) :: altFrames D) []).L.length +
      (mkSys .ER ((.O1, 0) :: altFrames D) []).R.length := by
  rcases altFrames_props D with ⟨⟨d0, f1, r1, heq⟩, hm, hep, hvs, hlen⟩
  rcases validSlStruct_props hm hvs with ⟨hb_odd, hb7, _, hc1, hc_lt⟩
  refine ⟨⟨?_, trivial, trivial, ?_⟩, by dsimp; omega⟩
  · rw [heq] at hm ⊢
    exact mrgL_pushO1 0 hm
  · rw [heq] at hep hvs hb_odd hb7 hc1 hc_lt ⊢
    dsimp [validStateBool]
    rw [hep, hvs]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨trivial, ?_⟩
    unfold okEr
    rw [okAll2Core_iff]
    simp only [kAfterAll2, dropAll2]
    set M := (stackBitLen specL ((.O01, d0) :: f1 :: r1) - 1) / 2
    have hM3 : 3 ≤ M := by omega
    have hp8 : 8 ≤ 2 ^ M := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM3
    exact ⟨⟨by omega, hc1⟩, by omega⟩

private def s_fam (d : ℕ) : Sys := mkSys .ER [(.O1, 0), (.O01, d + 3), (.O1, 0)] [(.W001, d)]

private theorem valid_s_fam (d : ℕ) : ValidState (s_fam d) := by
  refine ⟨mrgL_pushO1 0 (mrgL_pushO01 (d + 3) (mrgL_pushO1 0 mrgL_nil)),
    mrgR_pushW001 d mrgR_nil,
    ancR_nz (t := .W001) (by decide) d trivial, ?_⟩
  have hbl : stackBitLen specL [(.O01, d + 3), (.O1, 0)] = 2 * d + 9 := by
    simp only [stackBitLen, frameBitLen, specL, List.length]; omega
  have hcs : compSl [(.O01, d + 3), (.O1, 0)] = 2 ^ (d + 4) - 1 := by
    simp [compSl]
  have hnotlt : ¬(2 * d + 9 < 7) := by omega
  have hv : validStateBool (s_fam d).mode (s_fam d).L (s_fam d).R =
      okEr 0 (2 ^ (d + 4) - 1) (2 * d + 9) [(.W001, d)] 3 := by
    simp [s_fam, validStateBool, isEpL, validSlStruct, validSlTail, hbl, hcs]
  rw [hv]
  unfold okEr; unfold okEr
  rw [okAll2Core_iff]
  simp only [kAfterAll2, dropAll2]
  have hdiv : (2 * d + 9 - 1) / 2 = d + 4 := by omega
  rw [hdiv, show d + 4 = 4 + d by omega, show 0 + d + 1 = 1 + d by omega,
    Nat.pow_add 2 4 d, Nat.pow_add 2 1 d]
  have hp_d : 1 ≤ 2 ^ d := Nat.one_le_pow _ 2 (by omega)
  change (2 * (1 + d) + 3 ≤ 2 * d + 9 ∧ 0 < 16 * 2 ^ d - 1) ∧
    (16 * 2 ^ d - 1) + 4 * (2 * 2 ^ d) ≤ 0 + 2 * (16 * 2 ^ d)
  exact ⟨⟨by omega, by omega⟩, by omega⟩

private theorem valid_s0 : ValidState s0 := by
  refine ⟨mrgL_pushO01 2 (mrgL_pushO1 0 mrgL_nil),
    mrgR_pushW001 0 mrgR_nil,
    ancR_nz (t := .W001) (by decide) 0 trivial, ?_⟩
  have hv : validStateBool s0.mode s0.L s0.R = okBrNormal 7 7 [(.W001, 0)] 3 := rfl
  rw [hv]
  unfold okBrNormal; dsimp [peelZeroR]
  unfold okEr okFr; dsimp [peelZeroR, pushZerosR, prependZ00, bumpZeroR]
  unfold okClXs; dsimp [peelZeroR, bumpZeroR, peelW001]
  unfold okEr; dsimp [all2R, peelZeroR, pushZerosR, prependZ00]
  unfold okClXs; dsimp [peelZeroR, bumpZeroR]
  unfold okEr; dsimp [all2R, peelZeroR, pushZerosR, prependZ00, bumpZeroR]
  unfold okEr okT00111 okErEp; dsimp [pushZerosR, prependZ00]
  unfold okEr; dsimp [all2R, peelZeroR, pushZerosR, prependZ00, bumpZeroR]
  unfold okEr okD0011 okBrEp okBrNormal
  decide

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.BR, .CL, .ER, .FR], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.O1, .O01], [.W001, .Z00, .W01, .D011, .D0011, .T0111, .T00111],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .O1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .O01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩),
      (fun t => match t with
        | .W001 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .Z00 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .W01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .D011 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .D0011 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .T0111 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .T00111 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩)⟩,
    (fun m => match m with
      | .CL => ⟨2, .id [], .id [], by decide, by decide, Or.inr (Or.inl fun _ _ _ _ => rfl)⟩
      | .BR => ⟨1, .id [], .id [], by decide, by decide, Or.inr (Or.inr fun _ _ _ _ => rfl)⟩
      | .ER => ⟨4, .id [], .id [], by decide, by decide, Or.inr (Or.inr fun _ _ _ _ => rfl)⟩
      | .FR => ⟨0, .id [], .id [], by decide, by decide, Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, anchoredL_all s.L, hv.2.2.1⟩),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.O1, .O01] 2
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.W001, .Z00, .W01, .D011, .D0011, .T0111, .T00111] 5
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨fun D => mkSys .ER ((.O1, 0) :: altFrames D) [], valid_s_depth⟩,
    ⟨s0, valid_s0,
    by decide,
    ⟨61, by decide, chkLR 61 0 1 [] [] [0, 1, 0, 1, 0, 1, 1] [0, 0, 1] rfl
      (by
        simp only [s0, evalCfg, mkSys, qMode, encHalf, encRegs, encRegsAux, specL, specR,
          ← append_assoc_blank]
        rfl)
      (by decide)⟩,
    ⟨64, 855, s64, s855, by decide, by decide, by decide, reach_s64, reach_s855,
      by decide, by decide, by decide, by decide⟩,
    ⟨468, 854, 27, 30, s468, s469, s854, s855,
      by decide, by decide, by decide, by decide, by decide, reach_s468, rfl, reach_s854, rfl,
      Or.inl ⟨fin0_eq _, ⟨(.O1, 26), rfl⟩, by decide⟩,
      Or.inl ⟨fin0_eq _, ⟨(.O1, 29), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨126, s126, s127, by decide, by decide, reach_s126, rfl,
      fin0_eq _, ⟨(.O1, 17), rfl⟩, by decide⟩),
    (fun _ => ⟨174, s174, s175, by decide, by decide, reach_s174, rfl,
      fin0_eq _, ⟨(.W001, 5), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .BR => ⟨0, s0, by decide, rfl, rfl⟩
      | .ER => ⟨1, s1, by decide, reach_s1, rfl⟩
      | .FR => ⟨2, s2, by decide, reach_s2, rfl⟩
      | .CL => ⟨3, s3, by decide, reach_s3, rfl⟩),
    (fun t => match t with
      | .O01 => ⟨0, s0, 2, by decide, rfl, by decide⟩
      | .O1 => ⟨0, s0, 0, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .W001 => ⟨0, s0, 0, by decide, rfl, by decide⟩
      | .W01 => ⟨1, s1, 0, by decide, reach_s1, by decide⟩
      | .Z00 => ⟨3, s3, 0, by decide, reach_s3, by decide⟩
      | .D011 => ⟨5, s5, 0, by decide, reach_s5, by decide⟩
      | .T0111 => ⟨7, s7, 0, by decide, reach_s7, by decide⟩
      | .T00111 => ⟨8, s8, 0, by decide, reach_s8, by decide⟩
      | .D0011 => ⟨14, s14, 0, by decide, reach_s14, by decide⟩),
    Or.inr ⟨.W001, s_fam, by decide,
      ⟨25, s25, 1, by decide, reach_s25, by decide, by decide⟩,
      fun d => ⟨valid_s_fam d, ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .ER [(.O1, 3 * d + 3), (.O01, d + 3), (.O1, 0)] [],
          (by simp [s_fam, stepMacro, mkSys, pushO1, pushRun]),
          ⟨(.W001, d), rfl⟩, by
          simp [s_fam, topFrameBitLen, totalSystemBitLen, stackBitLen,
            frameBitLen, regsBitLenAux, specL, specR]
          omega⟩⟩⟩⟩⟩

end BusyBeaver.M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA
