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
# Shared Proof Module `Part0` for `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH

def tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction


inductive WordMode where
  | BR
  | CL
  | ER
  | FR
  deriving DecidableEq

inductive TokL where
  | O1
  | O01
  deriving DecidableEq

inductive OldTokR where
  | W001
  | Z00
  | W01
  | O1
  deriving DecidableEq

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .O1 => [1]
    | .O01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def oldWord : OldTokR → List (Fin 2)
  | .W001 => [0, 0, 1]
  | .Z00 => [0, 0]
  | .W01 => [0, 1]
  | .O1 => [1]

def oldStride : OldTokR → ℕ
  | .W001 => 1
  | .O1 => 1
  | _ => 0

def MrgR : List (OldTokR × ℕ) → Prop
  | [] => True
  | [(t, d)] => oldStride t = 0 → d = 0
  | (t₁, d₁) :: (t₂, d₂) :: rest =>
      (oldStride t₁ = 0 → d₁ = 0) ∧
      (1 ≤ oldStride t₁ → t₁ ≠ t₂) ∧
      MrgR ((t₂, d₂) :: rest)

def AncR : List (OldTokR × ℕ) → Prop
  | [] => True
  | [(t, _)] => t ≠ .Z00
  | _ :: f₂ :: rest => AncR (f₂ :: rest)

def rFrameBitLen : OldTokR × ℕ → ℕ
  | (.W001, d) => 3 * (d + 1)
  | (.Z00, _) => 2
  | (.W01, _) => 2
  | (.O1, d) => d + 1

def rTopBitLen : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | f :: _ => rFrameBitLen f

def rStackBitLen : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | f :: r => rFrameBitLen f + rStackBitLen r

def eR_old : List (OldTokR × ℕ) → ListBlank (Fin 2)
  | [] => default
  | (.W001, d) :: rest => (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> eR_old rest
  | (.Z00, _) :: rest => ([0, 0] : List (Fin 2)) +> eR_old rest
  | (.W01, _) :: rest => ([0, 1] : List (Fin 2)) +> eR_old rest
  | (.O1, d) :: rest => (([1] : List (Fin 2)) ^ (d + 1)) +> eR_old rest

abbrev OldSys := WordSysState WordMode TokL OldTokR 0 0

abbrev mkOldSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : OldSys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def qMode : WordMode → Fin 6
  | .BR => 1
  | .CL => 2
  | .ER => 4
  | .FR => 5

def oldEvalCfg (s : OldSys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .CL => (encHalf specL s.regsL s.L) <{{2}} (eR_old s.R)
  | m => (encHalf specL s.regsL s.L) {{qMode m}}> (eR_old s.R)

-- ============================================================================
-- 1. Stack Manipulation Primitives & Macro Transition
-- ============================================================================

abbrev pushO1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O1 n L
abbrev pushO01 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .O01 n L
abbrev pushW001 (n : ℕ) (R : List (OldTokR × ℕ)) : List (OldTokR × ℕ) := pushRun .W001 n R

def pushO01Cnt : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, L => pushO01 k L

def peelO1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O1, d) :: rest

def peelO01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.O01, d) :: rest

def pushZeroFromO1 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (_, d) :: rest => pushO01 0 (peelO1 d rest)

def peelW001 : ℕ → List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W001, d) :: rest

def prependZ00 : ℕ → List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | 0, R => R
  | q + 1, R => (.Z00, 0) :: prependZ00 q R

def bumpZeroR : List (OldTokR × ℕ) → List (OldTokR × ℕ)
  | [] => []
  | (.Z00, _) :: rest => (.Z00, 0) :: bumpZeroR rest
  | (.W01, _) :: rest => pushW001 0 rest
  | (.W001, d) :: rest => (.Z00, 0) :: (.W01, 0) :: peelW001 d rest
  | (.O1, d) :: rest => (.O1, d) :: rest

def pushZerosR (cnt : ℕ) (R : List (OldTokR × ℕ)) : List (OldTokR × ℕ) :=
  prependZ00 (cnt / 2) (if cnt % 2 = 1 then bumpZeroR R else R)

def peelZeroR : List (OldTokR × ℕ) → ℕ × List (OldTokR × ℕ)
  | [] => (0, [])
  | (.Z00, _) :: rest => (0, bumpZeroR rest)
  | (.W001, d) :: rest => (0, (.W01, 0) :: peelW001 d rest)
  | (.W01, _) :: (.O1, d) :: rest => (d + 2, rest)
  | (.W01, _) :: rest => (1, rest)
  | (.O1, _) :: rest => (0, rest)

def pushW01Ones (ex : ℕ) (Rs : List (OldTokR × ℕ)) : List (OldTokR × ℕ) :=
  if ex = 0 then (.W01, 0) :: Rs
  else (.W01, 0) :: (.O1, ex - 1) :: Rs

def countO1 : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | (.O1, _) :: rest => 1 + countO1 rest
  | _ :: rest => countO1 rest

def noZ00BeforeO1 : List (OldTokR × ℕ) → Bool
  | [] => true
  | (.Z00, _) :: (.O1, _) :: _ => false
  | _ :: rest => noZ00BeforeO1 rest

def notHeadO1 : List (OldTokR × ℕ) → Bool
  | (.O1, _) :: _ => false
  | _ => true

def finishOnesB (L_at_B : List (TokL × ℕ)) (tot : ℕ) (Rs : List (OldTokR × ℕ)) : OldSys :=
  if tot = 0 then mkOldSys .BR L_at_B Rs
  else
    let L_cur := pushO01Cnt (tot / 2) L_at_B
    if tot % 2 = 0 then mkOldSys .BR L_cur Rs
    else mkOldSys .ER (pushO1 0 L_cur) Rs

def bounceTailB (tailL : List (TokL × ℕ)) (r_ones extra : ℕ) (Rs : List
    (OldTokR × ℕ)) : Option OldSys :=
  let tot := r_ones + extra
  match tailL with
  | [] => some (finishOnesB [(.O01, 0), (.O1, 0)] (tot - 1) Rs)
  | (.O01, d2) :: r2 =>
      let tail2 := peelO01 d2 r2
      let L_at_B := pushZeroFromO1 (pushO1 2 tail2)
      some (finishOnesB L_at_B (tot - 1) Rs)
  | (.O1, _) :: _ => none

def stepClO01 : List (TokL × ℕ) → List (OldTokR × ℕ) → Option OldSys
  | (.O01, d) :: rest, R =>
      let tail1 := peelO01 d rest
      match tail1 with
      | (.O1, d2) :: r2 => bounceTailB r2 (d2 + 2) 0 R
      | _ => bounceTailB tail1 1 0 R
  | _, _ => none

def stepBrO01 : List (TokL × ℕ) → List (OldTokR × ℕ) → Option OldSys
  | (.O01, d) :: rest, R =>
      let (extra, Rs) := peelZeroR R
      match d, rest with
      | 0, (.O1, d2) :: r2 => bounceTailB r2 (d2 + 3) extra Rs
      | _, _ => bounceTailB (peelO01 d rest) 2 extra Rs
  | _, _ => none

def stepClChain (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : Option OldSys :=
  match stepClO01 L R with
  | some s1 =>
      match s1.mode, s1.L with
      | .BR, (.O01, _) :: _ =>
          if notHeadO1 s1.R && decide ((peelZeroR s1.R).1 = 0) then stepBrO01 s1.L s1.R else some s1
      | _, _ => some s1
  | none => none

def stepErBody (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : Option OldSys :=
  match R with
  | [] => some (mkOldSys .BR (pushO1 1 L) [])
  | (.W001, d) :: rest => some (mkOldSys .ER (pushO1 (3 * d + 2) L) rest)
  | (.W01, _) :: (.O1, _) :: _ => none
  | (.W01, _) :: rest => some (mkOldSys .FR (pushO1 1 L) rest)
  | (.Z00, _) :: rest =>
      match L, rest with
      | (.O1, dL) :: xs, g :: gs =>
          if g.1 = .O1 then none
          else
            let (ex1, Rs1) := peelZeroR (g :: gs)
            some (mkOldSys .CL xs (pushZerosR (dL + 2) (pushW01Ones ex1 Rs1)))
      | _, _ => none
  | (.O1, dR) :: rest =>
      match L with
      | (.O1, _) :: _ => some (finishOnesB (pushZeroFromO1 L) dR rest)
      | _ => none

def oldStepMacro (s : OldSys) : Option OldSys :=
  match s.mode with
  | .ER => stepErBody s.L s.R
  | .FR =>
      match s.R with
      | [] => some (mkOldSys .BR (pushO1 1 s.L) [])
      | (.Z00, _) :: rest => some (mkOldSys .BR (pushO1 1 s.L) rest)
      | (.W001, d) :: rest => some (mkOldSys .ER (pushO1 2 s.L) (peelW001 d rest))
      | (.W01, _) :: (.O1, _) :: _ => none
      | (.W01, _) :: rest => some (mkOldSys .FR (pushO1 1 s.L) rest)
      | (.O1, _) :: _ => none
  | .BR =>
      match s.L with
      | [] => none
      | (.O1, d) :: xs =>
          if notHeadO1 s.R then
            let (extra, Rs) := peelZeroR s.R
            some (mkOldSys .CL xs (pushZerosR d (pushW01Ones extra Rs)))
          else none
      | (.O01, _) :: _ =>
          if notHeadO1 s.R then stepBrO01 s.L s.R else none
  | .CL =>
      match s.L with
      | (.O01, _) :: _ =>
          if notHeadO1 s.R then stepClChain s.L s.R else none
      | _ => none

-- ============================================================================
-- 2. Closed State Invariant (`ValidState`) & Terminating `ok*`
-- ============================================================================

def rMeasure : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => 2 + rMeasure r
  | (.W01, _) :: r => 2 + rMeasure r
  | (.W001, d) :: r => 3 * d + 3 + rMeasure r
  | (.O1, d) :: r => d + 1 + rMeasure r

theorem rMeasure_pushW001_zero (r : List (OldTokR × ℕ)) :
    rMeasure (pushW001 0 r) = 3 + rMeasure r := by
  cases r with
  | nil => rfl
  | cons f sub =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [pushW001, pushRun, rMeasure]; try omega)

theorem rMeasure_peelW001 (d : ℕ) (r : List (OldTokR × ℕ)) :
    rMeasure (peelW001 d r) = 3 * d + rMeasure r := by
  cases d <;> (simp [peelW001, rMeasure]; try omega)

theorem rMeasure_bumpZeroR_le :
    ∀ R : List (OldTokR × ℕ), rMeasure (bumpZeroR R) ≤ rMeasure R + 1
  | [] => by simp [bumpZeroR, rMeasure]
  | (.Z00, _) :: r => by
      have ih := rMeasure_bumpZeroR_le r
      simp [bumpZeroR, rMeasure]; omega
  | (.W01, _) :: r => by
      simp [bumpZeroR, rMeasure, rMeasure_pushW001_zero]; omega
  | (.W001, d) :: r => by
      simp [bumpZeroR, rMeasure, rMeasure_peelW001]; omega
  | (.O1, d) :: r => by simp [bumpZeroR, rMeasure]

theorem rMeasure_prependZ00 :
    ∀ (q : ℕ) (R : List (OldTokR × ℕ)), rMeasure (prependZ00 q R) = 2 * q + rMeasure R
  | 0, R => by simp [prependZ00]
  | q + 1, R => by
      have ih := rMeasure_prependZ00 q R
      simp [prependZ00, rMeasure]; omega

theorem rMeasure_pushZerosR_le (cnt : ℕ) (R : List (OldTokR × ℕ)) :
    rMeasure (pushZerosR cnt R) ≤ cnt + rMeasure R := by
  dsimp [pushZerosR]
  rw [rMeasure_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd]
    have hb := rMeasure_bumpZeroR_le R
    omega
  · rw [ite_eq_right hodd]; omega

theorem rMeasure_peelZeroR_lt :
    ∀ {R : List (OldTokR × ℕ)}, R ≠ [] → rMeasure (peelZeroR R).2 < rMeasure R
  | [], h => absurd rfl h
  | (.Z00, _) :: r, _ => by
      have hb := rMeasure_bumpZeroR_le r
      simp [peelZeroR, rMeasure]; omega
  | (.W001, d) :: r, _ => by
      simp [peelZeroR, rMeasure, rMeasure_peelW001]; omega
  | (.W01, _) :: (.O1, d) :: r, _ => by
      simp [peelZeroR, rMeasure]; omega
  | (.W01, _) :: [], _ => by simp [peelZeroR, rMeasure]
  | (.W01, _) :: (.W001, d) :: r, _ => by simp [peelZeroR, rMeasure]
  | (.W01, _) :: (.Z00, d) :: r, _ => by simp [peelZeroR, rMeasure]
  | (.W01, _) :: (.W01, d) :: r, _ => by simp [peelZeroR, rMeasure]
  | (.O1, d) :: r, _ => by simp [peelZeroR, rMeasure]

theorem rMeasure_peelZeroR_le (R : List (OldTokR × ℕ)) :
    rMeasure (peelZeroR R).2 ≤ rMeasure R := by
  cases R with
  | nil => simp [peelZeroR, rMeasure]
  | cons f r => exact Nat.le_of_lt (rMeasure_peelZeroR_lt (fun h => nomatch h))

theorem rMeasure_pushW01Ones_peelZeroR_le :
    ∀ (g : OldTokR × ℕ) (gs : List (OldTokR × ℕ)),
      rMeasure (pushW01Ones (peelZeroR (g :: gs)).1 (peelZeroR (g :: gs)).2) ≤
        rMeasure (g :: gs) + 1
  | (.Z00, _), gs => by
      have hb := rMeasure_bumpZeroR_le gs
      simp [peelZeroR, pushW01Ones, rMeasure]; omega
  | (.W001, d), gs => by
      simp [peelZeroR, pushW01Ones, rMeasure, rMeasure_peelW001]; omega
  | (.W01, _), (.O1, d) :: r => by
      simp [peelZeroR, pushW01Ones, rMeasure]; omega
  | (.W01, _), [] => by simp [peelZeroR, pushW01Ones, rMeasure]
  | (.W01, _), (.W001, d) :: r => by simp [peelZeroR, pushW01Ones, rMeasure]; omega
  | (.W01, _), (.Z00, d) :: r => by simp [peelZeroR, pushW01Ones, rMeasure]; omega
  | (.W01, _), (.W01, d) :: r => by simp [peelZeroR, pushW01Ones, rMeasure]; omega
  | (.O1, d), gs => by simp [peelZeroR, pushW01Ones, rMeasure]; omega

def onesR : List (OldTokR × ℕ) → ℕ
  | [] => 0
  | (.Z00, _) :: r => onesR r
  | (.W01, _) :: r => 1 + onesR r
  | (.W001, d) :: r => d + 1 + onesR r
  | (.O1, d) :: r => d + 1 + onesR r

theorem onesR_peelW001 (d : ℕ) (r : List (OldTokR × ℕ)) :
    onesR (peelW001 d r) = d + onesR r := by
  cases d <;> (simp [peelW001, onesR]; try omega)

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

private theorem lex5_4 {a b₁ b₂ c d₁ d₂ e₁ e₂ : ℕ} (hb : b₁ ≤ b₂) (hd : d₁ < d₂) :
    Lex5 (a, b₁, c, d₁, e₁) (a, b₂, c, d₂, e₂) := by
  by_cases hlt : b₁ < b₂
  · exact lex5_2 hlt
  · have heq : b₁ = b₂ := by omega
    subst heq
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hd)))

private theorem lex5_5 {a b c d e₁ e₂ : ℕ} (he : e₁ < e₂) :
    Lex5 (a, b, c, d, e₁) (a, b, c, d, e₂) :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ he)))

private theorem lex5_5_eq {a b₁ b₂ c d₁ d₂ e₁ e₂ : ℕ}
    (hb : b₁ = b₂) (hd : d₁ = d₂) (he : e₁ < e₂) :
    Lex5 (a, b₁, c, d₁, e₁) (a, b₂, c, d₂, e₂) := by
  subst hb; subst hd
  exact lex5_5 he

def okBase (d0 b : ℕ) : Bool :=
  decide (7 ≤ b) &&
  decide (if d0 % 3 = 0 then 2 * (d0 / 3) + 3 ≤ b else 2 * (d0 / 3) + 5 ≤ b)

def okPeelBr : ℕ → Bool
  | 0 | 1 => true
  | _ => false

def okPeelEr (d0 c : ℕ) (rest : List (OldTokR × ℕ)) (ex : ℕ) : Bool :=
  match ex with
  | 0 | 1 => true
  | _ => decide (rest = [(.W01, 0), (.O1, 0)]) && decide (d0 % 3 = 0) &&
         decide (4 * (2 ^ (d0 / 3) - 1) + 7 ≤ c)

mutual

def okBrNormal (c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (3 ≤ c) && decide (7 ≤ b) && notHeadO1 R &&
  match R with
  | [] => okBase 0 b
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      let e := p.1 / 2
      if p.1 % 2 = 0 then
        okEr 0 ((2 ^ e) * (c - 1) - 1) (b + p.1) p.2 fuel
      else
        okBrNormal ((2 ^ (e + 1)) * (c - 1) - 1) (b + p.1 + 1) p.2 fuel
termination_by (fuel, rMeasure R, 0, 0, 1)
decreasing_by
  all_goals
    simp_wf
    exact lex5_2 (by simpa using rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))

def okBrEp (j c_sub b_sub : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b_sub) && decide (1 ≤ c_sub) && notHeadO1 R &&
  match R with
  | [] =>
      let c_grow := (2 ^ (j + 2)) * c_sub - 1
      let b_after := b_sub + 2 * j + 4
      okBrNormal c_grow b_after [] fuel
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      let e := p.1 / 2
      let c_grow := (2 ^ (j + 2 + e)) * c_sub - 1
      let b_after := b_sub + 2 * j + 4 + 2 * e
      if p.1 % 2 = 0 then okBrNormal c_grow b_after p.2 fuel
      else okEr 0 c_grow b_after p.2 fuel
termination_by (fuel, rMeasure R, 0, 0, 2)
decreasing_by
  · exact lex5_5 (by decide)
  · exact lex5_2 (rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))
  · simp_wf; exact lex5_2 (by simpa using rMeasure_peelZeroR_lt (R := f :: rs) (fun h => nomatch h))

def okClEp (j c_sub b_sub : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b_sub) && decide (1 ≤ c_sub) && notHeadO1 R &&
  okEr 0 ((2 ^ (j + 1)) * c_sub - 1) (b_sub + 2 * j + 2) R fuel
termination_by (fuel, rMeasure R + 1, 0, 0, 0)
decreasing_by
  simp_wf; exact lex5_2 (by omega)

def okErEp (j c_sub b_sub : ℕ) (fuel : ℕ) : Bool :=
  decide (7 ≤ b_sub) && decide (1 ≤ c_sub) &&
  match fuel with
  | 0 => false
  | fuel' + 1 => okClEp j c_sub b_sub [(.Z00, 0), (.W01, 0)] fuel'
termination_by (fuel, 0, 0, 0, 0)
decreasing_by
  simp_wf; exact lex5_1 (by omega)

def okErO1 (d0 dR c b : ℕ) (rest : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 rest ≤ 1) && decide (7 ≤ b) && decide (1 ≤ c) && notHeadO1 rest &&
  if d0 = 0 then
    let q := dR / 2
    let nc := (2 ^ (q + 1)) * (c + 1) - 1
    let nb := b + 2 + 2 * q
    if dR % 2 = 0 then okBrNormal nc nb rest fuel
    else okEr 0 nc nb rest fuel
  else if d0 % 2 = 0 then
    let c1 := (2 ^ (d0 / 2 + 1)) * c + 1
    let b1 := b + d0 + 2
    let q := dR / 2
    let nc := (2 ^ q) * (c1 + 1) - 1
    let nb := b1 + 2 * q
    if dR % 2 = 0 then okBrNormal nc nb rest fuel
    else okEr 0 nc nb rest fuel
  else
    let j := (d0 - 1) / 2
    if dR = 0 then okBrEp j c b rest fuel
    else if dR = 1 then
      match rest with
      | [] => okErEp j c b fuel
      | _ :: _ => false
    else false
termination_by (fuel, d0 + dR + 1 + rMeasure rest, c, dR + 1 + onesR rest, 4)
decreasing_by
  all_goals
    simp_wf
    exact lex5_2 (by omega)

def okBrO1 (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c) && decide (2 ≤ d0) && notHeadO1 R &&
  match R with
  | [] => okBase (d0 - 2) b
  | g :: gs =>
      let p := peelZeroR (g :: gs)
      let R_cl := pushZerosR d0 (pushW01Ones p.1 p.2)
      if okPeelBr p.1 && decide (countO1 R_cl ≤ 2) then
        if c = 1 || c = 3 then
          match fuel with
          | 0 => false
          | fuel' + 1 => okClXs c b R_cl fuel'
        else if h5 : 5 ≤ c then
          if h2 : 2 ≤ d0 then
            let R_er := pushZerosR (d0 - 1) (pushW01Ones p.1 p.2)
            okEr 0 (c - 4) b R_er fuel
          else false
        else false
      else false
termination_by (fuel, d0 + rMeasure R, c, onesR R + 1, 3)
decreasing_by
  · simp_wf; exact lex5_1 (by omega)
  · simp_wf
    have hpush := rMeasure_pushZerosR_le (d0 - 1) (pushW01Ones (peelZeroR (g :: gs)).1
      (peelZeroR (g :: gs)).2)
    have hpw := rMeasure_pushW01Ones_peelZeroR_le g gs
    exact lex5_3 (by omega) (by omega)

def okFr (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c) && notHeadO1 R &&
  match R with
  | [] => okBase d0 b
  | (.O1, _) :: _ => false
  | (.Z00, _) :: rest => okBrO1 (d0 + 2) c b rest fuel
  | (.W001, d) :: rest => okEr (d0 + 3) c b (peelW001 d rest) fuel
  | (.W01, _) :: (.O1, _) :: _ => true
  | (.W01, _) :: rest => okFr (d0 + 2) c b rest fuel
termination_by (fuel, d0 + rMeasure R, c, onesR R + 1, 4)
decreasing_by
  · simp [rMeasure, onesR, Nat.add_assoc]; exact lex5_5 (by decide)
  · simp [rMeasure, onesR, rMeasure_peelW001, onesR_peelW001]
    exact lex5_4 (by omega) (by omega)
  · simp [rMeasure, onesR]; exact lex5_4 (by omega) (by omega)

def okEr (d0 c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b) && decide (1 ≤ c) &&
  match R with
  | [] => okBase d0 b
  | (.W001, d) :: rest => okEr (d0 + 3 * d + 3) c b rest fuel
  | (.W01, _) :: (.O1, _) :: _ => true
  | (.W01, _) :: rest => okFr (d0 + 2) c b rest fuel
  | (.O1, dR) :: rest => okErO1 d0 dR c b rest fuel
  | (.Z00, _dz) :: rest =>
      match rest with
      | [] => false
      | g :: gs =>
          if g.1 = .O1 then false
          else
            let p := peelZeroR (g :: gs)
            let R_cl := pushZerosR (d0 + 2) (pushW01Ones p.1 p.2)
            if okPeelEr d0 c (g :: gs) p.1 && decide (countO1 R_cl ≤ 2) then
              if c = 1 || c = 3 then
                match fuel with
                | 0 => false
                | fuel' + 1 => okClXs c b R_cl fuel'
              else if h5 : 5 ≤ c then
                let R_er := pushZerosR (d0 + 1) (pushW01Ones p.1 p.2)
                okEr 0 (c - 4) b R_er fuel
              else false
            else false
termination_by (fuel, d0 + rMeasure R, c, onesR R, 5)
decreasing_by
  · simp [rMeasure, onesR]; exact lex5_4 (by omega) (by omega)
  · simp only [rMeasure, onesR]; exact lex5_5_eq (by omega) (by omega) (by decide)
  · simp only [rMeasure, onesR]; exact lex5_5_eq (by omega) (by omega) (by decide)
  · simp_wf; exact lex5_1 (by omega)
  · simp_wf
    have hpush := rMeasure_pushZerosR_le (d0 + 1) (pushW01Ones (peelZeroR (g :: gs)).1
      (peelZeroR (g :: gs)).2)
    have hpw := rMeasure_pushW01Ones_peelZeroR_le g gs
    have hrg : rMeasure ((.Z00, _dz) :: g :: gs) = 2 + rMeasure (g :: gs) := rfl
    exact lex5_3 (by omega) (by omega)

def okClXs (c b : ℕ) (R : List (OldTokR × ℕ)) (fuel : ℕ) : Bool :=
  decide (countO1 R ≤ 2) && decide (7 ≤ b) && notHeadO1 R &&
  match R with
  | [] => false
  | f :: rs =>
      let p := peelZeroR (f :: rs)
      if p.1 ≠ 0 then false
      else if c = 1 then
        let j := (b - 3) / 2
        okEr 0 ((2 ^ (j + 1)) - 1) b (f :: rs) fuel
      else if c = 3 then
        let j := (b - 5) / 2
        okBrNormal ((2 ^ (j + 3)) - 1) (b + 2) p.2 fuel
      else if 5 ≤ c then
        okEr 0 (c - 4) b p.2 fuel
      else false
termination_by (fuel, rMeasure R + 1, 0, 0, 0)
decreasing_by
  all_goals
    simp_wf
    have hle := rMeasure_peelZeroR_le (f :: rs)
    exact lex5_2 (by omega)

end

def compSl : List (TokL × ℕ) → ℕ
  | [] => 0
  | [(.O1, _)] => 0
  | (.O01, d) :: rest => (2 ^ (d + 1)) * (compSl rest + 1) - 1
  | (.O1, d) :: rest => (2 ^ ((d + 1) / 2)) * compSl rest

def validSlTail : List (TokL × ℕ) → Bool
  | [(.O1, d)] => decide (d % 2 = 0)
  | (.O1, d) :: f2 :: rest => decide (d % 2 = 1) && validSlTail (f2 :: rest)
  | (.O01, _) :: f2 :: rest => validSlTail (f2 :: rest)
  | _ => false

def validSlStruct (sl : List (TokL × ℕ)) : Bool :=
  match sl with
  | (.O01, _) :: f2 :: rest =>
      validSlTail (f2 :: rest) && decide (7 ≤ stackBitLen specL sl)
  | _ => false

def isEpL : List (TokL × ℕ) → Bool
  | (.O01, 0) :: (.O1, d1) :: _ :: _ => decide (d1 % 2 = 0)
  | _ => false

def validStateBool (m : WordMode) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) : Bool :=
  if !noZ00BeforeO1 R || decide (2 < countO1 R) then false
  else
  match L with
  | [] => false
  | [_] => false
  | (.O1, d0) :: xs =>
      if isEpL xs then
        match xs with
        | (.O01, 0) :: (.O1, d1) :: f2 :: r2 =>
            let sl := f2 :: r2
            if !validSlStruct sl then false
            else
              let j := d1 / 2
              let cs := compSl sl
              let bs := stackBitLen specL sl
              match m with
              | .ER => decide (d0 = 0) && decide (R = []) && okErEp j cs bs 2
              | .BR => decide (d0 = 2) && decide (R = []) && okClEp j cs bs [(.Z00, 0), (.W01, 0)] 2
              | _ => false
        | _ => false
      else if !validSlStruct xs then false
      else
        let c := compSl xs
        let b := stackBitLen specL xs
        match m with
        | .ER => okEr d0 c b R 2
        | .FR => okFr d0 c b R 2
        | .BR => okBrO1 d0 c b R 2
        | .CL => false
  | (.O01, d0) :: f1 :: rest =>
      let xs := (.O01, d0) :: f1 :: rest
      if isEpL xs then
        match f1, rest with
        | (.O1, d1), f2 :: r2 =>
            let sl := f2 :: r2
            if !validSlStruct sl then false
            else
              let j := d1 / 2
              let cs := compSl sl
              let bs := stackBitLen specL sl
              match m with
              | .BR => okBrEp j cs bs R 2
              | .CL => okClEp j cs bs R 2
              | _ => false
        | _, _ => false
      else if !validSlStruct xs then false
      else
        let c := compSl xs
        let b := stackBitLen specL xs
        match m with
        | .BR => okBrNormal c b R 2
        | .CL => okClXs c b R 2
        | _ => false

def OldValidState (s : OldSys) : Prop :=
  MergedRunFrames specL s.L ∧ MrgR s.R ∧
  AncR s.R ∧ validStateBool s.mode s.L s.R = true

-- ============================================================================
-- 3. Encoding Lemmas & Raw TM Step Soundness
-- ============================================================================

theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
theorem oldEvalCfg_mk_cl (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) :
    oldEvalCfg ⟨.CL, rL, rR, L, R⟩ = (eL L) <{{2}} (eR_old R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

theorem oldEvalCfg_mk_br (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) :
    oldEvalCfg ⟨.BR, rL, rR, L, R⟩ = (eL L) {{1}}> (eR_old R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

theorem oldEvalCfg_mk_er (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) :
    oldEvalCfg ⟨.ER, rL, rR, L, R⟩ = (eL L) {{4}}> (eR_old R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

theorem oldEvalCfg_mk_fr (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) :
    oldEvalCfg ⟨.FR, rL, rR, L, R⟩ = (eL L) {{5}}> (eR_old R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

theorem chkLR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> default))
    (hc : checkHeadRight true true tm n q ls rs q' ls' rs' = true) :
    c₁ [tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound n q ls rs q' ls' rs' default default (fun _ => rfl) (fun _ =>
    rfl) hc

theorem chk {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight false false tm n q ls rs q' ls' rs' = true) :
    c₁ [tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound (bL := false) (bR := false) n q ls rs q' ls' rs' l r
    (fun h => nomatch h) (fun h => nomatch h) hc

theorem eL_O1 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.O1, d) :: L) = (([1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  simp [eL, specL]

theorem eL_O01 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.O01, d) :: L) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  simp [eL, specL]

theorem eL_pushO1 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushO1 n L) = (([1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

theorem eL_pushO01 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushO01 n L) = (([0, 1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

theorem eL_pushO01Cnt :
    ∀ (cnt : ℕ) (L : List (TokL × ℕ)),
      eL (pushO01Cnt cnt L) = (([0, 1] : List (Fin 2)) ^ cnt) +> eL L
  | 0, _L => rfl
  | k + 1, L => eL_pushO01 k L

theorem eL_peelO1 :
    ∀ (d : ℕ) (r : List (TokL × ℕ)), [1] +> eL (peelO1 d r) = eL ((.O1, d) :: r)
  | 0, r => by simp [peelO1, eL, specL]
  | d + 1, r => by simp only [peelO1, eL_O1]; rfl

theorem eL_peelO01 :
    ∀ (d : ℕ) (r : List (TokL × ℕ)), [0, 1] +> eL (peelO01 d r) = eL ((.O01, d) :: r)
  | 0, r => by simp [peelO01, eL, specL]
  | d + 1, r => by simp only [peelO01, eL_O01]; rfl

theorem eL_pushZeroFromO1 (d : ℕ) (r : List (TokL × ℕ)) :
    eL (pushZeroFromO1 ((.O1, d) :: r)) = [0] +> eL ((.O1, d) :: r) := by
  dsimp only [pushZeroFromO1]
  rw [eL_pushO01 0 (peelO1 d r)]
  change [0, 1] +> eL (peelO1 d r) = [0] +> eL ((.O1, d) :: r)
  rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, append_assoc_blank, eL_peelO1]

theorem eR_W001 (d : ℕ) (R : List (OldTokR × ℕ)) :
    eR_old ((.W001, d) :: R) = (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> eR_old R := rfl

theorem eR_O1 (d : ℕ) (R : List (OldTokR × ℕ)) :
    eR_old ((.O1, d) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> eR_old R := rfl

theorem eR_f {t : OldTokR} (d : ℕ) (R : List (OldTokR × ℕ)) (ht : oldStride t = 0 := by decide) :
    eR_old ((t, d) :: R) = oldWord t +> eR_old R := by
  cases t <;> first | contradiction | rfl

theorem eR_pushW001 (n : ℕ) (R : List (OldTokR × ℕ)) :
    eR_old (pushW001 n R) = (([0, 0, 1] : List (Fin 2)) ^ (n + 1)) +> eR_old R := by
  cases R with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | W001 =>
          change eR_old ((.W001, df + n + 1) :: rs) = _
          rw [eR_W001, eR_W001, ← append_assoc_blank, ← list_pow_add,
            show n + 1 + (df + 1) = df + n + 1 + 1 by omega]
      | Z00 | W01 | O1 => rfl

theorem eR_peelW001 :
    ∀ (d : ℕ) (r : List (OldTokR × ℕ)), [0, 0, 1] +> eR_old (peelW001 d r)
      = eR_old ((.W001, d) :: r)
  | 0, r => by simp [peelW001, eR_old]
  | d + 1, r => by simp only [peelW001, eR_W001]; rfl

theorem eR_bumpZeroR :
    ∀ {R : List (OldTokR × ℕ)}, notHeadO1 R = true → noZ00BeforeO1 R = true →
      eR_old (bumpZeroR R) = [0] +> eR_old R
  | [], _, _ => by simp [bumpZeroR, eR_old, ListBlank.cons_zero_default]
  | (.Z00, d) :: [], _, _ => by
      dsimp only [bumpZeroR]
      rw [eR_f, eR_f]
      simp [oldWord, eR_old, ListBlank.cons_zero_default]
  | (.Z00, d) :: (t2, d2) :: r2, _, hnz => by
      have ht2 : t2 ≠ .O1 := by
        cases t2 with
        | O1 => nomatch hnz
        | Z00 | W01 | W001 => decide
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with
        | O1 => exact absurd rfl ht2
        | Z00 | W01 | W001 => rfl
      have hnz' : noZ00BeforeO1 ((t2, d2) :: r2) = true := by
        cases t2 with
        | O1 => exact absurd rfl ht2
        | Z00 | W01 | W001 => exact hnz
      dsimp only [bumpZeroR]
      rw [eR_f (t := .Z00), eR_bumpZeroR hno1' hnz', eR_f (t := .Z00)]
      rfl
  | (.W01, d) :: rest, _, _ => by
      dsimp only [bumpZeroR]
      rw [eR_pushW001 0 rest, eR_f]
      rfl
  | (.W001, d) :: rest, _, _ => by
      dsimp only [bumpZeroR]
      rw [eR_f, eR_f, ← eR_peelW001 d rest]
      rfl
  | (.O1, _) :: _, hno1, _ => nomatch hno1

theorem eR_prependZ00 :
    ∀ (q : ℕ) (R : List (OldTokR × ℕ)),
      eR_old (prependZ00 q R) = (([0] : List (Fin 2)) ^ (2 * q)) +> eR_old R
  | 0, R => rfl
  | q + 1, R => by
      rw [prependZ00, eR_f, eR_prependZ00 q R, show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      rfl

theorem eR_pushZerosR (cnt : ℕ) {R : List (OldTokR × ℕ)}
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) :
    eR_old (pushZerosR cnt R) = (([0] : List (Fin 2)) ^ cnt) +> eR_old R := by
  dsimp only [pushZerosR]
  rw [eR_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd, eR_bumpZeroR hno1 hnz, ← append_assoc_blank, list_pow_append_one,
      show 2 * (cnt / 2) + 1 = cnt by omega]
  · rw [ite_eq_right hodd, show 2 * (cnt / 2) = cnt by omega]

theorem eR_pushW01Ones (ex : ℕ) (Rs : List (OldTokR × ℕ)) :
    eR_old (pushW01Ones ex Rs) = [0] +> ((([1] : List (Fin 2)) ^ (ex + 1)) +> eR_old Rs) := by
  cases ex with
  | zero =>
      dsimp only [pushW01Ones]
      rw [ite_eq_left rfl, eR_f]
      rfl
  | succ k =>
      dsimp only [pushW01Ones]
      rw [ite_eq_right (by omega), eR_f, eR_O1]
      change [0, 1] +> (([1] : List (Fin 2)) ^ (k + 1) +> eR_old Rs) =
        [0] +> (([1] : List (Fin 2)) ^ (k + 2) +> eR_old Rs)
      rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, append_assoc_blank]
      rfl

theorem eR_peelZeroR :
    ∀ {R : List (OldTokR × ℕ)}, notHeadO1 R = true → noZ00BeforeO1 R = true →
      eR_old R = [0] +> ((([1] : List (Fin 2)) ^ (peelZeroR R).1) +> eR_old (peelZeroR R).2)
  | [], _, _ => by
      change eR_old [] = [0] +> eR_old []
      exact ListBlank.cons_zero_default.symm
  | (.Z00, d) :: [], _, _ => by
      change eR_old [(.Z00, d)] = [0] +> eR_old []
      rw [eR_f]
      simp [oldWord, eR_old, ListBlank.cons_zero_default]
  | (.Z00, d) :: (t2, d2) :: r2, _, hnz => by
      have ht2 : t2 ≠ .O1 := by
        cases t2 with
        | O1 => nomatch hnz
        | Z00 | W01 | W001 => decide
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with
        | O1 => exact absurd rfl ht2
        | Z00 | W01 | W001 => rfl
      have hnz' : noZ00BeforeO1 ((t2, d2) :: r2) = true := by
        cases t2 with
        | O1 => exact absurd rfl ht2
        | Z00 | W01 | W001 => exact hnz
      change eR_old ((.Z00, d) :: (t2, d2) :: r2) = [0] +> eR_old (bumpZeroR ((t2, d2) :: r2))
      rw [eR_f, eR_bumpZeroR hno1' hnz']
      rfl
  | (.W001, d) :: rest, _, _ => by
      change eR_old ((.W001, d) :: rest) = [0] +> eR_old ((.W01, 0) :: peelW001 d rest)
      rw [eR_f (t := .W01),
        show ([0] : List (Fin 2)) +> (oldWord .W01 +> eR_old (peelW001 d rest)) =
          [0, 0, 1] +> eR_old (peelW001 d rest) from rfl,
        eR_peelW001]
  | (.W01, d) :: (.O1, d2) :: rest, _, _ => by
      dsimp only [peelZeroR]
      rw [eR_f, eR_O1]
      change [0, 1] +> (([1] : List (Fin 2)) ^ (d2 + 1) +> eR_old rest) =
        [0] +> (([1] : List (Fin 2)) ^ (d2 + 2) +> eR_old rest)
      rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, append_assoc_blank]
      rfl
  | (.W01, d) :: [], _, _ => by dsimp only [peelZeroR]; rw [eR_f]; rfl
  | (.W01, d) :: (.W001, d2) :: rest, _, _ => by dsimp only [peelZeroR]; rw [eR_f]; rfl
  | (.W01, d) :: (.Z00, d2) :: rest, _, _ => by dsimp only [peelZeroR]; rw [eR_f]; rfl
  | (.W01, d) :: (.W01, d2) :: rest, _, _ => by dsimp only [peelZeroR]; rw [eR_f]; rfl
  | (.O1, _) :: _, hno1, _ => nomatch hno1

theorem pow_one_snoc (w : List (Fin 2)) (k : ℕ) (r : ListBlank (Fin 2)) :
    (w ^ k) +> (w +> r) = (w ^ (k + 1)) +> r := by
  rw [← append_assoc_blank, list_pow_append_one]

theorem walkOnesLeftC :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      ((([1] : List (Fin 2)) ^ k +> l) <{{2}} r) [tm]⊢^{k}
        (l <{{2}} (([0] : List (Fin 2)) ^ k +> r))
  | 0, l, r => rfl
  | k + 1, l, r => by
      have h1 : (([1] +> (([1] : List (Fin 2)) ^ k +> l)) <{{2}} r) [tm]⊢^{1}
          ((([1] : List (Fin 2)) ^ k +> l) <{{2}} ([0] +> r)) :=
        step_headLeft_left rfl _ r
      have h2 := walkOnesLeftC k l ([0] +> r)
      rw [pow_one_snoc [0] k r] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 1 + k = k + 1 by omega] at h12

theorem shiftOnesLeftD :
    ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
      ((([1] : List (Fin 2)) ^ k +> l) <{{3}} ([0] +> r)) [tm]⊢^{3 * k}
        (l <{{3}} ([0] +> (([1] : List (Fin 2)) ^ k +> r)))
  | 0, l, r => rfl
  | k + 1, l, r => by
      set l' := ([1] : List (Fin 2)) ^ k +> l
      have s1 : (([1] +> l') <{{3}} ([0] +> r)) [tm]⊢^{1}
          (([0] +> l') {{1}}> ([0] +> r)) :=
        step_headLeft_right rfl l' ([0] +> r)
      have s2 : (([0] +> l') {{1}}> ([0] +> r)) [tm]⊢^{1}
          (([0] +> l') <{{2}} ([1] +> r)) :=
        step_headRight_left rfl ([0] +> l') r
      have s3 : (([0] +> l') <{{2}} ([1] +> r)) [tm]⊢^{1}
          (l' <{{3}} ([0] +> ([1] +> r))) :=
        step_headLeft_left rfl l' ([1] +> r)
      have h1 : (([1] +> l') <{{3}} ([0] +> r)) [tm]⊢^{3}
          (l' <{{3}} ([0] +> ([1] +> r))) :=
        multiStep_trans (multiStep_trans s1 s2) s3
      have h2 := shiftOnesLeftD k l ([1] +> r)
      rw [pow_one_snoc [1] k r] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 3 + 3 * k = 3 * (k + 1) by omega] at h12

theorem walkPairsB :
    ∀ (q : ℕ) (l r : ListBlank (Fin 2)),
      (l {{1}}> (([1] : List (Fin 2)) ^ (2 * q) +> r)) [tm]⊢^{2 * q}
        ((([0, 1] : List (Fin 2)) ^ q +> l) {{1}}> r)
  | 0, l, r => rfl
  | q + 1, l, r => by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      change (l {{1}}> ([1, 1] +> (([1] : List (Fin 2)) ^ (2 * q) +> r))) [tm]⊢^{(2 * q + 1) + 1}
        ((([0, 1] : List (Fin 2)) ^ (q + 1) +> l) {{1}}> r)
      have h1 : (l {{1}}> ([1, 1] +> (([1] : List (Fin 2)) ^ (2 * q) +> r))) [tm]⊢^{2}
          (([0, 1] +> l) {{1}}> (([1] : List (Fin 2)) ^ (2 * q) +> r)) :=
        chk 2 1 1 [] [1, 1] [0, 1] [] l (([1] : List (Fin 2)) ^ (2 * q) +> r) rfl rfl (by decide)
      have h2 := walkPairsB q ([0, 1] +> l) r
      rw [pow_one_snoc [0, 1] q l] at h2
      have h12 := multiStep_trans h1 h2
      rwa [show 2 + 2 * q = (2 * q + 1) + 1 by omega] at h12

theorem finishOnesB_raw (m : ℕ) (L_at_B : List (TokL × ℕ)) (Rs : List (OldTokR × ℕ)) :
    ((eL L_at_B) {{1}}> (([1] : List (Fin 2)) ^ m +> eR_old Rs)) [tm]⊢^{m}
      oldEvalCfg (finishOnesB L_at_B m Rs) := by
  by_cases hm0 : m = 0
  · subst hm0; rfl
  · dsimp only [finishOnesB]
    rw [ite_eq_right hm0]
    by_cases heven : m % 2 = 0
    · rw [ite_eq_left heven, oldEvalCfg_mk_br, eL_pushO01Cnt]
      have hm : m = 2 * (m / 2) := by omega
      have hw := walkPairsB (m / 2) (eL L_at_B) (eR_old Rs)
      rwa [← hm] at hw
    · rw [ite_eq_right heven, oldEvalCfg_mk_er, eL_pushO1 0, eL_pushO01Cnt]
      have hm : m = 2 * (m / 2) + 1 := by omega
      have hsplit : (([1] : List (Fin 2)) ^ m) +> eR_old Rs =
          (([1] : List (Fin 2)) ^ (2 * (m / 2))) +> ([1] +> eR_old Rs) := by
        conv_lhs => rw [hm]
        rw [← pow_one_snoc [1] (2 * (m / 2)) (eR_old Rs)]
      rw [hsplit]
      have h1 := walkPairsB (m / 2) (eL L_at_B) ([1] +> eR_old Rs)
      have h2 : ((([0, 1] : List (Fin 2)) ^ (m / 2) +> eL L_at_B) {{1}}>
          ([1] +> eR_old Rs)) [tm]⊢^{1}
          ((([1] : List (Fin 2)) ^ 1 +> (([0, 1] : List (Fin 2)) ^ (m / 2) +> eL L_at_B)) {{4}}>
            eR_old Rs) :=
        chk 1 1 4 [] [1] [1] [] (([0, 1] : List (Fin 2)) ^ (m / 2) +> eL L_at_B) (eR_old Rs)
          rfl rfl (by decide)
      have h12 := multiStep_trans h1 h2
      rwa [← hm] at h12

private theorem bounceTailB_raw (tailL : List (TokL × ℕ)) (r_ones extra : ℕ)
    (Rs : List (OldTokR × ℕ)) {s' : OldSys}
    (hr : 1 ≤ r_ones)
    (hb : bounceTailB tailL r_ones extra Rs = some s') :
    ((eL tailL) <{{3}} ([0] +> (([1] : List (Fin 2)) ^ (r_ones + extra) +> eR_old Rs)))
      [tm]⊢^{3 + (r_ones + extra - 1)} oldEvalCfg s' := by
  have htot : r_ones + extra = (r_ones + extra - 1) + 1 := by omega
  cases tailL with
  | nil =>
      dsimp only [bounceTailB] at hb; injection hb with hs'; subst hs'
      rw [htot]
      have h0 : eL [] = [0] +> (default : ListBlank (Fin 2)) :=
        ListBlank.cons_zero_default.symm
      rw [h0]
      set r_rem := ([1] : List (Fin 2)) ^ (r_ones + extra - 1) +> eR_old Rs
      have h1 : (([0] +> (default : ListBlank (Fin 2))) <{{3}} ([0] +> ([1] +> r_rem)))
          [tm]⊢^{3}
          ((eL [(.O01, 0), (.O1, 0)]) {{1}}> r_rem) := by
        have s1 : (([0] +> (default : ListBlank (Fin 2))) <{{3}} ([0] +> ([1] +> r_rem)))
            [tm]⊢^{1}
            (([1] +> (default : ListBlank (Fin 2))) {{3}}> ([0] +> ([1] +> r_rem))) := by
          rw [multiStep_one]
          exact step_headLeft_right rfl (default : ListBlank (Fin 2)) ([0] +> ([1] +> r_rem))
        have s23 : (([1] +> (default : ListBlank (Fin 2))) {{3}}> ([0] +> ([1] +> r_rem)))
            [tm]⊢^{2}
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
          set r_rem := ([1] : List (Fin 2)) ^ (r_ones + extra - 1) +> eR_old Rs
          have h1 : (([0, 1] +> l_rem) <{{3}} ([0] +> ([1] +> r_rem)))
              [tm]⊢^{3}
              (([0, 1, 1, 1] +> l_rem) {{1}}> r_rem) := by
            have s1 : (([0] +> ([1] +> l_rem)) <{{3}} ([0] +> ([1] +> r_rem)))
                [tm]⊢^{1}
                (([1] +> ([1] +> l_rem)) {{3}}> ([0] +> ([1] +> r_rem))) :=
              step_headLeft_right rfl ([1] +> l_rem) ([0] +> ([1] +> r_rem))
            have s23 : (([1] +> ([1] +> l_rem)) {{3}}> ([0] +> ([1] +> r_rem)))
                [tm]⊢^{2}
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
    (([0, 1] +> l) <{{2}} r) [tm]⊢^{4}
      (l <{{3}} ([0] +> (([1] : List (Fin 2)) ^ 1 +> r))) := by
  have s1 : (([0, 1] +> l) <{{2}} r) [tm]⊢^{1} (([1] +> l) <{{3}} ([0] +> r)) :=
    step_headLeft_left rfl ([1] +> l) r
  have s2 : (([1] +> l) <{{3}} ([0] +> r)) [tm]⊢^{1} (([0] +> l) {{1}}> ([0] +> r)) :=
    step_headLeft_right rfl l ([0] +> r)
  have s3 : (([0] +> l) {{1}}> ([0] +> r)) [tm]⊢^{1} (([0] +> l) <{{2}} ([1] +> r)) :=
    step_headRight_left rfl ([0] +> l) r
  have s4 : (([0] +> l) <{{2}} ([1] +> r)) [tm]⊢^{1}
      (l <{{3}} ([0] +> (([1] : List (Fin 2)) ^ 1 +> r))) :=
    step_headLeft_left rfl l ([1] +> r)
  exact multiStep_trans (multiStep_trans (multiStep_trans s1 s2) s3) s4

private theorem stepClO01_raw (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) {s1 : OldSys}
    (hs : stepClO01 L R = some s1) :
    ∃ n1, 7 ≤ n1 ∧ ((eL L) <{{2}} (eR_old R)) [tm]⊢^{n1} oldEvalCfg s1 := by
  cases L with
  | nil => nomatch hs
  | cons f0 rest =>
      rcases f0 with ⟨t0, d⟩
      cases t0 with
      | O1 => nomatch hs
      | O01 =>
          dsimp only [stepClO01] at hs
          have h4 : ((eL ((.O01, d) :: rest)) <{{2}} (eR_old R)) [tm]⊢^{4}
              ((eL (peelO01 d rest)) <{{3}} ([0] +> (([1] : List (Fin 2)) ^ 1 +> eR_old R))) := by
            rw [← eL_peelO01 d rest]
            exact stepClO01_h4 (eL (peelO01 d rest)) (eR_old R)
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
                  have hsh := shiftOnesLeftD (d2 + 1) (eL r2) ([1] +> eR_old R)
                  rw [pow_one_snoc [1] (d2 + 1) (eR_old R),
                    show d2 + 1 + 1 = d2 + 2 + 0 by omega] at hsh
                  have hb := bounceTailB_raw r2 (d2 + 2) 0 R (by omega) hs
                  refine ⟨4 + 3 * (d2 + 1) + (3 + (d2 + 2 + 0 - 1)), by omega, ?_⟩
                  exact multiStep_trans (multiStep_trans h4 hsh) hb

theorem stepBrO01_raw (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) {s2 : OldSys}
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true)
    (hs : stepBrO01 L R = some s2) :
    ∃ n2, 8 ≤ n2 ∧ ((eL L) {{1}}> (eR_old R)) [tm]⊢^{n2} oldEvalCfg s2 := by
  cases L with
  | nil => nomatch hs
  | cons f0 rest =>
      rcases f0 with ⟨t0, d⟩
      cases t0 with
      | O1 => nomatch hs
      | O01 =>
          dsimp only [stepBrO01] at hs
          have hpR := eR_peelZeroR hno1 hnz
          set extra := (peelZeroR R).1
          set Rs := (peelZeroR R).2
          by_cases hcase : d = 0 ∧ ∃ d2 r2, rest = (.O1, d2) :: r2
          · rcases hcase with ⟨rfl, d2, r2, rfl⟩
            set l_ones := (([1] : List (Fin 2)) ^ (d2 + 2)) +> eL r2
            set r_ones_tail := (([1] : List (Fin 2)) ^ extra) +> eR_old Rs
            have h2 : ((eL ((.O01, 0) :: (.O1, d2) :: r2)) {{1}}> (eR_old R)) [tm]⊢^{2}
                (l_ones <{{3}} ([0] +> ([1] +> r_ones_tail))) := by
              rw [hpR, eL_O01, eL_O1]
              have hl_eq : ([0, 1] : List (Fin 2)) ^ 1 +> (([1] : List (Fin 2)) ^ (d2 + 1) +> eL r2)
                =
                  [0] +> l_ones := rfl
              rw [hl_eq]
              have s1 : (([0] +> l_ones) {{1}}> ([0] +> r_ones_tail)) [tm]⊢^{1}
                  (([0] +> l_ones) <{{2}} ([1] +> r_ones_tail)) :=
                step_headRight_left rfl ([0] +> l_ones) r_ones_tail
              have s2 : (([0] +> l_ones) <{{2}} ([1] +> r_ones_tail)) [tm]⊢^{1}
                  (l_ones <{{3}} ([0] +> ([1] +> r_ones_tail))) :=
                step_headLeft_left rfl l_ones ([1] +> r_ones_tail)
              exact multiStep_trans s1 s2
            have hsh := shiftOnesLeftD (d2 + 2) (eL r2) ([1] +> r_ones_tail)
            have hr_eq : (([1] : List (Fin 2)) ^ (d2 + 2)) +> ([1] +> r_ones_tail) =
                (([1] : List (Fin 2)) ^ (d2 + 3 + extra)) +> eR_old Rs := by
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
            set r_tail := (([1] : List (Fin 2)) ^ extra) +> eR_old Rs
            have h5 : ((eL ((.O01, d) :: rest)) {{1}}> (eR_old R)) [tm]⊢^{5}
                (l_tail <{{3}} ([0] +> (([1] : List (Fin 2)) ^ (2 + extra) +> eR_old Rs))) := by
              rw [hpR, ← eL_peelO01 d rest]
              have s1 : (([0, 1] +> l_tail) {{1}}> ([0] +> r_tail)) [tm]⊢^{1}
                  (([0, 1] +> l_tail) <{{2}} ([1] +> r_tail)) :=
                step_headRight_left rfl ([0, 1] +> l_tail) r_tail
              have s4 := stepClO01_h4 l_tail ([1] +> r_tail)
              have hr_eq : (([1] : List (Fin 2)) ^ 1) +> ([1] +> r_tail) =
                  (([1] : List (Fin 2)) ^ (2 + extra)) +> eR_old Rs := by
                dsimp only [r_tail]
                change [1, 1] +> (([1] : List (Fin 2)) ^ extra +> eR_old Rs) =
                  (([1] : List (Fin 2)) ^ (2 + extra)) +> eR_old Rs
                rw [show (2 + extra : ℕ) = (extra + 1) + 1 by omega]
                rfl
              rw [hr_eq] at s4
              exact multiStep_trans s1 s4
            have hb := bounceTailB_raw (peelO01 d rest) 2 extra Rs (by omega) hfall
            refine ⟨5 + (3 + (2 + extra - 1)), by omega, multiStep_trans h5 hb⟩

private theorem stepClO01_R_eq (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) {s1 : OldSys}
    (hs : stepClO01 L R = some s1) : s1.R = R := by
  have hbR : ∀ tl r e Rs s', bounceTailB tl r e Rs = some s' → s'.R = Rs := by
    intro tl r e Rs s' hb
    cases tl with
    | nil =>
        dsimp [bounceTailB] at hb; injection hb with h; subst h
        dsimp [finishOnesB]; split_ifs <;> rfl
    | cons f r2 =>
        rcases f with ⟨tf, df⟩
        cases tf with
        | O1 => nomatch hb
        | O01 =>
            dsimp [bounceTailB] at hb; injection hb with h; subst h
            dsimp [finishOnesB]; split_ifs <;> rfl
  cases L with
  | nil => nomatch hs
  | cons f rest =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | O1 => nomatch hs
      | O01 =>
          dsimp only [stepClO01] at hs
          cases htail : peelO01 df rest with
          | nil => rw [htail] at hs; exact hbR _ _ _ _ _ hs
          | cons g gr =>
              rw [htail] at hs; rcases g with ⟨tg, dg⟩
              cases tg <;> exact hbR _ _ _ _ _ hs

theorem stepClChain_raw (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) {s' : OldSys}
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true)
    (hs : stepClChain L R = some s') :
    ∃ n, 7 ≤ n ∧ ((eL L) <{{2}} (eR_old R)) [tm]⊢^{n} oldEvalCfg s' := by
  dsimp only [stepClChain] at hs
  cases h1 : stepClO01 L R with
  | none => rw [h1] at hs; nomatch hs
  | some s1 =>
      rw [h1] at hs
      have hR1 : s1.R = R := stepClO01_R_eq L R h1
      rcases stepClO01_raw L R h1 with ⟨n1, hn1, hr1⟩
      rcases s1 with ⟨m1, rL1, rR1, L1, R1⟩
      dsimp at hR1; subst R1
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
                  by_cases hp0 : (notHeadO1 R && decide ((peelZeroR R).1 = 0)) = true
                  · rw [ite_eq_left hp0] at hs
                    rw [oldEvalCfg_mk_br] at hr1
                    rcases stepBrO01_raw ((.O01, d1) :: rest1) R hno1 hnz hs with ⟨n2, hn2, hr2⟩
                    exact ⟨n1 + n2, by omega, multiStep_trans hr1 hr2⟩
                  · rw [ite_eq_right hp0] at hs
                    injection hs with hs'; subst hs'
                    exact ⟨n1, hn1, hr1⟩

theorem sweepErW001 (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) :
    (oldEvalCfg (mkOldSys .ER L ((.W001, d) :: rest)))
      [tm]⊢^{3 * (d + 1)}
    oldEvalCfg (mkOldSys .ER (pushO1 (3 * d + 2) L) rest) := by
  rw [oldEvalCfg_mk_er, oldEvalCfg_mk_er, eR_W001, eL_pushO1 (3 * d + 2) L]
  rw [show 3 * d + 2 + 1 = 3 * (d + 1) by omega]
  have hw := walkWordRightRatio (M := tm) 3 3 1 4 [] [1] [] [0, 0, 1] (by decide) (d + 1)
    (eL L) (eR_old rest)
  rwa [Nat.one_mul] at hw

-- ============================================================================
-- 4. Structural Frame, Side-Invariant, BitLen & Progress Lemmas
-- ============================================================================

theorem anchoredL_all (L : List (TokL × ℕ)) : AnchoredFrames specL L :=
  anchoredFrames_of_all_nonzero specL (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) L

theorem mrgL_nil : MergedRunFrames specL [] := trivial

theorem mrgR_tail : ∀ {f : OldTokR × ℕ} {r : List (OldTokR × ℕ)}, MrgR (f :: r) → MrgR r
  | _, [], _ => trivial
  | _, _ :: _, h => h.2.2

theorem mrgR_cons_fixed {t : OldTokR} (ht : oldStride t = 0) {r : List (OldTokR × ℕ)}
    (h : MrgR r) : MrgR ((t, 0) :: r) := by
  cases r with
  | nil => exact fun _ => rfl
  | cons f rs => exact ⟨fun _ => rfl, fun h1 => by omega, h⟩

theorem mrgR_decrement {t : OldTokR} (ht : 1 ≤ oldStride t) {d : ℕ} {r : List (OldTokR × ℕ)}
    (h : MrgR ((t, d + 1) :: r)) : MrgR ((t, d) :: r) := by
  cases r with
  | nil => exact fun h0 => by omega
  | cons f rs => exact ⟨fun h0 => by omega, h.2.1, h.2.2⟩

theorem mrgR_pushW001 (n : ℕ) {R : List (OldTokR × ℕ)} (h : MrgR R) :
    MrgR (pushW001 n R) := by
  cases R with
  | nil => exact fun h0 => by simp [oldStride] at h0
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | W001 =>
          change MrgR ((.W001, df + n + 1) :: rs)
          cases rs with
          | nil => exact fun h0 => by simp [oldStride] at h0
          | cons g gs => exact ⟨fun h0 => by simp [oldStride] at h0, h.2.1, h.2.2⟩
      | Z00 | W01 | O1 =>
          exact ⟨fun h0 => by simp [oldStride] at h0, fun _ => by decide, h⟩

theorem mrgL_pushO1 (n : ℕ) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL (pushO1 n L) :=
  mergedRunFrames_pushRun (by decide) n h

theorem mrgL_pushO01 (n : ℕ) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL (pushO01 n L) :=
  mergedRunFrames_pushRun (by decide) n h

theorem mrgL_pushO01Cnt :
    ∀ (cnt : ℕ) {L : List (TokL × ℕ)}, MergedRunFrames specL L →
      MergedRunFrames specL (pushO01Cnt cnt L)
  | 0, _, h => h
  | k + 1, _, h => mrgL_pushO01 k h

theorem mrgL_peelO1 (d : ℕ) {r : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.O1, d) :: r)) : MergedRunFrames specL (peelO1 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

theorem mrgL_peelO01 (d : ℕ) {r : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.O01, d) :: r)) : MergedRunFrames specL (peelO01 d r) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k => exact mergedRunFrames_decrement (by decide) h

theorem mrgL_pushZeroFromO1 (d : ℕ) {r : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.O1, d) :: r)) :
    MergedRunFrames specL (pushZeroFromO1 ((.O1, d) :: r)) :=
  mrgL_pushO01 0 (mrgL_peelO1 d h)

theorem mrgL_pushZeroFromO1_pushO1 (n : ℕ) {L : List (TokL × ℕ)}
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

theorem ancR_tail : ∀ {f : OldTokR × ℕ} {r : List (OldTokR × ℕ)}, AncR (f :: r) → AncR r
  | _, [], _ => trivial
  | _, _ :: _, h => h

theorem ancR_cons_of_ne_nil (f : OldTokR × ℕ) {xs : List (OldTokR × ℕ)}
    (hne : xs ≠ []) (h : AncR xs) : AncR (f :: xs) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons _ _ => exact h

theorem ancR_nz {t : OldTokR} (ht : t ≠ .Z00) (d : ℕ) {R : List (OldTokR × ℕ)}
    (h : AncR R) : AncR ((t, d) :: R) := by
  cases R with
  | nil => exact ht
  | cons _ _ => exact h

theorem ancR_pushW001 (n : ℕ) {R : List (OldTokR × ℕ)}
    (h : AncR R) : AncR (pushW001 n R) := by
  cases R with
  | nil => intro hc; nomatch hc
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | W001 =>
          change AncR ((.W001, df + n + 1) :: rs)
          cases rs with
          | nil => intro hc; nomatch hc
          | cons _ _ => exact h
      | Z00 | W01 | O1 => exact h

theorem z00_not_last {d : ℕ} (h : AncR [(.Z00, d)]) : False := h rfl

theorem bumpZeroR_ne_nil : ∀ {R : List (OldTokR × ℕ)}, R ≠ [] → bumpZeroR R ≠ []
  | [], h => absurd rfl h
  | (t, d) :: r, _ => by
      cases t with
      | W01 => exact pushRun_ne_nil .W001 0 r
      | Z00 | W001 | O1 => intro hc; nomatch hc

theorem mrgR_peelW001 (d : ℕ) {r : List (OldTokR × ℕ)}
    (h : MrgR ((.W001, d) :: r)) : MrgR (peelW001 d r) := by
  cases d with
  | zero => exact mrgR_tail h
  | succ k => exact mrgR_decrement (by decide) h

theorem ancR_peelW001 (d : ℕ) {r : List (OldTokR × ℕ)}
    (h : AncR ((.W001, d) :: r)) : AncR (peelW001 d r) := by
  cases d with
  | zero => exact ancR_tail h
  | succ k => exact ancR_nz (by decide) k (ancR_tail h)

theorem mrgR_bumpZeroR :
    ∀ {R : List (OldTokR × ℕ)}, MrgR R → MrgR (bumpZeroR R)
  | [], _ => trivial
  | (.Z00, _) :: _r, h => mrgR_cons_fixed rfl (mrgR_bumpZeroR (mrgR_tail h))
  | (.W01, _) :: _r, h => mrgR_pushW001 0 (mrgR_tail h)
  | (.W001, d) :: _r, h =>
      mrgR_cons_fixed rfl (mrgR_cons_fixed rfl (mrgR_peelW001 d h))
  | (.O1, _) :: _, h => h

theorem ancR_bumpZeroR :
    ∀ {R : List (OldTokR × ℕ)}, AncR R → AncR (bumpZeroR R)
  | [], _ => trivial
  | [(.Z00, _)], h => False.elim (z00_not_last h)
  | (.Z00, _) :: f2 :: r2, h => by
      dsimp only [bumpZeroR]
      exact ancR_cons_of_ne_nil (OldTokR.Z00, 0)
        (bumpZeroR_ne_nil (R := f2 :: r2) (fun hc => nomatch hc))
        (ancR_bumpZeroR (ancR_tail h))
  | (.W01, _) :: r, h => ancR_pushW001 0 (ancR_tail h)
  | (.W001, d) :: r, h => by
      dsimp only [bumpZeroR]
      exact ancR_cons_of_ne_nil (OldTokR.Z00, 0)
        (xs := (OldTokR.W01, 0) :: peelW001 d r) (fun hc => nomatch hc)
        (ancR_nz (t := OldTokR.W01) (by decide) 0 (ancR_peelW001 d h))
  | (.O1, _) :: _, h => h

theorem mrgR_prependZ00 :
    ∀ (q : ℕ) {R : List (OldTokR × ℕ)}, MrgR R → MrgR (prependZ00 q R)
  | 0, _, h => h
  | q + 1, _, h => mrgR_cons_fixed rfl (mrgR_prependZ00 q h)

theorem prependZ00_ne_nil :
    ∀ (q : ℕ) {R : List (OldTokR × ℕ)}, R ≠ [] → prependZ00 q R ≠ []
  | 0, _, hne => hne
  | _ + 1, _, _ => fun hc => nomatch hc

theorem ancR_prependZ00 :
    ∀ (q : ℕ) {R : List (OldTokR × ℕ)}, R ≠ [] → AncR R → AncR (prependZ00 q R)
  | 0, _, _, ha => ha
  | q + 1, _, hne, ha => by
      dsimp only [prependZ00]
      exact ancR_cons_of_ne_nil (OldTokR.Z00, 0)
        (prependZ00_ne_nil q hne) (ancR_prependZ00 q hne ha)

theorem mrgR_pushZerosR (cnt : ℕ) {R : List (OldTokR × ℕ)}
    (hm : MrgR R) : MrgR (pushZerosR cnt R) := by
  dsimp only [pushZerosR]
  split_ifs
  · exact mrgR_prependZ00 (cnt / 2) (mrgR_bumpZeroR hm)
  · exact mrgR_prependZ00 (cnt / 2) hm

theorem ancR_pushZerosR (cnt : ℕ) {R : List (OldTokR × ℕ)} (hne : R ≠ [])
    (ha : AncR R) : AncR (pushZerosR cnt R) := by
  dsimp only [pushZerosR]
  split_ifs
  · exact ancR_prependZ00 (cnt / 2) (bumpZeroR_ne_nil hne) (ancR_bumpZeroR ha)
  · exact ancR_prependZ00 (cnt / 2) hne ha

theorem mrgR_peelZeroR :
    ∀ {R : List (OldTokR × ℕ)}, MrgR R → MrgR (peelZeroR R).2
  | [], _ => trivial
  | (.Z00, _) :: _r, h => mrgR_bumpZeroR (mrgR_tail h)
  | (.W001, d) :: _r, h => mrgR_cons_fixed rfl (mrgR_peelW001 d h)
  | (.W01, _) :: (.O1, _) :: _r, h => mrgR_tail (mrgR_tail h)
  | (.W01, _) :: [], _ => trivial
  | (.W01, _) :: (.W001, _) :: _r, h => mrgR_tail h
  | (.W01, _) :: (.Z00, _) :: _r, h => mrgR_tail h
  | (.W01, _) :: (.W01, _) :: _r, h => mrgR_tail h
  | (.O1, _) :: _r, h => mrgR_tail h

theorem ancR_peelZeroR :
    ∀ {R : List (OldTokR × ℕ)}, AncR R → AncR (peelZeroR R).2
  | [], _ => trivial
  | (.Z00, _) :: r, h => ancR_bumpZeroR (ancR_tail h)
  | (.W001, d) :: r, h => ancR_nz (by decide) 0 (ancR_peelW001 d h)
  | (.W01, _) :: (.O1, _) :: r, h => ancR_tail (ancR_tail h)
  | (.W01, _) :: [], _ => trivial
  | (.W01, _) :: (.W001, _) :: r, h => ancR_tail h
  | (.W01, _) :: (.Z00, _) :: r, h => ancR_tail h
  | (.W01, _) :: (.W01, _) :: r, h => ancR_tail h
  | (.O1, _) :: r, h => ancR_tail h

theorem mrgR_pushW01Ones (ex : ℕ) {Rs : List (OldTokR × ℕ)}
    (hm : MrgR Rs) (hno1 : notHeadO1 Rs = true) :
    MrgR (pushW01Ones ex Rs) := by
  cases ex with
  | zero =>
      dsimp only [pushW01Ones]; rw [ite_eq_left rfl]
      exact mrgR_cons_fixed rfl hm
  | succ k =>
      dsimp only [pushW01Ones]; rw [ite_eq_right (by omega)]
      apply mrgR_cons_fixed rfl
      cases Rs with
      | nil => exact fun h => by simp [oldStride] at h
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 => nomatch hno1
          | W001 | Z00 | W01 =>
              exact ⟨(fun h => by simp [oldStride] at h), (fun _ => by decide), hm⟩

theorem ancR_pushW01Ones (ex : ℕ) {Rs : List (OldTokR × ℕ)}
    (ha : AncR Rs) : AncR (pushW01Ones ex Rs) := by
  cases ex with
  | zero =>
      dsimp only [pushW01Ones]; rw [ite_eq_left rfl]
      exact ancR_nz (by decide) 0 ha
  | succ k =>
      dsimp only [pushW01Ones]; rw [ite_eq_right (by omega)]
      exact ancR_nz (by decide) 0 (ancR_nz (by decide) k ha)

theorem pushW01Ones_ne_nil (ex : ℕ) (Rs : List (OldTokR × ℕ)) : pushW01Ones ex Rs ≠ [] := by
  cases ex <;> simp [pushW01Ones]

theorem noZ00_tail : ∀ {f : OldTokR × ℕ} {r : List (OldTokR × ℕ)},
    noZ00BeforeO1 (f :: r) = true → noZ00BeforeO1 r = true
  | (.Z00, _), [], _ => rfl
  | (.Z00, _), (.O1, _) :: _, h => nomatch h
  | (.Z00, _), (.Z00, _) :: _, h => h
  | (.Z00, _), (.W01, _) :: _, h => h
  | (.Z00, _), (.W001, _) :: _, h => h
  | (.W01, _), _, h => h
  | (.W001, _), _, h => h
  | (.O1, _), _, h => h

theorem noZ00_pushW001 (n : ℕ) {R : List (OldTokR × ℕ)} (h : noZ00BeforeO1 R = true) :
    noZ00BeforeO1 (pushW001 n R) = true := by
  cases R with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨tf, df⟩
      cases tf <;> simp [pushW001, pushRun, noZ00BeforeO1] at h ⊢ <;> exact h

theorem noZ00_peelW001 (d : ℕ) {r : List (OldTokR × ℕ)}
    (h : noZ00BeforeO1 ((.W001, d) :: r) = true) : noZ00BeforeO1 (peelW001 d r) = true := by
  cases d <;> exact h

theorem notHeadO1_bumpZeroR : ∀ {R : List (OldTokR × ℕ)},
    notHeadO1 R = true → notHeadO1 (bumpZeroR R) = true
  | [], _ => rfl
  | (.Z00, _) :: _, _ => rfl
  | (.W01, _) :: r, _ => by
      cases r with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
  | (.W001, _) :: _, _ => rfl
  | (.O1, _) :: _, h => nomatch h

theorem noZ00_bumpZeroR : ∀ {R : List (OldTokR × ℕ)},
    notHeadO1 R = true → noZ00BeforeO1 R = true → noZ00BeforeO1 (bumpZeroR R) = true
  | [], _, _ => rfl
  | (.Z00, _) :: [], _, _ => rfl
  | (.Z00, _) :: (t2, d2) :: r2, _, hnz => by
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      have hnz' : noZ00BeforeO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => exact hnz
      have ih := noZ00_bumpZeroR hno1' hnz'
      have hno1b := notHeadO1_bumpZeroR hno1'
      dsimp only [bumpZeroR]
      cases hb : bumpZeroR ((t2, d2) :: r2) with
      | nil => rfl
      | cons g gs =>
          rw [hb] at ih hno1b
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 => nomatch hno1b
          | Z00 | W01 | W001 => exact ih
  | (.W01, _) :: r, _, hnz => noZ00_pushW001 0 hnz
  | (.W001, d) :: r, _, hnz => noZ00_peelW001 d hnz
  | (.O1, _) :: _, hno1, _ => nomatch hno1

theorem noZ00_prependZ00 : ∀ (q : ℕ) {R : List (OldTokR × ℕ)},
    notHeadO1 R = true → noZ00BeforeO1 R = true → noZ00BeforeO1 (prependZ00 q R) = true
  | 0, _, _, hnz => hnz
  | q + 1, R, hno1, hnz => by
      have ih := noZ00_prependZ00 q hno1 hnz
      dsimp only [prependZ00]
      cases hq : prependZ00 q R with
      | nil => rfl
      | cons g gs =>
          rw [hq] at ih
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 =>
              cases q with
              | zero => dsimp [prependZ00] at hq; rw [hq] at hno1; nomatch hno1
              | succ _ => dsimp [prependZ00] at hq; nomatch hq
          | Z00 | W01 | W001 => exact ih

theorem notHeadO1_prependZ00 : ∀ (q : ℕ) {R : List (OldTokR × ℕ)},
    notHeadO1 R = true → notHeadO1 (prependZ00 q R) = true
  | 0, _, h => h
  | _ + 1, _, _ => rfl

theorem noZ00_pushZerosR (cnt : ℕ) {R : List (OldTokR × ℕ)}
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) :
    noZ00BeforeO1 (pushZerosR cnt R) = true := by
  dsimp only [pushZerosR]
  split_ifs
  · exact noZ00_prependZ00 (cnt / 2) (notHeadO1_bumpZeroR hno1) (noZ00_bumpZeroR hno1 hnz)
  · exact noZ00_prependZ00 (cnt / 2) hno1 hnz

theorem notHeadO1_pushZerosR (cnt : ℕ) {R : List (OldTokR × ℕ)}
    (hno1 : notHeadO1 R = true) : notHeadO1 (pushZerosR cnt R) = true := by
  dsimp only [pushZerosR]
  split_ifs
  · exact notHeadO1_prependZ00 (cnt / 2) (notHeadO1_bumpZeroR hno1)
  · exact notHeadO1_prependZ00 (cnt / 2) hno1

theorem notHeadO1_peelZeroR : ∀ {R : List (OldTokR × ℕ)},
    MrgR R → notHeadO1 R = true → noZ00BeforeO1 R = true →
      notHeadO1 (peelZeroR R).2 = true
  | [], _, _, _ => rfl
  | (.Z00, _) :: [], _, _, _ => rfl
  | (.Z00, _) :: (t2, d2) :: r2, _, _, hnz => by
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      exact notHeadO1_bumpZeroR hno1'
  | (.W001, _) :: _, _, _, _ => rfl
  | (.W01, _) :: (.O1, _) :: [], _, _, _ => rfl
  | (.W01, _) :: (.O1, _) :: (t3, d3) :: r3, hm, _, _ => by
      have ht3 : t3 ≠ .O1 := Ne.symm ((mrgR_tail hm).2.1 (by decide))
      cases t3 with
      | O1 => exact absurd rfl ht3
      | W001 | Z00 | W01 => rfl
  | (.W01, _) :: [], _, _, _ => rfl
  | (.W01, _) :: (.W001, _) :: _, _, _, _ => rfl
  | (.W01, _) :: (.Z00, _) :: _, _, _, _ => rfl
  | (.W01, _) :: (.W01, _) :: _, _, _, _ => rfl
  | (.O1, _) :: _, _, hno1, _ => nomatch hno1

theorem noZ00_peelZeroR : ∀ {R : List (OldTokR × ℕ)},
    notHeadO1 R = true → noZ00BeforeO1 R = true → noZ00BeforeO1 (peelZeroR R).2 = true
  | [], _, _ => rfl
  | (.Z00, _) :: [], _, _ => rfl
  | (.Z00, _) :: (t2, d2) :: r2, _, hnz => by
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      have hnz' : noZ00BeforeO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => exact hnz
      exact noZ00_bumpZeroR hno1' hnz'
  | (.W001, d) :: r, _, hnz => noZ00_peelW001 d hnz
  | (.W01, _) :: (.O1, _) :: r, _, hnz => hnz
  | (.W01, _) :: [], _, _ => rfl
  | (.W01, _) :: (.W001, _) :: _, _, hnz => hnz
  | (.W01, _) :: (.Z00, _) :: _, _, hnz => hnz
  | (.W01, _) :: (.W01, _) :: _, _, hnz => hnz
  | (.O1, _) :: _, hno1, _ => nomatch hno1

theorem noZ00_pushW01Ones (ex : ℕ) {Rs : List (OldTokR × ℕ)} (hnz : noZ00BeforeO1 Rs = true) :
    noZ00BeforeO1 (pushW01Ones ex Rs) = true := by
  cases ex <;> simp [pushW01Ones, noZ00BeforeO1, hnz]

theorem notHeadO1_pushW01Ones (ex : ℕ) (Rs : List (OldTokR × ℕ)) :
    notHeadO1 (pushW01Ones ex Rs) = true := by
  cases ex <;> simp [pushW01Ones, notHeadO1]

theorem countO1_pushW001 (n : ℕ) (R : List (OldTokR × ℕ)) :
    countO1 (pushW001 n R) = countO1 R := by
  cases R with
  | nil => rfl
  | cons f r => rcases f with ⟨tf, df⟩; cases tf <;> rfl

theorem countO1_peelW001 (d : ℕ) (r : List (OldTokR × ℕ)) :
    countO1 (peelW001 d r) = countO1 r := by
  cases d <;> rfl

theorem countO1_bumpZeroR : ∀ R : List (OldTokR × ℕ), countO1 (bumpZeroR R) = countO1 R
  | [] => rfl
  | (.Z00, _) :: r => countO1_bumpZeroR r
  | (.W01, _) :: r => countO1_pushW001 0 r
  | (.W001, d) :: r => countO1_peelW001 d r
  | (.O1, _) :: _ => rfl

theorem countO1_prependZ00 : ∀ (q : ℕ) (R : List (OldTokR × ℕ)), countO1 (prependZ00 q R)
    = countO1 R
  | 0, _ => rfl
  | q + 1, R => countO1_prependZ00 q R

theorem countO1_pushZerosR (cnt : ℕ) (R : List (OldTokR × ℕ)) :
    countO1 (pushZerosR cnt R) = countO1 R := by
  dsimp only [pushZerosR]
  rw [countO1_prependZ00]
  split_ifs
  · exact countO1_bumpZeroR R
  · rfl

theorem countO1_peelZeroR_le : ∀ R : List (OldTokR × ℕ), countO1 (peelZeroR R).2 ≤ countO1 R
  | [] => Nat.le_refl 0
  | (.Z00, _) :: r => by simp [peelZeroR, countO1, countO1_bumpZeroR]
  | (.W001, d) :: r => by simp [peelZeroR, countO1, countO1_peelW001]
  | (.W01, _) :: (.O1, _) :: r => by simp [peelZeroR, countO1]
  | (.W01, _) :: [] => Nat.le_refl 0
  | (.W01, _) :: (.W001, _) :: _ => Nat.le_refl _
  | (.W01, _) :: (.Z00, _) :: _ => Nat.le_refl _
  | (.W01, _) :: (.W01, _) :: _ => Nat.le_refl _
  | (.O1, _) :: r => by simp [peelZeroR, countO1]

theorem bitLenL_O1 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.O1, d) :: r) = d + 1 + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

theorem bitLenL_O01 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL ((.O01, d) :: r) = 2 * d + 2 + stackBitLen specL r := by
  simp only [stackBitLen, frameBitLen, specL, List.length]; omega

theorem bitLenL_pushO01 (n : ℕ) (L : List (TokL × ℕ)) :
    stackBitLen specL (pushO01 n L) = 2 * (n + 1) + stackBitLen specL L := by
  have h := stackBitLen_pushRun_eq specL (t := .O01) rfl rfl n L
  simpa [specL] using h

theorem bitLenL_pushO01Cnt :
    ∀ (cnt : ℕ) (L : List (TokL × ℕ)),
      stackBitLen specL (pushO01Cnt cnt L) = 2 * cnt + stackBitLen specL L
  | 0, L => by simp [pushO01Cnt]
  | k + 1, L => by simp only [pushO01Cnt, bitLenL_pushO01]

theorem bitLenL_peelO1 :
    ∀ (d : ℕ) (r : List (TokL × ℕ)),
      stackBitLen specL (peelO1 d r) = d + stackBitLen specL r
  | 0, r => by simp [peelO1]
  | d + 1, r => by simp only [peelO1, bitLenL_O1]

theorem bitLenL_pushZeroFromO1 (d : ℕ) (r : List (TokL × ℕ)) :
    stackBitLen specL (pushZeroFromO1 ((.O1, d) :: r)) =
      1 + stackBitLen specL ((.O1, d) :: r) := by
  simp only [pushZeroFromO1, bitLenL_pushO01, bitLenL_peelO1, bitLenL_O1]; omega

theorem bitLenR_Z00 (d : ℕ) (r : List (OldTokR × ℕ)) :
    rStackBitLen ((.Z00, d) :: r) = 2 + rStackBitLen r := rfl

theorem bitLenR_W01 (d : ℕ) (r : List (OldTokR × ℕ)) :
    rStackBitLen ((.W01, d) :: r) = 2 + rStackBitLen r := rfl

theorem bitLenR_O1 (d : ℕ) (r : List (OldTokR × ℕ)) :
    rStackBitLen ((.O1, d) :: r) = d + 1 + rStackBitLen r := rfl

theorem bitLenR_W001 (d : ℕ) (r : List (OldTokR × ℕ)) :
    rStackBitLen ((.W001, d) :: r) = 3 * (d + 1) + rStackBitLen r := rfl

theorem bitLenR_pushW001_zero (r : List (OldTokR × ℕ)) :
    rStackBitLen (pushW001 0 r) = 3 + rStackBitLen r := by
  cases r with
  | nil => rfl
  | cons f rs =>
      rcases f with ⟨tf, df⟩
      cases tf <;> (simp [pushW001, pushRun, rStackBitLen, rFrameBitLen]; try omega)

theorem bitLenR_peelW001 :
    ∀ (d : ℕ) (r : List (OldTokR × ℕ)),
      rStackBitLen (peelW001 d r) = 3 * d + rStackBitLen r
  | 0, r => by simp [peelW001]
  | d + 1, r => by simp only [peelW001, bitLenR_W001]

theorem bitLenR_bumpZeroR_eq :
    ∀ {R : List (OldTokR × ℕ)}, MrgR R → AncR R →
      notHeadO1 R = true → noZ00BeforeO1 R = true → R ≠ [] →
      rStackBitLen (bumpZeroR R) = 1 + rStackBitLen R
  | [], _, _, _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _, _, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: (t2, d2) :: r2, hm, ha, _, hnz, _ => by
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      have hnz' : noZ00BeforeO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => exact hnz
      have ih := bitLenR_bumpZeroR_eq (mrgR_tail hm) (ancR_tail ha)
        hno1' hnz' (fun hc => nomatch hc)
      simp only [bumpZeroR, bitLenR_Z00]; omega
  | (.W01, d) :: r, _, _, _, _, _ => by
      simp only [bumpZeroR, bitLenR_pushW001_zero, bitLenR_W01]; omega
  | (.W001, d) :: r, _, _, _, _, _ => by
      simp only [bumpZeroR, bitLenR_Z00, bitLenR_W01, bitLenR_W001, bitLenR_peelW001]; omega
  | (.O1, _) :: _, _, _, hno1, _, _ => nomatch hno1

theorem bitLenR_prependZ00 :
    ∀ (q : ℕ) (R : List (OldTokR × ℕ)),
      rStackBitLen (prependZ00 q R) = 2 * q + rStackBitLen R
  | 0, R => by simp [prependZ00]
  | q + 1, R => by
      have ih := bitLenR_prependZ00 q R
      simp only [prependZ00, bitLenR_Z00]; omega

theorem bitLenR_pushZerosR_eq (cnt : ℕ) {R : List (OldTokR × ℕ)}
    (hm : MrgR R) (ha : AncR R)
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) (hne : R ≠ []) :
    rStackBitLen (pushZerosR cnt R) = cnt + rStackBitLen R := by
  dsimp only [pushZerosR]
  rw [bitLenR_prependZ00]
  by_cases hodd : cnt % 2 = 1
  · rw [ite_eq_left hodd, bitLenR_bumpZeroR_eq hm ha hno1 hnz hne]; omega
  · rw [ite_eq_right hodd]; omega

theorem bitLenR_pushW01Ones (ex : ℕ) (Rs : List (OldTokR × ℕ)) :
    rStackBitLen (pushW01Ones ex Rs) = 2 + ex + rStackBitLen Rs := by
  cases ex with
  | zero => simp [pushW01Ones, bitLenR_W01]
  | succ k => simp [pushW01Ones, bitLenR_W01, bitLenR_O1]; omega

theorem bitLenR_peelZeroR :
    ∀ {R : List (OldTokR × ℕ)}, MrgR R → AncR R →
      notHeadO1 R = true → noZ00BeforeO1 R = true → R ≠ [] →
      rStackBitLen R = 1 + (peelZeroR R).1 + rStackBitLen (peelZeroR R).2
  | [], _, _, _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _, _, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: (t2, d2) :: r2, hm, ha, _, hnz, _ => by
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      have hnz' : noZ00BeforeO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => exact hnz
      have hb := bitLenR_bumpZeroR_eq (mrgR_tail hm) (ancR_tail ha)
        hno1' hnz' (fun hc => nomatch hc)
      simp only [peelZeroR, bitLenR_Z00]; omega
  | (.W001, d) :: r, _, _, _, _, _ => by
      simp only [peelZeroR, bitLenR_W001, bitLenR_W01, bitLenR_peelW001]; omega
  | (.W01, _) :: (.O1, d) :: r, _, _, _, _, _ => by
      simp only [peelZeroR, bitLenR_W01, bitLenR_O1]; omega
  | (.W01, _) :: [], _, _, _, _, _ => by simp only [peelZeroR, bitLenR_W01]
  | (.W01, _) :: (.W001, _) :: _, _, _, _, _, _ => by simp only [peelZeroR, bitLenR_W01]
  | (.W01, _) :: (.Z00, _) :: _, _, _, _, _, _ => by simp only [peelZeroR, bitLenR_W01]
  | (.W01, _) :: (.W01, _) :: _, _, _, _, _, _ => by simp only [peelZeroR, bitLenR_W01]
  | (.O1, _) :: _, _, _, hno1, _, _ => nomatch hno1

def isHeadW01O1 : List (OldTokR × ℕ) → Bool
  | (.W01, _) :: (.O1, _) :: _ => true
  | _ => false

def isHeadW001 : List (OldTokR × ℕ) → Bool
  | (.W001, _) :: _ => true
  | _ => false

def isHeadZ00 : List (OldTokR × ℕ) → Bool
  | (.Z00, _) :: _ => true
  | _ => false

def OldProgress (s s' : OldSys) (n : ℕ) : Prop :=
  1 ≤ n ∧
  (notHeadO1 s.R = true → 2 ≤ n) ∧
  (isHeadW01O1 s.R = true → 3 ≤ n) ∧
  (isHeadW001 s.R = true → 3 ≤ n) ∧
  (s.mode = .ER → isHeadZ00 s.R = true → topFrameBitLen specL s.L ≤ n) ∧
  (PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n) ∧
  (PopsTop s.R s'.R → rTopBitLen s.R ≤ n)

theorem oldProgL {s s' : OldSys} {n : ℕ} (hn : 2 ≤ n)
    (hw01o1 : isHeadW01O1 s.R = true → 3 ≤ n)
    (hw001 : isHeadW001 s.R = true → 3 ≤ n)
    (hz00 : s.mode = .ER → isHeadZ00 s.R = true → topFrameBitLen specL s.L ≤ n)
    (hL : stackBitLen specL s.L ≤ stackBitLen specL s'.L)
    (hpopR : PopsTop s.R s'.R → rTopBitLen s.R ≤ n) :
    OldProgress s s' n := by
  refine ⟨by omega, fun _ => hn, hw01o1, hw001, hz00, ?_, hpopR⟩
  intro ⟨f, hpop⟩
  have hpos : 1 ≤ frameBitLen specL f := by
    rcases f with ⟨t, _⟩; cases t <;> (simp only [frameBitLen, specL, List.length]; omega)
  rw [hpop] at hL; simp only [stackBitLen] at hL; omega

theorem oldProgR {s s' : OldSys} {n : ℕ} (hn : 2 ≤ n)
    (hw01o1 : isHeadW01O1 s.R = true → 3 ≤ n)
    (hw001 : isHeadW001 s.R = true → 3 ≤ n)
    (hz00 : s.mode = .ER → isHeadZ00 s.R = true → topFrameBitLen specL s.L ≤ n)
    (hR : rStackBitLen s.R ≤ rStackBitLen s'.R)
    (hpopL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n) :
    OldProgress s s' n := by
  refine ⟨by omega, fun _ => hn, hw01o1, hw001, hz00, hpopL, ?_⟩
  intro ⟨f, hpop⟩
  have hpos : 1 ≤ rFrameBitLen f := by
    rcases f with ⟨t, _⟩; cases t <;> (simp only [rFrameBitLen]; omega)
  rw [hpop] at hR; simp only [rStackBitLen] at hR; omega

theorem popR_peelZeroR_le {R : List (OldTokR × ℕ)} (hmR : MrgR R)
    (hno1 : notHeadO1 R = true)
    (hp : PopsTop R (peelZeroR R).2) : rTopBitLen R ≤ 3 := by
  cases R with
  | nil => nomatch hp
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | Z00 => simp [rTopBitLen, rFrameBitLen]
      | W01 => simp [rTopBitLen, rFrameBitLen]
      | W001 =>
          rcases hp with ⟨_, heq⟩
          dsimp only [peelZeroR] at heq
          have hl := congrArg List.length heq
          cases d <;> simp [peelW001] at hl
      | O1 => nomatch hno1

-- ============================================================================
-- 5. R-Stack Unary Zero-Counter Identities
-- ============================================================================

theorem pushW001_zero_peelW001 (d : ℕ) {r : List (OldTokR × ℕ)}
    (hm : MrgR ((.W001, d) :: r)) :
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
          | Z00 | W01 | O1 => rfl
  | succ k => simp [peelW001, pushW001, pushRun]

theorem bumpZeroR_bumpZeroR :
    ∀ {R : List (OldTokR × ℕ)}, MrgR R → AncR R →
      notHeadO1 R = true → noZ00BeforeO1 R = true → R ≠ [] →
      bumpZeroR (bumpZeroR R) = (.Z00, 0) :: R
  | [], _, _, _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _, _, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: (t2, d2) :: r2, hm, ha, _, hnz, _ => by
      have hd0 : d = 0 := hm.1 rfl; subst hd0
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      have hnz' : noZ00BeforeO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => exact hnz
      have ih := bumpZeroR_bumpZeroR (mrgR_tail hm) (ancR_tail ha)
        hno1' hnz' (fun hc => nomatch hc)
      simp [bumpZeroR, ih]
  | (.W01, d) :: r, hm, _, _, _, _ => by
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
  | (.W001, d) :: r, hm, _, _, _, _ => by
      dsimp [bumpZeroR]
      rw [pushW001_zero_peelW001 d hm]
  | (.O1, _) :: _, _, _, hno1, _, _ => nomatch hno1

theorem peelZeroR_bumpZeroR :
    ∀ {R : List (OldTokR × ℕ)}, MrgR R → AncR R →
      notHeadO1 R = true → noZ00BeforeO1 R = true → R ≠ [] →
      peelZeroR (bumpZeroR R) = (0, R)
  | [], _, _, _, _, hne => absurd rfl hne
  | [(.Z00, _)], _, ha, _, _, _ => False.elim (z00_not_last ha)
  | (.Z00, d) :: (t2, d2) :: r2, hm, ha, _, hnz, _ => by
      have hd0 : d = 0 := hm.1 rfl; subst hd0
      have hno1' : notHeadO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      have hnz' : noZ00BeforeO1 ((t2, d2) :: r2) = true := by
        cases t2 with | O1 => nomatch hnz | Z00 | W01 | W001 => exact hnz
      have hb := bumpZeroR_bumpZeroR (mrgR_tail hm) (ancR_tail ha)
        hno1' hnz' (fun hc => nomatch hc)
      simp [bumpZeroR, peelZeroR, hb]
  | (.W01, d) :: r, hm, _, _, _, _ => by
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
  | (.W001, d) :: r, hm, _, _, _, _ => by
      dsimp [bumpZeroR, peelZeroR]
      rw [pushW001_zero_peelW001 d hm]
  | (.O1, _) :: _, _, _, hno1, _, _ => nomatch hno1

theorem bumpZeroR_prependZ00 :
    ∀ (q : ℕ) (R : List (OldTokR × ℕ)),
      bumpZeroR (prependZ00 q R) = prependZ00 q (bumpZeroR R)
  | 0, _ => rfl
  | q + 1, R => by simp [prependZ00, bumpZeroR, bumpZeroR_prependZ00 q R]

theorem prependZ00_add :
    ∀ (q₁ q₂ : ℕ) (R : List (OldTokR × ℕ)),
      prependZ00 (q₁ + q₂) R = prependZ00 q₁ (prependZ00 q₂ R)
  | 0, _, _ => by simp [prependZ00]
  | q₁ + 1, q₂, R => by
      rw [show q₁ + 1 + q₂ = (q₁ + q₂) + 1 by omega]
      simp [prependZ00, prependZ00_add q₁ q₂ R]

theorem pushZerosR_ne_nil (cnt : ℕ) {R : List (OldTokR × ℕ)} (hne : R ≠ []) :
    pushZerosR cnt R ≠ [] := by
  dsimp [pushZerosR]
  split_ifs
  · exact prependZ00_ne_nil (cnt / 2) (bumpZeroR_ne_nil hne)
  · exact prependZ00_ne_nil (cnt / 2) hne

theorem peelZeroR_pushZerosR_succ (cnt : ℕ) {R : List (OldTokR × ℕ)}
    (hm : MrgR R) (ha : AncR R)
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) (hne : R ≠ []) :
    peelZeroR (pushZerosR (cnt + 1) R) = (0, pushZerosR cnt R) := by
  dsimp only [pushZerosR]
  by_cases hodd : cnt % 2 = 1
  · have hodd1 : (cnt + 1) % 2 ≠ 1 := by omega
    have hq : (cnt + 1) / 2 = cnt / 2 + 1 := by omega
    rw [ite_eq_right hodd1, ite_eq_left hodd, hq]
    dsimp [prependZ00, peelZeroR]
    rw [bumpZeroR_prependZ00]
  · have hodd1 : (cnt + 1) % 2 = 1 := by omega
    have hq : (cnt + 1) / 2 = cnt / 2 := by omega
    rw [ite_eq_left hodd1, ite_eq_right hodd, hq]
    cases hq0 : cnt / 2 with
    | zero =>
        dsimp [prependZ00]
        exact peelZeroR_bumpZeroR hm ha hno1 hnz hne
    | succ q' =>
        dsimp [prependZ00, peelZeroR]
        rw [bumpZeroR_prependZ00, bumpZeroR_bumpZeroR hm ha hno1 hnz hne]
        rw [show (.Z00, 0) :: R = prependZ00 1 R from rfl, ← prependZ00_add q' 1 R]
        rfl

theorem pushZerosR_add (a b : ℕ) {R : List (OldTokR × ℕ)}
    (hm : MrgR R) (ha : AncR R)
    (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) (hne : R ≠ []) :
    pushZerosR (a + b) R = pushZerosR a (pushZerosR b R) := by
  dsimp only [pushZerosR]
  by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1
  · have hab : (a + b) % 2 ≠ 1 := by omega
    rw [ite_eq_right hab, ite_eq_left ha1, ite_eq_left hb1, bumpZeroR_prependZ00,
      bumpZeroR_bumpZeroR hm ha hno1 hnz hne,
      show (.Z00, 0) :: R = prependZ00 1 R from rfl, ← prependZ00_add, ← prependZ00_add]
    congr 1; omega
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ite_eq_left hab, ite_eq_left ha1, ite_eq_right hb1, bumpZeroR_prependZ00, ← prependZ00_add]
    congr 1; omega
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ite_eq_left hab, ite_eq_right ha1, ite_eq_left hb1, ← prependZ00_add]
    congr 1; omega
  · have hab : (a + b) % 2 ≠ 1 := by omega
    rw [ite_eq_right hab, ite_eq_right ha1, ite_eq_right hb1, ← prependZ00_add]
    congr 1; omega

-- ============================================================================
-- 6. Algebraic L-Stack Lemmas (`compSl`, `validSlStruct`, `stepBrO01`, `stepClChain`, `stepErO1`)
-- ============================================================================

theorem validSlTail_props :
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

theorem validSlStruct_props {xs : List (TokL × ℕ)}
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

theorem pushO01Cnt_props :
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
            | nil => simp only [validSlTail, decide_eq_true_eq] at hvt ⊢; omega
            | cons f4 r4 =>
                simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt ⊢
                exact ⟨by omega, hvt.2⟩
          have hep : isEpL L_at_B = false := by
            rw [hLB]
            cases r3 with
            | nil => rfl
            | cons f4 r4 =>
                simp only [validSlTail, Bool.and_eq_true, decide_eq_true_eq] at hvt
                simp only [isEpL, decide_eq_false_iff_not]; omega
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

theorem bounceTailB_alg (tailL : List (TokL × ℕ)) (r_ones extra : ℕ)
    (Rs : List (OldTokR × ℕ)) (V B : ℕ)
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
        bounceTailB tailL r_ones extra Rs = some (mkOldSys .BR L_cur Rs)) ∧
      ((r_ones + extra - 1) % 2 = 1 →
        bounceTailB tailL r_ones extra Rs = some (mkOldSys .ER ((.O1, 0) :: L_cur) Rs) ∧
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
    have hpush0 : pushO1 0 L_cur = (.O1, 0) :: L_cur := by rw [heqC]; rfl
    refine ⟨?_, ?_, bitLenL_O1 0 L_cur⟩
    · rw [hbt]; simp [finishOnesB, hm0, heven_f, L_cur, q, hpush0]
    · rw [← hpush0]; exact mrgL_pushO1 0 hmC

theorem compSl_eq_one_iff {xs : List (TokL × ℕ)}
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

theorem compSl_eq_three_iff {xs : List (TokL × ℕ)}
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
                    change 2 * (compSl ((.O1, d1) :: r1) + 1) - 1 = 3 at hc3; omega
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

private theorem validStateBool_mk_normal_br {L : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hvL : validSlStruct L = true) (hepL : isEpL L = false)
    (hnz : noZ00BeforeO1 R = true) (hco : countO1 R ≤ 2)
    (hok : okBrNormal (compSl L) (stackBitLen specL L) R 2 = true) :
    validStateBool .BR L R = true := by
  cases hL : L with
  | nil => rw [hL] at hvL; nomatch hvL
  | cons g0 gs =>
      rcases g0 with ⟨tg0, dg0⟩
      cases tg0 with
      | O1 => rw [hL] at hvL; nomatch hvL
      | O01 =>
          cases gs with
          | nil => rw [hL] at hvL; nomatch hvL
          | cons g1 gr =>
              dsimp [validStateBool]
              have hnotgt : ¬ (2 < countO1 R) := by omega
              rw [hnz, decide_eq_false hnotgt]
              simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              rw [← hL, hepL, hvL]
              simpa using hok

private theorem validStateBool_mk_normal_er {d0 : ℕ} {L : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hvL : validSlStruct L = true) (hepL : isEpL L = false)
    (hnz : noZ00BeforeO1 R = true) (hco : countO1 R ≤ 2)
    (hok : okEr d0 (compSl L) (stackBitLen specL L) R 2 = true) :
    validStateBool .ER ((.O1, d0) :: L) R = true := by
  cases hL : L with
  | nil => rw [hL] at hvL; nomatch hvL
  | cons g0 gs =>
      dsimp [validStateBool]
      have hnotgt : ¬ (2 < countO1 R) := by omega
      rw [hnz, decide_eq_false hnotgt]
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [← hL, hepL, hvL]
      simpa using hok

theorem stepBrEp_alg {d1 : ℕ} {tailL : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hd1_even : d1 % 2 = 0)
    (hmT : MergedRunFrames specL tailL) (hvT : validSlStruct tailL = true)
    (hmR : MrgR R) (haR : AncR R)
    (hnzR : noZ00BeforeO1 R = true)
    (hok : okBrEp (d1 / 2) (compSl tailL) (stackBitLen specL tailL) R 2 = true) :
    ∃ s', stepBrO01 ((.O01, 0) :: (.O1, d1) :: tailL) R = some s' ∧
      s'.R = (peelZeroR R).2 ∧
      stackBitLen specL ((.O01, 0) :: (.O1, d1) :: tailL) ≤ stackBitLen specL s'.L ∧
      MergedRunFrames specL s'.L ∧
      MrgR s'.R ∧
      AncR s'.R ∧
      validStateBool s'.mode s'.L s'.R = true := by
  set j := d1 / 2
  set V := compSl tailL
  set B := stackBitLen specL tailL
  rcases validSlStruct_props hmT hvT with ⟨_, hB7, _, hVp, _⟩
  have hbt_hyp : ∃ d2 r2, tailL = (.O01, d2) :: r2 ∧ MergedRunFrames specL tailL ∧
      validSlTail r2 = true ∧ V = compSl tailL ∧ B = stackBitLen specL tailL ∧ 1 ≤ V := by
    cases tailL with
    | nil => nomatch hvT
    | cons f2 r2 =>
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | O1 => nomatch hvT
        | O01 =>
            cases r2 with
            | nil => nomatch hvT
            | cons f3 r3 =>
                simp only [validSlStruct, Bool.and_eq_true] at hvT
                exact ⟨d2, f3 :: r3, rfl, hmT, hvT.1, rfl, rfl, hVp⟩
  have hbl_in : stackBitLen specL ((.O01, 0) :: (.O1, d1) :: tailL) ≤ B + 2 * j + 4 := by
    simp only [bitLenL_O01, bitLenL_O1]; omega
  unfold okBrEp at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hcoR, _⟩, _⟩, hno1R⟩, hok_body⟩
  rcases R with _ | ⟨fR, rsR⟩
  · dsimp only at hok_body
    rcases bounceTailB_alg tailL (d1 + 3) 0 [] V B (by omega) (Or.inr hbt_hyp) with
      ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, hev, _⟩
    have hq : (d1 + 3 + 0 - 1) / 2 = j + 1 := by omega
    have hbl_eq : stackBitLen specL L_cur = B + 2 * j + 4 := by rw [hblC, hq]; omega
    have hcs_eq : compSl L_cur = (2 ^ (j + 2)) * V - 1 := by rw [hcsC, hq]
    have hv_ok : validSlStruct L_cur = true := hvC (by omega)
    refine ⟨mkOldSys .BR L_cur [], by dsimp [stepBrO01, peelZeroR]; exact hev (by omega),
      rfl, by rw [hbl_eq]; exact hbl_in, hmC, trivial, trivial, ?_⟩
    exact validStateBool_mk_normal_br hv_ok hepC rfl (by simp [countO1]) (by
      rw [hcs_eq, hbl_eq]; exact hok_body)
  · dsimp only at hok_body
    set extra := (peelZeroR (fR :: rsR)).1
    set Rs := (peelZeroR (fR :: rsR)).2
    have hnzRs : noZ00BeforeO1 Rs = true := noZ00_peelZeroR hno1R hnzR
    have hcoRs : countO1 Rs ≤ 2 := Nat.le_trans (countO1_peelZeroR_le _) hcoR
    rcases bounceTailB_alg tailL (d1 + 3) extra Rs V B (by omega) (Or.inr hbt_hyp) with
      ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, hev, hodd⟩
    have hq : (d1 + 3 + extra - 1) / 2 = j + 1 + extra / 2 := by omega
    have hbl_eq : stackBitLen specL L_cur = B + 2 * j + 4 + 2 * (extra / 2) := by
      rw [hblC, hq]; omega
    have hcs_eq : compSl L_cur = (2 ^ (j + 2 + extra / 2)) * V - 1 := by
      rw [hcsC, hq, show j + 1 + extra / 2 + 1 = j + 2 + extra / 2 by omega]
    have hv_ok : validSlStruct L_cur = true := hvC (by omega)
    by_cases hexev : extra % 2 = 0
    · rw [ite_eq_left hexev] at hok_body
      refine ⟨mkOldSys .BR L_cur Rs, by dsimp [stepBrO01]; exact hev (by omega),
        rfl, by rw [hbl_eq]; omega, hmC, mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
      exact validStateBool_mk_normal_br hv_ok hepC hnzRs hcoRs
        (by rw [hcs_eq, hbl_eq]; exact hok_body)
    · rw [ite_eq_right hexev] at hok_body
      rcases hodd (by omega) with ⟨hbt_eq, hm_er, hbl_er⟩
      refine ⟨mkOldSys .ER ((.O1, 0) :: L_cur) Rs, by dsimp [stepBrO01]; exact hbt_eq,
        rfl, by rw [hbl_er, hbl_eq]; omega, hm_er, mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
      exact validStateBool_mk_normal_er hv_ok hepC hnzRs hcoRs
        (by rw [hcs_eq, hbl_eq]; exact hok_body)

theorem stepBrNormal_decomp {L : List (TokL × ℕ)}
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
                  | nil => simp [compSl] at hc3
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
                        rw [Nat.mul_assoc]; omega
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
                    rw [Nat.mul_assoc]; omega

theorem stepBrNormal_alg {L : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hmL : MergedRunFrames specL L) (hvL : validSlStruct L = true)
    (hepL : isEpL L = false)
    (hmR : MrgR R) (haR : AncR R)
    (hnzR : noZ00BeforeO1 R = true)
    (hok : okBrNormal (compSl L) (stackBitLen specL L) R 2 = true) :
    ∃ s', stepBrO01 L R = some s' ∧
      s'.R = (peelZeroR R).2 ∧
      stackBitLen specL L ≤ stackBitLen specL s'.L ∧
      MergedRunFrames specL s'.L ∧
      MrgR s'.R ∧
      AncR s'.R ∧
      validStateBool s'.mode s'.L s'.R = true := by
  unfold okBrNormal at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hcoR, hc3⟩, h7⟩, hno1R⟩, hok_body⟩
  rcases stepBrNormal_decomp hmL hvL hepL hc3 with
    ⟨r_ones, tailL, d2, r2, hr1, hreven, htl, hmT, hvt, hcT_pos, hbr_eq, hblL, hcsL⟩
  rcases R with _ | ⟨fR, rsR⟩
  · dsimp only at hok_body
    rcases bounceTailB_alg tailL r_ones 0 [] (compSl tailL) (stackBitLen specL tailL) hr1
      (Or.inr ⟨d2, r2, htl, hmT, hvt, rfl, rfl, hcT_pos⟩) with
      ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, _, hodd⟩
    have hq : (r_ones + 0 - 1) / 2 + 1 = r_ones / 2 := by omega
    have hbl_eq : stackBitLen specL L_cur = stackBitLen specL L := by omega
    have hcs_eq : compSl L_cur = compSl L - 2 := by rw [hcsC, hq, hcsL]; omega
    rcases hodd (by omega) with ⟨hbt_eq, hm_er, hbl_er⟩
    refine ⟨mkOldSys .ER ((.O1, 0) :: L_cur) [], by rw [hbr_eq]; exact hbt_eq, rfl,
      by rw [hbl_er, hbl_eq]; omega, hm_er, trivial, trivial, ?_⟩
    apply validStateBool_mk_normal_er (hvC (by omega)) hepC rfl (by simp [countO1])
    unfold okEr
    rw [hcs_eq, hbl_eq]
    simp only [countO1, Nat.zero_le, decide_true, Bool.true_and, decide_eq_true h7,
      decide_eq_true (show 1 ≤ compSl L - 2 by omega)]
    exact hok_body
  · dsimp only at hok_body
    set extra := (peelZeroR (fR :: rsR)).1
    set Rs := (peelZeroR (fR :: rsR)).2
    have hnzRs : noZ00BeforeO1 Rs = true := noZ00_peelZeroR hno1R hnzR
    have hcoRs : countO1 Rs ≤ 2 := Nat.le_trans (countO1_peelZeroR_le _) hcoR
    rcases bounceTailB_alg tailL r_ones extra Rs (compSl tailL) (stackBitLen specL tailL) hr1
      (Or.inr ⟨d2, r2, htl, hmT, hvt, rfl, rfl, hcT_pos⟩) with
      ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, hev, hodd⟩
    by_cases hexev : extra % 2 = 0
    · rw [ite_eq_left hexev] at hok_body
      have hq : (r_ones + extra - 1) / 2 + 1 = extra / 2 + r_ones / 2 := by omega
      have hbl_eq : stackBitLen specL L_cur = stackBitLen specL L + extra := by omega
      have hcs_eq : compSl L_cur = (2 ^ (extra / 2)) * (compSl L - 1) - 1 := by
        rw [hcsC, hq, Nat.pow_add, Nat.mul_assoc, hcsL, Nat.add_sub_cancel]
      rcases hodd (by omega) with ⟨hbt_eq, hm_er, hbl_er⟩
      refine ⟨mkOldSys .ER ((.O1, 0) :: L_cur) Rs, by rw [hbr_eq]; exact hbt_eq, rfl,
        by rw [hbl_er, hbl_eq]; omega, hm_er, mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
      exact validStateBool_mk_normal_er (hvC (by omega)) hepC hnzRs hcoRs
        (by rw [hcs_eq, hbl_eq]; exact hok_body)
    · rw [ite_eq_right hexev] at hok_body
      have hq : (r_ones + extra - 1) / 2 + 1 = (extra / 2 + 1) + r_ones / 2 := by omega
      have hbl_eq : stackBitLen specL L_cur = stackBitLen specL L + extra + 1 := by omega
      have hcs_eq : compSl L_cur = (2 ^ (extra / 2 + 1)) * (compSl L - 1) - 1 := by
        rw [hcsC, hq, Nat.pow_add, Nat.mul_assoc, hcsL, Nat.add_sub_cancel]
      refine ⟨mkOldSys .BR L_cur Rs, by rw [hbr_eq]; exact hev (by omega), rfl,
        by dsimp [mkOldSys]; omega, hmC, mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
      exact validStateBool_mk_normal_br (hvC (by omega)) hepC hnzRs hcoRs
        (by rw [hcs_eq, hbl_eq]; exact hok_body)

theorem stepClChain_alg {xs : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hmL : MergedRunFrames specL xs) (hvL : validSlStruct xs = true)
    (hepL : isEpL xs = false)
    (hmR : MrgR R) (haR : AncR R)
    (hnzR : noZ00BeforeO1 R = true)
    (hok : okClXs (compSl xs) (stackBitLen specL xs) R 2 = true) :
    ∃ s', stepClChain xs R = some s' ∧
      (s'.R = R ∨ s'.R = (peelZeroR R).2) ∧
      rStackBitLen R ≤ 1 + rStackBitLen s'.R ∧
      stackBitLen specL xs ≤ stackBitLen specL s'.L ∧
      MergedRunFrames specL s'.L ∧
      MrgR s'.R ∧
      AncR s'.R ∧
      validStateBool s'.mode s'.L s'.R = true := by
  rcases validSlStruct_props hmL hvL with ⟨_, h7, hc_odd, hc_pos, _⟩
  unfold okClXs at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hcoR, _⟩, hno1R⟩, hok_body⟩
  cases R with
  | nil => nomatch hok_body
  | cons fR rsR =>
      dsimp only at hok_body
      have hex0 : (peelZeroR (fR :: rsR)).1 = 0 := by
        by_cases h0 : (peelZeroR (fR :: rsR)).1 = 0
        · exact h0
        · rw [ite_eq_left h0] at hok_body; nomatch hok_body
      simp only [hex0, ne_eq, not_true_eq_false, ↓reduceIte] at hok_body
      have hblR_peel := bitLenR_peelZeroR hmR haR hno1R hnzR (fun hc => nomatch hc)
      rw [hex0] at hblR_peel
      by_cases hc1 : compSl xs = 1
      · rw [ite_eq_left hc1] at hok_body
        rcases compSl_eq_one_iff hmL hvL hepL hc1 with ⟨j, hj2, hxs_eq, hbl_xs⟩
        rw [hbl_xs] at hok_body
        have hj_eq : (2 * j + 3 - 3) / 2 = j := by omega
        rw [hj_eq] at hok_body
        subst hxs_eq
        rcases bounceTailB_alg [] (2 * j + 2) 0 (fR :: rsR) 1 1 (by omega)
          (Or.inl ⟨rfl, rfl, rfl⟩) with ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, _, hodd⟩
        have hq : (2 * j + 2 + 0 - 1) / 2 = j := by omega
        have hbl_eq : stackBitLen specL L_cur = 2 * j + 3 := by rw [hblC, hq]; omega
        have hcs_eq : compSl L_cur = (2 ^ (j + 1)) - 1 := by rw [hcsC, hq]; simp
        rcases hodd (by omega) with ⟨hbt_eq, hm_er, hbl_er⟩
        have hstep : stepClChain [(.O01, 0), (.O1, 2 * j)] (fR :: rsR) =
            some (mkOldSys .ER ((.O1, 0) :: L_cur) (fR :: rsR)) := by
          dsimp [stepClChain, stepClO01, peelO01]; rw [hbt_eq]
        refine ⟨mkOldSys .ER ((.O1, 0) :: L_cur) (fR :: rsR), hstep, Or.inl rfl,
          by dsimp [mkOldSys]; omega, by dsimp [mkOldSys]; rw [hbl_er, hbl_eq, hbl_xs]; omega,
          hm_er, hmR, haR, ?_⟩
        exact validStateBool_mk_normal_er (hvC (by omega)) hepC hnzR hcoR
          (by rw [hcs_eq, hbl_eq]; exact hok_body)
      · rw [ite_eq_right hc1] at hok_body
        by_cases hc3 : compSl xs = 3
        · rw [ite_eq_left hc3] at hok_body
          rcases compSl_eq_three_iff hmL hvL hc3 with ⟨j, hj1, hxs_eq, hbl_xs⟩
          rw [hbl_xs] at hok_body
          have hj_eq : (2 * j + 5 - 5) / 2 = j := by omega
          rw [hj_eq] at hok_body
          subst hxs_eq
          have hcl1 : stepClO01 [(.O01, 1), (.O1, 2 * j)] (fR :: rsR) =
              some (mkOldSys .BR [(.O01, 0), (.O1, 2 * j + 2)] (fR :: rsR)) := rfl
          set Rs := (peelZeroR (fR :: rsR)).2
          have hnzRs : noZ00BeforeO1 Rs = true := noZ00_peelZeroR hno1R hnzR
          have hcoRs : countO1 Rs ≤ 2 := Nat.le_trans (countO1_peelZeroR_le _) hcoR
          rcases bounceTailB_alg [] (2 * j + 5) 0 Rs 1 1 (by omega)
            (Or.inl ⟨rfl, rfl, rfl⟩) with ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, hev, _⟩
          have hq : (2 * j + 5 + 0 - 1) / 2 = j + 2 := by omega
          have hbl_eq : stackBitLen specL L_cur = 2 * j + 5 + 2 := by rw [hblC, hq]; omega
          have hcs_eq : compSl L_cur = (2 ^ (j + 3)) - 1 := by rw [hcsC, hq]; simp
          have hbr_step : stepBrO01 [(.O01, 0), (.O1, 2 * j + 2)] (fR :: rsR) =
              some (mkOldSys .BR L_cur Rs) := by
            dsimp [stepBrO01]
            rw [hex0]
            change bounceTailB [] (2 * j + 2 + 3) 0 Rs = _
            rw [show 2 * j + 2 + 3 = 2 * j + 5 by omega]
            exact hev (by omega)
          have hstep : stepClChain [(.O01, 1), (.O1, 2 * j)] (fR :: rsR) =
              some (mkOldSys .BR L_cur Rs) := by
            dsimp [stepClChain]; rw [hcl1]; dsimp
            rw [hno1R, decide_eq_true hex0]; exact hbr_step
          refine ⟨mkOldSys .BR L_cur Rs, hstep, Or.inr rfl, by dsimp [mkOldSys]; omega,
            by dsimp [mkOldSys]; rw [hbl_eq, hbl_xs]; omega, hmC,
            mrgR_peelZeroR hmR, ancR_peelZeroR haR, ?_⟩
          exact validStateBool_mk_normal_br (hvC (by omega)) hepC hnzRs hcoRs
            (by rw [hcs_eq, hbl_eq]; exact hok_body)
        · rw [ite_eq_right hc3] at hok_body
          have hc5 : 5 ≤ compSl xs := by omega
          rw [ite_eq_left hc5] at hok_body
          have hcl1 : ∃ L1 d0' g1 gr,
              stepClO01 xs (fR :: rsR) = some (mkOldSys .BR L1 (fR :: rsR)) ∧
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
                                  rw [hcs1]; simp only [compSl]
                                  have hexp : (d1 + 2 + 0 - 1) / 2 + 1 = 1 + (d1 + 1) / 2 := by
                                    omega
                                  rw [hexp, Nat.pow_add 2 1 ((d1 + 1) / 2)]
                                  change (2 * 2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2') :: r2') - 1
                                    =
                                    (2 * (2 ^ ((d1 + 1) / 2) * compSl ((.O01, d2') :: r2') + 1) - 1)
                                      - 2
                                  rw [Nat.mul_assoc]; omega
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
                                            dsimp [stepClO01, peelO01]; exact hev1 (by omega)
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
                              rw [hcs1]; simp only [compSl]
                              have hpos : 1 ≤ (2 ^ (d' + 1)) * (compSl ((.O1, d1) :: r1) + 1) := by
                                have hp : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ 2 (by omega)
                                exact Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
                              have hexp : d' + 1 + 1 = 1 + (d' + 1) := by omega
                              rw [hexp, Nat.pow_add 2 1 (d' + 1)]
                              change 2 * (2 ^ (d' + 1) * (compSl ((.O1, d1) :: r1) + 1) - 1) - 1 =
                                ((2 * 2 ^ (d' + 1)) * (compSl ((.O1, d1) :: r1) + 1) - 1) - 2
                              rw [Nat.mul_assoc]; omega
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
                                        dsimp [stepClO01, peelO01]; exact hev1 (by omega)
          rcases hcl1 with ⟨L1, d0', g1, gr, hstep1, hL1_cons, hm1, hep1, hv1, hbl1, hcs1⟩
          have hok_br1 : okBrNormal (compSl L1) (stackBitLen specL L1) (fR :: rsR) 2 = true := by
            unfold okBrNormal
            dsimp only
            rw [hcs1, hbl1, decide_eq_true hcoR, decide_eq_true (by omega : 3 ≤ compSl xs - 2),
              decide_eq_true h7, hno1R, hex0]
            simp only [Bool.true_and, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.pow_zero,
              Nat.one_mul, Nat.add_zero]
            have hsub : compSl xs - 2 - 1 - 1 = compSl xs - 4 := by omega
            rw [hsub]; exact hok_body
          rcases stepBrNormal_alg hm1 hv1 hep1 hmR haR hnzR hok_br1 with
            ⟨s', hstep2, hsR, hbl_le, hmLs', hmRs', haRs', hvs'⟩
          have hstep : stepClChain xs (fR :: rsR) = some s' := by
            dsimp [stepClChain]
            rw [hstep1, hL1_cons]; dsimp
            rw [hno1R, decide_eq_true hex0, ← hL1_cons]
            exact hstep2
          exact ⟨s', hstep, Or.inr hsR, by rw [hsR]; omega,
            by rw [← hbl1]; exact hbl_le, hmLs', hmRs', haRs', hvs'⟩

theorem stepClEp_alg {d1 : ℕ} {sl : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hd1_even : d1 % 2 = 0)
    (hmSl : MergedRunFrames specL sl) (hvSl : validSlStruct sl = true)
    (_hmR : MrgR R) (_haR : AncR R)
    (hnzR : noZ00BeforeO1 R = true)
    (hok : okClEp (d1 / 2) (compSl sl) (stackBitLen specL sl) R 2 = true) :
    ∃ s', stepClChain ((.O01, 0) :: (.O1, d1) :: sl) R = some s' ∧
      s'.R = R ∧
      stackBitLen specL ((.O01, 0) :: (.O1, d1) :: sl) ≤ stackBitLen specL s'.L ∧
      MergedRunFrames specL s'.L ∧
      validStateBool s'.mode s'.L s'.R = true := by
  set j := d1 / 2
  rcases validSlStruct_props hmSl hvSl with ⟨_, hB7, _, hVp, _⟩
  have hbt_hyp : ∃ d2 r2, sl = (.O01, d2) :: r2 ∧ MergedRunFrames specL sl ∧
      validSlTail r2 = true ∧ compSl sl = compSl sl ∧ stackBitLen specL sl = stackBitLen specL sl
        ∧ 1 ≤ compSl sl := by
    cases sl with
    | nil => nomatch hvSl
    | cons f2 r2 =>
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | O1 => nomatch hvSl
        | O01 =>
            cases r2 with
            | nil => nomatch hvSl
            | cons f3 r3 =>
                simp only [validSlStruct, Bool.and_eq_true] at hvSl
                exact ⟨d2, f3 :: r3, rfl, hmSl, hvSl.1, rfl, rfl, hVp⟩
  unfold okClEp at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hcoR, _⟩, _⟩, _⟩, hok_er⟩
  rcases bounceTailB_alg sl (d1 + 2) 0 R (compSl sl) (stackBitLen specL sl) (by omega)
    (Or.inr hbt_hyp) with ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, _, hodd⟩
  have hq : (d1 + 2 + 0 - 1) / 2 = j := by omega
  have hbl_eq : stackBitLen specL L_cur = stackBitLen specL sl + 2 * j + 2 := by
    rw [hblC, hq]; omega
  have hcs_eq : compSl L_cur = (2 ^ (j + 1)) * compSl sl - 1 := by rw [hcsC, hq]
  rcases hodd (by omega) with ⟨hbt_eq, hm_er, hbl_er⟩
  have hstep : stepClChain ((.O01, 0) :: (.O1, d1) :: sl) R = some
    (mkOldSys .ER ((.O1, 0) :: L_cur) R) := by
    dsimp [stepClChain, stepClO01, peelO01]; rw [hbt_eq]
  refine ⟨mkOldSys .ER ((.O1, 0) :: L_cur) R, hstep, rfl, ?_, hm_er, ?_⟩
  · dsimp [mkOldSys]; rw [hbl_er, hbl_eq]; simp [bitLenL_O01, bitLenL_O1]; omega
  · exact validStateBool_mk_normal_er (hvC (by omega)) hepC hnzR hcoR
      (by rw [hcs_eq, hbl_eq]; exact hok_er)

theorem stepErO1_alg {d0 dR : ℕ} {xs : List (TokL × ℕ)} {rest : List (OldTokR × ℕ)}
    (hmL : MergedRunFrames specL ((.O1, d0) :: xs))
    (hep : isEpL xs = false) (hvS : validSlStruct xs = true)
    (hnzR : noZ00BeforeO1 rest = true)
    (hok : okErO1 d0 dR (compSl xs) (stackBitLen specL xs) rest 2 = true) :
    let s' := finishOnesB (pushZeroFromO1 ((.O1, d0) :: xs)) dR rest
    s'.R = rest ∧
    stackBitLen specL ((.O1, d0) :: xs) ≤ stackBitLen specL s'.L ∧
    MergedRunFrames specL s'.L ∧
    validStateBool s'.mode s'.L s'.R = true := by
  intro s'
  have hmXs := mergedRunFrames_tail hmL
  rcases validSlStruct_props hmXs hvS with ⟨_, hB7, _, hVp, _⟩
  have hxs_cons : ∃ dx f1 r1, xs = (.O01, dx) :: f1 :: r1 ∧ validSlTail (f1 :: r1) = true := by
    cases xs with
    | nil => nomatch hvS
    | cons f0 r0 =>
        rcases f0 with ⟨t0, dx⟩
        cases t0 with
        | O1 => nomatch hvS
        | O01 =>
            cases r0 with
            | nil => nomatch hvS
            | cons f1 r1 =>
                simp only [validSlStruct, Bool.and_eq_true] at hvS
                exact ⟨dx, f1, r1, rfl, hvS.1⟩
  rcases hxs_cons with ⟨dx, f1, r1, hxs_eq, hvt_xs⟩
  unfold okErO1 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hcoR, _⟩, _⟩, _⟩, hok_body⟩
  have hco2 : countO1 rest ≤ 2 := by omega
  by_cases hd0z : d0 = 0
  · subst hd0z
    rw [ite_eq_left rfl] at hok_body
    have hL1 : pushZeroFromO1 ((.O1, 0) :: xs) = pushO01Cnt 1 xs := rfl
    rcases pushO01Cnt_props 1 hxs_eq hmXs hvt_xs hep with
      ⟨hm1, hep1, hbl1, hcs1, d1', f1', r1', hL1_eq, hvt1⟩
    rcases pushO01Cnt_props (dR / 2) hL1_eq hm1 hvt1 hep1 with
      ⟨hmC, hepC, hblC, hcsC, dC, fC, rC, hLC_eq, hvtC⟩
    set L_cur := pushO01Cnt (dR / 2) (pushO01Cnt 1 xs)
    have hbl_eq : stackBitLen specL L_cur = stackBitLen specL xs + 2 + 2 * (dR / 2) := by omega
    have hcs_eq : compSl L_cur = (2 ^ (dR / 2 + 1)) * (compSl xs + 1) - 1 := by
      rw [hcs1] at hcsC
      have hmul : (2 ^ (dR / 2)) * (2 ^ 1 * (compSl xs + 1)) =
          (2 ^ (dR / 2 + 1)) * (compSl xs + 1) := by rw [Nat.pow_succ]; ring
      rw [hmul] at hcsC; omega
    have hvC : validSlStruct L_cur = true := by
      rw [hLC_eq]; simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq]
      rw [← hLC_eq]; exact ⟨hvtC, by omega⟩
    by_cases hev : dR % 2 = 0
    · rw [ite_eq_left hev] at hok_body
      have hs'_eq : s' = mkOldSys .BR L_cur rest := by
        dsimp [s', finishOnesB]; rw [hL1]
        by_cases h0 : dR = 0
        · subst h0; simp [L_cur, pushO01Cnt]
        · simp [h0, hev, L_cur]
      rw [hs'_eq]
      refine ⟨rfl, by dsimp [mkOldSys]; rw [hbl_eq, bitLenL_O1]; omega, hmC, ?_⟩
      exact validStateBool_mk_normal_br hvC hepC hnzR hco2
        (by rw [hcs_eq, hbl_eq]; exact hok_body)
    · rw [ite_eq_right hev] at hok_body
      have hne0 : dR ≠ 0 := by omega
      have hpush0 : pushO1 0 L_cur = (.O1, 0) :: L_cur := by rw [hLC_eq]; rfl
      have hs'_eq : s' = mkOldSys .ER ((.O1, 0) :: L_cur) rest := by
        dsimp [s', finishOnesB]; rw [hL1, ite_eq_right hne0, ite_eq_right hev, hpush0]
      rw [hs'_eq]
      refine ⟨rfl, by dsimp [mkOldSys]; rw [bitLenL_O1, bitLenL_O1, hbl_eq]; omega,
        by rw [← hpush0]; exact mrgL_pushO1 0 hmC, ?_⟩
      exact validStateBool_mk_normal_er hvC hepC hnzR hco2
        (by rw [hcs_eq, hbl_eq]; exact hok_body)
  · rw [ite_eq_right hd0z] at hok_body
    by_cases hd0ev : d0 % 2 = 0
    · rw [ite_eq_left hd0ev] at hok_body
      have hL1 : pushZeroFromO1 ((.O1, d0) :: xs) = (.O01, 0) :: (.O1, d0 - 1) :: xs := by
        cases d0 with
        | zero => exact absurd rfl hd0z
        | succ k => simp [pushZeroFromO1, peelO1, pushO01, pushRun]
      set L1 := (.O01, 0) :: (.O1, d0 - 1) :: xs
      have hm1 : MergedRunFrames specL L1 := by
        rw [← hL1]; exact mrgL_pushZeroFromO1 d0 hmL
      have hvt1 : validSlTail ((.O1, d0 - 1) :: xs) = true := by
        rw [hxs_eq]; simp [validSlTail, hvt_xs]; omega
      have hep1 : isEpL L1 = false := by
        dsimp [L1]; rw [hxs_eq]; simp [isEpL]; omega
      have hbl1 : stackBitLen specL L1 = stackBitLen specL xs + d0 + 2 := by
        dsimp [L1]; simp [bitLenL_O01, bitLenL_O1]; omega
      have hcs1 : compSl L1 = (2 ^ (d0 / 2 + 1)) * compSl xs + 1 := by
        dsimp [L1]; rw [hxs_eq]; simp only [compSl]
        have hexp : (d0 - 1 + 1) / 2 = d0 / 2 := by omega
        rw [hexp, show d0 / 2 + 1 = 1 + d0 / 2 by omega, Nat.pow_add 2 1 (d0 / 2)]
        change 2 * (2 ^ (d0 / 2) * compSl ((.O01, dx) :: f1 :: r1) + 1) - 1 =
          (2 * 2 ^ (d0 / 2)) * compSl ((.O01, dx) :: f1 :: r1) + 1
        rw [Nat.mul_assoc]; omega
      rcases pushO01Cnt_props (dR / 2) (rfl : L1 = (.O01, 0) :: (.O1, d0 - 1)
        :: xs) hm1 hvt1 hep1 with
        ⟨hmC, hepC, hblC, hcsC, dC, fC, rC, hLC_eq, hvtC⟩
      set L_cur := pushO01Cnt (dR / 2) L1
      have hbl_eq : stackBitLen specL L_cur = stackBitLen specL xs + d0 + 2 + 2 * (dR / 2) := by
        omega
      have hcs_eq : compSl L_cur = (2 ^ (dR / 2)) * ((2 ^ (d0 / 2 + 1)) * compSl xs + 1
        + 1) - 1 := by
        rw [hcs1] at hcsC; omega
      have hvC : validSlStruct L_cur = true := by
        rw [hLC_eq]; simp only [validSlStruct, Bool.and_eq_true, decide_eq_true_eq]
        rw [← hLC_eq]; exact ⟨hvtC, by omega⟩
      by_cases hev : dR % 2 = 0
      · rw [ite_eq_left hev] at hok_body
        have hs'_eq : s' = mkOldSys .BR L_cur rest := by
          dsimp [s', finishOnesB]; rw [hL1]
          by_cases h0 : dR = 0
          · subst h0; simp [L_cur, pushO01Cnt]
          · simp [h0, hev, L_cur]
        rw [hs'_eq]
        refine ⟨rfl, by dsimp [mkOldSys]; rw [hbl_eq, bitLenL_O1]; omega, hmC, ?_⟩
        exact validStateBool_mk_normal_br hvC hepC hnzR hco2
          (by rw [hcs_eq, hbl_eq]; exact hok_body)
      · rw [ite_eq_right hev] at hok_body
        have hne0 : dR ≠ 0 := by omega
        have hpush0 : pushO1 0 L_cur = (.O1, 0) :: L_cur := by rw [hLC_eq]; rfl
        have hs'_eq : s' = mkOldSys .ER ((.O1, 0) :: L_cur) rest := by
          dsimp [s', finishOnesB]; rw [hL1, ite_eq_right hne0, ite_eq_right hev, hpush0]
        rw [hs'_eq]
        refine ⟨rfl, by dsimp [mkOldSys]; rw [bitLenL_O1, bitLenL_O1, hbl_eq]; omega,
          by rw [← hpush0]; exact mrgL_pushO1 0 hmC, ?_⟩
        exact validStateBool_mk_normal_er hvC hepC hnzR hco2
          (by rw [hcs_eq, hbl_eq]; exact hok_body)
    · rw [ite_eq_right hd0ev] at hok_body
      have hL1 : pushZeroFromO1 ((.O1, d0) :: xs) = (.O01, 0) :: (.O1, d0 - 1) :: xs := by
        cases d0 with
        | zero => exact absurd rfl hd0z
        | succ k => simp [pushZeroFromO1, peelO1, pushO01, pushRun]
      have hm1 : MergedRunFrames specL ((.O01, 0) :: (.O1, d0 - 1) :: xs) := by
        rw [← hL1]; exact mrgL_pushZeroFromO1 d0 hmL
      have hep1 : isEpL ((.O01, 0) :: (.O1, d0 - 1) :: xs) = true := by
        rw [hxs_eq]; simp [isEpL]; omega
      by_cases hdR0 : dR = 0
      · subst hdR0
        rw [ite_eq_left rfl] at hok_body
        have hs'_eq : s' = mkOldSys .BR ((.O01, 0) :: (.O1, d0 - 1) :: xs) rest := by
          dsimp [s', finishOnesB]; rw [hL1]
        rw [hs'_eq]
        refine ⟨rfl, by dsimp [mkOldSys]; simp [bitLenL_O01, bitLenL_O1]; omega, hm1, ?_⟩
        have hnotgt : ¬ (2 < countO1 rest) := by omega
        dsimp [validStateBool]
        rw [hnzR, decide_eq_false hnotgt]
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rw [hep1, hxs_eq]; dsimp
        rw [← hxs_eq, hvS]
        simpa using hok_body
      · rw [ite_eq_right hdR0] at hok_body
        by_cases hdR1 : dR = 1
        · subst hdR1
          rw [ite_eq_left rfl] at hok_body
          cases rest with
          | cons _ _ => nomatch hok_body
          | nil =>
              have hs'_eq : s' = mkOldSys .ER ((.O1, 0) :: (.O01, 0) :: (.O1, d0 - 1) :: xs)
                [] := by
                dsimp [s', finishOnesB]; rw [hL1]; rfl
              rw [hs'_eq]
              refine ⟨rfl, by dsimp [mkOldSys]; simp [bitLenL_O01, bitLenL_O1]; omega,
                mrgL_pushO1 0 hm1, ?_⟩
              dsimp [validStateBool]
              simp only [noZ00BeforeO1, countO1, Bool.not_true, Bool.false_or,
                ↓reduceIte, hep1]
              rw [hxs_eq] at hvS hok_body ⊢
              simpa [hvS] using hok_body
        · rw [ite_eq_right hdR1] at hok_body; nomatch hok_body


-- ============================================================================
-- 7. `stepClChain_ge5` Helper (No `ok*` Dependency)
-- ============================================================================

theorem stepClO01_ge5 {xs : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hmL : MergedRunFrames specL xs) (hvL : validSlStruct xs = true)
    (hepL : isEpL xs = false) (hc5 : 5 ≤ compSl xs) :
    ∃ L1 d0' g1 gr,
      stepClO01 xs R = some (mkOldSys .BR L1 R) ∧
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
                        | O1 => exact False.elim ((mergedRunFrames_tail hmL).2.1 (by decide) rfl)
                        | O01 => exact ⟨d2', rfl⟩
                      rcases hf2 with ⟨d2', rfl⟩
                      have hmT' := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                      rcases validSlTail_props hmT' hvL.1.2 with ⟨_, _, ho01⟩
                      rcases ho01 d2' r2' rfl with ⟨_, hc2_pos, _⟩
                      have hvt_r2' : validSlTail r2' = true := by
                        cases r2' with
                        | nil => nomatch hvL.1.2
                        | cons _ _ => exact hvL.1.2
                      rcases bounceTailB_alg ((.O01, d2') :: r2') (d1 + 2) 0 R
                        (compSl ((.O01, d2') :: r2'))
                        (stackBitLen specL ((.O01, d2') :: r2'))
                        (by omega)
                        (Or.inr ⟨d2', r2', rfl, hmT', hvt_r2', rfl, rfl, hc2_pos⟩) with
                        ⟨L1, hm1, hep1, hbl1, hcs1, hv1, hev1, _⟩
                      have hbl_eq1 : stackBitLen specL L1 =
                          stackBitLen specL ((.O01, 0) :: (.O1, d1) :: (.O01, d2') :: r2') := by
                        rw [hbl1]; simp [bitLenL_O01, bitLenL_O1]; omega
                      have hcs_eq1 : compSl L1 =
                          compSl ((.O01, 0) :: (.O1, d1) :: (.O01, d2') :: r2') - 2 := by
                        rw [hcs1]; simp only [compSl]
                        have hexp : (d1 + 2 + 0 - 1) / 2 + 1 = 1 + (d1 + 1) / 2 := by omega
                        rw [hexp, Nat.pow_add 2 1 ((d1 + 1) / 2)]
                        change (2 * 2 ^ ((d1 + 1) / 2)) * compSl ((.O01, d2') :: r2') - 1 =
                          (2 * (2 ^ ((d1 + 1) / 2) * compSl ((.O01, d2') :: r2') + 1) - 1) - 2
                        rw [Nat.mul_assoc]; omega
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
                                  refine ⟨L1, dg0, g1, gr, ?_, hL1, hm1, hep1, hv_ok1, hbl_eq1,
                                    hcs_eq1⟩
                                  dsimp [stepClO01, peelO01]; exact hev1 (by omega)
              | succ d' =>
                  have hmT' : MergedRunFrames specL ((.O01, d') :: (.O1, d1) :: r1) :=
                    mrgL_peelO01 (d' + 1) hmL
                  rcases (validSlTail_props hmT' (by simp [validSlTail, hvL.1])).2.2
                    d' ((.O1, d1) :: r1) rfl with ⟨_, hcT_pos, _⟩
                  rcases bounceTailB_alg ((.O01, d') :: (.O1, d1) :: r1) 1 0 R
                    (compSl ((.O01, d') :: (.O1, d1) :: r1))
                    (stackBitLen specL ((.O01, d') :: (.O1, d1) :: r1))
                    (by omega)
                    (Or.inr ⟨d', (.O1, d1) :: r1, rfl, hmT', hvL.1, rfl, rfl, hcT_pos⟩) with
                    ⟨L1, hm1, hep1, hbl1, hcs1, hv1, hev1, _⟩
                  have hbl_eq1 : stackBitLen specL L1 =
                      stackBitLen specL ((.O01, d' + 1) :: (.O1, d1) :: r1) := by
                    rw [hbl1]; simp [bitLenL_O01]; omega
                  have hcs_eq1 : compSl L1 =
                      compSl ((.O01, d' + 1) :: (.O1, d1) :: r1) - 2 := by
                    rw [hcs1]; simp only [compSl]
                    have hpos : 1 ≤ (2 ^ (d' + 1)) * (compSl ((.O1, d1) :: r1) + 1) := by
                      have hp : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_pow _ 2 (by omega)
                      exact Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
                    have hexp : d' + 1 + 1 = 1 + (d' + 1) := by omega
                    rw [hexp, Nat.pow_add 2 1 (d' + 1)]
                    change 2 * (2 ^ (d' + 1) * (compSl ((.O1, d1) :: r1) + 1) - 1) - 1 =
                      ((2 * 2 ^ (d' + 1)) * (compSl ((.O1, d1) :: r1) + 1) - 1) - 2
                    rw [Nat.mul_assoc]; omega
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
                              refine ⟨L1, dg0, g1, gr, ?_, hL1, hm1, hep1, hv_ok1, hbl_eq1, hcs_eq1⟩
                              dsimp [stepClO01, peelO01]; exact hev1 (by omega)

theorem stepClChain_ge5 {xs : List (TokL × ℕ)} {R : List (OldTokR × ℕ)}
    (hmL : MergedRunFrames specL xs) (hvL : validSlStruct xs = true)
    (hepL : isEpL xs = false) (hc5 : 5 ≤ compSl xs)
    (hno1R : notHeadO1 R = true) (hex0 : (peelZeroR R).1 = 0) :
    ∃ xs', stepClChain xs R = some (mkOldSys .ER ((.O1, 0) :: xs') (peelZeroR R).2) ∧
      MergedRunFrames specL xs' ∧
      isEpL xs' = false ∧
      validSlStruct xs' = true ∧
      compSl xs' = compSl xs - 4 := by
  rcases validSlStruct_props hmL hvL with ⟨_, h7, _, _, _⟩
  rcases stepClO01_ge5 hmL hvL hepL hc5 with
    ⟨L1, d0', g1, gr, hstep1, hL1_cons, hm1, hep1, hv1, hbl1, hcs1⟩
  rcases stepBrNormal_decomp hm1 hv1 hep1 (by omega) with
    ⟨r_ones, tailL, d2, r2, hr1, hreven, htl, hmT, hvt, hcT_pos, hbr_eq, hblL1, hcsL1⟩
  rcases bounceTailB_alg tailL r_ones 0 (peelZeroR R).2 (compSl tailL) (stackBitLen specL tailL) hr1
    (Or.inr ⟨d2, r2, htl, hmT, hvt, rfl, rfl, hcT_pos⟩) with
    ⟨L_cur, hmC, hepC, hblC, hcsC, hvC, _, hodd⟩
  have hq : (r_ones + 0 - 1) / 2 + 1 = r_ones / 2 := by omega
  have hbl_eq : stackBitLen specL L_cur = stackBitLen specL xs := by omega
  have hcs_eq : compSl L_cur = compSl xs - 4 := by rw [hcsC, hq]; omega
  rcases hodd (by omega) with ⟨hbt_eq, _, _⟩
  have hbr_step : stepBrO01 L1 R = some (mkOldSys .ER ((.O1, 0) :: L_cur) (peelZeroR R).2) := by
    rw [hbr_eq, hex0]; exact hbt_eq
  have hstep : stepClChain xs R = some (mkOldSys .ER ((.O1, 0) :: L_cur) (peelZeroR R).2) := by
    dsimp [stepClChain]
    rw [hstep1, hL1_cons]; dsimp
    rw [hno1R, decide_eq_true hex0, ← hL1_cons]
    exact hbr_step
  exact ⟨L_cur, hstep, hmC, hepC, hvC (by omega), hcs_eq⟩

-- ============================================================================
-- 8. Public 5-Token `TokR` (`Kraft = 13 < 16`), `toOld`/`fromOld`, `stepMacro`, `ValidState`
-- ============================================================================

inductive TokR where
  | W001
  | Z00
  | W01
  | D011
  | D0011
  deriving DecidableEq

def specR : WordStackSpec (Fin 2) TokR 0 where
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

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .CL => (encHalf specL s.regsL s.L) <{{2}} (encHalf specR s.regsR s.R)
  | m => (encHalf specL s.regsL s.L) {{qMode m}}> (encHalf specR s.regsR s.R)

def toOldR : List (TokR × ℕ) → List (OldTokR × ℕ)
  | [] => []
  | (.W001, d) :: rest => pushW001 d (toOldR rest)
  | (.Z00, _) :: rest => (.Z00, 0) :: toOldR rest
  | (.W01, _) :: rest => (.W01, 0) :: toOldR rest
  | (.D011, _) :: rest => (.W01, 0) :: (.O1, 0) :: toOldR rest
  | (.D0011, _) :: rest => (.W001, 0) :: (.O1, 0) :: toOldR rest

def toOld (s : Sys) : OldSys :=
  mkOldSys s.mode s.L (toOldR s.R)

def fromOldR : List (OldTokR × ℕ) → Option (List (TokR × ℕ))
  | [] => some []
  | (.Z00, 0) :: rest => (fromOldR rest).map ((.Z00, 0) :: ·)
  | (.W01, 0) :: (.O1, 0) :: rest => (fromOldR rest).map ((.D011, 0) :: ·)
  | (.W01, 0) :: rest => (fromOldR rest).map ((.W01, 0) :: ·)
  | (.W001, d) :: (.O1, 0) :: rest =>
      match d with
      | 0 => (fromOldR rest).map ((.D0011, 0) :: ·)
      | d' + 1 => (fromOldR rest).map (fun r => (.W001, d') :: (.D0011, 0) :: r)
  | (.W001, d) :: rest => (fromOldR rest).map ((.W001, d) :: ·)
  | _ => none

def fromOld (os : OldSys) : Option Sys :=
  (fromOldR os.R).map (mkSys os.mode os.L)

def allO1Zero : List (OldTokR × ℕ) → Bool
  | [] => true
  | (.O1, d) :: rest => decide (d = 0) && allO1Zero rest
  | _ :: rest => allO1Zero rest

def stepUntil : ℕ → OldSys → Option Sys
  | 0, _ => none
  | fuel + 1, os =>
      match oldStepMacro os with
      | none => none
      | some os' =>
          match fromOld os' with
          | some s' => some s'
          | none => stepUntil fuel os'

def stepMacro (s : Sys) : Option Sys :=
  let fuel := match s.mode, s.L, s.R with
    | .ER, (.O1, d0) :: _, [(.Z00, _), (.D011, _)] => 8 * 2 ^ (d0 / 3)
    | _, _, _ => 2
  stepUntil fuel (toOld s)

def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  AnchoredFrames specR s.R ∧ OldValidState (toOld s)

theorem eR_old_toOldR : ∀ R : List (TokR × ℕ), eR_old (toOldR R) = eR R
  | [] => rfl
  | (.W001, d) :: rest => by
      dsimp only [toOldR]
      rw [eR_pushW001, eR_old_toOldR rest]
      simp [eR, specR]
  | (.Z00, d) :: rest => by
      dsimp only [toOldR]
      rw [eR_f (t := .Z00), eR_old_toOldR rest]
      simp [eR, specR, oldWord]
  | (.W01, d) :: rest => by
      dsimp only [toOldR]
      rw [eR_f (t := .W01), eR_old_toOldR rest]
      simp [eR, specR, oldWord]
  | (.D011, d) :: rest => by
      dsimp only [toOldR]
      rw [eR_f (t := .W01), eR_O1, eR_old_toOldR rest]
      simp [eR, specR, oldWord]
  | (.D0011, d) :: rest => by
      dsimp only [toOldR]
      rw [eR_W001, eR_O1, eR_old_toOldR rest]
      simp [eR, specR]

theorem evalCfg_eq_old (s : Sys) : evalCfg s = oldEvalCfg (toOld s) := by
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR]
  cases m <;> simp [evalCfg, oldEvalCfg, toOld, mkOldSys, eR_old_toOldR, eR]

theorem notHeadO1_toOldR : ∀ R : List (TokR × ℕ), notHeadO1 (toOldR R) = true
  | [] => rfl
  | (.W001, d) :: rest => by
      dsimp only [toOldR]
      cases toOldR rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
  | (.Z00, _) :: _ => rfl
  | (.W01, _) :: _ => rfl
  | (.D011, _) :: _ => rfl
  | (.D0011, _) :: _ => rfl

theorem noZ00_toOldR : ∀ R : List (TokR × ℕ), noZ00BeforeO1 (toOldR R) = true
  | [] => rfl
  | (.W001, d) :: rest => noZ00_pushW001 d (noZ00_toOldR rest)
  | (.Z00, _) :: rest => by
      have hno1 := notHeadO1_toOldR rest
      have hnz := noZ00_toOldR rest
      dsimp only [toOldR]
      cases hr : toOldR rest with
      | nil => rfl
      | cons g gs =>
          rw [hr] at hno1 hnz
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 => nomatch hno1
          | Z00 | W01 | W001 => exact hnz
  | (.W01, _) :: rest => noZ00_toOldR rest
  | (.D011, _) :: rest => noZ00_toOldR rest
  | (.D0011, _) :: rest => noZ00_toOldR rest

theorem allO1Zero_pushW001 (d : ℕ) {R : List (OldTokR × ℕ)} (h : allO1Zero R = true) :
    allO1Zero (pushW001 d R) = true := by
  cases R with
  | nil => rfl
  | cons g gs => rcases g with ⟨tg, dg⟩; cases tg <;> exact h

theorem allO1Zero_peelW001 (d : ℕ) {r : List (OldTokR × ℕ)} (h : allO1Zero ((.W001, d) :: r)
    = true) :
    allO1Zero (peelW001 d r) = true := by
  cases d <;> exact h

theorem allO1Zero_bumpZeroR :
    ∀ {R : List (OldTokR × ℕ)}, allO1Zero R = true → allO1Zero (bumpZeroR R) = true
  | [], _ => rfl
  | (.Z00, _) :: r, h => allO1Zero_bumpZeroR (R := r) h
  | (.W01, _) :: _r, h => allO1Zero_pushW001 0 h
  | (.W001, d) :: _r, h => allO1Zero_peelW001 d h
  | (.O1, _) :: _, h => h

theorem allO1Zero_prependZ00 :
    ∀ (q : ℕ) {R : List (OldTokR × ℕ)}, allO1Zero R = true → allO1Zero (prependZ00 q R) = true
  | 0, _, h => h
  | q + 1, _, h => allO1Zero_prependZ00 q h

theorem allO1Zero_pushZerosR (cnt : ℕ) {R : List (OldTokR × ℕ)} (h : allO1Zero R = true) :
    allO1Zero (pushZerosR cnt R) = true := by
  dsimp only [pushZerosR]
  split_ifs
  · exact allO1Zero_prependZ00 _ (allO1Zero_bumpZeroR h)
  · exact allO1Zero_prependZ00 _ h

theorem allO1Zero_peelZeroR :
    ∀ {R : List (OldTokR × ℕ)}, allO1Zero R = true → allO1Zero (peelZeroR R).2 = true
  | [], _ => rfl
  | (.Z00, _) :: _r, h => allO1Zero_bumpZeroR h
  | (.W001, d) :: _r, h => allO1Zero_peelW001 d h
  | (.W01, _) :: (.O1, _) :: _r, h => (Bool.and_eq_true _ _).mp h |>.2
  | (.W01, _) :: [], _ => rfl
  | (.W01, _) :: (.W001, _) :: _, h => h
  | (.W01, _) :: (.Z00, _) :: _, h => h
  | (.W01, _) :: (.W01, _) :: _, h => h
  | (.O1, _) :: _, h => (Bool.and_eq_true _ _).mp h |>.2

theorem allO1Zero_pushW01Ones {ex : ℕ} (hex : ex ≤ 1) {Rs : List (OldTokR × ℕ)}
    (h : allO1Zero Rs = true) : allO1Zero (pushW01Ones ex Rs) = true := by
  cases ex with
  | zero => exact h
  | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0; simpa [pushW01Ones, allO1Zero] using h

theorem allO1Zero_toOldR : ∀ R : List (TokR × ℕ), allO1Zero (toOldR R) = true
  | [] => rfl
  | (.W001, d) :: rest => allO1Zero_pushW001 d (allO1Zero_toOldR rest)
  | (.Z00, _) :: rest => allO1Zero_toOldR rest
  | (.W01, _) :: rest => allO1Zero_toOldR rest
  | (.D011, _) :: rest => by simp [toOldR, allO1Zero, allO1Zero_toOldR rest]
  | (.D0011, _) :: rest => by simp [toOldR, allO1Zero, allO1Zero_toOldR rest]

theorem mrgR_toOldR : ∀ R : List (TokR × ℕ), MrgR (toOldR R)
  | [] => trivial
  | (.W001, d) :: rest => mrgR_pushW001 d (mrgR_toOldR rest)
  | (.Z00, _) :: rest => mrgR_cons_fixed rfl (mrgR_toOldR rest)
  | (.W01, _) :: rest => mrgR_cons_fixed rfl (mrgR_toOldR rest)
  | (.D011, _) :: rest => mrgR_pushW01Ones 1 (mrgR_toOldR rest) (notHeadO1_toOldR rest)
  | (.D0011, _) :: rest =>
      mrgR_pushW001 0 (mrgR_tail (mrgR_pushW01Ones 1 (mrgR_toOldR rest) (notHeadO1_toOldR rest)))

theorem ancR_toOldR : ∀ {R : List (TokR × ℕ)}, AnchoredFrames specR R → AncR (toOldR R)
  | [], _ => trivial
  | [(.Z00, _)], ha => by
      rcases ha with ⟨x, hx, hne⟩ | ⟨x, hx, _⟩
      · simp only [specR, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact False.elim (hne rfl)
      · nomatch hx
  | (.Z00, _) :: f2 :: r2, ha => by
      dsimp only [toOldR]
      have hne : toOldR (f2 :: r2) ≠ [] := by
        rcases f2 with ⟨t2, d2⟩
        cases t2 with
        | W001 => exact pushRun_ne_nil OldTokR.W001 d2 _
        | Z00 | W01 | D011 | D0011 => intro hc; nomatch hc
      exact ancR_cons_of_ne_nil (OldTokR.Z00, 0) hne (ancR_toOldR (anchoredFrames_tail ha))
  | (.W001, d) :: rest, ha => ancR_pushW001 d (ancR_toOldR (anchoredFrames_tail ha))
  | (.W01, _) :: rest, ha => ancR_nz (by decide) 0 (ancR_toOldR (anchoredFrames_tail ha))
  | (.D011, _) :: rest, ha =>
      ancR_nz (by decide) 0 (ancR_nz (by decide) 0 (ancR_toOldR (anchoredFrames_tail ha)))
  | (.D0011, _) :: rest, ha =>
      ancR_nz (by decide) 0 (ancR_nz (by decide) 0 (ancR_toOldR (anchoredFrames_tail ha)))

theorem fromOldR_isSome :
    ∀ (R : List (OldTokR × ℕ)), MrgR R → noZ00BeforeO1 R = true →
      notHeadO1 R = true → allO1Zero R = true → ∃ r, fromOldR R = some r
  | [], _, _, _, _ => ⟨[], rfl⟩
  | (.O1, _) :: _, _, _, hno1, _ => nomatch hno1
  | (.Z00, d) :: rest, hm, hnz, _, hall => by
      have hd0 : d = 0 := by cases rest with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      have hno1' : notHeadO1 rest = true := by
        cases rest with
        | nil => rfl
        | cons g _ =>
            rcases g with ⟨tg, _⟩; cases tg with | O1 => nomatch hnz | Z00 | W01 | W001 => rfl
      rcases fromOldR_isSome rest (mrgR_tail hm) (noZ00_tail hnz) hno1' hall with ⟨r, hr⟩
      exact ⟨(.Z00, 0) :: r, by simp [fromOldR, hr]⟩
  | (.W01, d) :: rest, hm, hnz, _, hall => by
      have hd0 : d = 0 := by cases rest with | nil => exact hm rfl | cons _ _ => exact hm.1 rfl
      subst hd0
      cases rest with
      | nil => exact ⟨[(.W01, 0)], rfl⟩
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 =>
              simp only [allO1Zero, Bool.and_eq_true, decide_eq_true_eq] at hall
              rcases hall with ⟨rfl, hall_gs⟩
              have hno1_gs : notHeadO1 gs = true := by
                cases gs with
                | nil => rfl
                | cons h _ =>
                    rcases h with ⟨th, _⟩
                    cases th with
                    | O1 => exact False.elim ((mrgR_tail hm).2.1 (by decide) rfl)
                    | Z00 | W01 | W001 => rfl
              rcases fromOldR_isSome gs (mrgR_tail (mrgR_tail hm)) hnz hno1_gs hall_gs with ⟨r, hr⟩
              exact ⟨(.D011, 0) :: r, by simp [fromOldR, hr]⟩
          | Z00 | W01 | W001 =>
              rcases fromOldR_isSome ((_, dg) :: gs) (mrgR_tail hm) hnz rfl hall with ⟨r, hr⟩
              exact ⟨(.W01, 0) :: r, by simp [fromOldR, hr]⟩
  | (.W001, d) :: rest, hm, hnz, _, hall => by
      cases rest with
      | nil => exact ⟨[(.W001, d)], rfl⟩
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 =>
              simp only [allO1Zero, Bool.and_eq_true, decide_eq_true_eq] at hall
              rcases hall with ⟨rfl, hall_gs⟩
              have hno1_gs : notHeadO1 gs = true := by
                cases gs with
                | nil => rfl
                | cons h _ =>
                    rcases h with ⟨th, _⟩
                    cases th with
                    | O1 => exact False.elim ((mrgR_tail hm).2.1 (by decide) rfl)
                    | Z00 | W01 | W001 => rfl
              rcases fromOldR_isSome gs (mrgR_tail (mrgR_tail hm)) hnz hno1_gs hall_gs with ⟨r, hr⟩
              cases d with
              | zero => exact ⟨(.D0011, 0) :: r, by simp [fromOldR, hr]⟩
              | succ d' => exact ⟨(.W001, d') :: (.D0011, 0) :: r, by simp [fromOldR, hr]⟩
          | Z00 | W01 | W001 =>
              rcases fromOldR_isSome ((_, dg) :: gs) (mrgR_tail hm) hnz rfl hall with ⟨r, hr⟩
              exact ⟨(.W001, d) :: r, by simp [fromOldR, hr]⟩
termination_by R => R.length

theorem toOldR_fromOldR :
    ∀ {R : List (OldTokR × ℕ)} {r : List (TokR × ℕ)},
      MrgR R → fromOldR R = some r → toOldR r = R
  | [], r, _, h => by simp [fromOldR] at h; subst h; rfl
  | (.Z00, 0) :: rest, r, hm, h => by
      simp only [fromOldR] at h
      cases h' : fromOldR rest with
      | none => rw [h'] at h; nomatch h
      | some r' =>
          rw [h'] at h; injection h with hr; subst hr
          dsimp only [toOldR]; rw [toOldR_fromOldR (mrgR_tail hm) h']
  | (.W01, 0) :: rest, r, hm, h => by
      cases rest with
      | nil =>
          simp [fromOldR] at h; subst h; rfl
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 =>
              cases dg with
              | zero =>
                  simp only [fromOldR] at h
                  cases h' : fromOldR gs with
                  | none => rw [h'] at h; nomatch h
                  | some r' =>
                      rw [h'] at h; injection h with hr; subst hr
                      dsimp only [toOldR]; rw [toOldR_fromOldR (mrgR_tail (mrgR_tail hm)) h']
              | succ _ => simp [fromOldR] at h
          | Z00 | W01 | W001 =>
              simp only [fromOldR] at h
              cases h' : fromOldR ((_, dg) :: gs) with
              | none => rw [h'] at h; nomatch h
              | some r' =>
                  rw [h'] at h; injection h with hr; subst hr
                  dsimp only [toOldR]; rw [toOldR_fromOldR (mrgR_tail hm) h']
  | (.W001, d) :: rest, r, hm, h => by
      cases rest with
      | nil =>
          simp [fromOldR] at h; subst h; rfl
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | W001 => exact False.elim (hm.2.1 (by decide) rfl)
          | O1 =>
              cases dg with
              | succ _ => simp [fromOldR] at h
              | zero =>
                  cases d with
                  | zero =>
                      simp only [fromOldR] at h
                      cases h' : fromOldR gs with
                      | none => rw [h'] at h; nomatch h
                      | some r' =>
                          rw [h'] at h; injection h with hr; subst hr
                          dsimp only [toOldR]; rw [toOldR_fromOldR (mrgR_tail (mrgR_tail hm)) h']
                  | succ d' =>
                      simp only [fromOldR] at h
                      cases h' : fromOldR gs with
                      | none => rw [h'] at h; nomatch h
                      | some r' =>
                          rw [h'] at h; injection h with hr; subst hr
                          dsimp only [toOldR]
                          rw [toOldR_fromOldR (mrgR_tail (mrgR_tail hm)) h']
                          simp [pushW001, pushRun]
          | Z00 | W01 =>
              simp only [fromOldR] at h
              cases h' : fromOldR ((_, dg) :: gs) with
              | none => rw [h'] at h; nomatch h
              | some r' =>
                  rw [h'] at h; injection h with hr; subst hr
                  dsimp only [toOldR]
                  rw [toOldR_fromOldR (mrgR_tail hm) h']
                  rfl
  | (.Z00, _ + 1) :: _, _, _, h => nomatch h
  | (.W01, _ + 1) :: _, _, _, h => nomatch h
  | (.O1, _) :: _, _, _, h => nomatch h
termination_by R => R.length

theorem fromOldR_head_ne_W001 :
    ∀ {R : List (OldTokR × ℕ)} {r : List (TokR × ℕ)},
      (∀ d rest, R ≠ (.W001, d) :: rest) → fromOldR R = some r →
      ∀ d rest', r ≠ (.W001, d) :: rest'
  | [], r, _, h => by simp [fromOldR] at h; subst h; intro _ _ hc; nomatch hc
  | (.Z00, 0) :: rest, r, _, h => by
      simp only [fromOldR] at h
      cases h' : fromOldR rest with
      | none => rw [h'] at h; nomatch h
      | some r' => rw [h'] at h; injection h with hr; subst hr; intro _ _ hc; nomatch hc
  | (.W01, 0) :: rest, r, _, h => by
      cases rest with
      | nil => simp [fromOldR] at h; subst h; intro _ _ hc; nomatch hc
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 =>
              cases dg with
              | succ _ => simp [fromOldR] at h
              | zero =>
                  simp only [fromOldR] at h
                  cases h' : fromOldR gs with
                  | none => rw [h'] at h; nomatch h
                  | some r' => rw [h'] at h; injection h with hr; subst hr; intro _ _ hc; nomatch hc
          | Z00 | W01 | W001 =>
              simp only [fromOldR] at h
              cases h' : fromOldR ((_, dg) :: gs) with
              | none => rw [h'] at h; nomatch h
              | some r' => rw [h'] at h; injection h with hr; subst hr; intro _ _ hc; nomatch hc
  | (.W001, d) :: rest, _, hne, _ => absurd rfl (hne d rest)
  | (.Z00, _ + 1) :: _, _, _, h => nomatch h
  | (.W01, _ + 1) :: _, _, _, h => nomatch h
  | (.O1, _) :: _, _, _, h => nomatch h

theorem fromOldR_ne_nil :
    ∀ {R : List (OldTokR × ℕ)} {r : List (TokR × ℕ)},
      R ≠ [] → fromOldR R = some r → r ≠ []
  | [], _, hne, _ => absurd rfl hne
  | (.Z00, 0) :: rest, r, _, h => by
      simp only [fromOldR] at h
      cases h' : fromOldR rest with
      | none => rw [h'] at h; nomatch h
      | some r' => rw [h'] at h; injection h with hr; subst hr; intro hc; nomatch hc
  | (.W01, 0) :: rest, r, _, h => by
      cases rest with
      | nil => simp [fromOldR] at h; subst h; intro hc; nomatch hc
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 =>
              cases dg with
              | succ _ => simp [fromOldR] at h
              | zero =>
                  simp only [fromOldR] at h
                  cases h' : fromOldR gs with
                  | none => rw [h'] at h; nomatch h
                  | some r' => rw [h'] at h; injection h with hr; subst hr; intro hc; nomatch hc
          | Z00 | W01 | W001 =>
              simp only [fromOldR] at h
              cases h' : fromOldR ((_, dg) :: gs) with
              | none => rw [h'] at h; nomatch h
              | some r' => rw [h'] at h; injection h with hr; subst hr; intro hc; nomatch hc
  | (.W001, d) :: rest, r, _, h => by
      cases rest with
      | nil => simp [fromOldR] at h; subst h; intro hc; nomatch hc
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 =>
              cases dg with
              | succ _ => simp [fromOldR] at h
              | zero =>
                  cases d with
                  | zero =>
                      simp only [fromOldR] at h
                      cases h' : fromOldR gs with
                      | none => rw [h'] at h; nomatch h
                      | some r' => rw [h'] at h; injection h with hr; subst hr; intro hc; nomatch hc
                  | succ d' =>
                      simp only [fromOldR] at h
                      cases h' : fromOldR gs with
                      | none => rw [h'] at h; nomatch h
                      | some r' => rw [h'] at h; injection h with hr; subst hr; intro hc; nomatch hc
          | Z00 | W01 | W001 =>
              simp only [fromOldR] at h
              cases h' : fromOldR ((_, dg) :: gs) with
              | none => rw [h'] at h; nomatch h
              | some r' => rw [h'] at h; injection h with hr; subst hr; intro hc; nomatch hc
  | (.Z00, _ + 1) :: _, _, _, h => nomatch h
  | (.W01, _ + 1) :: _, _, _, h => nomatch h
  | (.O1, _) :: _, _, _, h => nomatch h

theorem fromOldR_mrg_anc :
    ∀ {R : List (OldTokR × ℕ)} {r : List (TokR × ℕ)},
      MrgR R → AncR R → fromOldR R = some r →
      MergedRunFrames specR r ∧ AnchoredFrames specR r
  | [], r, _, _, h => by simp [fromOldR] at h; subst h; exact ⟨trivial, trivial⟩
  | (.Z00, 0) :: rest, r, hm, ha, h => by
      simp only [fromOldR] at h
      cases h' : fromOldR rest with
      | none => rw [h'] at h; nomatch h
      | some r' =>
          rw [h'] at h; injection h with hr; subst hr
          have hne_rest : rest ≠ [] := by
            cases rest with
            | nil => exact False.elim (z00_not_last ha)
            | cons _ _ => intro hc; nomatch hc
          rcases fromOldR_mrg_anc (mrgR_tail hm) (ancR_tail ha) h' with ⟨hm', ha'⟩
          exact ⟨mergedRunFrames_cons_fixed rfl hm',
            anchoredFrames_cons_of_ne_nil (TokR.Z00, 0) (fromOldR_ne_nil hne_rest h') ha'⟩
  | (.W01, 0) :: rest, r, hm, ha, h => by
      cases rest with
      | nil =>
          simp [fromOldR] at h; subst h
          exact ⟨fun _ => rfl, anchoredFrames_cons_nonzero (spec := specR) (t := TokR.W01)
            ⟨(1 : Fin 2), by decide, by decide⟩ 0 (xs := []) trivial⟩
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | O1 =>
              cases dg with
              | succ _ => simp [fromOldR] at h
              | zero =>
                  simp only [fromOldR] at h
                  cases h' : fromOldR gs with
                  | none => rw [h'] at h; nomatch h
                  | some r' =>
                      rw [h'] at h; injection h with hr; subst hr
                      rcases fromOldR_mrg_anc (mrgR_tail (mrgR_tail hm))
                        (ancR_tail (ancR_tail ha)) h' with ⟨hm', ha'⟩
                      exact ⟨mergedRunFrames_cons_fixed rfl hm',
                        anchoredFrames_cons_nonzero (t := .D011) ⟨1, by decide, by decide⟩ 0 ha'⟩
          | Z00 | W01 | W001 =>
              simp only [fromOldR] at h
              cases h' : fromOldR ((_, dg) :: gs) with
              | none => rw [h'] at h; nomatch h
              | some r' =>
                  rw [h'] at h; injection h with hr; subst hr
                  rcases fromOldR_mrg_anc (mrgR_tail hm) (ancR_tail ha) h' with ⟨hm', ha'⟩
                  exact ⟨mergedRunFrames_cons_fixed rfl hm',
                    anchoredFrames_cons_nonzero (t := .W01) ⟨1, by decide, by decide⟩ 0 ha'⟩
  | (.W001, d) :: rest, r, hm, ha, h => by
      cases rest with
      | nil =>
          simp [fromOldR] at h; subst h
          exact ⟨fun h0 => by simp [specR] at h0,
            anchoredFrames_cons_nonzero (spec := specR) (t := TokR.W001) ⟨(1 : Fin 2), by decide, by
              decide⟩ d (xs := []) trivial⟩
      | cons g gs =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | W001 => exact False.elim (hm.2.1 (by decide) rfl)
          | O1 =>
              cases dg with
              | succ _ => simp [fromOldR] at h
              | zero =>
                  cases d with
                  | zero =>
                      simp only [fromOldR] at h
                      cases h' : fromOldR gs with
                      | none => rw [h'] at h; nomatch h
                      | some r' =>
                          rw [h'] at h; injection h with hr; subst hr
                          rcases fromOldR_mrg_anc (mrgR_tail (mrgR_tail hm))
                            (ancR_tail (ancR_tail ha)) h' with ⟨hm', ha'⟩
                          exact ⟨mergedRunFrames_cons_fixed rfl hm',
                            anchoredFrames_cons_nonzero (t := .D0011) ⟨1, by decide, by
                              decide⟩ 0 ha'⟩
                  | succ d' =>
                      simp only [fromOldR] at h
                      cases h' : fromOldR gs with
                      | none => rw [h'] at h; nomatch h
                      | some r' =>
                          rw [h'] at h; injection h with hr; subst hr
                          rcases fromOldR_mrg_anc (mrgR_tail (mrgR_tail hm))
                            (ancR_tail (ancR_tail ha)) h' with ⟨hm', ha'⟩
                          refine ⟨⟨fun h0 => by simp [specR] at h0, fun _ => by decide,
                            mergedRunFrames_cons_fixed rfl hm'⟩, ?_⟩
                          exact anchoredFrames_cons_nonzero (t := .W001) ⟨1, by decide, by
                            decide⟩ d'
                            (anchoredFrames_cons_nonzero (t := .D0011) ⟨1, by decide, by
                              decide⟩ 0 ha')
          | Z00 | W01 =>
              simp only [fromOldR] at h
              cases h' : fromOldR ((_, dg) :: gs) with
              | none => rw [h'] at h; nomatch h
              | some r' =>
                  rw [h'] at h; injection h with hr; subst hr
                  rcases fromOldR_mrg_anc (mrgR_tail hm) (ancR_tail ha) h' with ⟨hm', ha'⟩
                  have hneW := fromOldR_head_ne_W001 (R := (_, dg) :: gs)
                    (fun _ _ hc => by cases hc) h'
                  refine ⟨?_, anchoredFrames_cons_nonzero (t := .W001) ⟨1, by decide, by
                    decide⟩ d ha'⟩
                  cases r' with
                  | nil => exact fun h0 => by simp [specR] at h0
                  | cons u us =>
                      rcases u with ⟨tu, du⟩
                      refine ⟨fun h0 => by simp [specR] at h0, fun _ hEq => ?_, hm'⟩
                      subst hEq; exact hneW du us rfl
  | (.Z00, _ + 1) :: _, _, _, _, h => nomatch h
  | (.W01, _ + 1) :: _, _, _, _, h => nomatch h
  | (.O1, _) :: _, _, _, _, h => nomatch h
termination_by R => R.length

theorem toOld_fromOld {os : OldSys} {s : Sys}
    (hmR : MrgR os.R) (h : fromOld os = some s) : toOld s = os := by
  rcases os with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at h ⊢
  dsimp only [fromOld] at h
  cases hr : fromOldR R with
  | none => rw [hr] at h; nomatch h
  | some r =>
      rw [hr] at h; injection h with hs; subst hs
      dsimp only [toOld, mkOldSys, mkSys]
      rw [toOldR_fromOldR hmR hr]

theorem fromOld_valid {os : OldSys} {s : Sys}
    (hv : OldValidState os) (h : fromOld os = some s) : ValidState s := by
  have hto : toOld s = os := toOld_fromOld hv.2.1 h
  rcases os with ⟨m, rL, rR, L, R⟩
  dsimp only [fromOld] at h
  cases hr : fromOldR R with
  | none => rw [hr] at h; nomatch h
  | some r =>
      rw [hr] at h; injection h with hs; subst hs
      rcases fromOldR_mrg_anc hv.2.1 hv.2.2.1 hr with ⟨hmr, har⟩
      exact ⟨hv.1, hmr, har, hto.symm ▸ hv⟩

theorem stepUntil_isSome_of_iter :
    ∀ (k fuel : ℕ) (os os' : OldSys) (s' : Sys),
      k < fuel →
      iterWordMacro oldStepMacro (k + 1) os = some os' →
      fromOld os' = some s' →
      (stepUntil fuel os).isSome = true
  | 0, 0, _, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | 0, fuel' + 1, os, os', s', _, hit, hfr => by
      dsimp only [iterWordMacro] at hit
      cases hs1 : oldStepMacro os with
      | none => rw [hs1] at hit; nomatch hit
      | some os1 =>
          rw [hs1] at hit; injection hit with heq; subst heq
          simp [stepUntil, hs1, hfr]
  | k + 1, 0, _, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, fuel' + 1, os, os', s', hlt, hit, hfr => by
      rw [iterWordMacro_succ] at hit
      cases hs1 : oldStepMacro os with
      | none => rw [hs1] at hit; nomatch hit
      | some os1 =>
          rw [hs1] at hit
          dsimp only [stepUntil]
          rw [hs1]; dsimp only
          cases hf1 : fromOld os1 with
          | some _ => simp
          | none => simp; exact stepUntil_isSome_of_iter k fuel' os1 os' s' (by omega) hit hfr

theorem nd_L : IsNowhereDenseFamily ValidState (fun s => encHalf specL s.regsL s.L) :=
  encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
    specL [.O1, .O01] 2
    (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
    (by decide) (fun t => by cases t <;> decide) (by decide)

theorem nd_R : IsNowhereDenseFamily ValidState (fun s => encHalf specR s.regsR s.R) :=
  encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
    specR [.W001, .Z00, .W01, .D011, .D0011] 4
    (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
    (by decide) (fun t => by cases t <;> decide) (by decide)

end BusyBeaver.M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH
