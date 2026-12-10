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
# Busy Beaver Holdout `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 0 Dir.right)


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | FwdD
  | SweepB
  | RetC
  deriving DecidableEq

private inductive TokL where
  | U1
  | U01
  | U001
  | U0001
  deriving DecidableEq

private inductive TokR where
  | W1
  | W01
  | W001
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .U1 => [1]
    | .U01 => [0, 1]
    | .U001 => [0, 0, 1]
    | .U0001 => [0, 0, 0, 1]
  stride
    | .U1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .W1 => [1]
    | .W01 => [0, 1]
    | .W001 => [0, 0, 1]
  stride
    | .W1 => 1
    | .W01 => 1
    | .W001 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .FwdD => 3
  | .SweepB => 1
  | .RetC => 2

private def vL : WordMode → HalfTapeView (Fin 2)
  | _ => .id []

private def vR : WordMode → HalfTapeView (Fin 2)
  | .FwdD => .id []
  | .SweepB => .id [1]
  | .RetC => .id [1, 0, 1, 1]

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  (applyView (vL s.mode) (encHalf specL s.regsL s.L)) {{qMode s.mode}}>
    (applyView (vR s.mode) (encHalf specR s.regsR s.R))

private def HeadNotW001 : List (TokR × ℕ) → Prop
  | (.W001, _) :: _ => False
  | _ => True

private def NoW1SuccW001 : List (TokR × ℕ) → Prop
  | [] => True
  | (.W1, _ + 1) :: rest => HeadNotW001 rest ∧ NoW1SuccW001 rest
  | (.W1, 0) :: rest => NoW1SuccW001 rest
  | (.W01, _) :: rest => NoW1SuccW001 rest
  | (.W001, _) :: rest => NoW1SuccW001 rest

private def HeadNotW1W001 : List (TokR × ℕ) → Prop
  | (.W1, _) :: (.W001, _) :: _ => False
  | _ => True

private def HeadNotU01 : List (TokL × ℕ) → Prop
  | (.U01, _) :: _ => False
  | _ => True

private def ValidHead (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Prop :=
  match m with
  | .RetC => HeadNotW1W001 R
  | .SweepB => HeadNotW001 R ∧ HeadNotW1W001 R
  | .FwdD =>
      match L with
      | (.U1, 0) :: rest => HeadNotU01 rest ∧ HeadNotW1W001 R
      | (.U1, _ + 2) :: _ => True
      | _ => False

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  NoW1SuccW001 s.R ∧ ValidHead s.mode s.L s.R

private abbrev pushU1 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .U1 n L
private abbrev pushW1 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W1 n R
private abbrev pushW01 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .W01 n R

private def peelU1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.U1, d) :: rest

private def peelW1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W1, d) :: rest

private def peelW01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.W01, d) :: rest

private def stepRetCU1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Option Sys
  | 1, l_rest, R => some (mkSys .RetC l_rest (pushW01 0 R))
  | 0, [], R => some (mkSys .SweepB [(.U1, 0)] (pushW01 0 R))
  | 0, (.U1, _) :: _, _ => none
  | 0, (.U01, _) :: l₂, R => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) (pushW01 0 R))
  | 0, (.U001, _) :: l₂, R => some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: l₂) (pushW01 0 R))
  | 0, (.U0001, _) :: l₂, R =>
      some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₂) ((.W1, 0) :: pushW01 0 R))
  | d + 2, l_rest, R => stepRetCU1 d l_rest (pushW01 0 R)

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .FwdD =>
      match s.R with
      | [] => some (mkSys .SweepB s.L [(.W1, 1)])
      | (.W01, dR) :: r_rest => some (mkSys .FwdD (pushU1 (2 * dR + 1) s.L) r_rest)
      | (.W001, _) :: [] => none
      | (.W001, _) :: (.W01, _) :: _ => none
      | (.W001, _) :: (.W001, _) :: _ => none
      | (.W001, _) :: (.W1, d₂ + 1) :: r₂ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) (peelW1 d₂ r₂))
      | (.W001, _) :: (.W1, 0) :: [] =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) [])
      | (.W001, _) :: (.W1, 0) :: (.W1, _) :: _ => none
      | (.W001, _) :: (.W1, 0) :: (.W001, _) :: r₃ =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) (pushW01 0 r₃))
      | (.W001, _) :: (.W1, 0) :: (.W01, d₃ + 1) :: r₃ =>
          some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: s.L) ((.W1, 0) :: (.W01, d₃) :: r₃))
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: [] =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) [])
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W1, d₄) :: r₄ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: s.L) (pushW01 0 (peelW1 d₄ r₄)))
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W01, _) :: _ => none
      | (.W001, _) :: (.W1, 0) :: (.W01, 0) :: (.W001, _) :: r₄ =>
          some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: pushU1 0 s.L) (pushW01 0 r₄))
      | (.W1, dR) :: r_rest =>
          match s.L with
          | (.U1, 0) :: l_rest =>
              match dR with
              | dR' + 1 =>
                  let bump := pushW01 0 (peelW1 dR' r_rest)
                  match l_rest with
                  | [] => some (mkSys .SweepB [(.U1, 0)] bump)
                  | (.U001, _) :: l₂ => some (mkSys .RetC l₂ bump)
                  | (.U0001, _) :: l₂ => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) bump)
                  | _ => none
              | 0 =>
                  match r_rest with
                  | [] =>
                      match l_rest with
                      | [] => some (mkSys .SweepB [(.U1, 0)] [])
                      | (.U001, _) :: l₂ => some (mkSys .RetC l₂ [])
                      | (.U0001, _) :: l₂ => some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) [])
                      | _ => none
                  | (.W01, d₂) :: r₂ =>
                      let rp := peelW01 d₂ r₂
                      match l_rest with
                      | [] =>
                          some (mkSys .FwdD [(.U1, 0)] ((.W01, 0) :: (.W1, 0) :: (.W001, 0) :: rp))
                      | (.U001, _) :: l₂ => some (mkSys .RetC l₂ ((.W001, 0) :: rp))
                      | (.U0001, _) :: l₂ =>
                          some (mkSys .FwdD (pushU1 3 l₂) ((.W1, 0) :: (.W001, 0) :: rp))
                      | _ => none
                  | _ => none
          | (.U1, dL + 2) :: l_rest =>
              let lr3 := peelU1 dL l_rest
              match dR with
              | dR' + 2 =>
                  some (mkSys .RetC lr3 (pushW01 0 (peelW1 dR' r_rest)))
              | 1 =>
                  match r_rest with
                  | [] => some (mkSys .SweepB ((.U1, 0) :: (.U01, 0) :: lr3) [])
                  | (.W01, d₂) :: r₂ =>
                      some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: lr3)
                        ((.W1, 0) :: (.W01, d₂) :: r₂))
                  | _ => none
              | 0 =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: lr3) r_rest)
          | _ => none
  | .SweepB =>
      match s.L with
      | [] => some (mkSys .FwdD [(.U1, 2)] s.R)
      | (.U1, dL) :: l_rest => some (mkSys .SweepB l_rest (pushW1 dL s.R))
      | (.U001, _) :: l_rest => some (mkSys .FwdD (pushU1 3 l_rest) s.R)
      | (.U0001, _) :: l_rest => some (mkSys .FwdD ((.U1, 2) :: (.U01, 0) :: l_rest) s.R)
      | (.U01, _) :: l_rest =>
          match s.R with
          | (.W1, dR) :: r_rest => some (mkSys .RetC l_rest (peelW1 dR r_rest))
          | (.W001, _) :: _ => none
          | _ =>
              match l_rest with
              | [] => some (mkSys .SweepB [(.U1, 0)] (pushW01 0 s.R))
              | (.U01, _) :: l₂ => some (mkSys .SweepB (pushU1 1 l₂) (pushW01 0 s.R))
              | (.U001, _) :: l₂ =>
                  some (mkSys .SweepB ((.U1, 0) :: (.U01, 0) :: l₂) (pushW01 0 s.R))
              | (.U0001, _) :: l₂ =>
                  some (mkSys .SweepB ((.U1, 0) :: (.U001, 0) :: l₂) (pushW01 0 s.R))
              | (.U1, d₂ + 1) :: l₂ =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U001, 0) :: peelU1 d₂ l₂) ((.W1, 0) :: s.R))
              | (.U1, 0) :: [] =>
                  some (mkSys .FwdD [(.U1, 0)] ((.W1, 0) :: s.R))
              | (.U1, 0) :: (.U1, _) :: _ => none
              | (.U1, 0) :: (.U01, _) :: l₃ =>
                  some (mkSys .FwdD ((.U1, 0) :: (.U0001, 0) :: l₃) ((.W1, 0) :: s.R))
              | (.U1, 0) :: (.U001, _) :: l₃ =>
                  match s.R with
                  | [] => some (mkSys .SweepB ((.U1, 0) :: (.U0001, 0) :: l₃) [])
                  | (.W01, dR) :: r_rest =>
                      some (mkSys .FwdD ((.U1, 2) :: (.U01, 0) :: l₃)
                        ((.W1, 0) :: (.W001, 0) :: peelW01 dR r_rest))
                  | _ => none
              | (.U1, 0) :: (.U0001, _) :: l₃ =>
                  match s.R with
                  | [] => some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₃) [(.W1, 0)])
                  | (.W01, dR) :: r_rest =>
                      some (mkSys .FwdD ((.U1, 2) :: (.U001, 0) :: l₃)
                        ((.W1, 0) :: (.W001, 0) :: peelW01 dR r_rest))
                  | _ => none
  | .RetC =>
      match s.L with
      | [] => some (mkSys .SweepB [(.U1, 0)] ((.W01, 0) :: pushW1 0 s.R))
      | (.U01, _) :: l_rest => some (mkSys .SweepB (pushU1 1 l_rest) ((.W01, 0) :: pushW1 0 s.R))
      | (.U001, _) :: l_rest => some (mkSys .RetC l_rest ((.W01, 0) :: pushW1 0 s.R))
      | (.U0001, _) :: l_rest =>
          some (mkSys .FwdD (pushU1 3 l_rest) ((.W1, 0) :: (.W01, 0) :: pushW1 0 s.R))
      | (.U1, dL) :: l_rest => stepRetCU1 dL l_rest s.R

private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

private theorem evalCfg_mk (m : WordMode) (rL rR : Fin 0 → ℕ)
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨m, rL, rR, L, R⟩ =
      (applyView (vL m) (eL L)) {{qMode m}}> (applyView (vR m) (eR R)) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem chk_eq {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (hbl : bl = true → l = default) (hbr : br = true → r = default)
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight bl br target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂ :=
  h₁ ▸ h₂ ▸ checkHeadRight_sound n q ls rs q' ls' rs' l r hbl hbr hc

private theorem chk {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq false false n q q' ls rs ls' rs' l r (fun h => nomatch h) (fun h => nomatch h) h₁ h₂ hc

private theorem chkL {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r))
    (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq true false n q q' ls rs ls' rs' default r (fun _ => rfl) (fun h => nomatch h) h₁ h₂ hc

private theorem chkR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default))
    (hc : checkHeadRight false true target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq false true n q q' ls rs ls' rs' l default (fun h => nomatch h) (fun _ => rfl) h₁ h₂ hc

private theorem chkLR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> default))
    (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> default))
    (hc : checkHeadRight true true target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq true true n q q' ls rs ls' rs' default default (fun _ => rfl) (fun _ => rfl) h₁ h₂ hc

private theorem eL_f {t : TokL} (d : ℕ) (L : List (TokL × ℕ)) (ht : specL.stride t = 0 := by
    decide) :
    eL ((t, d) :: L) = specL.word t +> eL L := by
  rw [eL, encHalf_cons, ht, Nat.zero_mul]; cases t <;> first | contradiction | rfl

private theorem eR_f {t : TokR} (d : ℕ) (R : List (TokR × ℕ)) (ht : specR.stride t = 0 := by
    decide) :
    eR ((t, d) :: R) = specR.word t +> eR R := by
  rw [eR, encHalf_cons, ht, Nat.zero_mul]; cases t <;> first | contradiction | rfl

private theorem eL_U1 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.U1, d) :: L) = (([1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  rw [eL, encHalf_cons, show specL.stride .U1 = 1 from rfl,
    show specL.word .U1 = [1] from rfl, show specL.offset .U1 = 1 from rfl, Nat.one_mul]

private theorem eR_W1 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W1, d) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .W1 = 1 from rfl,
    show specR.word .W1 = [1] from rfl, show specR.offset .W1 = 1 from rfl, Nat.one_mul]

private theorem eR_W01 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W01, d) :: R) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .W01 = 1 from rfl,
    show specR.word .W01 = [0, 1] from rfl, show specR.offset .W01 = 1 from rfl, Nat.one_mul]

private theorem eL_pushU1 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushU1 n L) = (([1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eR_pushW1 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushW1 n R) = (([1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eR_pushW01 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushW01 n R) = (([0, 1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eL_u1_peel : ∀ (d : ℕ) (L : List (TokL × ℕ)),
    eL ((.U1, d) :: L) = [1] +> eL (peelU1 d L)
  | 0, L => by rw [eL_U1]; rfl
  | d + 1, L => by
      rw [eL_U1, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [1] +> eL ((.U1, d) :: L); rw [eL_U1]; rfl

private theorem eL_u1_peel2 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.U1, d + 2) :: L) = [1, 1, 1] +> eL (peelU1 d L) := by
  rw [eL_u1_peel (d + 2), show peelU1 (d + 2) L = (.U1, d + 1) :: L from rfl,
    eL_u1_peel (d + 1), show peelU1 (d + 1) L = (.U1, d) :: L from rfl, eL_u1_peel d]
  rfl

private theorem eR_w1_peel : ∀ (d : ℕ) (R : List (TokR × ℕ)),
    eR ((.W1, d) :: R) = [1] +> eR (peelW1 d R)
  | 0, R => by rw [eR_W1]; rfl
  | d + 1, R => by
      rw [eR_W1, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [1] +> eR ((.W1, d) :: R); rw [eR_W1]; rfl

private theorem eR_w1_peel1 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W1, d + 1) :: R) = [1, 1] +> eR (peelW1 d R) := by
  rw [eR_w1_peel (d + 1), show peelW1 (d + 1) R = (.W1, d) :: R from rfl, eR_w1_peel d]
  rfl

private theorem eR_w1_peel2 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.W1, d + 2) :: R) = [1, 1, 1] +> eR (peelW1 d R) := by
  rw [eR_w1_peel (d + 2), show peelW1 (d + 2) R = (.W1, d + 1) :: R from rfl, eR_w1_peel1 d]
  rfl

private theorem eR_w01_peel : ∀ (d : ℕ) (R : List (TokR × ℕ)),
    eR ((.W01, d) :: R) = [0, 1] +> eR (peelW01 d R)
  | 0, R => by rw [eR_W01]; rfl
  | d + 1, R => by
      rw [eR_W01, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split, append_assoc_blank]
      change _ = [0, 1] +> eR ((.W01, d) :: R); rw [eR_W01]; rfl

private theorem mrgL_u1_fixed {t : TokL} (ht : t ≠ .U1) (ht0 : specL.stride t = 0 := by decide)
    {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL ((.U1, 0) :: (t, 0) :: L) :=
  mergedRunFrames_cons_run (by decide) 0 (fun _ _ _ hc => by cases hc; exact ht.symm)
    (mergedRunFrames_cons_fixed ht0 h)

private theorem mrgL_u1d_fixed (d : ℕ) {t : TokL} (ht : t ≠ .U1)
    (ht0 : specL.stride t = 0 := by decide) {L : List (TokL × ℕ)} (h : MergedRunFrames specL L) :
    MergedRunFrames specL ((.U1, d) :: (t, 0) :: L) :=
  mergedRunFrames_cons_run (by decide) d (fun _ _ _ hc => by cases hc; exact ht.symm)
    (mergedRunFrames_cons_fixed ht0 h)

private theorem mrgR_w1_cons {R : List (TokR × ℕ)}
    (hhd : ∀ t d rs, R = (t, d) :: rs → .W1 ≠ t)
    (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.W1, 0) :: R) :=
  mergedRunFrames_cons_run (by decide) 0 hhd h

private theorem mrgR_w1_w01 (d : ℕ) {R : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.W01, d) :: R)) :
    MergedRunFrames specR ((.W1, 0) :: (.W01, d) :: R) :=
  mrgR_w1_cons (fun _ _ _ hc => by cases hc; decide) h

private theorem mrgR_w1_w001 {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.W1, 0) :: (.W001, 0) :: R) :=
  mrgR_w1_cons (fun _ _ _ hc => by cases hc; decide) (mergedRunFrames_cons_fixed rfl h)

private theorem mrgR_w01_w1_w001 {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.W01, 0) :: (.W1, 0) :: (.W001, 0) :: R) :=
  mergedRunFrames_cons_run (by decide) 0 (fun _ _ _ hc => by cases hc; decide) (mrgR_w1_w001 h)

private theorem head_pushW1_ne_w01 (n : ℕ) :
    ∀ (R : List (TokR × ℕ)) (t : TokR) (d : ℕ) (rs : List (TokR × ℕ)),
      pushW1 n R = (t, d) :: rs → .W01 ≠ t
  | [], _, _, _, h => by injection h with h1 _; injection h1 with h2 _; subst h2; decide
  | (tf, df) :: r, _, _, _, h => by
      change (if tf = .W1 then (.W1, df + n + 1) :: r else (.W1, n) :: (tf, df) :: r) = _ at h
      split at h <;> (injection h with h1 _; injection h1 with h2 _; subst h2; decide)

private theorem head_pushW01_ne_w1 (n : ℕ) :
    ∀ (R : List (TokR × ℕ)) (t : TokR) (d : ℕ) (rs : List (TokR × ℕ)),
      pushW01 n R = (t, d) :: rs → .W1 ≠ t
  | [], _, _, _, h => by injection h with h1 _; injection h1 with h2 _; subst h2; decide
  | (tf, df) :: r, _, _, _, h => by
      change (if tf = .W01 then (.W01, df + n + 1) :: r else (.W01, n) :: (tf, df) :: r) = _ at h
      split at h <;> (injection h with h1 _; injection h1 with h2 _; subst h2; decide)

private theorem mrgR_w01_pushW1 {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.W01, 0) :: pushW1 0 R) :=
  mergedRunFrames_cons_run (by decide) 0 (head_pushW1_ne_w01 0 R)
    (mergedRunFrames_pushRun (by decide) 0 h)

private theorem mrgR_w1_w01_pushW1 {R : List (TokR × ℕ)} (h : MergedRunFrames specR R) :
    MergedRunFrames specR ((.W1, 0) :: (.W01, 0) :: pushW1 0 R) :=
  mrgR_w1_w01 0 (mrgR_w01_pushW1 h)

private theorem mrgL_peelU1 {d₀ : ℕ} {rest : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.U1, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specL (peelU1 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelU1]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons f r => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgR_peelW1 {d₀ : ℕ} {rest : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.W1, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specR (peelW1 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelW1]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons f r => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgR_peelW01 {d₀ : ℕ} {rest : List (TokR × ℕ)}
    (h : MergedRunFrames specR ((.W01, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specR (peelW01 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelW01]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons f r => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem noW1_tail : ∀ {f : TokR × ℕ} {R : List (TokR × ℕ)},
    NoW1SuccW001 (f :: R) → NoW1SuccW001 R
  | (.W1, 0), _, h => h
  | (.W1, _ + 1), _, h => h.2
  | (.W01, _), _, h => h
  | (.W001, _), _, h => h

private theorem noW1_peelW1 : ∀ {d : ℕ} {rest : List (TokR × ℕ)},
    NoW1SuccW001 ((.W1, d) :: rest) → NoW1SuccW001 (peelW1 d rest)
  | 0, _, h => h
  | 1, _, h => h.2
  | _ + 2, _, h => h

private theorem noW1_peelW1_succ : ∀ {d : ℕ} {rest : List (TokR × ℕ)},
    NoW1SuccW001 ((.W1, d + 1) :: rest) → NoW1SuccW001 (peelW1 d rest)
  | 0, _, h => h.2
  | 1, _, h => h.2
  | _ + 2, _, h => h

private theorem sweepHead_peelW1_succ {d : ℕ} {rest : List (TokR × ℕ)}
    (hm : MergedRunFrames specR ((.W1, d + 1) :: rest))
    (hn : NoW1SuccW001 ((.W1, d + 1) :: rest)) :
    HeadNotW001 (peelW1 d rest) ∧ HeadNotW1W001 (peelW1 d rest) := by
  cases d with
  | zero =>
      dsimp [peelW1]
      cases rest with
      | nil => exact ⟨trivial, trivial⟩
      | cons f₂ r₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | W1 => exact False.elim (hm.2.1 (by decide) rfl)
          | W01 => exact ⟨trivial, trivial⟩
          | W001 => exact False.elim hn.1
  | succ k =>
      dsimp [peelW1]
      cases rest with
      | nil => exact ⟨trivial, trivial⟩
      | cons f₂ r₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | W001 => exact False.elim hn.1
          | W1 | W01 => exact ⟨trivial, trivial⟩

private theorem retHead_peelW1 {d : ℕ} {rest : List (TokR × ℕ)}
    (hm : MergedRunFrames specR ((.W1, d) :: rest))
    (hhd : HeadNotW1W001 ((.W1, d) :: rest)) :
    HeadNotW1W001 (peelW1 d rest) := by
  cases d with
  | zero =>
      dsimp [peelW1]
      cases rest with
      | nil => trivial
      | cons f₂ r₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | W1 => exact False.elim (hm.2.1 (by decide) rfl)
          | W01 | W001 => trivial
  | succ k =>
      dsimp [peelW1]
      cases rest with
      | nil => trivial
      | cons f₂ r₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | W001 => exact False.elim hhd
          | W1 | W01 => trivial

private theorem retHead_not_w1 {d₀ : ℕ} {R : List (TokR × ℕ)}
    (hm : MergedRunFrames specR ((.W1, d₀) :: R)) : HeadNotW1W001 R := by
  cases R with
  | nil => trivial
  | cons f r =>
      rcases f with ⟨t, d⟩; cases t with
      | W1 => exact False.elim (hm.2.1 (by decide) rfl)
      | W01 | W001 => trivial

private theorem noW1_peelW01 {d₀ : ℕ} {rest : List (TokR × ℕ)}
    (h : NoW1SuccW001 ((.W01, d₀) :: rest)) (d : ℕ) : NoW1SuccW001 (peelW01 d rest) := by
  cases d <;> exact h

private theorem noW1_pushW01 (n : ℕ) {R : List (TokR × ℕ)} (h : NoW1SuccW001 R) :
    NoW1SuccW001 (pushW01 n R) := by
  cases R with
  | nil => trivial
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> exact h

private theorem head_pushW01 (n : ℕ) (R : List (TokR × ℕ)) :
    HeadNotW001 (pushW01 n R) ∧ HeadNotW1W001 (pushW01 n R) := by
  cases R with
  | nil => exact ⟨trivial, trivial⟩
  | cons f r => rcases f with ⟨t, _⟩; cases t <;> exact ⟨trivial, trivial⟩

private theorem noW1_pushW1_sweep (n : ℕ) {R : List (TokR × ℕ)}
    (hn : NoW1SuccW001 R) (h1 : HeadNotW001 R) (h2 : HeadNotW1W001 R) :
    NoW1SuccW001 (pushW1 n R) ∧ HeadNotW001 (pushW1 n R) ∧ HeadNotW1W001 (pushW1 n R) := by
  cases R with
  | nil => cases n <;> exact ⟨by trivial, trivial, trivial⟩
  | cons f r =>
      rcases f with ⟨t, d⟩; cases t with
      | W001 => exact False.elim h1
      | W01 =>
          cases n with
          | zero => exact ⟨hn, trivial, trivial⟩
          | succ _ => exact ⟨⟨trivial, hn⟩, trivial, trivial⟩
      | W1 =>
          cases r with
          | nil => exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
          | cons f₂ _ =>
              rcases f₂ with ⟨t₂, _⟩; cases t₂ with
              | W001 => exact False.elim h2
              | W1 | W01 => exact ⟨⟨trivial, noW1_tail hn⟩, trivial, trivial⟩

private theorem noW1_pushW1_ret {R : List (TokR × ℕ)}
    (hn : NoW1SuccW001 R) (h2 : HeadNotW1W001 R) :
    NoW1SuccW001 (pushW1 0 R) := by
  cases R with
  | nil => trivial
  | cons f r =>
      rcases f with ⟨t, d⟩; cases t with
      | W001 | W01 => exact hn
      | W1 =>
          have hr_not_w001 : HeadNotW001 r := by
            cases r with
            | nil => trivial
            | cons f₂ _ =>
                rcases f₂ with ⟨t₂, _⟩; cases t₂ with
                | W001 => exact False.elim h2
                | W1 | W01 => trivial
          exact ⟨hr_not_w001, noW1_tail hn⟩

private theorem headNotU01_pushU1_pos (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ d rest, pushU1 (k + 2) L = (.U1, d + 2) :: rest := by
  cases L with
  | nil => exact ⟨k, [], rfl⟩
  | cons f r =>
      rcases f with ⟨t, d⟩; cases t with
      | U1 => exact ⟨d + k + 1, r, rfl⟩
      | U01 | U001 | U0001 => exact ⟨k, _, rfl⟩

private theorem validHead_fwdD_pushU1 (k : ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    ValidHead .FwdD (pushU1 (k + 2) L) R := by
  rcases headNotU01_pushU1_pos k L with ⟨d, rest, heq⟩
  rw [heq]; trivial

private theorem validHead_fwdD_pushU1_odd (dR : ℕ) {L : List (TokL × ℕ)} {R₀ : List (TokR × ℕ)}
    (hvh : ValidHead .FwdD L R₀) (R : List (TokR × ℕ)) :
    ValidHead .FwdD (pushU1 (2 * dR + 1) L) R := by
  cases L with
  | nil => exact False.elim hvh
  | cons f l_rest =>
      rcases f with ⟨t, dL⟩; cases t with
      | U01 | U001 | U0001 => exact False.elim hvh
      | U1 =>
          change ValidHead .FwdD ((.U1, dL + (2 * dR + 1) + 1) :: l_rest) R
          rw [show dL + (2 * dR + 1) + 1 = (dL + 2 * dR) + 2 by omega]; trivial

private theorem len_pushRun_ge {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    ∀ xs : List (Tok × ℕ), xs.length ≤ (pushRun t k xs).length
  | [] => Nat.zero_le _
  | (t', d) :: rest => by
      change ((t', d) :: rest).length ≤
        (if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest).length
      split <;> simp

private theorem pushRun_ne_self {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    ∀ xs : List (Tok × ℕ), pushRun t k xs ≠ xs
  | [], h => nomatch h
  | (t', d) :: rest, h => by
      change (if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest) =
        (t', d) :: rest at h
      split at h
      · injection h with hhd _; have hd := congrArg Prod.snd hhd; dsimp at hd; omega
      · have hl := congrArg List.length h; simp at hl

private theorem not_popsTop_of_len_le {Tok : Type*} {xs xs' : List (Tok × ℕ)}
    (h : xs.length ≤ xs'.length) : ¬ PopsTop xs xs' := by
  rintro ⟨_, rfl⟩; simp at h

private theorem not_popsTop_pushRun {Tok : Type*} [DecidableEq Tok] (f : Tok × ℕ) (t : Tok) (k : ℕ)
    (xs : List (Tok × ℕ)) : ¬ PopsTop (f :: xs) (pushRun t k xs) := by
  rintro ⟨_, h⟩; injection h with _ ht; exact pushRun_ne_self t k xs ht.symm

private theorem not_popsTop_bumpW1 (f : TokR × ℕ) (d : ℕ) (r : List (TokR × ℕ)) :
    ¬ PopsTop (f :: r) (pushW01 0 (peelW1 d r)) := by
  cases d with
  | zero => exact not_popsTop_pushRun f .W01 0 r
  | succ k => exact not_popsTop_of_len_le (len_pushRun_ge .W01 0 ((.W1, k) :: r))

private theorem preservesOrGrows_pushW1 (dL : ℕ) :
    ∀ R : List (TokR × ℕ), PreservesOrGrows specR R (pushW1 dL R)
  | [] => ⟨[], [(.W1, dL)], [], rfl, rfl, Nat.zero_le _⟩
  | (.W1, dR) :: r =>
      ⟨[(.W1, dR)], [(.W1, dR + dL + 1)], r, rfl, rfl, by
        simp [stackBitLen, frameBitLen, specR]; omega⟩
  | (.W01, dR) :: r => ⟨[], [(.W1, dL)], (.W01, dR) :: r, rfl, rfl, Nat.zero_le _⟩
  | (.W001, dR) :: r => ⟨[], [(.W1, dL)], (.W001, dR) :: r, rfl, rfl, Nat.zero_le _⟩

private theorem len_peelU1_ge (d : ℕ) (r : List (TokL × ℕ)) : r.length ≤ (peelU1 d r).length := by
  cases d <;> simp [peelU1]

private theorem popsTop_peelU1 {f : TokL × ℕ} {d : ℕ} {r : List (TokL × ℕ)}
    (h : PopsTop (f :: r) (peelU1 d r)) : d = 0 := by
  cases d with
  | zero => rfl
  | succ k =>
      rcases h with ⟨_, heq⟩; dsimp [peelU1] at heq
      injection heq with _ ht; have := congrArg List.length ht; simp at this

private theorem popsTop_peelW1 {f : TokR × ℕ} {d : ℕ} {r : List (TokR × ℕ)}
    (h : PopsTop (f :: r) (peelW1 d r)) : d = 0 := by
  cases d with
  | zero => rfl
  | succ k =>
      rcases h with ⟨_, heq⟩; dsimp [peelW1] at heq
      injection heq with _ ht; have := congrArg List.length ht; simp at this

private theorem progGe2 {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n)
    (hR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  ⟨by omega, fun _ _ => hn, fun _ _ => hn, hL, hR⟩

-- Dynamic word-run sweep lemmas
private theorem sweepFwdDW01 (L : List (TokL × ℕ)) (dR : ℕ) (r_rest : List (TokR × ℕ)) :
    (evalCfg (mkSys .FwdD L ((.W01, dR) :: r_rest)))
      [target_tm]⊢^{2 * (dR + 1)}
    evalCfg (mkSys .FwdD (pushU1 (2 * dR + 1) L) r_rest) := by
  dsimp only [mkSys]; simp only [evalCfg_mk]
  rw [eR_W01, eL_pushU1 (2 * dR + 1) L]
  dsimp only [vL, vR, qMode, applyView]
  rw [show 2 * dR + 1 + 1 = 2 * (dR + 1) by omega]
  have hw := walkWordRightRatio (M := target_tm) 2 2 1 3 [] [1] [] [0, 1] (by decide) (dR + 1)
    (eL L) (eR r_rest)
  rwa [Nat.one_mul] at hw

private theorem sweepSweepBU1 (dL : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (evalCfg (mkSys .SweepB ((.U1, dL) :: l_rest) R))
      [target_tm]⊢^{dL + 1}
    evalCfg (mkSys .SweepB l_rest (pushW1 dL R)) := by
  dsimp only [mkSys]; simp only [evalCfg_mk]
  rw [eL_U1, eR_pushW1 dL R]
  dsimp only [vL, vR, qMode, applyView]
  have hw := walkWordLeft (M := target_tm) 1 1 [] [1] [1] [1] (by decide) (dL + 1)
    (eL l_rest) (eR R)
  rwa [Nat.one_mul] at hw

private theorem stepRetCU1_sound :
    ∀ (dL : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys),
      MergedRunFrames specL ((.U1, dL) :: l_rest) →
      MergedRunFrames specR R →
      NoW1SuccW001 R →
      HeadNotW1W001 R →
      stepRetCU1 dL l_rest R = some s' →
      ValidState s' ∧ ∃ n, 2 ≤ n ∧ dL + 1 ≤ n ∧ R.length ≤ s'.R.length ∧
        ((evalCfg (mkSys .RetC ((.U1, dL) :: l_rest) R)) [target_tm]⊢^{n} evalCfg s')
  | 1, l_rest, R, s', hmL, hmR, hnR, _, hsm => by
      dsimp [stepRetCU1] at hsm; injection hsm with hs'; subst hs'
      refine ⟨⟨mergedRunFrames_tail hmL, mergedRunFrames_pushRun (by decide) 0 hmR,
        noW1_pushW01 0 hnR, (head_pushW01 0 R).2⟩, 10, by decide, by decide,
        len_pushRun_ge .W01 0 R, ?_⟩
      dsimp only [mkSys]; simp only [evalCfg_mk]; rw [eL_U1, eR_pushW01 0 R]
      exact chk 10 2 2 [1, 1] [1, 0, 1, 1] [] [1, 0, 1, 1, 0, 1] (eL l_rest) (eR R) rfl rfl (by
        decide)
  | 0, [], R, s', _, hmR, hnR, _, hsm => by
      dsimp [stepRetCU1] at hsm; injection hsm with hs'; subst hs'
      refine ⟨⟨(fun hs => nomatch hs), mergedRunFrames_pushRun (by decide) 0 hmR,
        noW1_pushW01 0 hnR, head_pushW01 0 R⟩, 7, by decide, by decide,
        len_pushRun_ge .W01 0 R, ?_⟩
      dsimp only [mkSys]; simp only [evalCfg_mk]; rw [eL_U1, eR_pushW01 0 R]
      exact chkL 7 2 1 [1] [1, 0, 1, 1] [1] [1, 0, 1] (eR R) rfl rfl (by decide)
  | 0, (.U1, _) :: _, _, _, _, _, _, _, hsm => nomatch hsm
  | 0, (.U01, d₂) :: l₂, R, s', hmL, hmR, hnR, _, hsm => by
      dsimp [stepRetCU1] at hsm; injection hsm with hs'; subst hs'
      have hm₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
      refine ⟨⟨mrgL_u1_fixed (by decide) rfl hm₂, mergedRunFrames_pushRun (by decide) 0 hmR,
        noW1_pushW01 0 hnR, head_pushW01 0 R⟩, 7, by decide, by decide,
        len_pushRun_ge .W01 0 R, ?_⟩
      dsimp only [mkSys]; simp only [evalCfg_mk]
      rw [eL_U1, eL_f d₂ l₂, eL_U1, eL_f 0 l₂, eR_pushW01 0 R]
      exact chk 7 2 1 [1, 0, 1] [1, 0, 1, 1] [1, 0, 0, 1] [1, 0, 1] (eL l₂) (eR R) rfl rfl (by
        decide)
  | 0, (.U001, d₂) :: l₂, R, s', hmL, hmR, hnR, _, hsm => by
      dsimp [stepRetCU1] at hsm; injection hsm with hs'; subst hs'
      have hm₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
      refine ⟨⟨mrgL_u1_fixed (by decide) rfl hm₂, mergedRunFrames_pushRun (by decide) 0 hmR,
        noW1_pushW01 0 hnR, head_pushW01 0 R⟩, 7, by decide, by decide,
        len_pushRun_ge .W01 0 R, ?_⟩
      dsimp only [mkSys]; simp only [evalCfg_mk]
      rw [eL_U1, eL_f d₂ l₂, eL_U1, eL_f 0 l₂, eR_pushW01 0 R]
      exact chk 7 2 1 [1, 0, 0, 1] [1, 0, 1, 1] [1, 0, 0, 0, 1] [1, 0, 1] (eL l₂) (eR R) rfl rfl (by
        decide)
  | 0, (.U0001, d₂) :: l₂, R, s', hmL, hmR, hnR, _, hsm => by
      dsimp [stepRetCU1] at hsm; injection hsm with hs'; subst hs'
      have hm₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
      have hmRp : MergedRunFrames specR ((.W1, 0) :: pushW01 0 R) :=
        mrgR_w1_cons (head_pushW01_ne_w1 0 R) (mergedRunFrames_pushRun (by decide) 0 hmR)
      refine ⟨⟨mrgL_u1d_fixed 2 (by decide) rfl hm₂, hmRp, noW1_pushW01 0 hnR, trivial⟩,
        13, by decide, by decide, Nat.le_trans (len_pushRun_ge .W01 0 R) (Nat.le_succ _), ?_⟩
      dsimp only [mkSys]; simp only [evalCfg_mk]
      rw [eL_U1, eL_f d₂ l₂, eL_U1, eL_f 0 l₂, eR_W1, eR_pushW01 0 R]
      exact chk 13 2 3 [1, 0, 0, 0, 1] [1, 0, 1, 1] [1, 1, 1, 0, 0, 1] [1, 0, 1]
        (eL l₂) (eR R) rfl rfl (by decide)
  | d + 2, l_rest, R, s', hmL, hmR, hnR, _, hsm => by
      dsimp [stepRetCU1] at hsm
      have hmL' : MergedRunFrames specL ((.U1, d) :: l_rest) := by
        cases l_rest with
        | nil => exact (fun hs => nomatch hs)
        | cons _ _ => exact ⟨(fun hs => nomatch hs), hmL.2.1, hmL.2.2⟩
      have h1 : (evalCfg (mkSys .RetC ((.U1, d + 2) :: l_rest) R)) [target_tm]⊢^{10}
          evalCfg (mkSys .RetC ((.U1, d) :: l_rest) (pushW01 0 R)) := by
        dsimp only [mkSys]; simp only [evalCfg_mk]
        rw [eL_U1 (d + 2), show d + 2 + 1 = 2 + (d + 1) by omega, list_pow_split,
          append_assoc_blank, ← eL_U1 d, eR_pushW01 0 R]
        exact chk 10 2 2 [1, 1] [1, 0, 1, 1] [] [1, 0, 1, 1, 0, 1]
          (eL ((.U1, d) :: l_rest)) (eR R) rfl rfl (by decide)
      rcases stepRetCU1_sound d l_rest (pushW01 0 R) s' hmL'
        (mergedRunFrames_pushRun (by decide) 0 hmR) (noW1_pushW01 0 hnR)
        (head_pushW01 0 R).2 hsm with ⟨hvs, n₀, hn₀, hd₀, hlen₀, h2⟩
      exact ⟨hvs, 10 + n₀, by omega, by omega,
        Nat.le_trans (len_pushRun_ge .W01 0 R) hlen₀, ReachesIn.trans h1 h2⟩

private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s)
    (hsm : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases s with ⟨m, rL, rR, L, R⟩; rcases hv with ⟨hmL, hmR, hnR, hvh⟩
  cases m with
  | FwdD =>
      cases R with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨hmL, (fun hs => nomatch hs), ⟨trivial, trivial⟩, trivial, trivial⟩, 8,
            progGe2 (by decide) (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp))
              (fun ⟨_, h⟩ => nomatch h), ?_⟩
          dsimp only [mkSys]; simp only [evalCfg_mk]; rw [eR_W1]
          exact chkR 8 3 1 [] [] [] [1, 1, 1] (eL L) rfl rfl (by decide)
      | cons fR r_rest =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | W01 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_pushRun (by decide) (2 * dR + 1) hmL,
                mergedRunFrames_tail hmR, noW1_tail hnR,
                validHead_fwdD_pushU1_odd dR hvh r_rest⟩, 2 * (dR + 1),
                progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .U1 _ L) hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
              simpa only [evalCfg_mk, mkSys] using sweepFwdDW01 L dR r_rest
          | W001 =>
              cases r_rest with
              | nil => nomatch hsm
              | cons f₂ r₂ =>
                  rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                  | W01 | W001 => nomatch hsm
                  | W1 =>
                      cases d₂ with
                      | succ d₂' =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          have hmR₁ := mergedRunFrames_tail hmR
                          have hnR₁ := noW1_tail hnR
                          refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL, mrgR_peelW1 hmR₁ d₂',
                            noW1_peelW1_succ hnR₁, sweepHead_peelW1_succ hmR₁ hnR₁⟩, 6,
                            progGe2 (by decide)
                              (fun hp => False.elim (not_popsTop_of_len_le (by simp; omega) hp))
                              (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                          dsimp only [mkSys]; simp only [evalCfg_mk]
                          rw [eR_f dR, eR_w1_peel1 d₂' r₂, eL_U1, eL_f 0 L]
                          exact chk 6 3 1 [] [0, 0, 1, 1, 1] [1, 0, 0, 1] [1]
                            (eL L) (eR (peelW1 d₂' r₂)) rfl rfl (by decide)
                      | zero =>
                          cases r₂ with
                          | nil =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL, trivial, trivial,
                                trivial, trivial⟩, 5,
                                progGe2 (by decide)
                                  (fun hp => False.elim (not_popsTop_of_len_le (by simp; omega) hp))
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                              dsimp only [mkSys]; simp only [evalCfg_mk]
                              rw [eR_f dR, eR_W1, eL_U1, eL_f 0 L]
                              exact chkR 5 3 3 [] [0, 0, 1, 1] [1, 0, 0, 0, 1] []
                                (eL L) rfl rfl (by decide)
                          | cons f₃ r₃ =>
                              rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                              | W1 => nomatch hsm
                              | W001 =>
                                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                  have hmR₃ := mergedRunFrames_tail
                                    (mergedRunFrames_tail (mergedRunFrames_tail hmR))
                                  have hnR₃ := noW1_tail (noW1_tail (noW1_tail hnR))
                                  refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL,
                                    mergedRunFrames_pushRun (by decide) 0 hmR₃,
                                    noW1_pushW01 0 hnR₃, trivial, (head_pushW01 0 r₃).2⟩, 5,
                                    progGe2 (by decide)
                                      (fun hp => False.elim (not_popsTop_of_len_le (by
                                        simp; omega) hp))
                                      (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                  dsimp only [mkSys]; simp only [evalCfg_mk]
                                  rw [eR_f dR, eR_W1, eR_f d₃, eL_U1, eL_f 0 L, eR_pushW01 0 r₃]
                                  exact chk 5 3 3 [] [0, 0, 1, 1, 0, 0, 1] [1, 0, 0, 0, 1] [0, 1]
                                    (eL L) (eR r₃) rfl rfl (by decide)
                              | W01 =>
                                  cases d₃ with
                                  | succ d₃' =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      have hmR₂ := mergedRunFrames_tail (mergedRunFrames_tail hmR)
                                      have hmR₂' : MergedRunFrames specR ((.W01, d₃') :: r₃) :=
                                        mrgR_peelW01 hmR₂ (d₃' + 1)
                                      have hnR₃ := noW1_tail (noW1_tail (noW1_tail hnR))
                                      refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL,
                                        mrgR_w1_w01 d₃' hmR₂', hnR₃, trivial, trivial⟩, 5,
                                        progGe2 (by decide)
                                          (fun hp => False.elim (not_popsTop_of_len_le (by
                                            simp; omega) hp))
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specR]),
                                            ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]
                                      rw [eR_f dR, eR_W1, eR_w01_peel (d₃' + 1) r₃,
                                        show peelW01 (d₃' + 1) r₃ = (.W01, d₃') :: r₃ from rfl,
                                        eL_U1, eL_f 0 L, eR_W1]
                                      exact chk 5 3 3 [] [0, 0, 1, 1, 0, 1] [1, 0, 0, 0, 1] [1]
                                        (eL L) (eR ((.W01, d₃') :: r₃)) rfl rfl (by decide)
                                  | zero =>
                                      cases r₃ with
                                      | nil =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs';
                                          subst hs'
                                          refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL, trivial,
                                            trivial, trivial, trivial⟩, 8,
                                            progGe2 (by decide)
                                              (fun hp => False.elim (not_popsTop_of_len_le (by
                                                simp; omega) hp))
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                          dsimp only [mkSys]; simp only [evalCfg_mk]
                                          rw [eR_f dR, eR_W1, eR_W01, eL_U1, eL_f 0 L]
                                          exact chkR 8 3 1 [] [0, 0, 1, 1, 0, 1] [1, 0, 0, 1] [1]
                                            (eL L) rfl rfl (by decide)
                                      | cons f₄ r₄ =>
                                          rcases f₄ with ⟨t₄, d₄⟩; cases t₄ with
                                          | W01 => nomatch hsm
                                          | W1 =>
                                              dsimp [stepMacro] at hsm; injection hsm with hs';
                                              subst hs'
                                              have hmR₄ := mergedRunFrames_tail
                                                (mergedRunFrames_tail (mergedRunFrames_tail hmR))
                                              have hnR₄ := noW1_tail (noW1_tail (noW1_tail hnR))
                                              refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL,
                                                mergedRunFrames_pushRun (by
                                                  decide) 0 (mrgR_peelW1 hmR₄ d₄),
                                                noW1_pushW01 0 (noW1_peelW1 hnR₄),
                                                head_pushW01 0 _⟩, 8,
                                                progGe2 (by decide)
                                                  (fun hp => False.elim (not_popsTop_of_len_le (by
                                                    simp; omega) hp))
                                                  (fun _ => by
                                                    simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                              dsimp only [mkSys]; simp only [evalCfg_mk]
                                              rw [eR_f dR, eR_W1, eR_W01, eR_w1_peel d₄ r₄,
                                                eL_U1, eL_f 0 L, eR_pushW01 0 (peelW1 d₄ r₄)]
                                              exact chk 8 3 1 [] [0, 0, 1, 1, 0, 1, 1] [1, 0, 0,
                                                1] [1, 0, 1]
                                                (eL L) (eR (peelW1 d₄ r₄)) rfl rfl (by decide)
                                          | W001 =>
                                              dsimp [stepMacro] at hsm; injection hsm with hs';
                                              subst hs'
                                              have hmR₅ := mergedRunFrames_tail
                                                (mergedRunFrames_tail
                                                (mergedRunFrames_tail (mergedRunFrames_tail hmR)))
                                              have hnR₅ := noW1_tail
                                                (noW1_tail (noW1_tail (noW1_tail hnR)))
                                              refine ⟨⟨mrgL_u1_fixed (by decide) rfl
                                                  (mergedRunFrames_pushRun (by decide) 0 hmL),
                                                mergedRunFrames_pushRun (by decide) 0 hmR₅,
                                                noW1_pushW01 0 hnR₅, head_pushW01 0 r₄⟩, 32,
                                                progGe2 (by decide)
                                                  (fun hp => False.elim (not_popsTop_of_len_le
                                                    (Nat.le_trans (len_pushRun_ge .U1 0 L)
                                                      (Nat.le_trans (Nat.le_succ _)
                                                        (Nat.le_succ _))) hp))
                                                  (fun _ => by
                                                    simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                              dsimp only [mkSys]; simp only [evalCfg_mk]
                                              rw [eR_f dR, eR_W1, eR_W01, eR_f d₄,
                                                eL_U1, eL_f 0, eL_pushU1 0 L, eR_pushW01 0 r₄]
                                              exact chk 32 3 1 [] [0, 0, 1, 1, 0, 1, 0, 0, 1]
                                                [1, 0, 0, 0, 1, 1] [1, 0,
                                                  1] (eL L) (eR r₄) rfl rfl (by decide)
          | W1 =>
              cases L with
              | nil => nomatch hsm
              | cons fL l_rest =>
                  rcases fL with ⟨tL, dL⟩; cases tL with
                  | U01 | U001 | U0001 => nomatch hsm
                  | U1 =>
                      cases dL with
                      | zero =>
                          cases dR with
                          | succ dR' =>
                              have hmR' := mergedRunFrames_pushRun (t := .W01) (by
                                decide) 0 (mrgR_peelW1 hmR dR')
                              have hnR' := noW1_pushW01 0 (noW1_peelW1_succ hnR)
                              have hhd' := head_pushW01 0 (peelW1 dR' r_rest)
                              cases l_rest with
                              | nil =>
                                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                  refine ⟨⟨(fun hs => nomatch hs), hmR', hnR', hhd'⟩, 3,
                                    progGe2 (by decide)
                                      (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                      (fun hp => False.elim (not_popsTop_bumpW1 _ dR' r_rest hp)),
                                        ?_⟩
                                  dsimp only [mkSys]; simp only [evalCfg_mk]
                                  rw [eL_U1, eR_w1_peel1 dR' r_rest,
                                    eR_pushW01 0 (peelW1 dR' r_rest)]
                                  exact chkL 3 3 1 [1] [1, 1] [1] [1, 0, 1]
                                    (eR (peelW1 dR' r_rest)) rfl rfl (by decide)
                              | cons fL₂ l₂ =>
                                  rcases fL₂ with ⟨tL₂, dL₂⟩; cases tL₂ with
                                  | U1 | U01 => nomatch hsm
                                  | U001 =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      have hmL₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                                      refine ⟨⟨hmL₂, hmR', hnR', hhd'.2⟩, 6,
                                        progGe2 (by decide)
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                          (fun hp => False.elim (not_popsTop_bumpW1 _ dR' r_rest
                                            hp)), ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]
                                      rw [eL_U1, eL_f dL₂ l₂, eR_w1_peel1 dR' r_rest,
                                        eR_pushW01 0 (peelW1 dR' r_rest)]
                                      exact chk 6 3 2 [1, 0, 0, 1] [1, 1] [] [1, 0, 1, 1, 0, 1]
                                        (eL l₂) (eR (peelW1 dR' r_rest)) rfl rfl (by decide)
                                  | U0001 =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      have hmL₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                                      refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL₂, hmR', hnR',
                                        hhd'⟩, 3,
                                        progGe2 (by decide)
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                          (fun hp => False.elim (not_popsTop_bumpW1 _ dR' r_rest
                                            hp)), ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]
                                      rw [eL_U1, eL_f dL₂ l₂, eL_U1, eL_f 0 l₂,
                                        eR_w1_peel1 dR' r_rest, eR_pushW01 0 (peelW1 dR' r_rest)]
                                      exact chk 3 3 1 [1, 0, 0, 0, 1] [1, 1] [1, 0, 0, 1] [1, 0, 1]
                                        (eL l₂) (eR (peelW1 dR' r_rest)) rfl rfl (by decide)
                          | zero =>
                              cases r_rest with
                              | nil =>
                                  cases l_rest with
                                  | nil =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      refine ⟨⟨(fun hs => nomatch hs), trivial, trivial, trivial,
                                        trivial⟩, 3,
                                        progGe2 (by decide)
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specR]),
                                            ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]; rw [eL_U1, eR_W1]
                                      exact chkLR 3 3 1 [1] [1] [1] [1] rfl rfl (by decide)
                                  | cons fL₂ l₂ =>
                                      rcases fL₂ with ⟨tL₂, dL₂⟩; cases tL₂ with
                                      | U1 | U01 => nomatch hsm
                                      | U001 =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs';
                                          subst hs'
                                          have hmL₂ := mergedRunFrames_tail
                                            (mergedRunFrames_tail hmL)
                                          refine ⟨⟨hmL₂, trivial, trivial, trivial⟩, 6,
                                            progGe2 (by decide)
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specL])
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                          dsimp only [mkSys]; simp only [evalCfg_mk]
                                          rw [eL_U1, eL_f dL₂ l₂, eR_W1]
                                          exact chkR 6 3 2 [1, 0, 0, 1] [1] [] [1, 0, 1, 1]
                                            (eL l₂) rfl rfl (by decide)
                                      | U0001 =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs';
                                          subst hs'
                                          have hmL₂ := mergedRunFrames_tail
                                            (mergedRunFrames_tail hmL)
                                          refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL₂, trivial,
                                            trivial, trivial, trivial⟩, 3,
                                            progGe2 (by decide)
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specL])
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                          dsimp only [mkSys]; simp only [evalCfg_mk]
                                          rw [eL_U1, eL_f dL₂ l₂, eL_U1, eL_f 0 l₂, eR_W1]
                                          exact chkR 3 3 1 [1, 0, 0, 0, 1] [1] [1, 0, 0, 1] [1]
                                            (eL l₂) rfl rfl (by decide)
                              | cons fR₂ r₂ =>
                                  rcases fR₂ with ⟨tR₂, d₂⟩; cases tR₂ with
                                  | W1 | W001 => nomatch hsm
                                  | W01 =>
                                      have hmRp := mrgR_peelW01 (mergedRunFrames_tail hmR) d₂
                                      have hnRp := noW1_peelW01 (noW1_tail hnR) d₂
                                      cases l_rest with
                                      | nil =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs';
                                          subst hs'
                                          refine ⟨⟨(fun hs => nomatch hs), mrgR_w01_w1_w001 hmRp,
                                            hnRp, trivial, trivial⟩, 7,
                                            progGe2 (by decide)
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specL])
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                          dsimp only [mkSys]; simp only [evalCfg_mk]
                                          rw [eL_U1, eR_W1, eR_w01_peel d₂ r₂, eR_W01, eR_W1,
                                            eR_f 0]
                                          exact chkL 7 3 3 [1] [1, 0, 1] [1] [0, 1, 1, 0, 0, 1]
                                            (eR (peelW01 d₂ r₂)) rfl rfl (by decide)
                                      | cons fL₂ l₂ =>
                                          rcases fL₂ with ⟨tL₂, dL₂⟩; cases tL₂ with
                                          | U1 | U01 => nomatch hsm
                                          | U001 =>
                                              dsimp [stepMacro] at hsm; injection hsm with hs';
                                              subst hs'
                                              have hmL₂ := mergedRunFrames_tail
                                                (mergedRunFrames_tail hmL)
                                              refine ⟨⟨hmL₂, mergedRunFrames_cons_fixed rfl hmRp,
                                                hnRp, trivial⟩, 6,
                                                progGe2 (by decide)
                                                  (fun _ => by
                                                    simp [topFrameBitLen, frameBitLen, specL])
                                                  (fun _ => by
                                                    simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                              dsimp only [mkSys]; simp only [evalCfg_mk]
                                              rw [eL_U1, eL_f dL₂ l₂, eR_W1, eR_w01_peel d₂ r₂,
                                                eR_f 0]
                                              exact chk 6 3 2 [1, 0, 0, 1] [1, 0, 1] [] [1, 0, 1, 1,
                                                0, 0, 1]
                                                (eL l₂) (eR (peelW01 d₂ r₂)) rfl rfl (by decide)
                                          | U0001 =>
                                              dsimp [stepMacro] at hsm; injection hsm with hs';
                                              subst hs'
                                              have hmL₂ := mergedRunFrames_tail
                                                (mergedRunFrames_tail hmL)
                                              refine ⟨⟨mergedRunFrames_pushRun (by decide) 3 hmL₂,
                                                mrgR_w1_w001 hmRp, hnRp,
                                                  validHead_fwdD_pushU1 1 l₂ _⟩, 9,
                                                progGe2 (by decide)
                                                  (fun _ => by
                                                    simp [topFrameBitLen, frameBitLen, specL])
                                                  (fun _ => by
                                                    simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                              dsimp only [mkSys]; simp only [evalCfg_mk]
                                              rw [eL_U1, eL_f dL₂ l₂, eR_W1, eR_w01_peel d₂ r₂,
                                                eL_pushU1 3 l₂, eR_W1, eR_f 0]
                                              exact chk 9 3 3 [1, 0, 0, 0, 1] [1, 0, 1] [1, 1, 1,
                                                1] [1, 0, 0, 1]
                                                (eL l₂) (eR (peelW01 d₂ r₂)) rfl rfl (by decide)
                      | succ dL₁ =>
                          cases dL₁ with
                          | zero => nomatch hsm
                          | succ dL' =>
                              have hmLp := mrgL_peelU1 hmL dL'
                              cases dR with
                              | zero =>
                                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                  refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmLp,
                                    mergedRunFrames_tail hmR, noW1_tail hnR,
                                    trivial, retHead_not_w1 hmR⟩, 5,
                                    progGe2 (by decide)
                                      (fun hp => False.elim (not_popsTop_of_len_le
                                        (by have := len_peelU1_ge dL' l_rest; simp; omega) hp))
                                      (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                  dsimp only [mkSys]; simp only [evalCfg_mk]
                                  rw [eL_u1_peel2 dL' l_rest, eR_W1, eL_U1, eL_f 0]
                                  exact chk 5 3 3 [1, 1, 1] [1] [1, 0, 0, 1] []
                                    (eL (peelU1 dL' l_rest)) (eR r_rest) rfl rfl (by decide)
                              | succ dR₁ =>
                                  cases dR₁ with
                                  | zero =>
                                      cases r_rest with
                                      | nil =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs';
                                          subst hs'
                                          refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmLp,
                                            trivial, trivial, trivial, trivial⟩, 8,
                                            progGe2 (by decide)
                                              (fun hp => False.elim (not_popsTop_of_len_le
                                                (by have := len_peelU1_ge dL' l_rest; simp; omega)
                                                  hp))
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                          dsimp only [mkSys]; simp only [evalCfg_mk]
                                          rw [eL_u1_peel2 dL' l_rest, eR_W1, eL_U1, eL_f 0]
                                          exact chkR 8 3 1 [1, 1, 1] [1, 1] [1, 0, 1] [1]
                                            (eL (peelU1 dL' l_rest)) rfl rfl (by decide)
                                      | cons fR₂ r₂ =>
                                          rcases fR₂ with ⟨tR₂, d₂⟩; cases tR₂ with
                                          | W1 | W001 => nomatch hsm
                                          | W01 =>
                                              dsimp [stepMacro] at hsm; injection hsm with hs';
                                              subst hs'
                                              refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmLp,
                                                mrgR_w1_w01 d₂ (mergedRunFrames_tail hmR),
                                                noW1_tail (R := (.W01, d₂) :: r₂) hnR, trivial,
                                                  trivial⟩, 5,
                                                progGe2 (by decide)
                                                  (fun hp => False.elim (not_popsTop_of_len_le
                                                    (by
                                                      have := len_peelU1_ge dL' l_rest; simp;
                                                      omega) hp))
                                                  (fun _ => by
                                                    simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                                              dsimp only [mkSys]; simp only [evalCfg_mk]
                                              rw [eL_u1_peel2 dL' l_rest, eR_W1, eR_w01_peel d₂ r₂,
                                                eL_U1, eL_f 0, eR_W1, eR_w01_peel d₂ r₂]
                                              exact chk 5 3 3 [1, 1, 1] [1, 1, 0, 1] [1, 0, 0,
                                                1] [1, 0, 1]
                                                (eL (peelU1 dL' l_rest))
                                                  (eR (peelW01 d₂ r₂)) rfl rfl (by decide)
                                  | succ dR' =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      have hmRp := mergedRunFrames_pushRun (t := .W01) (by
                                        decide) 0 (mrgR_peelW1 hmR dR')
                                      have hnRp := noW1_pushW01 0
                                        (noW1_peelW1 (d := dR') (noW1_peelW1_succ hnR))
                                      refine ⟨⟨hmLp, hmRp, hnRp, (head_pushW01 0 _).2⟩, 11,
                                        progGe2 (by decide)
                                          (fun hp => by
                                            have hd0 := popsTop_peelU1 hp
                                            subst hd0; simp [topFrameBitLen, frameBitLen, specL])
                                          (fun hp => False.elim (not_popsTop_bumpW1 _ dR' r_rest
                                            hp)), ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]
                                      rw [eL_u1_peel2 dL' l_rest, eR_w1_peel2 dR' r_rest,
                                        eR_pushW01 0 (peelW1 dR' r_rest)]
                                      exact chk 11 3 2 [1, 1, 1] [1, 1, 1] [] [1, 0, 1, 1, 0, 1]
                                        (eL (peelU1 dL' l_rest)) (eR (peelW1 dR' r_rest)) rfl rfl
                                          (by decide)
  | SweepB =>
      cases L with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨(fun hs => nomatch hs), hmR, hnR, trivial⟩, 5,
            progGe2 (by decide) (fun ⟨_, h⟩ => nomatch h)
              (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp)), ?_⟩
          dsimp only [mkSys]; simp only [evalCfg_mk]; rw [eL_U1]
          exact chkL 5 1 3 [] [1] [1, 1, 1] [] (eR R) rfl rfl (by decide)
      | cons fL l_rest =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hw1 := noW1_pushW1_sweep dL hnR hvh.1 hvh.2
              have hprog : StrictFrameProgress specL specR
                  ⟨.SweepB, rL, rR, (.U1, dL) :: l_rest, R⟩
                  (mkSys .SweepB l_rest (pushW1 dL R)) (dL + 1) := by
                refine ⟨by omega,
                  (fun _ h2 => by simp [topFrameBitLen, frameBitLen, specL] at h2; omega),
                  (fun hdr _ => False.elim (hdr (preservesOrGrows_pushW1 dL R))),
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL]),
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .W1 dL R) hp))⟩
              refine ⟨⟨mergedRunFrames_tail hmL, mergedRunFrames_pushRun (by decide) dL hmR,
                hw1.1, hw1.2⟩, dL + 1, hprog, ?_⟩
              simpa only [evalCfg_mk, mkSys] using sweepSweepBU1 dL l_rest R
          | U001 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_pushRun (by decide) 3 (mergedRunFrames_tail hmL),
                hmR, hnR, validHead_fwdD_pushU1 1 l_rest R⟩, 5,
                progGe2 (by decide)
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp)), ?_⟩
              dsimp only [mkSys]; simp only [evalCfg_mk]; rw [eL_f dL l_rest, eL_pushU1 3 l_rest]
              exact chk 5 1 3 [0, 0, 1] [1] [1, 1, 1, 1] [] (eL l_rest) (eR R) rfl rfl (by decide)
          | U0001 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mrgL_u1d_fixed 2 (by decide) rfl (mergedRunFrames_tail hmL),
                hmR, hnR, trivial⟩, 5,
                progGe2 (by decide)
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp)), ?_⟩
              dsimp only [mkSys]; simp only [evalCfg_mk]
              rw [eL_f dL l_rest, eL_U1, eL_f 0 l_rest]
              exact chk 5 1 3 [0, 0, 0, 1] [1] [1, 1, 1, 0, 1] [] (eL l_rest) (eR R) rfl rfl (by
                decide)
          | U01 =>
              cases R with
              | cons fR r_rest =>
                  rcases fR with ⟨tR, dR⟩; cases tR with
                  | W001 => nomatch hsm
                  | W1 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      refine ⟨⟨mergedRunFrames_tail hmL, mrgR_peelW1 hmR dR,
                        noW1_peelW1 hnR, retHead_peelW1 hmR hvh.2⟩, 2,
                        progGe2 (by decide)
                          (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                          (fun hp => by
                            have hd0 := popsTop_peelW1 hp
                            subst hd0; simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                      dsimp only [mkSys]; simp only [evalCfg_mk]
                      rw [eL_f dL l_rest, eR_w1_peel dR r_rest]
                      exact chk 2 1 2 [0, 1] [1, 1] [] [1, 0, 1, 1]
                        (eL l_rest) (eR (peelW1 dR r_rest)) rfl rfl (by decide)
                  | W01 =>
                      have hmL₁ := mergedRunFrames_tail hmL
                      have hmRp := mergedRunFrames_pushRun (t := .W01) (by decide) 0 hmR
                      have hnRp := noW1_pushW01 0 hnR
                      have hhdRp := head_pushW01 0 ((.W01, dR) :: r_rest)
                      cases l_rest with
                      | nil =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          refine ⟨⟨(fun hs => nomatch hs), hmRp, hnRp, hhdRp⟩, 4,
                            progGe2 (by decide)
                              (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                              (fun hp => False.elim (not_popsTop_of_len_le
                                (len_pushRun_ge TokR.W01 0 _) hp)), ?_⟩
                          dsimp only [mkSys]; simp only [evalCfg_mk]
                          rw [eL_f dL [], eL_U1, eR_pushW01 0]
                          exact chkL 4 1 1 [0, 1] [1] [1] [1, 0, 1]
                            (eR ((.W01, dR) :: r_rest)) rfl rfl (by decide)
                      | cons f₂ l₂ =>
                          rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                          | U01 =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              refine ⟨⟨mergedRunFrames_pushRun (by
                                decide) 1 (mergedRunFrames_tail hmL₁),
                                hmRp, hnRp, hhdRp⟩, 4,
                                progGe2 (by decide)
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                  (fun hp => False.elim (not_popsTop_of_len_le
                                    (len_pushRun_ge TokR.W01 0 _) hp)), ?_⟩
                              dsimp only [mkSys]; simp only [evalCfg_mk]
                              rw [eL_f dL, eL_f d₂ l₂, eL_pushU1 1 l₂, eR_pushW01 0]
                              exact chk 4 1 1 [0, 1, 0, 1] [1] [1, 1] [1, 0, 1]
                                (eL l₂) (eR ((.W01, dR) :: r_rest)) rfl rfl (by decide)
                          | U001 =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              refine ⟨⟨mrgL_u1_fixed (by decide) rfl (mergedRunFrames_tail hmL₁),
                                hmRp, hnRp, hhdRp⟩, 4,
                                progGe2 (by decide)
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                  (fun hp => False.elim (not_popsTop_of_len_le
                                    (len_pushRun_ge TokR.W01 0 _) hp)), ?_⟩
                              dsimp only [mkSys]; simp only [evalCfg_mk]
                              rw [eL_f dL, eL_f d₂ l₂, eL_U1, eL_f 0 l₂, eR_pushW01 0]
                              exact chk 4 1 1 [0, 1, 0, 0, 1] [1] [1, 0, 1] [1, 0, 1]
                                (eL l₂) (eR ((.W01, dR) :: r_rest)) rfl rfl (by decide)
                          | U0001 =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              refine ⟨⟨mrgL_u1_fixed (by decide) rfl (mergedRunFrames_tail hmL₁),
                                hmRp, hnRp, hhdRp⟩, 4,
                                progGe2 (by decide)
                                  (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                  (fun hp => False.elim (not_popsTop_of_len_le
                                    (len_pushRun_ge TokR.W01 0 _) hp)), ?_⟩
                              dsimp only [mkSys]; simp only [evalCfg_mk]
                              rw [eL_f dL, eL_f d₂ l₂, eL_U1, eL_f 0 l₂, eR_pushW01 0]
                              exact chk 4 1 1 [0, 1, 0, 0, 0, 1] [1] [1, 0, 0, 1] [1, 0, 1]
                                (eL l₂) (eR ((.W01, dR) :: r_rest)) rfl rfl (by decide)
                          | U1 =>
                              cases d₂ with
                              | succ d₂' =>
                                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                  refine ⟨⟨mrgL_u1_fixed (by decide) rfl (mrgL_peelU1 hmL₁ d₂'),
                                    mrgR_w1_w01 dR hmR, hnR, trivial, trivial⟩, 6,
                                    progGe2 (by decide)
                                      (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                      (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp)),
                                        ?_⟩
                                  dsimp only [mkSys]; simp only [evalCfg_mk]
                                  rw [eL_f dL, eL_u1_peel (d₂' + 1) l₂,
                                    show peelU1 (d₂' + 1) l₂ = (.U1, d₂') :: l₂ from rfl,
                                    eL_u1_peel d₂' l₂, eL_U1, eL_f 0, eR_W1]
                                  exact chk 6 1 3 [0, 1, 1, 1] [1] [1, 0, 0, 1] [1]
                                    (eL (peelU1 d₂' l₂)) (eR ((.W01, dR) :: r_rest)) rfl rfl (by
                                      decide)
                              | zero =>
                                  cases l₂ with
                                  | nil =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      refine ⟨⟨(fun hs => nomatch hs), mrgR_w1_w01 dR hmR,
                                        hnR, trivial, trivial⟩, 6,
                                        progGe2 (by decide)
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                          (fun hp => False.elim (not_popsTop_of_len_le (by
                                            simp) hp)), ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]
                                      rw [eL_f dL, eL_U1, eR_W1]
                                      exact chkL 6 1 3 [0, 1, 1] [1] [1] [1]
                                        (eR ((.W01, dR) :: r_rest)) rfl rfl (by decide)
                                  | cons f₃ l₃ =>
                                      rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                                      | U1 => nomatch hsm
                                      | U01 =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs';
                                          subst hs'
                                          have hmL₃ := mergedRunFrames_tail
                                            (mergedRunFrames_tail hmL₁)
                                          refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL₃,
                                            mrgR_w1_w01 dR hmR, hnR, trivial, trivial⟩, 6,
                                            progGe2 (by decide)
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specL])
                                              (fun hp => False.elim (not_popsTop_of_len_le (by
                                                simp) hp)), ?_⟩
                                          dsimp only [mkSys]; simp only [evalCfg_mk]
                                          rw [eL_f dL, eL_U1, eL_f d₃ l₃, eL_U1, eL_f 0 l₃, eR_W1]
                                          exact chk 6 1 3 [0, 1, 1, 0, 1] [1] [1, 0, 0, 0, 1] [1]
                                            (eL l₃) (eR ((.W01, dR) :: r_rest)) rfl rfl (by decide)
                                      | U001 =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs';
                                          subst hs'
                                          have hmL₃ := mergedRunFrames_tail
                                            (mergedRunFrames_tail hmL₁)
                                          refine ⟨⟨mrgL_u1d_fixed 2 (by decide) rfl hmL₃,
                                            mrgR_w1_w001 (mrgR_peelW01 hmR dR),
                                            noW1_peelW01 hnR dR, trivial⟩, 15,
                                            progGe2 (by decide)
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specL])
                                              (fun hp => False.elim (not_popsTop_of_len_le
                                                (by cases dR <;> simp [peelW01]) hp)), ?_⟩
                                          dsimp only [mkSys]; simp only [evalCfg_mk]
                                          rw [eL_f dL, eL_U1, eL_f d₃ l₃, eR_w01_peel dR r_rest,
                                            eL_U1, eL_f 0 l₃, eR_W1, eR_f 0]
                                          exact chk 15 1 3 [0, 1, 1, 0, 0, 1] [1, 0, 1]
                                            [1, 1, 1, 0, 1] [1, 0, 0, 1]
                                            (eL l₃) (eR (peelW01 dR r_rest)) rfl rfl (by decide)
                                      | U0001 =>
                                          dsimp [stepMacro] at hsm; injection hsm with hs';
                                          subst hs'
                                          have hmL₃ := mergedRunFrames_tail
                                            (mergedRunFrames_tail hmL₁)
                                          refine ⟨⟨mrgL_u1d_fixed 2 (by decide) rfl hmL₃,
                                            mrgR_w1_w001 (mrgR_peelW01 hmR dR),
                                            noW1_peelW01 hnR dR, trivial⟩, 15,
                                            progGe2 (by decide)
                                              (fun _ => by
                                                simp [topFrameBitLen, frameBitLen, specL])
                                              (fun hp => False.elim (not_popsTop_of_len_le
                                                (by cases dR <;> simp [peelW01]) hp)), ?_⟩
                                          dsimp only [mkSys]; simp only [evalCfg_mk]
                                          rw [eL_f dL, eL_U1, eL_f d₃ l₃, eR_w01_peel dR r_rest,
                                            eL_U1, eL_f 0 l₃, eR_W1, eR_f 0]
                                          exact chk 15 1 3 [0, 1, 1, 0, 0, 0, 1] [1, 0, 1]
                                            [1, 1, 1, 0, 0, 1] [1, 0, 0, 1]
                                            (eL l₃) (eR (peelW01 dR r_rest)) rfl rfl (by decide)
              | nil =>
                  have hmL₁ := mergedRunFrames_tail hmL
                  cases l_rest with
                  | nil =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      refine ⟨⟨(fun hs => nomatch hs), (fun hs => nomatch hs), trivial, trivial,
                        trivial⟩, 4,
                        progGe2 (by decide) (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                          (fun ⟨_, h⟩ => nomatch h), ?_⟩
                      dsimp only [mkSys]; simp only [evalCfg_mk]
                      rw [eL_f dL [], eL_U1, eR_pushW01 0 []]
                      exact chkLR 4 1 1 [0, 1] [1] [1] [1, 0, 1] rfl rfl (by decide)
                  | cons f₂ l₂ =>
                      rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                      | U01 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          refine ⟨⟨mergedRunFrames_pushRun (by decide) 1
                            (mergedRunFrames_tail hmL₁),
                            (fun hs => nomatch hs), trivial, trivial, trivial⟩, 4,
                            progGe2 (by decide) (fun _ => by
                              simp [topFrameBitLen, frameBitLen, specL])
                              (fun ⟨_, h⟩ => nomatch h), ?_⟩
                          dsimp only [mkSys]; simp only [evalCfg_mk]
                          rw [eL_f dL, eL_f d₂ l₂, eL_pushU1 1 l₂, eR_pushW01 0 []]
                          exact chkR 4 1 1 [0, 1, 0, 1] [1] [1, 1] [1, 0, 1] (eL l₂) rfl rfl (by
                            decide)
                      | U001 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          refine ⟨⟨mrgL_u1_fixed (by decide) rfl (mergedRunFrames_tail hmL₁),
                            (fun hs => nomatch hs), trivial, trivial, trivial⟩, 4,
                            progGe2 (by decide) (fun _ => by
                              simp [topFrameBitLen, frameBitLen, specL])
                              (fun ⟨_, h⟩ => nomatch h), ?_⟩
                          dsimp only [mkSys]; simp only [evalCfg_mk]
                          rw [eL_f dL, eL_f d₂ l₂, eL_U1, eL_f 0 l₂, eR_pushW01 0 []]
                          exact chkR 4 1 1 [0, 1, 0, 0, 1] [1] [1, 0, 1] [1, 0, 1]
                            (eL l₂) rfl rfl (by decide)
                      | U0001 =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                          refine ⟨⟨mrgL_u1_fixed (by decide) rfl (mergedRunFrames_tail hmL₁),
                            (fun hs => nomatch hs), trivial, trivial, trivial⟩, 4,
                            progGe2 (by decide) (fun _ => by
                              simp [topFrameBitLen, frameBitLen, specL])
                              (fun ⟨_, h⟩ => nomatch h), ?_⟩
                          dsimp only [mkSys]; simp only [evalCfg_mk]
                          rw [eL_f dL, eL_f d₂ l₂, eL_U1, eL_f 0 l₂, eR_pushW01 0 []]
                          exact chkR 4 1 1 [0, 1, 0, 0, 0, 1] [1] [1, 0, 0, 1] [1, 0, 1]
                            (eL l₂) rfl rfl (by decide)
                      | U1 =>
                          cases d₂ with
                          | succ d₂' =>
                              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                              refine ⟨⟨mrgL_u1_fixed (by decide) rfl (mrgL_peelU1 hmL₁ d₂'),
                                (fun hs => nomatch hs), trivial, trivial, trivial⟩, 6,
                                progGe2 (by decide) (fun _ => by
                                  simp [topFrameBitLen, frameBitLen, specL])
                                  (fun ⟨_, h⟩ => nomatch h), ?_⟩
                              dsimp only [mkSys]; simp only [evalCfg_mk]
                              rw [eL_f dL, eL_u1_peel (d₂' + 1) l₂,
                                show peelU1 (d₂' + 1) l₂ = (.U1, d₂') :: l₂ from rfl,
                                eL_u1_peel d₂' l₂, eL_U1, eL_f 0, eR_W1]
                              exact chkR 6 1 3 [0, 1, 1, 1] [1] [1, 0, 0, 1] [1]
                                (eL (peelU1 d₂' l₂)) rfl rfl (by decide)
                          | zero =>
                              cases l₂ with
                              | nil =>
                                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                  refine ⟨⟨(fun hs => nomatch hs), (fun hs => nomatch hs),
                                    trivial, trivial, trivial⟩, 6,
                                    progGe2 (by decide) (fun _ => by
                                      simp [topFrameBitLen, frameBitLen, specL])
                                      (fun ⟨_, h⟩ => nomatch h), ?_⟩
                                  dsimp only [mkSys]; simp only [evalCfg_mk]
                                  rw [eL_f dL, eL_U1, eR_W1]
                                  exact chkLR 6 1 3 [0, 1, 1] [1] [1] [1] rfl rfl (by decide)
                              | cons f₃ l₃ =>
                                  rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                                  | U1 => nomatch hsm
                                  | U01 =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      have hmL₃ := mergedRunFrames_tail (mergedRunFrames_tail hmL₁)
                                      refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL₃,
                                        (fun hs => nomatch hs), trivial, trivial, trivial⟩, 6,
                                        progGe2 (by decide)
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                          (fun ⟨_, h⟩ => nomatch h), ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]
                                      rw [eL_f dL, eL_U1, eL_f d₃ l₃, eL_U1, eL_f 0 l₃, eR_W1]
                                      exact chkR 6 1 3 [0, 1, 1, 0, 1] [1] [1, 0, 0, 0, 1] [1]
                                        (eL l₃) rfl rfl (by decide)
                                  | U001 =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      have hmL₃ := mergedRunFrames_tail (mergedRunFrames_tail hmL₁)
                                      refine ⟨⟨mrgL_u1_fixed (by decide) rfl hmL₃,
                                        trivial, trivial, trivial, trivial⟩, 9,
                                        progGe2 (by decide)
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                          (fun ⟨_, h⟩ => nomatch h), ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]
                                      rw [eL_f dL, eL_U1, eL_f d₃ l₃, eL_U1, eL_f 0 l₃]
                                      exact chkR 9 1 1 [0, 1, 1, 0, 0, 1] [1] [1, 0, 0, 0, 1] [1]
                                        (eL l₃) rfl rfl (by decide)
                                  | U0001 =>
                                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                                      have hmL₃ := mergedRunFrames_tail (mergedRunFrames_tail hmL₁)
                                      refine ⟨⟨mrgL_u1d_fixed 2 (by decide) rfl hmL₃,
                                        (fun hs => nomatch hs), trivial, trivial⟩, 15,
                                        progGe2 (by decide)
                                          (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                                          (fun ⟨_, h⟩ => nomatch h), ?_⟩
                                      dsimp only [mkSys]; simp only [evalCfg_mk]
                                      rw [eL_f dL, eL_U1, eL_f d₃ l₃, eL_U1, eL_f 0 l₃, eR_W1]
                                      exact chkR 15 1 3 [0, 1, 1, 0, 0, 0, 1] [1] [1, 1, 1, 0, 0,
                                        1] [1]
                                        (eL l₃) rfl rfl (by decide)
  | RetC =>
      have hnRp := noW1_pushW1_ret hnR hvh
      cases L with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨⟨(fun hs => nomatch hs), mrgR_w01_pushW1 hmR, hnRp, trivial, trivial⟩, 2,
            progGe2 (by decide) (fun ⟨_, h⟩ => nomatch h)
              (fun hp => False.elim (not_popsTop_of_len_le
                (Nat.le_trans (len_pushRun_ge .W1 0 R) (Nat.le_succ _)) hp)), ?_⟩
          dsimp only [mkSys]; simp only [evalCfg_mk]; rw [eL_U1, eR_W01, eR_pushW1 0 R]
          exact chkL 2 2 1 [] [1, 0, 1, 1] [1] [1, 0, 1, 1] (eR R) rfl rfl (by decide)
      | cons fL l_rest =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_pushRun (by decide) 1 (mergedRunFrames_tail hmL),
                mrgR_w01_pushW1 hmR, hnRp, trivial, trivial⟩, 2,
                progGe2 (by decide) (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le
                    (Nat.le_trans (len_pushRun_ge .W1 0 R) (Nat.le_succ _)) hp)), ?_⟩
              dsimp only [mkSys]; simp only [evalCfg_mk]
              rw [eL_f dL l_rest, eL_pushU1 1 l_rest, eR_W01, eR_pushW1 0 R]
              exact chk 2 2 1 [0, 1] [1, 0, 1, 1] [1, 1] [1, 0, 1, 1]
                (eL l_rest) (eR R) rfl rfl (by decide)
          | U001 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_tail hmL, mrgR_w01_pushW1 hmR, hnRp, trivial⟩, 5,
                progGe2 (by decide) (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le
                    (Nat.le_trans (len_pushRun_ge .W1 0 R) (Nat.le_succ _)) hp)), ?_⟩
              dsimp only [mkSys]; simp only [evalCfg_mk]
              rw [eL_f dL l_rest, eR_W01, eR_pushW1 0 R]
              exact chk 5 2 2 [0, 0, 1] [1, 0, 1, 1] [] [1, 0, 1, 1, 0, 1, 1]
                (eL l_rest) (eR R) rfl rfl (by decide)
          | U0001 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨⟨mergedRunFrames_pushRun (by decide) 3 (mergedRunFrames_tail hmL),
                mrgR_w1_w01_pushW1 hmR, hnRp, validHead_fwdD_pushU1 1 l_rest _⟩, 8,
                progGe2 (by decide) (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le
                    (Nat.le_trans (len_pushRun_ge .W1 0 R) (Nat.le_trans (Nat.le_succ _)
                      (Nat.le_succ _))) hp)), ?_⟩
              dsimp only [mkSys]; simp only [evalCfg_mk]
              rw [eL_f dL l_rest, eL_pushU1 3 l_rest, eR_W1, eR_W01, eR_pushW1 0 R]
              exact chk 8 2 3 [0, 0, 0, 1] [1, 0, 1, 1] [1, 1, 1, 1] [1, 0, 1, 1]
                (eL l_rest) (eR R) rfl rfl (by decide)
          | U1 =>
              dsimp [stepMacro] at hsm
              rcases stepRetCU1_sound dL l_rest R s' hmL hmR hnR hvh hsm with
                ⟨hvs, n, hn2, hdL, hlenR, htr⟩
              refine ⟨hvs, n, progGe2 hn2
                (fun _ => by simp [topFrameBitLen, frameBitLen, specL]; omega)
                (fun hp => False.elim (not_popsTop_of_len_le hlenR hp)), ?_⟩
              simpa only [evalCfg_mk, mkSys] using htr

private theorem stepRetCU1_none_absurd :
    ∀ (dL : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)),
      MergedRunFrames specL ((.U1, dL) :: l_rest) →
      stepRetCU1 dL l_rest R = none → False
  | 1, _, _, _, hsm => nomatch hsm
  | 0, [], _, _, hsm => nomatch hsm
  | 0, (.U1, _) :: _, _, hmL, _ => hmL.2.1 (by decide) rfl
  | 0, (.U01, _) :: _, _, _, hsm => nomatch hsm
  | 0, (.U001, _) :: _, _, _, hsm => nomatch hsm
  | 0, (.U0001, _) :: _, _, _, hsm => nomatch hsm
  | d + 2, l_rest, R, hmL, hsm => by
      have hmL' : MergedRunFrames specL ((.U1, d) :: l_rest) := by
        cases l_rest with
        | nil => exact (fun hs => nomatch hs)
        | cons _ _ => exact ⟨(fun hs => nomatch hs), hmL.2.1, hmL.2.2⟩
      exact stepRetCU1_none_absurd d l_rest (pushW01 0 R) hmL' hsm

private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s)
    (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
        ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, rL, rR, L, R⟩; rcases hv with ⟨hmL, hmR, hnR, hvh⟩
  cases m with
  | FwdD =>
      cases R with
      | nil => nomatch hsm
      | cons fR r_rest =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | W01 => nomatch hsm
          | W001 =>
              cases r_rest with
              | nil =>
                  simp only [evalCfg_mk]; rw [eR_f dR []]
                  exact ⟨3, ([0, 0, 1] +> eL L) {{5}}> ([] +> default), by decide, by decide,
                    chkR 3 3 5 [] [0, 0, 1] [0, 0, 1] [] (eL L) rfl rfl (by decide),
                    by simp [step, target_tm]⟩
              | cons f₂ r₂ =>
                  rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                  | W01 =>
                      simp only [evalCfg_mk]; rw [eR_f dR, eR_w01_peel d₂ r₂]
                      exact ⟨3, ([0, 0, 1] +> eL L) {{5}}> ([0, 1] +> eR (peelW01 d₂ r₂)),
                        by decide, by decide,
                        chk 3 3 5 [] [0, 0, 1, 0, 1] [0, 0, 1] [0, 1]
                          (eL L) (eR (peelW01 d₂ r₂)) rfl rfl (by decide),
                        by simp [step, target_tm]⟩
                  | W001 =>
                      simp only [evalCfg_mk]; rw [eR_f dR, eR_f d₂ r₂]
                      exact ⟨3, ([0, 0, 1] +> eL L) {{5}}> ([0, 0, 1] +> eR r₂),
                        by decide, by decide,
                        chk 3 3 5 [] [0, 0, 1, 0, 0, 1] [0, 0, 1] [0, 0, 1]
                          (eL L) (eR r₂) rfl rfl (by decide),
                        by simp [step, target_tm]⟩
                  | W1 =>
                      cases d₂ with
                      | succ _ => nomatch hsm
                      | zero =>
                          cases r₂ with
                          | nil => nomatch hsm
                          | cons f₃ r₃ =>
                              rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                              | W1 =>
                                  exact False.elim ((mergedRunFrames_tail hmR).2.1 (by decide) rfl)
                              | W001 => nomatch hsm
                              | W01 =>
                                  cases d₃ with
                                  | succ _ => nomatch hsm
                                  | zero =>
                                      cases r₃ with
                                      | nil => nomatch hsm
                                      | cons f₄ r₄ =>
                                          rcases f₄ with ⟨t₄, d₄⟩; cases t₄ with
                                          | W1 | W001 => nomatch hsm
                                          | W01 =>
                                              exact False.elim ((mergedRunFrames_tail
                                                (mergedRunFrames_tail hmR)).2.1 (by decide) rfl)
          | W1 =>
              cases L with
              | nil => exact False.elim hvh
              | cons fL l_rest =>
                  rcases fL with ⟨tL, dL⟩; cases tL with
                  | U01 | U001 | U0001 => exact False.elim hvh
                  | U1 =>
                      cases dL with
                      | zero =>
                          cases dR with
                          | succ dR' =>
                              cases l_rest with
                              | nil => nomatch hsm
                              | cons fL₂ l₂ =>
                                  rcases fL₂ with ⟨tL₂, _⟩; cases tL₂ with
                                  | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                                  | U01 => exact False.elim hvh.1
                                  | U001 | U0001 => nomatch hsm
                          | zero =>
                              cases r_rest with
                              | nil =>
                                  cases l_rest with
                                  | nil => nomatch hsm
                                  | cons fL₂ _ =>
                                      rcases fL₂ with ⟨tL₂, _⟩; cases tL₂ with
                                      | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                                      | U01 => exact False.elim hvh.1
                                      | U001 | U0001 => nomatch hsm
                              | cons fR₂ r₂ =>
                                  rcases fR₂ with ⟨tR₂, _⟩; cases tR₂ with
                                  | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                                  | W001 => exact False.elim hvh.2
                                  | W01 =>
                                      cases l_rest with
                                      | nil => nomatch hsm
                                      | cons fL₂ _ =>
                                          rcases fL₂ with ⟨tL₂, _⟩; cases tL₂ with
                                          | U1 => exact False.elim (hmL.2.1 (by decide) rfl)
                                          | U01 => exact False.elim hvh.1
                                          | U001 | U0001 => nomatch hsm
                      | succ dL₁ =>
                          cases dL₁ with
                          | zero => exact False.elim hvh
                          | succ dL' =>
                              cases dR with
                              | zero => nomatch hsm
                              | succ dR₁ =>
                                  cases dR₁ with
                                  | succ _ => nomatch hsm
                                  | zero =>
                                      cases r_rest with
                                      | nil => nomatch hsm
                                      | cons fR₂ _ =>
                                          rcases fR₂ with ⟨tR₂, _⟩; cases tR₂ with
                                          | W1 => exact False.elim (hmR.2.1 (by decide) rfl)
                                          | W001 => exact False.elim hnR.1
                                          | W01 => nomatch hsm
  | SweepB =>
      cases L with
      | nil => nomatch hsm
      | cons fL l_rest =>
          rcases fL with ⟨tL, _⟩; cases tL with
          | U1 | U001 | U0001 => nomatch hsm
          | U01 =>
              cases R with
              | cons fR _ =>
                  rcases fR with ⟨tR, _⟩; cases tR with
                  | W1 => nomatch hsm
                  | W001 => exact False.elim hvh.1
                  | W01 =>
                      cases l_rest with
                      | nil => nomatch hsm
                      | cons f₂ l₂ =>
                          rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                          | U01 | U001 | U0001 => nomatch hsm
                          | U1 =>
                              cases d₂ with
                              | succ _ => nomatch hsm
                              | zero =>
                                  cases l₂ with
                                  | nil => nomatch hsm
                                  | cons f₃ _ =>
                                      rcases f₃ with ⟨t₃, _⟩; cases t₃ with
                                      | U1 =>
                                          exact False.elim ((mergedRunFrames_tail hmL).2.1 (by
                                            decide) rfl)
                                      | U01 | U001 | U0001 => nomatch hsm
              | nil =>
                  cases l_rest with
                  | nil => nomatch hsm
                  | cons f₂ l₂ =>
                      rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                      | U01 | U001 | U0001 => nomatch hsm
                      | U1 =>
                          cases d₂ with
                          | succ _ => nomatch hsm
                          | zero =>
                              cases l₂ with
                              | nil => nomatch hsm
                              | cons f₃ _ =>
                                  rcases f₃ with ⟨t₃, _⟩; cases t₃ with
                                  | U1 =>
                                      exact False.elim ((mergedRunFrames_tail hmL).2.1 (by
                                        decide) rfl)
                                  | U01 | U001 | U0001 => nomatch hsm
  | RetC =>
      cases L with
      | nil => nomatch hsm
      | cons fL l_rest =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | U01 | U001 | U0001 => nomatch hsm
          | U1 => exact False.elim (stepRetCU1_none_absurd dL l_rest R hmL hsm)

private theorem valid_depth : ∀ D : ℕ, MergedRunFrames specL (List.replicate D (.U01, 0))
  | 0 => trivial
  | 1 => fun _ => rfl
  | D + 2 => mergedRunFrames_cons_fixed rfl (valid_depth (D + 1))

private theorem anchoredL_all (L : List (TokL × ℕ)) : AnchoredFrames specL L :=
  anchoredFrames_of_all_nonzero specL (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) L

private theorem anchoredR_all (R : List (TokR × ℕ)) : AnchoredFrames specR R :=
  anchoredFrames_of_all_nonzero specR (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) R

private def s₀ : Sys := mkSys .FwdD [(.U1, 0)] [(.W01, 0), (.W1, 0)]
private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private theorem iterChunk {m n : ℕ} {s s₁ s₂ : Sys}
    (h₁ : iterWordMacro stepMacro m s = some s₁)
    (h₂ : iterWordMacro stepMacro n s₁ = some s₂) :
    iterWordMacro stepMacro (m + n) s = some s₂ := by
  rw [iterWordMacro_add, h₁, Option.bind_some, h₂]

private def s71 : Sys := mkSys .RetC [(.U1, 0)] [(.W001, 0), (.W1, 0), (.W01, 0), (.W1, 0),
    (.W01, 1), (.W1, 0), (.W01, 1)]
private def s124 : Sys := mkSys .FwdD [(.U1, 9), (.U001, 0), (.U001, 0), (.U1, 3), (.U001, 0),
    (.U001, 0), (.U001, 0)] [(.W1, 2)]
private def s200 : Sys := mkSys .FwdD [(.U1, 2)] [(.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0),
    (.W1, 0), (.W01, 2), (.W1, 0), (.W01, 3), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 1), (.W1, 0),
      (.W01, 1), (.W1, 0)]
private def s280 : Sys := mkSys .FwdD [(.U1, 3), (.U01, 0), (.U1, 3), (.U001, 0), (.U001, 0),
    (.U001, 0)] [(.W1, 11), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 4), (.W1, 0)]
private def s360 : Sys := mkSys .SweepB [(.U1, 12), (.U001, 0), (.U01, 0), (.U001, 0), (.U1, 3),
    (.U001, 0), (.U1, 7), (.U001, 0), (.U1, 5), (.U001, 0), (.U1, 1), (.U001, 0),
      (.U001, 0)] [(.W1, 1)]
private def s440 : Sys := mkSys .SweepB [(.U1, 0), (.U001, 0), (.U1, 6), (.U001, 0), (.U1, 3),
    (.U001, 0), (.U001, 0), (.U001, 0)] [(.W01, 7), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 1),
      (.W1, 0), (.W01, 1), (.W1, 5)]
private def s467 : Sys := mkSys .FwdD [(.U1, 2)] [(.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0),
    (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 2), (.W1, 0), (.W01, 4), (.W1, 0),
      (.W01, 7), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 1), (.W1, 0), (.W01, 1), (.W1, 2)]
private def s540 : Sys := mkSys .RetC [(.U1, 3), (.U001, 0), (.U01, 0), (.U001, 0), (.U1, 13),
    (.U001, 0), (.U1, 7), (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0), (.U001, 0), (.U001, 0)] [(.W01, 0), (.W1, 0)]
private def s583 : Sys := mkSys .FwdD [(.U1, 0), (.U001, 0), (.U01, 0), (.U01, 0), (.U1, 7),
    (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0)] [(.W01, 10), (.W1, 0), (.W01, 1), (.W1, 6)]
private def s589 : Sys := mkSys .RetC [(.U1, 19), (.U001, 0), (.U01, 0), (.U01, 0), (.U1, 7),
    (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0)] [(.W01, 0), (.W1, 0), (.W01, 1), (.W1, 3)]
private def s660 : Sys := mkSys .FwdD [(.U1, 0), (.U001, 0), (.U001, 0)] [(.W01, 0), (.W1, 0),
    (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0),
      (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 2), (.W1, 0),
        (.W01, 3), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 0), (.W1, 0), (.W01, 10), (.W1, 0),
          (.W01, 1), (.W1, 0)]
private def s737 : Sys := mkSys .FwdD [(.U1, 0), (.U001, 0), (.U1, 3), (.U001, 0), (.U01, 0),
    (.U1, 5), (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
        (.U001, 0)] [(.W01, 12), (.W1, 0), (.W01, 1)]
private def s748 : Sys := mkSys .FwdD [(.U1, 0), (.U001, 0), (.U01, 0), (.U1, 3), (.U001, 0),
    (.U01, 0), (.U1, 5), (.U001, 0), (.U1, 3), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
      (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0), (.U001, 0),
        (.U001, 0)] [(.W01, 13), (.W1, 3)]

private theorem r71 : iterWordMacro stepMacro 71 s₀ = some s71 := rfl
private theorem r124 : iterWordMacro stepMacro 124 s₀ = some s124 := iterChunk (n := 53) r71 rfl
private theorem r200 : iterWordMacro stepMacro 200 s₀ = some s200 := iterChunk (n := 76) r124 rfl
private theorem r280 : iterWordMacro stepMacro 280 s₀ = some s280 := iterChunk (n := 80) r200 rfl
private theorem r360 : iterWordMacro stepMacro 360 s₀ = some s360 := iterChunk (n := 80) r280 rfl
private theorem r440 : iterWordMacro stepMacro 440 s₀ = some s440 := iterChunk (n := 80) r360 rfl
private theorem r467 : iterWordMacro stepMacro 467 s₀ = some s467 := iterChunk (n := 27) r440 rfl
private theorem r540 : iterWordMacro stepMacro 540 s₀ = some s540 := iterChunk (n := 73) r467 rfl
private theorem r583 : iterWordMacro stepMacro 583 s₀ = some s583 := iterChunk (n := 43) r540 rfl
private theorem r589 : iterWordMacro stepMacro 589 s₀ = some s589 := iterChunk (n := 6) r583 rfl
private theorem r660 : iterWordMacro stepMacro 660 s₀ = some s660 := iterChunk (n := 71) r589 rfl
private theorem r737 : iterWordMacro stepMacro 737 s₀ = some s737 := iterChunk (n := 77) r660 rfl
private theorem r748 : iterWordMacro stepMacro 748 s₀ = some s748 := iterChunk (n := 11) r737 rfl

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.FwdD, .SweepB, .RetC], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.U1, .U01, .U001, .U0001], [.W1, .W01, .W001],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .U1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .U01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .U001 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .U0001 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩),
      (fun t => match t with
        | .W1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .W01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .W001 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩)⟩,
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, anchoredL_all s.L, anchoredR_all s.R⟩),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.U1, .U01, .U001, .U0001] 4
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.W1, .W01, .W001] 3
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨fun D => mkSys .SweepB (List.replicate D (.U01, 0)) [],
      fun D => ⟨⟨valid_depth D, trivial, trivial, trivial, trivial⟩, by simp⟩⟩,
    ⟨s₀, ⟨(fun hs => nomatch hs), ⟨(fun hs => nomatch hs), (fun _ h => nomatch h),
      (fun hs => nomatch hs)⟩,
      trivial, trivial, trivial⟩,
    by decide,
    ⟨8, by decide, chkLR 8 0 3 [] [] [1] [0, 1, 1] rfl rfl (by decide)⟩,
    ⟨124, 467, s124, s467, by decide, by decide, by decide, r124, r467,
      by decide, by decide, by decide, by decide⟩,
    ⟨737, 748, 26, 28, s737, iterVal 1 s737, s748, iterVal 1 s748,
      by decide, by decide, by decide, by decide, by decide, r737, rfl, r748, rfl,
      Or.inr ⟨fin0_eq _, ⟨(.W01, 12), rfl⟩, by decide⟩,
      Or.inr ⟨fin0_eq _, ⟨(.W01, 13), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨589, s589, iterVal 1 s589, by decide, by decide, r589, rfl,
      fin0_eq _, ⟨(.U1, 19), rfl⟩, by decide⟩),
    (fun _ => ⟨583, s583, iterVal 1 s583, by decide, by decide, r583, rfl,
      fin0_eq _, ⟨(.W01, 10), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .FwdD => ⟨0, s₀, by decide, rfl, rfl⟩
      | .SweepB => ⟨3, iterVal 3 s₀, by decide, rfl, rfl⟩
      | .RetC => ⟨6, iterVal 6 s₀, by decide, rfl, rfl⟩),
    (fun t => match t with
      | .U1 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .U001 => ⟨2, iterVal 2 s₀, 0, by decide, rfl, by decide⟩
      | .U0001 => ⟨38, iterVal 38 s₀, 0, by decide, rfl, by decide⟩
      | .U01 => ⟨40, iterVal 40 s₀, 0, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .W01 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .W1 => ⟨0, s₀, 0, by decide, rfl, by decide⟩
      | .W001 => ⟨71, s71, 0, by decide, r71, by decide⟩),
    Or.inl ⟨.U1, fun d => mkSys .SweepB [(.U1, d)] [], by decide,
      ⟨1, iterVal 1 s₀, 2, by decide, rfl, by decide, by decide⟩,
      fun d => ⟨⟨(fun hs => nomatch hs), trivial, trivial, trivial, trivial⟩,
        ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .SweepB [] [(.W1, d)], rfl, ⟨(.U1, d), rfl⟩, by
          simp [topFrameBitLen, totalSystemBitLen, stackBitLen,
            frameBitLen, regsBitLenAux, specL, specR]⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_HHH0RC
