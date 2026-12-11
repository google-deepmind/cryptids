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
# Busy Beaver Holdout `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

private inductive WordMode where
  | FwdA
  | ModeB
  | SweepD
  deriving DecidableEq

private inductive TokL where
  | L1
  | L01
  | L001
  deriving DecidableEq

private inductive TokR where
  | R1
  | R01
  | R001
  | R0001
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L001 => [0, 0, 1]
  stride
    | .L1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R1 => [1]
    | .R01 => [0, 1]
    | .R001 => [0, 0, 1]
    | .R0001 => [0, 0, 0, 1]
  stride
    | .R1 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .FwdA => 0
  | .ModeB => 1
  | .SweepD => 3

private def vL : WordMode → HalfTapeView (Fin 2)
  | .SweepD => .id []
  | _ => .id [0]

private def vR : WordMode → HalfTapeView (Fin 2)
  | .SweepD => .id [1]
  | _ => .id []

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  (applyView (vL s.mode) (encHalf specL s.regsL s.L)) {{qMode s.mode}}>
    (applyView (vR s.mode) (encHalf specR s.regsR s.R))

private abbrev pushL1 (k : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .L1 k L
private abbrev pushR1 (k : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .R1 k R
private def consume0R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R01, _) :: rr => pushR1 0 rr
  | (.R001, _) :: rr => (.R01, 0) :: rr
  | (.R0001, _) :: rr => (.R001, 0) :: rr
  | R => R

private def consume00R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R001, _) :: rr => pushR1 0 rr
  | (.R0001, _) :: rr => (.R01, 0) :: rr
  | R => R

private def peelL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L1, d) :: rest

private def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .SweepD =>
      match s.L with
      | [] => some (mkSys .ModeB [(.L1, 0)] s.R)
      | (.L1, d) :: lr => some (mkSys .SweepD lr (pushR1 d s.R))
      | (.L01, _) :: lr => some (mkSys .ModeB (pushL1 1 lr) s.R)
      | (.L001, _) :: lr => some (mkSys .ModeB ((.L1, 0) :: (.L01, 0) :: lr) s.R)
  | .FwdA =>
      match s.R with
      | (.R1, dR) :: rr => some (mkSys .FwdA (pushL1 dR s.L) rr)
      | (.R01, _) :: rr =>
          match s.L with
          | [] => none
          | (.L1, d) :: lr => some (mkSys .FwdA ((.L1, 0) :: (.L01, 0) :: peelL1 d lr) rr)
          | (.L01, _) :: lr => some (mkSys .FwdA ((.L1, 0) :: (.L001, 0) :: lr) rr)
          | (.L001, _) :: _ => none
      | _ => some (mkSys .ModeB (pushL1 1 s.L) (consume00R s.R))
  | .ModeB =>
      match s.L with
      | (.L1, dL) :: lr =>
          match s.R with
          | (.R1, dR) :: rr =>
              let base := (.L01, 0) :: peelL1 dL lr
              some (mkSys .FwdA (peelL1 dR base) rr)
          | _ =>
              match dL with
              | 0 => none
              | 1 =>
                  let cR := consume0R s.R
                  match lr with
                  | [] => some (mkSys .ModeB [(.L1, 3)] cR)
                  | (.L01, _) :: lr₂ => some (mkSys .ModeB (pushL1 4 lr₂) cR)
                  | (.L001, _) :: lr₂ => some (mkSys .ModeB ((.L1, 3) :: (.L01, 0) :: lr₂) cR)
                  | (.L1, _) :: _ => none
              | 2 => some (mkSys .SweepD lr ((.R0001, 0) :: consume0R s.R))
              | k + 3 => some (mkSys .SweepD lr ((.R1, k) :: (.R0001, 0) :: consume0R s.R))
      | _ => none
private def headL1 : List (TokL × ℕ) → Bool
  | (.L1, _) :: _ => true
  | _ => false

private def headL01 : List (TokL × ℕ) → Bool
  | (.L01, _) :: _ => true
  | _ => false

private def headL001 : List (TokL × ℕ) → Bool
  | (.L001, _) :: _ => true
  | _ => false

private def headNotL001 : List (TokL × ℕ) → Bool
  | (.L001, _) :: _ => false
  | _ => true

private def isSingleL01 : List (TokL × ℕ) → Bool
  | [(.L01, _)] => true
  | _ => false

private def isDoubleL01 : List (TokL × ℕ) → Bool
  | (.L01, _) :: (.L01, _) :: _ => true
  | _ => false

private def reachesL12 : List (TokL × ℕ) → Bool
  | (.L01, _) :: (.L1, 2) :: (.L001, _) :: _ => true
  | (.L01, _) :: (.L1, 0) :: rest => reachesL12 rest
  | _ => false

private def reachesL12Tail : List (TokL × ℕ) → Bool
  | (.L1, 2) :: (.L001, _) :: _ => true
  | (.L1, 0) :: rest => reachesL12 rest
  | _ => false

private def reachesEndL12 : List (TokL × ℕ) → Bool
  | [(.L01, _), (.L1, 2)] => true
  | (.L01, _) :: (.L1, 0) :: rest => reachesEndL12 rest
  | _ => false

private def strictL2 : List (TokL × ℕ) → Bool
  | [] => true
  | (.L1, d) :: rest =>
      (match rest with
       | (.L1, _) :: _ => false
       | (.L001, _) :: _ => decide (2 ≤ d)
       | _ => true) && strictL2 rest
  | (.L01, _) :: rest => headL1 rest && strictL2 rest
  | (.L001, _) :: rest => headL1 rest && !reachesL12Tail rest && strictL2 rest

private def goodLTop2 : List (TokL × ℕ) → Bool
  | [(.L01, _)] => true
  | [(.L1, _), (.L01, _)] => true
  | (.L01, _) :: (.L01, d) :: rest => !reachesL12Tail rest && strictL2 ((.L01, d) :: rest)
  | (.L1, _) :: (.L01, _) :: (.L01, d) :: rest =>
      !reachesL12Tail rest && strictL2 ((.L01, d) :: rest)
  | L => strictL2 L

private def cleanHaltL : List (TokL × ℕ) → Bool
  | [] => true
  | (.L001, _) :: _ => true
  | [(.L01, _)] => true
  | (.L01, _) :: (.L001, _) :: _ => true
  | _ => false

private def headR1 : List (TokR × ℕ) → Bool
  | (.R1, _) :: _ => true
  | _ => false

private def headNotR01 : List (TokR × ℕ) → Bool
  | (.R01, _) :: _ => false
  | _ => true

private def startsR0001R01 : List (TokR × ℕ) → Bool
  | (.R0001, _) :: (.R01, _) :: _ => true
  | _ => false

private def startsR1_0_R0001 : List (TokR × ℕ) → Bool
  | (.R1, 0) :: (.R0001, _) :: _ => true
  | _ => false

private def startsR1_1_R0001 : List (TokR × ℕ) → Bool
  | (.R1, 1) :: (.R0001, _) :: _ => true
  | _ => false

private def pureR : List (TokR × ℕ) → Bool
  | [] => true
  | (.R1, _) :: r => pureR r
  | (.R001, _) :: r => pureR r
  | _ => false
private def isR01_R1_1 : List (TokR × ℕ) → Bool
  | [(.R01, _), (.R1, 1)] => true
  | _ => false

private def isR0001_R1_1 : List (TokR × ℕ) → Bool
  | [(.R0001, _), (.R1, 1)] => true
  | _ => false

private def isSingleR1_0 : List (TokR × ℕ) → Bool
  | [(.R1, 0)] => true
  | _ => false

private def isSingleR1_1 : List (TokR × ℕ) → Bool
  | [(.R1, 1)] => true
  | _ => false

private def isR001Star_R1_0 : List (TokR × ℕ) → Bool
  | [(.R1, 0)] => true
  | (.R001, _) :: rt => isR001Star_R1_0 rt
  | _ => false

private def isR001s_R1_0 : List (TokR × ℕ) → Bool
  | (.R001, _) :: rt => isR001Star_R1_0 rt
  | _ => false

private def isR01_R1_0_R001s : List (TokR × ℕ) → Bool
  | (.R01, _) :: (.R1, 0) :: rt => isR001s_R1_0 rt
  | _ => false

private def startsR001_R1_0_R001s : List (TokR × ℕ) → Bool
  | (.R001, _) :: (.R1, 0) :: rt => isR001s_R1_0 rt
  | _ => false

private def goodRTail : List (TokR × ℕ) → Bool
  | [] => true
  | (.R0001, _) :: _ => false
  | R => !isR01_R1_1 R &&
      match R with
      | (.R01, _) :: rest => headR1 rest && pureR rest
      | _ :: rest => pureR rest
      | [] => true

private def goodRD : List (TokR × ℕ) → Bool
  | (.R0001, _) :: rt => !isR01_R1_0_R001s rt && goodRTail rt
  | (.R1, 0) :: (.R0001, _) :: rt => !isR01_R1_0_R001s rt && goodRTail rt
  | (.R1, _ + 1) :: (.R0001, _) :: rt => pureR rt
  | _ => false

private def goodRA : List (TokR × ℕ) → Bool
  | [] => true
  | (.R0001, _) :: rt => !isR01_R1_0_R001s rt && goodRTail rt
  | (.R1, _) :: (.R0001, _) :: rt => pureR rt
  | R => goodRTail R

private def goodRB : List (TokR × ℕ) → Bool
  | [] => true
  | (.R1, 0) :: rr => goodRA rr
  | (.R1, _ + 1) :: rr => headNotR01 rr && !startsR0001R01 rr && goodRA rr
  | (.R01, _) :: rr => goodRTail rr
  | (.R001, _) :: rr => headR1 rr && !isSingleR1_1 rr && pureR rr
  | (.R0001, _) :: rr => pureR rr

private def badFinFwdA : List (TokL × ℕ) → List (TokR × ℕ) → Bool
  | [(.L1, 0)], [(.R1, 1), (.R0001, _)] => true
  | [(.L1, 0)], [(.R001, _), (.R1, 2)] => true
  | [(.L1, 0), (.L01, _)], (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 1)], [(.R1, 0), (.R0001, _)] => true
  | [(.L1, 2)], [(.R0001, _)] => true
  | [(.L1, 2), (.L01, _), (.L1, 1)], [] => true
  | [(.L01, _), (.L1, 1)], [(.R1, 2)] => true
  | [(.L1, 0), (.L01, _), (.L1, 1)], [(.R1, 1)] => true
  | [(.L1, 1), (.L01, _), (.L1, 1)], [(.R1, 0)] => true
  | (.L1, 0) :: lr, [(.R0001, _)] => reachesEndL12 lr
  | L, [(.R1, 0), (.R0001, _)] => reachesEndL12 L
  | _, _ => false

private def badFinModeB : List (TokL × ℕ) → List (TokR × ℕ) → Bool
  | [(.L1, 0)], (.R1, 1) :: (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 2)], [(.R1, 3)] => true
  | [(.L1, 2), (.L01, _)], (.R01, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 4)], [(.R01, _)] => true
  | [(.L1, 4)], (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 1)], (.R0001, _) :: (.R1, 0) :: rt => isR001s_R1_0 rt
  | [(.L1, 3)], [(.R1, 1), (.R0001, _)] => true
  | [(.L1, 4), (.L01, _), (.L1, 1)], [] => true
  | (.L1, 1) :: lr, [(.R1, 1), (.R0001, _)] => reachesEndL12 lr
  | (.L1, 4) :: (.L01, _) :: lr, [] => reachesEndL12 lr
  | (.L1, 2) :: lr, [(.R01, _)] => reachesEndL12 lr
  | (.L1, 2) :: lr, (.R0001, _) :: rt => reachesEndL12 lr && isR001Star_R1_0 rt
  | _, _ => false

private def badFinSweepD : List (TokL × ℕ) → List (TokR × ℕ) → Bool
  | [], (.R1, 1) :: (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 0)], (.R1, 0) :: (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L1, 1)], (.R0001, _) :: rt => isR001Star_R1_0 rt
  | [(.L01, _)], (.R0001, _) :: (.R1, 0) :: rt => isR001s_R1_0 rt
  | [(.L01, _), (.L1, 1)], [(.R1, 1), (.R0001, _)] => true
  | [(.L1, 0), (.L01, _), (.L1, 1)], [(.R1, 0), (.R0001, _)] => true
  | [(.L1, 1), (.L01, _), (.L1, 1)], [(.R0001, _)] => true
  | (.L1, 0) :: (.L01, _) :: lr, [(.R1, 0), (.R0001, _)] => reachesEndL12 lr
  | (.L1, 1) :: (.L01, _) :: lr, [(.R0001, _)] => reachesEndL12 lr
  | (.L01, _) :: lr, [(.R1, 1), (.R0001, _)] => reachesEndL12 lr
  | L, (.R0001, _) :: rt => reachesEndL12 L && isR001Star_R1_0 rt
  | _, _ => false

private def isBadFin : WordMode → List (TokL × ℕ) → List (TokR × ℕ) → Bool
  | .FwdA, L, R => badFinFwdA L R
  | .ModeB, L, R => badFinModeB L R
  | .SweepD, L, R => badFinSweepD L R
private def headR0001 : List (TokR × ℕ) → Bool
  | (.R0001, _) :: _ => true
  | _ => false

private def headR01 : List (TokR × ℕ) → Bool
  | (.R01, _) :: _ => true
  | _ => false

private def headR001 : List (TokR × ℕ) → Bool
  | (.R001, _) :: _ => true
  | _ => false

private def startsR01R01 : List (TokR × ℕ) → Bool
  | (.R01, _) :: (.R01, _) :: _ => true
  | _ => false

private def startsR1_0_bad : List (TokR × ℕ) → Bool
  | (.R1, 0) :: rt => isR01_R1_0_R001s rt
  | _ => false

private def startsR01_bad : List (TokR × ℕ) → Bool
  | (.R01, _) :: rt => isR01_R1_0_R001s rt
  | _ => false

private def startsR0001_bad : List (TokR × ℕ) → Bool
  | (.R0001, _) :: rt => isR01_R1_0_R001s rt
  | _ => false

private def startsR1_0_R01_or_R001s : List (TokR × ℕ) → Bool
  | (.R1, 0) :: rt => headR01 rt || isR001s_R1_0 rt
  | _ => false

private def startsR1_0_R001s : List (TokR × ℕ) → Bool
  | (.R1, 0) :: rt => isR001s_R1_0 rt
  | _ => false

private def validSweepD (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  goodRD R && !(isDoubleL01 L && !headR1 R) &&
  match L with
  | (.L1, d) :: lr =>
      !(startsR0001R01 R && decide (d ≠ 0)) &&
      !(headR1 R && startsR0001R01 R.tail) &&
      !(isDoubleL01 lr && decide (d = 0) && headR0001 R) &&
      !(headL001 lr && ((decide (d = 0) && startsR1_0_R0001 R) || (decide (d = 1) && !headR1 R))) &&
      goodLTop2 lr
  | _ =>
      goodLTop2 L && !startsR0001R01 R &&
      match L with
      | (.L001, _) :: _ => headR1 R && !startsR1_1_R0001 R
      | (.L01, _) :: lr =>
          !(reachesL12 L && !headR1 R) &&
          if !headL1 lr then
            !isR0001_R1_1 R && (!headR0001 R || headR1 R.tail)
          else true
      | _ => true
private def validModeB (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  goodLTop2 L && goodRB R &&
  match L with
  | (.L1, dL) :: lr =>
      (if headL001 lr then decide (3 ≤ dL) && !(decide (dL = 4) && !headR1 R) else true) &&
      !(startsR01R01 R && decide (dL ≠ 1)) &&
      !(headR001 R && decide (3 < dL)) &&
      !(decide (dL = 1) && headR0001 R &&
        (!headR1 R.tail || isR0001_R1_1 R || headL01 lr)) &&
      !(headR1 R && (isSingleL01 lr || (decide (1 ≤ dL) && isDoubleL01 lr))) &&
      !(decide (1 ≤ dL) && startsR1_0_bad R) &&
      !(decide (dL = 1) && startsR01_bad R) &&
      !(decide (2 ≤ dL) && startsR001_R1_0_R001s R) &&
      !(((decide (dL = 3) && headL001 lr) || (decide (dL = 1) && reachesL12 lr)) &&
        (isSingleR1_1 R || startsR1_1_R0001 R || startsR1_0_R01_or_R001s R)) &&
      match dL with
      | 0 =>
          !reachesL12 lr && !(decide (lr ≠ []) && startsR1_1_R0001 R) && goodRD R &&
          if headR1 R then strictL2 lr else cleanHaltL lr
      | 1 => if isDoubleL01 lr then headR01 R else true
      | 2 =>
          if !headR1 R then
            !reachesL12 lr && !headR001 R && !isDoubleL01 lr &&
              (if isSingleL01 lr then headR01 R else true)
          else true
      | _ + 3 => true
  | _ => false

private def headR1_and_R0001_second : List (TokR × ℕ) → Bool
  | (.R1, _) :: (.R0001, _) :: _ => true
  | _ => false

private def validFwdA (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  goodRA R && headNotL001 L &&
  match L with
  | [] => false
  | (t0, d0) :: lr =>
      !(startsR0001R01 R && decide (t0 ≠ .L01)) &&
      if headR01 R then
        match t0 with
        | .L01 => headL1 lr && strictL2 L && !reachesL12 L && !isR01_R1_0_R001s R
        | .L1 =>
            strictL2 L && decide (1 ≤ d0) && (decide (3 ≤ d0) || headNotL001 lr) &&
            !(decide (d0 = 1) && reachesL12 lr &&
              (isSingleR1_0 R.tail || startsR1_0_R0001 R.tail || isR001s_R1_0 R.tail))
        | .L001 => false
      else
        !(decide (t0 = .L01) && startsR0001_bad R) &&
        !(decide (t0 = .L01) && reachesL12 L &&
          (isSingleR1_0 R || startsR1_0_R0001 R || isR001s_R1_0 R)) &&
        !(decide (t0 = .L1) && decide (d0 = 0) && reachesL12 lr &&
          (decide (R = []) || headR0001 R)) &&
        if isSingleL01 L || (decide (t0 = .L1) && isSingleL01 lr) then
          headR0001 R
        else
          match t0 with
          | .L1 =>
              goodLTop2 lr && !isSingleL01 lr &&
              if isDoubleL01 lr then
                if d0 = 0 then headR1_and_R0001_second R
                else headR0001 R || headR1_and_R0001_second R
              else if headL001 lr then
                match d0 with
                | 0 => headR1 R && !isSingleR1_1 R && !startsR1_1_R0001 R && !startsR1_0_R001s R
                | 1 => !isSingleR1_0 R && !startsR1_0_R0001 R && !isR001s_R1_0 R
                | 2 => decide (R ≠ []) && !headR0001 R
                | _ + 3 => true
              else true
          | .L01 => goodLTop2 L && (if !headL1 lr then headR0001 R else true)
          | .L001 => false

private def noAdjL1 : List (TokL × ℕ) → Bool
  | (.L1, _) :: (.L1, _) :: _ => false
  | _ :: rest => noAdjL1 rest
  | [] => true

private def noAdjR1 : List (TokR × ℕ) → Bool
  | (.R1, _) :: (.R1, _) :: _ => false
  | _ :: rest => noAdjR1 rest
  | [] => true

private def validMode (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Bool :=
  noAdjL1 L && noAdjR1 R && !isBadFin m L R &&
  match m with
  | .SweepD => validSweepD L R
  | .ModeB => validModeB L R
  | .FwdA => validFwdA L R

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧ validMode s.mode s.L s.R = true
private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

private theorem evalCfg_SweepD (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.SweepD, rL, rR, L, R⟩ = ([] +> eL L) {{3}}> ([1] +> eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_FwdA (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.FwdA, rL, rR, L, R⟩ = ([0] +> eL L) {{0}}> ([] +> eR R) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem evalCfg_ModeB (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨.ModeB, rL, rR, L, R⟩ = ([0] +> eL L) {{1}}> ([] +> eR R) := by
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
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r))
    (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq false false n q q' ls rs ls' rs' l r (fun h => nomatch h) (fun h => nomatch h) h₁ h₂ hc

private theorem chkL {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (r : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r))
    (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) :
    c₁ [target_tm]⊢^{n} c₂ :=
  chk_eq true false n q q' ls rs ls' rs' default r (fun _ => rfl) (fun h => nomatch h) h₁ h₂ hc

private theorem chkR {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6)
    (ls rs ls' rs' : List (Fin 2)) (l : ListBlank (Fin 2))
    (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default))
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

private theorem eL_L1 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.L1, d) :: L) = (([1] : List (Fin 2)) ^ (d + 1)) +> eL L := by
  rw [eL, encHalf_cons, show specL.stride .L1 = 1 from rfl,
    show specL.word .L1 = [1] from rfl, show specL.offset .L1 = 1 from rfl, Nat.one_mul]

private theorem eR_R1 (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.R1, d) :: R) = (([1] : List (Fin 2)) ^ (d + 1)) +> eR R := by
  rw [eR, encHalf_cons, show specR.stride .R1 = 1 from rfl,
    show specR.word .R1 = [1] from rfl, show specR.offset .R1 = 1 from rfl, Nat.one_mul]

private theorem eL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushL1 n L) = (([1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eR_pushR1 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushR1 n R) = (([1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem eL_peelL1 (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.L1, d) :: L) = [1] +> eL (peelL1 d L) := by
  cases d with
  | zero => rw [peelL1, eL_L1]; rfl
  | succ k => rw [peelL1, eL_L1, eL_L1, Counter.pow_succ_list, append_assoc_blank]

private theorem eR_consume0R {R : List (TokR × ℕ)} (h : headR1 R = false) :
    ([] +> eR R : ListBlank (Fin 2)) = [0] +> eR (consume0R R) := by
  cases R with
  | nil => exact Counter.zero_cons_default.symm
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 => simp [headR1] at h
      | R01 =>
          rw [consume0R, eR_f d rr, eR_pushR1]; dsimp [specR]
          simp [ListBlank.append]
      | R001 => rw [consume0R, eR_f d rr, eR_f 0 rr]; rfl
      | R0001 => rw [consume0R, eR_f d rr, eR_f 0 rr]; rfl

private theorem eR_consume00R {R : List (TokR × ℕ)} (h1 : headR1 R = false)
    (h2 : headR01 R = false) :
    ([] +> eR R : ListBlank (Fin 2)) = [0, 0] +> eR (consume00R R) := by
  cases R with
  | nil =>
      have z : (default : ListBlank (Fin 2)) = [0] +> default := Counter.zero_cons_default.symm
      simp only [consume00R, eR, encHalf_nil, encRegs_zero, specR]
      conv_lhs => rw [show ([] +> default : ListBlank (Fin 2)) = default from rfl, z]
      conv_lhs => rw [z]
      rfl
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 => simp [headR1] at h1
      | R01 => simp [headR01] at h2
      | R001 =>
          rw [consume00R, eR_f d rr, eR_pushR1]; dsimp [specR]
          simp [ListBlank.append]
      | R0001 => rw [consume00R, eR_f d rr, eR_f 0 rr]; rfl
private theorem len_pushRun_ge {Tok : Type*} [DecidableEq Tok] (t : Tok) (k : ℕ) :
    ∀ xs : List (Tok × ℕ), xs.length ≤ (pushRun t k xs).length
  | [] => Nat.zero_le _
  | (t', d) :: rest => by
      change ((t', d) :: rest).length ≤
        (if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest).length
      split <;> simp

private theorem len_peelL1_ge (d : ℕ) (r : List (TokL × ℕ)) : r.length ≤ (peelL1 d r).length := by
  cases d <;> simp [peelL1]

private theorem topBitR_nonR1_le4 {R : List (TokR × ℕ)} (h : headR1 R = false) :
    topFrameBitLen specR R ≤ 4 := by
  cases R with
  | nil => simp [topFrameBitLen]
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 => simp [headR1] at h
      | R01 | R001 | R0001 => simp [topFrameBitLen, frameBitLen, specR]

private theorem not_popsTop_of_len_le {Tok : Type*} {xs xs' : List (Tok × ℕ)}
    (h : xs.length ≤ xs'.length) : ¬ PopsTop xs xs' := by
  rintro ⟨_, rfl⟩; simp at h

private theorem progGe2 {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n)
    (hR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  ⟨by omega, fun _ _ => hn, fun _ _ => hn, hL, hR⟩

private theorem prog_sweepL10 {rL rR : Fin 0 → ℕ} {lr : List (TokL × ℕ)} {R : List (TokR × ℕ)} :
    StrictFrameProgress specL specR ⟨.SweepD, rL, rR, (.L1, 0) :: lr, R⟩
      (mkSys .SweepD lr (pushR1 0 R)) 1 := by
  have hgrowR : stackBitLen specR R ≤ stackBitLen specR (pushR1 0 R) :=
    stackBitLen_pushRun_ge specR rfl rfl 0 R
  refine ⟨le_rfl,
    fun _ h2 => by simp [topFrameBitLen, frameBitLen, specL] at h2,
    fun hdR _ => absurd (preservesOrGrows_of_bitLen_le hgrowR) hdR,
    fun _ => by simp [topFrameBitLen, frameBitLen, specL],
    fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .R1 0 R) hp)⟩

private theorem prog1_modeB_R10 {rL rR : Fin 0 → ℕ} {dL : ℕ} {lr : List (TokL × ℕ)}
    {rr : List (TokR × ℕ)} :
    StrictFrameProgress specL specR ⟨.ModeB, rL, rR, (.L1, dL) :: lr, (.R1, 0) :: rr⟩
      (mkSys .FwdA ((.L01, 0) :: peelL1 dL lr) rr) 1 := by
  have hgrowL : stackBitLen specL ((.L1, dL) :: lr) ≤ stackBitLen specL
    ((.L01, 0) :: peelL1 dL lr) := by
    cases dL with
    | zero => simp [peelL1, stackBitLen, frameBitLen, specL]
    | succ k => simp [peelL1, stackBitLen, frameBitLen, specL]; omega
  have hlenL : ((.L1, dL) :: lr).length ≤ ((.L01, 0) :: peelL1 dL lr).length := by
    have := len_peelL1_ge dL lr; simp; omega
  refine ⟨le_rfl,
    fun hdL _ => absurd (preservesOrGrows_of_bitLen_le hgrowL) hdL,
    fun _ h2 => by simp [topFrameBitLen, frameBitLen, specR] at h2,
    fun hp => False.elim (not_popsTop_of_len_le hlenL hp),
    fun _ => by simp [topFrameBitLen, frameBitLen, specR]⟩
private theorem mrgL_peelL1 {d₀ : ℕ} {rest : List (TokL × ℕ)}
    (h : MergedRunFrames specL ((.L1, d₀) :: rest)) (d : ℕ) :
    MergedRunFrames specL (peelL1 d rest) := by
  cases d with
  | zero => exact mergedRunFrames_tail h
  | succ k =>
      dsimp [peelL1]
      cases rest with
      | nil => exact (fun hs => nomatch hs)
      | cons _ _ => exact ⟨(fun hs => nomatch hs), h.2.1, h.2.2⟩

private theorem mrgL_l1_fixed {t : TokL} {d d' : ℕ} {rest : List (TokL × ℕ)}
    (ht : t ≠ .L1) (hm : MergedRunFrames specL ((t, d') :: rest)) :
    MergedRunFrames specL ((.L1, d) :: (t, d') :: rest) :=
  mergedRunFrames_cons_run (by decide) d (fun _ _ _ heq => by cases heq; exact ht.symm) hm

private theorem mrgR_r1_r0001 {k : ℕ} {rest : List (TokR × ℕ)}
    (hm : MergedRunFrames specR rest) :
    MergedRunFrames specR ((.R1, k) :: (.R0001, 0) :: rest) :=
  mergedRunFrames_cons_run (by decide) k (fun _ _ _ heq => by cases heq; decide)
    (mergedRunFrames_cons_fixed rfl hm)

private theorem mrgR_consume0R {R : List (TokR × ℕ)} (h1 : headR1 R = false)
    (hm : MergedRunFrames specR R) : MergedRunFrames specR (consume0R R) := by
  cases R with
  | nil => trivial
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 => simp [headR1] at h1
      | R01 => exact mergedRunFrames_pushRun (by decide) 0 (mergedRunFrames_tail hm)
      | R001 | R0001 => exact mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail hm)

private theorem mrgR_consume00R {R : List (TokR × ℕ)}
    (h1 : headR1 R = false) (h2 : headR01 R = false)
    (hm : MergedRunFrames specR R) : MergedRunFrames specR (consume00R R) := by
  cases R with
  | nil => trivial
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 => simp [headR1] at h1
      | R01 => simp [headR01] at h2
      | R001 => exact mergedRunFrames_pushRun (by decide) 0 (mergedRunFrames_tail hm)
      | R0001 => exact mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail hm)

private theorem sweepSweepD_L1 (d : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    (evalCfg (mkSys .SweepD ((.L1, d) :: lr) R)) [target_tm]⊢^{d + 1}
      evalCfg (mkSys .SweepD lr (pushR1 d R)) := by
  dsimp only [mkSys]; rw [evalCfg_SweepD, evalCfg_SweepD, eL_L1, eR_pushR1]
  have hw := walkWordLeft (M := target_tm) 1 3 [] [1] [1] [1] (by decide) (d + 1) (eL lr) (eR R)
  rw [Nat.one_mul] at hw
  exact hw

private theorem sweepFwdA_R1 (L : List (TokL × ℕ)) (dR : ℕ) (rr : List (TokR × ℕ)) :
    (evalCfg (mkSys .FwdA L ((.R1, dR) :: rr))) [target_tm]⊢^{3 * (dR + 1)}
      evalCfg (mkSys .FwdA (pushL1 dR L) rr) := by
  dsimp only [mkSys]; rw [evalCfg_FwdA, evalCfg_FwdA, eR_R1, eL_pushL1]
  exact walkWordRight (M := target_tm) 3 0 [0] [1] [] [1] (by decide) (dR + 1) (eL L) (eR rr)

private theorem stepModeB_R1_raw (dL dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ)) :
    (evalCfg (mkSys .ModeB ((.L1, dL) :: lr) ((.R1, dR) :: rr))) [target_tm]⊢^{3 * dR + 1}
      evalCfg (mkSys .FwdA (peelL1 dR ((.L01, 0) :: peelL1 dL lr)) rr) := by
  dsimp only [mkSys]; rw [evalCfg_ModeB, evalCfg_FwdA, eL_peelL1 dL lr]
  cases dR with
  | zero =>
      rw [peelL1, eR_R1, eL_f 0 (peelL1 dL lr)]; dsimp [specL]
      exact chk 1 1 0 [0, 1] [1] [0, 0, 1] [] (eL (peelL1 dL lr)) (eR rr) rfl rfl (by decide)
  | succ k =>
      rw [peelL1, eR_R1, Counter.pow_succ_list, append_assoc_blank,
        eL_L1 k ((.L01, 0) :: peelL1 dL lr), eL_f 0 (peelL1 dL lr)]
      dsimp [specL]
      have h1 : (([0, 1] +> eL (peelL1 dL lr)) {{1}}> ([1] +> ((([1] : List (Fin 2)) ^
        (k + 1)) +> eR rr)))
          [target_tm]⊢^{1}
          (([0] +> ([0, 1] +> eL (peelL1 dL lr))) {{0}}> ([] +> ((([1] : List (Fin 2)) ^
            (k + 1)) +> eR rr))) :=
        chk 1 1 0 [0, 1] [1] [0, 0, 1] [] (eL (peelL1 dL lr)) ((([1] : List (Fin 2)) ^
          (k + 1)) +> eR rr)
          rfl rfl (by decide)
      have h2 := walkWordRight (M := target_tm) 3 0 [0] [1] [] [1] (by decide) (k + 1)
        ([0, 1] +> eL (peelL1 dL lr)) (eR rr)
      rw [show 3 * (k + 1) + 1 = 1 + 3 * (k + 1) by omega]
      exact Counter.multiStep_trans target_tm _ _ _ 1 (3 * (k + 1)) h1 h2

private theorem stepModeB_dL3_raw (k : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hR : headR1 R = false) :
    (evalCfg (mkSys .ModeB ((.L1, k + 3) :: lr) R)) [target_tm]⊢^{k + 5}
      evalCfg (mkSys .SweepD lr ((.R1, k) :: (.R0001, 0) :: consume0R R)) := by
  dsimp only [mkSys]; rw [evalCfg_ModeB, eR_consume0R hR]
  rw [eL_peelL1 (k + 3) lr]; dsimp only [peelL1]
  rw [eL_peelL1 (k + 2) lr]; dsimp only [peelL1]
  rw [eL_peelL1 (k + 1) lr]; dsimp only [peelL1]
  have h1 : (([0, 1, 1, 1] +> eL ((.L1, k) :: lr)) {{1}}> ([0] +> eR (consume0R R)))
      [target_tm]⊢^{4}
      evalCfg (mkSys .SweepD ((.L1, k) :: lr) ((.R0001, 0) :: consume0R R)) := by
    dsimp only [mkSys]; rw [evalCfg_SweepD, eR_f 0 (consume0R R)]; dsimp [specR]
    exact chk 4 1 3 [0, 1, 1, 1] [0] [] [1, 0, 0, 0, 1] (eL ((.L1, k) :: lr)) (eR (consume0R R))
      rfl rfl (by decide)
  have h2 := sweepSweepD_L1 k lr ((.R0001, 0) :: consume0R R)
  have hpush : pushR1 k ((.R0001, 0) :: consume0R R) = (.R1, k) :: (.R0001, 0) :: consume0R R := rfl
  rw [hpush] at h2
  rw [show k + 5 = 4 + (k + 1) by omega]
  exact Counter.multiStep_trans target_tm _ _ _ 4 (k + 1) h1 h2
private theorem stepModeB_nonR1_eq (dL : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hnotR1 : headR1 R = false) :
    stepMacro (mkSys .ModeB ((.L1, dL) :: lr) R) =
      match dL with
      | 0 => none
      | 1 =>
          let cR := consume0R R
          match lr with
          | [] => some (mkSys .ModeB [(.L1, 3)] cR)
          | (.L01, _) :: lr₂ => some (mkSys .ModeB (pushL1 4 lr₂) cR)
          | (.L001, _) :: lr₂ => some (mkSys .ModeB ((.L1, 3) :: (.L01, 0) :: lr₂) cR)
          | (.L1, _) :: _ => none
      | 2 => some (mkSys .SweepD lr ((.R0001, 0) :: consume0R R))
      | k + 3 => some (mkSys .SweepD lr ((.R1, k) :: (.R0001, 0) :: consume0R R)) := by
  cases R with
  | nil => rfl
  | cons fR rr =>
      rcases fR with ⟨tR, _⟩; cases tR with
      | R1 => simp [headR1] at hnotR1
      | R01 | R001 | R0001 => rfl

private theorem stepModeB_raw_mrg (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : Sys) (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R)
    (hsm : stepMacro ⟨.ModeB, rL, rR, L, R⟩ = some s') :
    MergedRunFrames specL s'.L ∧ MergedRunFrames specR s'.R ∧
      ∃ n, StrictFrameProgress specL specR ⟨.ModeB, rL, rR, L, R⟩ s' n ∧
        ((evalCfg ⟨.ModeB, rL, rR, L, R⟩) [target_tm]⊢^{n} evalCfg s') := by
  rw [fin0_eq rL, fin0_eq rR] at hsm ⊢
  cases L with
  | nil => nomatch hsm
  | cons fL lr =>
      rcases fL with ⟨tL, dL⟩; cases tL with
      | L01 | L001 => nomatch hsm
      | L1 =>
          cases hR_eq : headR1 R with
          | true =>
              cases R with
              | nil => simp [headR1] at hR_eq
              | cons fR rr =>
                  rcases fR with ⟨tR, dR⟩; cases tR with
                  | R01 | R001 | R0001 => simp [headR1] at hR_eq
                  | R1 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      have hm_base := mergedRunFrames_cons_fixed (spec := specL) (t := .L01) rfl
                        (mrgL_peelL1 hmL dL)
                      have hmL' : MergedRunFrames specL (peelL1 dR
                        ((.L01, 0) :: peelL1 dL lr)) := by
                        cases dR with
                        | zero => exact hm_base
                        | succ k => exact mrgL_l1_fixed (by decide) hm_base
                      refine ⟨hmL', mergedRunFrames_tail hmR, 3 * dR + 1, ?_,
                        stepModeB_R1_raw dL dR lr rr⟩
                      cases dR with
                      | zero => exact prog1_modeB_R10
                      | succ k =>
                          exact progGe2 (by omega)
                            (fun hp => False.elim (not_popsTop_of_len_le
                              (by cases dL <;> simp [peelL1]) hp))
                            (fun _ => by simp [topFrameBitLen, frameBitLen, specR]; omega)
          | false =>
              rw [stepModeB_nonR1_eq dL lr R hR_eq] at hsm
              have hm_cR := mrgR_consume0R hR_eq hmR
              have hbitR : topFrameBitLen specR R ≤ 4 := topBitR_nonR1_le4 hR_eq
              cases dL with
              | zero => nomatch hsm
              | succ dL1 =>
                  cases dL1 with
                  | zero =>
                      cases lr with
                      | nil =>
                          dsimp at hsm; injection hsm with hs'; subst hs'
                          refine ⟨(fun h => nomatch h), hm_cR, 9,
                            progGe2 (by decide) (fun _ => by
                              simp [topFrameBitLen, frameBitLen, specL])
                              (fun _ => by dsimp only; omega), ?_⟩
                          dsimp only [mkSys];
                          rw [evalCfg_ModeB, evalCfg_ModeB, eR_consume0R hR_eq, eL_L1, eL_L1];
                          dsimp [eL]
                          exact chkL 9 1 1 [0, 1, 1] [0] [0, 1, 1, 1,
                            1] [] (eR (consume0R R)) rfl rfl (by decide)
                      | cons f₂ lr₂ =>
                          rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                          | L1 => nomatch hsm
                          | L01 =>
                              dsimp at hsm; injection hsm with hs'; subst hs'
                              have hm₂ := mergedRunFrames_tail (mergedRunFrames_tail hmL)
                              refine ⟨mergedRunFrames_pushRun (by decide) 4 hm₂, hm_cR, 9,
                                progGe2 (by decide) (fun _ => by
                                  simp [topFrameBitLen, frameBitLen, specL])
                                  (fun _ => by dsimp only; omega), ?_⟩
                              dsimp only [mkSys];
                              rw [evalCfg_ModeB, evalCfg_ModeB, eR_consume0R hR_eq,
                                eL_L1, eL_f d₂ lr₂, eL_pushL1]; dsimp [specL]
                              exact chk 9 1 1 [0, 1, 1, 0, 1] [0] [0, 1, 1, 1, 1,
                                1] [] (eL lr₂) (eR (consume0R R)) rfl rfl (by decide)
                          | L001 =>
                              dsimp at hsm; injection hsm with hs'; subst hs'
                              have hm₂ := mergedRunFrames_cons_fixed (spec := specL) (t := .L01) rfl
                                (mergedRunFrames_tail (mergedRunFrames_tail hmL))
                              refine ⟨mrgL_l1_fixed (by decide) hm₂, hm_cR, 9,
                                progGe2 (by decide) (fun _ => by
                                  simp [topFrameBitLen, frameBitLen, specL])
                                  (fun _ => by dsimp only; omega), ?_⟩
                              dsimp only [mkSys];
                              rw [evalCfg_ModeB, evalCfg_ModeB, eR_consume0R hR_eq,
                                eL_L1, eL_f d₂ lr₂, eL_L1, eL_f 0 lr₂]; dsimp [specL]
                              exact chk 9 1 1 [0, 1, 1, 0, 0, 1] [0] [0, 1, 1, 1, 1, 0,
                                1] [] (eL lr₂) (eR (consume0R R)) rfl rfl (by decide)
                  | succ dL2 =>
                      cases dL2 with
                      | zero =>
                          dsimp at hsm; injection hsm with hs'; subst hs'
                          refine ⟨mergedRunFrames_tail hmL, mergedRunFrames_cons_fixed rfl hm_cR, 4,
                            progGe2 (by decide) (fun _ => by
                              simp [topFrameBitLen, frameBitLen, specL])
                              (fun _ => hbitR), ?_⟩
                          dsimp only [mkSys]; rw [evalCfg_ModeB, evalCfg_SweepD, eR_consume0R hR_eq,
                            eL_L1, eR_f 0 (consume0R R)]; dsimp [specR]
                          exact chk 4 1 3 [0, 1, 1, 1] [0] [] [1, 0, 0, 0,
                            1] (eL lr) (eR (consume0R R)) rfl rfl (by decide)
                      | succ k =>
                          dsimp at hsm; injection hsm with hs'; subst hs'
                          refine ⟨mergedRunFrames_tail hmL, mrgR_r1_r0001 hm_cR, k + 5,
                            progGe2 (by omega)
                              (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                              (fun _ => by dsimp only; omega),
                            stepModeB_dL3_raw k lr R hR_eq⟩
private theorem stepMacro_raw_mrg (s s' : Sys) (hmL : MergedRunFrames specL s.L)
    (hmR : MergedRunFrames specR s.R) (hsm : stepMacro s = some s') :
    MergedRunFrames specL s'.L ∧ MergedRunFrames specR s'.R ∧
      ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases s with ⟨m, rL, rR, L, R⟩
  cases m with
  | SweepD =>
      cases L with
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨(fun h => nomatch h), hmR, 3,
            progGe2 (by decide) (fun ⟨_, h⟩ => nomatch h)
              (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp)), ?_⟩
          dsimp only [mkSys]; rw [evalCfg_SweepD, evalCfg_ModeB, eL_L1]; dsimp [eL]
          exact chkL 3 3 1 [] [1] [0, 1] [] (eR R) rfl rfl (by decide)
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | L1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨mergedRunFrames_tail hmL, mergedRunFrames_pushRun (by decide) dL hmR, dL + 1,
                ?_, ?_⟩
              · cases dL with
                | zero => exact prog_sweepL10
                | succ k =>
                    exact progGe2 (by omega)
                      (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                      (fun hp => False.elim (not_popsTop_of_len_le
                        (len_pushRun_ge .R1 (k + 1) R) hp))
              · rw [evalCfg_SweepD]; have hw := sweepSweepD_L1 dL lr R
                dsimp only [mkSys] at hw; rwa [evalCfg_SweepD] at hw
          | L01 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨mergedRunFrames_pushRun (by decide) 1 (mergedRunFrames_tail hmL), hmR, 3,
                progGe2 (by decide) (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp)), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_SweepD, evalCfg_ModeB, eL_f dL lr, eL_pushL1];
              dsimp [specL]
              exact chk 3 3 1 [0, 1] [1] [0, 1, 1] [] (eL lr) (eR R) rfl rfl (by decide)
          | L001 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              have hm2 := mergedRunFrames_cons_fixed (spec := specL) (t := .L01) rfl
                (mergedRunFrames_tail hmL)
              refine ⟨mrgL_l1_fixed (by decide) hm2, hmR, 3,
                progGe2 (by decide) (fun _ => by simp [topFrameBitLen, frameBitLen, specL])
                  (fun hp => False.elim (not_popsTop_of_len_le le_rfl hp)), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_SweepD, evalCfg_ModeB, eL_f dL lr, eL_L1, eL_f 0 lr];
              dsimp [specL]
              exact chk 3 3 1 [0, 0, 1] [1] [0, 1, 0, 1] [] (eL lr) (eR R) rfl rfl (by decide)
  | FwdA =>
      cases R with
      | cons fR rr =>
          rcases fR with ⟨tR, dR⟩; cases tR with
          | R1 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨mergedRunFrames_pushRun (by decide) dR hmL, mergedRunFrames_tail hmR,
                3 * (dR + 1),
                progGe2 (by omega)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .L1 dR L) hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]; omega), ?_⟩
              rw [evalCfg_FwdA]; have hw := sweepFwdA_R1 L dR rr
              dsimp only [mkSys] at hw; rwa [evalCfg_FwdA] at hw
          | R01 =>
              cases L with
              | nil => nomatch hsm
              | cons fL lr =>
                  rcases fL with ⟨tL, dL⟩; cases tL with
                  | L001 => nomatch hsm
                  | L1 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      have hm_p := mrgL_peelL1 hmL dL
                      have hm_01 := mergedRunFrames_cons_fixed (spec := specL) (t := .L01) rfl hm_p
                      refine ⟨mrgL_l1_fixed (by decide) hm_01, mergedRunFrames_tail hmR, 2,
                        progGe2 (by decide)
                          (fun hp => False.elim (not_popsTop_of_len_le
                            (by cases dL <;> simp [peelL1]) hp))
                          (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                      dsimp only [mkSys];
                      rw [evalCfg_FwdA, evalCfg_FwdA, eR_f dR rr, eL_peelL1 dL lr,
                        eL_L1, eL_f 0 (peelL1 dL lr)]; dsimp [specL, specR]
                      exact chk 2 0 0 [0, 1] [0, 1] [0, 1, 0, 1] [] (eL (peelL1 dL lr))
                        (eR rr) rfl rfl (by decide)
                  | L01 =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
                      have hm_001 := mergedRunFrames_cons_fixed (spec := specL) (t := .L001) rfl
                        (mergedRunFrames_tail hmL)
                      refine ⟨mrgL_l1_fixed (by decide) hm_001, mergedRunFrames_tail hmR, 2,
                        progGe2 (by decide)
                          (fun hp => False.elim (not_popsTop_of_len_le (by simp) hp))
                          (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
                      dsimp only [mkSys]; rw [evalCfg_FwdA, evalCfg_FwdA, eR_f dR rr, eL_f dL lr,
                        eL_L1, eL_f 0 lr]; dsimp [specL, specR]
                      exact chk 2 0 0 [0, 0, 1] [0, 1] [0, 1, 0, 0,
                        1] [] (eL lr) (eR rr) rfl rfl (by decide)
          | R001 | R0001 =>
              dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
              refine ⟨mergedRunFrames_pushRun (by decide) 1 hmL, mrgR_consume00R rfl rfl hmR, 6,
                progGe2 (by decide)
                  (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .L1 1 L) hp))
                  (fun _ => by simp [topFrameBitLen, frameBitLen, specR]), ?_⟩
              dsimp only [mkSys]; rw [evalCfg_FwdA, evalCfg_ModeB, eR_consume00R rfl rfl, eL_pushL1]
              exact chk 6 0 1 [0] [0, 0] [0, 1, 1] [] (eL L) (eR (consume00R _)) rfl rfl (by decide)
      | nil =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          refine ⟨mergedRunFrames_pushRun (by decide) 1 hmL, trivial, 6,
            progGe2 (by decide)
              (fun hp => False.elim (not_popsTop_of_len_le (len_pushRun_ge .L1 1 L) hp))
              (fun ⟨_, h⟩ => nomatch h), ?_⟩
          dsimp only [mkSys];
          rw [evalCfg_FwdA, evalCfg_ModeB, eR_consume00R (R := []) rfl rfl, eL_pushL1]
          exact chk 6 0 1 [0] [0, 0] [0, 1, 1] [] (eL L) (eR (consume00R [])) rfl rfl (by decide)
  | ModeB => exact stepModeB_raw_mrg rL rR L R s' hmL hmR hsm
private theorem noAdjL1_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : noAdjL1 (f :: rest) = true) : noAdjL1 rest = true := by
  rcases f with ⟨t, _⟩; cases t with
  | L01 | L001 => dsimp [noAdjL1] at h; exact h
  | L1 =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [noAdjL1] at h ⊢ <;> exact h

private theorem noAdjR1_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : noAdjR1 (f :: rest) = true) : noAdjR1 rest = true := by
  rcases f with ⟨t, _⟩; cases t with
  | R01 | R001 | R0001 => dsimp [noAdjR1] at h; exact h
  | R1 =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [noAdjR1] at h ⊢ <;> exact h

private theorem noAdjL1_pushL1 (k : ℕ) {L : List (TokL × ℕ)}
    (h : noAdjL1 L = true) : noAdjL1 (pushL1 k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | L01 | L001 => dsimp [pushL1, pushRun, noAdjL1]; exact h
      | L1 =>
          dsimp [pushL1, pushRun]
          cases rest with
          | nil => rfl
          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [noAdjL1] at h ⊢ <;> exact h

private theorem noAdjR1_pushR1 (k : ℕ) {R : List (TokR × ℕ)}
    (h : noAdjR1 R = true) : noAdjR1 (pushR1 k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | R01 | R001 | R0001 => dsimp [pushR1, pushRun, noAdjR1]; exact h
      | R1 =>
          dsimp [pushR1, pushRun]
          cases rest with
          | nil => rfl
          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [noAdjR1] at h ⊢ <;> exact h

private theorem noAdjL1_peelL1 (d : ℕ) {d₀ : ℕ} {rest : List (TokL × ℕ)}
    (h : noAdjL1 ((.L1, d₀) :: rest) = true) : noAdjL1 (peelL1 d rest) = true := by
  cases d with
  | zero => exact noAdjL1_tail h
  | succ k =>
      dsimp [peelL1]
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact h

private theorem noAdjR1_consume0R {R : List (TokR × ℕ)}
    (h : noAdjR1 R = true) : noAdjR1 (consume0R R) = true := by
  cases R with
  | nil => rfl
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 => exact h
      | R01 => exact noAdjR1_pushR1 0 h
      | R001 | R0001 => exact h

private theorem noAdjR1_consume00R {R : List (TokR × ℕ)}
    (h : noAdjR1 R = true) : noAdjR1 (consume00R R) = true := by
  cases R with
  | nil => rfl
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 | R01 => exact h
      | R001 => exact noAdjR1_pushR1 0 h
      | R0001 => exact h

private theorem pureR_imp_goodRTail {R : List (TokR × ℕ)} (h : pureR R = true) :
    goodRTail R = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 | R001 => dsimp [pureR, goodRTail, isR01_R1_1] at h ⊢; exact h
      | R01 | R0001 => simp [pureR] at h

private theorem goodRTail_not_R01_imp_pureR {R : List (TokR × ℕ)}
    (h : goodRTail R = true) (hn : headR01 R = false) : pureR R = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩; cases t with
      | R0001 => simp [goodRTail] at h
      | R01 => simp [headR01] at hn
      | R1 | R001 => dsimp [goodRTail, isR01_R1_1, pureR] at h ⊢; exact h

private theorem strictL2_imp_goodLTop2 {L : List (TokL × ℕ)} (h : strictL2 L = true) :
    goodLTop2 L = true := by
  cases L with
  | nil => rfl
  | cons f₁ r₁ =>
      rcases f₁ with ⟨t₁, d₁⟩; cases t₁ with
      | L001 => exact h
      | L01 =>
          cases r₁ with
          | nil => rfl
          | cons f₂ r₂ =>
              rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
              | L1 => exact h
              | L01 | L001 => simp [strictL2, headL1] at h
      | L1 =>
          cases r₁ with
          | nil => exact h
          | cons f₂ r₂ =>
              rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
              | L1 | L001 => exact h
              | L01 =>
                  cases r₂ with
                  | nil => rfl
                  | cons f₃ r₃ =>
                      rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                      | L1 => dsimp [strictL2, headL1, goodLTop2] at h ⊢; exact h
                      | L01 | L001 => simp [strictL2, headL1] at h
private theorem pureR_pushR1 (k : ℕ) {R : List (TokR × ℕ)} (h : pureR R = true) :
    pureR (pushR1 k R) = true := by
  cases R with
  | nil => rfl
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R1 | R001 => dsimp [pushR1, pushRun, pureR] at h ⊢; exact h
      | R01 | R0001 => simp [pureR] at h

private theorem pureR_headNotR01 {R : List (TokR × ℕ)} (h : pureR R = true) :
    headNotR01 R = true := by
  cases R with
  | nil => rfl
  | cons f rr => rcases f with ⟨t, _⟩; cases t <;> first | rfl | simp [pureR] at h

private theorem pureR_not_startsR0001R01 {R : List (TokR × ℕ)} (h : pureR R = true) :
    startsR0001R01 R = false := by
  cases R with
  | nil => rfl
  | cons f rr => rcases f with ⟨t, _⟩; cases t <;> first | rfl | simp [pureR] at h

private theorem pureR_imp_goodRA {R : List (TokR × ℕ)} (h : pureR R = true) :
    goodRA R = true := by
  cases R with
  | nil => rfl
  | cons f rr =>
      rcases f with ⟨t, d⟩; cases t with
      | R01 | R0001 => simp [pureR] at h
      | R001 => exact pureR_imp_goodRTail h
      | R1 =>
          cases rr with
          | nil => rfl
          | cons g rr₂ =>
              rcases g with ⟨tg, _⟩; cases tg with
              | R01 | R0001 => simp [pureR] at h
              | R1 | R001 => exact pureR_imp_goodRTail h

private theorem pureR_pushR1_goodRB (k : ℕ) {R : List (TokR × ℕ)} (h : pureR R = true) :
    goodRB (pushR1 k R) = true := by
  have hp : pureR (pushR1 k R) = true := pureR_pushR1 k h
  cases hpush : pushR1 k R with
  | nil => rfl
  | cons f rr =>
      rw [hpush] at hp
      rcases f with ⟨t, d⟩; cases t with
      | R01 | R001 | R0001 =>
          cases R with
          | nil => simp [pushR1, pushRun] at hpush
          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [pushR1, pushRun] at hpush
      | R1 =>
          dsimp [pureR] at hp
          cases d with
          | zero => exact pureR_imp_goodRA hp
          | succ m =>
              simp [goodRB, pureR_headNotR01 hp, pureR_not_startsR0001R01 hp, pureR_imp_goodRA hp]

private theorem goodLTop2_cons_L1_L01 (k d : ℕ) {lr : List (TokL × ℕ)}
    (h : goodLTop2 ((.L01, d) :: lr) = true) :
    goodLTop2 ((.L1, k) :: (.L01, d) :: lr) = true := by
  cases lr with
  | nil => rfl
  | cons f₂ r₂ =>
      rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
      | L01 => exact h
      | L1 => dsimp [goodLTop2, strictL2] at h ⊢; exact h
      | L001 => simp [goodLTop2, strictL2, headL1] at h
private theorem pureR_isR01_bad_false {R : List (TokR × ℕ)} (hp : pureR R = true) :
    isR01_R1_0_R001s R = false := by
  cases R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | rfl | simp [pureR] at hp

private theorem goodRD_shape {R : List (TokR × ℕ)} (h : goodRD R = true) :
    (∃ d₁ rt, R = (.R0001, d₁) :: rt ∧ isR01_R1_0_R001s rt = false ∧ goodRTail rt = true) ∨
    (∃ d₂ rt, R = (.R1, 0) :: (.R0001, d₂) :: rt ∧ isR01_R1_0_R001s rt = false ∧ goodRTail rt
      = true) ∨
    (∃ kR d₂ rt, R = (.R1, kR + 1) :: (.R0001, d₂) :: rt ∧ pureR rt = true) := by
  cases R with
  | nil => simp [goodRD] at h
  | cons f₁ r₁ =>
      rcases f₁ with ⟨t₁, d₁⟩; cases t₁ with
      | R0001 =>
          simp only [goodRD, Bool.and_eq_true, Bool.not_eq_true'] at h
          exact Or.inl ⟨d₁, r₁, rfl, h.1, h.2⟩
      | R01 | R001 => simp [goodRD] at h
      | R1 =>
          cases r₁ with
          | nil => simp [goodRD] at h
          | cons f₂ rt =>
              rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
              | R1 | R01 | R001 => simp [goodRD] at h
              | R0001 =>
                  cases d₁ with
                  | zero =>
                      simp only [goodRD, Bool.and_eq_true, Bool.not_eq_true'] at h
                      exact Or.inr (Or.inl ⟨d₂, rt, rfl, h.1, h.2⟩)
                  | succ kR => exact Or.inr (Or.inr ⟨kR, d₂, rt, rfl, h⟩)

private theorem goodRD_not_R0001R01_goodRB {R : List (TokR × ℕ)}
    (hd : goodRD R = true) (hns : startsR0001R01 R = false) : goodRB R = true := by
  rcases goodRD_shape hd with ⟨d₁, rt, rfl, _, hrt⟩ | ⟨d₂, rt, rfl, hnb, hrt⟩ | ⟨kR, d₂, rt, rfl,
    hrt⟩
  · have hn01 : headR01 rt = false := by
      cases rt with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [startsR0001R01] at hns
    exact goodRTail_not_R01_imp_pureR hrt hn01
  · simp [goodRB, goodRA, hnb, hrt]
  · simp [goodRB, headNotR01, startsR0001R01, goodRA, pureR_imp_goodRTail hrt,
      pureR_isR01_bad_false hrt]
    cases rt with
    | nil => rfl
    | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [pureR] at hrt

private theorem goodRB_nonR1_shape {R : List (TokR × ℕ)}
    (hb : goodRB R = true) (hn1 : headR1 R = false) :
    R = [] ∨
    (∃ d₁ rr, R = (.R01, d₁) :: rr ∧ goodRTail rr = true) ∨
    (∃ d₁ rr, R = (.R001, d₁) :: rr ∧ headR1 rr = true ∧ isSingleR1_1 rr = false ∧ pureR rr = true)
      ∨
    (∃ d₁ rr, R = (.R0001, d₁) :: rr ∧ pureR rr = true) := by
  cases R with
  | nil => exact Or.inl rfl
  | cons f rr =>
      rcases f with ⟨t, d₁⟩; cases t with
      | R1 => simp [headR1] at hn1
      | R01 => exact Or.inr (Or.inl ⟨d₁, rr, rfl, hb⟩)
      | R001 =>
          simp only [goodRB, Bool.and_eq_true, Bool.not_eq_true'] at hb
          exact Or.inr (Or.inr (Or.inl ⟨d₁, rr, rfl, hb.1.1, hb.1.2, hb.2⟩))
      | R0001 => exact Or.inr (Or.inr (Or.inr ⟨d₁, rr, rfl, hb⟩))

private theorem goodLTop2_pushL1_succ (k : ℕ) {L : List (TokL × ℕ)}
    (hg : goodLTop2 L = true) (hk : 1 ≤ k ∨ headNotL001 L = true) :
    goodLTop2 (pushL1 (k + 1) L) = true := by
  cases L with
  | nil => rfl
  | cons f₁ r₁ =>
      rcases f₁ with ⟨t₁, d₁⟩; cases t₁ with
      | L01 => exact goodLTop2_cons_L1_L01 (k + 1) d₁ hg
      | L001 =>
          rcases hk with hk1 | hn
          · dsimp [pushL1, pushRun, goodLTop2, strictL2] at hg ⊢
            simp [hg]; omega
          · simp [headNotL001] at hn
      | L1 =>
          dsimp [pushL1, pushRun]
          cases r₁ with
          | nil => rfl
          | cons f₂ r₂ =>
              rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
              | L1 => simp [goodLTop2, strictL2] at hg
              | L001 =>
                  dsimp [goodLTop2, strictL2] at hg ⊢
                  rcases Bool.and_eq_true_iff.mp hg with ⟨_, hs⟩
                  simp [hs]; omega
              | L01 =>
                  cases r₂ with
                  | nil => rfl
                  | cons f₃ r₃ =>
                      rcases f₃ with ⟨t₃, d₃⟩; cases t₃ <;>
                        dsimp [goodLTop2, strictL2] at hg ⊢ <;> exact hg
private theorem badFinSweepD_iff {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (h : badFinSweepD L R = true) :
    (∃ d₂ rt, L = [] ∧ R = (.R1, 1) :: (.R0001, d₂) :: rt ∧ isR001Star_R1_0 rt = true) ∨
    (∃ d₂ rt, L = [(.L1, 0)] ∧ R = (.R1, 0) :: (.R0001, d₂) :: rt ∧ isR001Star_R1_0 rt = true) ∨
    (∃ d₁ rt, L = [(.L1, 1)] ∧ R = (.R0001, d₁) :: rt ∧ isR001Star_R1_0 rt = true) ∨
    (∃ dL d₁ rt, L = [(.L01, dL)] ∧ R = (.R0001, d₁) :: (.R1, 0) :: rt ∧ isR001s_R1_0 rt = true) ∨
    (∃ dL d₂, L = [(.L01, dL), (.L1, 1)] ∧ R = [(.R1, 1), (.R0001, d₂)]) ∨
    (∃ dL d₂, L = [(.L1, 0), (.L01, dL), (.L1, 1)] ∧ R = [(.R1, 0), (.R0001, d₂)]) ∨
    (∃ dL d₁, L = [(.L1, 1), (.L01, dL), (.L1, 1)] ∧ R = [(.R0001, d₁)]) ∨
    (∃ dL lr d₂, L = (.L1, 0) :: (.L01, dL) :: lr ∧ R = [(.R1, 0), (.R0001, d₂)] ∧ reachesEndL12 lr
      = true) ∨
    (∃ dL lr d₁, L = (.L1, 1) :: (.L01, dL) :: lr ∧ R = [(.R0001, d₁)] ∧ reachesEndL12 lr = true) ∨
    (∃ dL lr d₂, L = (.L01, dL) :: lr ∧ R = [(.R1, 1), (.R0001, d₂)] ∧ reachesEndL12 lr = true) ∨
    (∃ d₁ rt, R = (.R0001, d₁) :: rt ∧ reachesEndL12 L = true ∧ isR001Star_R1_0 rt = true) := by
  unfold badFinSweepD at h; split at h <;> simp_all

private theorem badFinModeB_iff {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (h : badFinModeB L R = true) :
    (∃ d₂ rt, L = [(.L1, 0)] ∧ R = (.R1, 1) :: (.R0001, d₂) :: rt ∧ isR001Star_R1_0 rt = true) ∨
    (L = [(.L1, 2)] ∧ R = [(.R1, 3)]) ∨
    (∃ dL d₁ rt, L = [(.L1, 2), (.L01, dL)] ∧ R = (.R01, d₁) :: rt ∧ isR001Star_R1_0 rt = true) ∨
    (∃ d₁, L = [(.L1, 4)] ∧ R = [(.R01, d₁)]) ∨
    (∃ d₁ rt, L = [(.L1, 4)] ∧ R = (.R0001, d₁) :: rt ∧ isR001Star_R1_0 rt = true) ∨
    (∃ d₁ rt, L = [(.L1, 1)] ∧ R = (.R0001, d₁) :: (.R1, 0) :: rt ∧ isR001s_R1_0 rt = true) ∨
    (∃ d₂, L = [(.L1, 3)] ∧ R = [(.R1, 1), (.R0001, d₂)]) ∨
    (∃ dL, L = [(.L1, 4), (.L01, dL), (.L1, 1)] ∧ R = []) ∨
    (∃ lr d₂, L = (.L1, 1) :: lr ∧ R = [(.R1, 1), (.R0001, d₂)] ∧ reachesEndL12 lr = true) ∨
    (∃ dL lr, L = (.L1, 4) :: (.L01, dL) :: lr ∧ R = [] ∧ reachesEndL12 lr = true) ∨
    (∃ lr d₁, L = (.L1, 2) :: lr ∧ R = [(.R01, d₁)] ∧ reachesEndL12 lr = true) ∨
    (∃ lr d₁ rt, L = (.L1, 2) :: lr ∧ R = (.R0001, d₁) :: rt ∧ reachesEndL12 lr = true
      ∧ isR001Star_R1_0 rt = true) := by
  unfold badFinModeB at h; split at h <;> simp_all

private theorem badFinFwdA_iff {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (h : badFinFwdA L R = true) :
    (∃ d₂, L = [(.L1, 0)] ∧ R = [(.R1, 1), (.R0001, d₂)]) ∨
    (∃ dg, L = [(.L1, 0)] ∧ R = [(.R001, dg), (.R1, 2)]) ∨
    (∃ dL d₁ rt, L = [(.L1, 0), (.L01, dL)] ∧ R = (.R0001, d₁) :: rt ∧ isR001Star_R1_0 rt = true) ∨
    (∃ d₂, L = [(.L1, 1)] ∧ R = [(.R1, 0), (.R0001, d₂)]) ∨
    (∃ d₁, L = [(.L1, 2)] ∧ R = [(.R0001, d₁)]) ∨
    (∃ dL, L = [(.L1, 2), (.L01, dL), (.L1, 1)] ∧ R = []) ∨
    (∃ dL, L = [(.L01, dL), (.L1, 1)] ∧ R = [(.R1, 2)]) ∨
    (∃ dL, L = [(.L1, 0), (.L01, dL), (.L1, 1)] ∧ R = [(.R1, 1)]) ∨
    (∃ dL, L = [(.L1, 1), (.L01, dL), (.L1, 1)] ∧ R = [(.R1, 0)]) ∨
    (∃ lr d₁, L = (.L1, 0) :: lr ∧ R = [(.R0001, d₁)] ∧ reachesEndL12 lr = true) ∨
    (∃ d₂, R = [(.R1, 0), (.R0001, d₂)] ∧ reachesEndL12 L = true) := by
  unfold badFinFwdA at h; split at h <;> simp_all
private theorem reachesEndL12_cons2 {L : List (TokL × ℕ)} (h : reachesEndL12 L = true) :
    (∃ d0, L = [(.L01, d0), (.L1, 2)]) ∨
    (∃ d0 r, L = (.L01, d0) :: (.L1, 0) :: r ∧ reachesEndL12 r = true) := by
  cases L with
  | nil => nomatch h
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d0⟩; cases t1 with
      | L1 | L001 => nomatch h
      | L01 =>
          cases r1 with
          | nil => nomatch h
          | cons f2 r =>
              rcases f2 with ⟨t2, k⟩; cases t2 with
              | L01 | L001 => nomatch h
              | L1 =>
                  cases k with
                  | zero => exact Or.inr ⟨d0, r, rfl, h⟩
                  | succ k1 => cases k1 with
                    | zero => nomatch h
                    | succ k2 => cases k2 with
                      | zero => cases r with | nil => exact Or.inl ⟨d0, rfl⟩ | cons _ _ => nomatch h
                      | succ _ => nomatch h

private theorem bfSD_L11_1 (dL d₁ : ℕ) :
    isBadFin .SweepD [(.L1, 1), (.L01, dL), (.L1, 1)] [(.R0001, d₁)] = true := rfl
private theorem bfSD_L10_1 (dL d₂ : ℕ) :
    isBadFin .SweepD [(.L1, 0), (.L01, dL), (.L1, 1)] [(.R1, 0), (.R0001, d₂)] = true := rfl
private theorem bfSD_L01_1 (dL d₂ : ℕ) :
    isBadFin .SweepD [(.L01, dL), (.L1, 1)] [(.R1, 1), (.R0001, d₂)] = true := rfl
private theorem bfSD_L11_re (dL d₁ : ℕ) {lr : List (TokL × ℕ)} (h : reachesEndL12 lr = true) :
    isBadFin .SweepD ((.L1, 1) :: (.L01, dL) :: lr) [(.R0001, d₁)] = true := by
  rcases reachesEndL12_cons2 h with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact h
private theorem bfSD_L10_re (dL d₂ : ℕ) {lr : List (TokL × ℕ)} (h : reachesEndL12 lr = true) :
    isBadFin .SweepD ((.L1, 0) :: (.L01, dL) :: lr) [(.R1, 0), (.R0001, d₂)] = true := by
  rcases reachesEndL12_cons2 h with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact h
private theorem bfSD_L01_s (dL d₁ : ℕ) {rt : List (TokR × ℕ)} (h : isR001s_R1_0 rt = true) :
    isBadFin .SweepD [(.L01, dL)] ((.R0001, d₁) :: (.R1, 0) :: rt) = true := h
private theorem bfSD_L01_re (dL d₂ : ℕ) {lr : List (TokL × ℕ)} (h : reachesEndL12 lr = true) :
    isBadFin .SweepD ((.L01, dL) :: lr) [(.R1, 1), (.R0001, d₂)] = true := by
  rcases reachesEndL12_cons2 h with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact h
private theorem bfSD_re_R0001 {L : List (TokL × ℕ)} (d₁ : ℕ) {rt : List (TokR × ℕ)}
    (hL : reachesEndL12 L = true) (hR : isR001Star_R1_0 rt = true) :
    isBadFin .SweepD L ((.R0001, d₁) :: rt) = true := by
  rcases reachesEndL12_cons2 hL with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;>
    exact Bool.and_eq_true_iff.mpr ⟨hL, hR⟩

private theorem bfFA_L01_1 (dL : ℕ) : isBadFin .FwdA [(.L01, dL), (.L1, 1)] [(.R1, 2)] = true := rfl
private theorem bfFA_L10_1 (dL : ℕ) : isBadFin .FwdA [(.L1, 0), (.L01, dL), (.L1, 1)] [(.R1, 1)]
    = true := rfl
private theorem bfFA_L11_1 (dL : ℕ) : isBadFin .FwdA [(.L1, 1), (.L01, dL), (.L1, 1)] [(.R1, 0)]
    = true := rfl
private theorem bfFA_L10_R11 (d₂ : ℕ) : isBadFin .FwdA [(.L1, 0)] [(.R1, 1), (.R0001, d₂)] = true :=
    rfl
private theorem bfFA_L11_R10 (d₂ : ℕ) : isBadFin .FwdA [(.L1, 1)] [(.R1, 0), (.R0001, d₂)] = true :=
    rfl
private theorem bfFA_L12_R0001 (d₁ : ℕ) : isBadFin .FwdA [(.L1, 2)] [(.R0001, d₁)] = true := rfl
private theorem bfFA_L10_R001 (dg : ℕ) : isBadFin .FwdA [(.L1, 0)] [(.R001, dg), (.R1, 2)] = true :=
    rfl
private theorem bfFA_L12_1 (dL : ℕ) : isBadFin .FwdA [(.L1, 2), (.L01, dL), (.L1, 1)] [] = true :=
    rfl
private theorem bfFA_re_R10 {L : List (TokL × ℕ)} (d₂ : ℕ) (h : reachesEndL12 L = true) :
    isBadFin .FwdA L [(.R1, 0), (.R0001, d₂)] = true := by
  rcases reachesEndL12_cons2 h with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact h
private theorem bfFA_L10_re {lr : List (TokL × ℕ)} (d₁ : ℕ) (h : reachesEndL12 lr = true) :
    isBadFin .FwdA ((.L1, 0) :: lr) [(.R0001, d₁)] = true := by
  rcases reachesEndL12_cons2 h with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact h
private theorem bfFA_L10_L01 (dL d₁ : ℕ) {rt : List (TokR × ℕ)} (h : isR001Star_R1_0 rt = true) :
    isBadFin .FwdA [(.L1, 0), (.L01, dL)] ((.R0001, d₁) :: rt) = true := h

private theorem bfMB_L12_R13 : isBadFin .ModeB [(.L1, 2)] [(.R1, 3)] = true := rfl
private theorem bfMB_L13_R11 (d₂ : ℕ) : isBadFin .ModeB [(.L1, 3)] [(.R1, 1), (.R0001, d₂)]
    = true := rfl
private theorem bfMB_L14_R01 (d₁ : ℕ) : isBadFin .ModeB [(.L1, 4)] [(.R01, d₁)] = true := rfl
private theorem bfMB_L14_1 (dL : ℕ) : isBadFin .ModeB [(.L1, 4), (.L01, dL), (.L1, 1)] [] = true :=
    rfl
private theorem bfMB_L10_R11 (d₂ : ℕ) {rt : List (TokR × ℕ)} (h : isR001Star_R1_0 rt = true) :
    isBadFin .ModeB [(.L1, 0)] ((.R1, 1) :: (.R0001, d₂) :: rt) = true := h
private theorem bfMB_L11_re {lr : List (TokL × ℕ)} (d₂ : ℕ) (h : reachesEndL12 lr = true) :
    isBadFin .ModeB ((.L1, 1) :: lr) [(.R1, 1), (.R0001, d₂)] = true := by
  rcases reachesEndL12_cons2 h with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact h
private theorem bfMB_L11_s (d₁ : ℕ) {rt : List (TokR × ℕ)} (h : isR001s_R1_0 rt = true) :
    isBadFin .ModeB [(.L1, 1)] ((.R0001, d₁) :: (.R1, 0) :: rt) = true := h
private theorem bfMB_L14_R0001 (d₁ : ℕ) {rt : List (TokR × ℕ)} (h : isR001Star_R1_0 rt = true) :
    isBadFin .ModeB [(.L1, 4)] ((.R0001, d₁) :: rt) = true := h
private theorem bfMB_L14_re (dL : ℕ) {lr : List (TokL × ℕ)} (h : reachesEndL12 lr = true) :
    isBadFin .ModeB ((.L1, 4) :: (.L01, dL) :: lr) [] = true := by
  rcases reachesEndL12_cons2 h with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact h
private theorem bfMB_L12_L01 (dL d₁ : ℕ) {rt : List (TokR × ℕ)} (h : isR001Star_R1_0 rt = true) :
    isBadFin .ModeB [(.L1, 2), (.L01, dL)] ((.R01, d₁) :: rt) = true := h
private theorem bfMB_L12_re_R01 {lr : List (TokL × ℕ)} (d₁ : ℕ) (h : reachesEndL12 lr = true) :
    isBadFin .ModeB ((.L1, 2) :: lr) [(.R01, d₁)] = true := by
  rcases reachesEndL12_cons2 h with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact h
private theorem bfMB_L12_re_R0001 {lr : List (TokL × ℕ)} (d₁ : ℕ) {rt : List (TokR × ℕ)}
    (hL : reachesEndL12 lr = true) (hR : isR001Star_R1_0 rt = true) :
    isBadFin .ModeB ((.L1, 2) :: lr) ((.R0001, d₁) :: rt) = true := by
  rcases reachesEndL12_cons2 hL with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;>
    exact Bool.and_eq_true_iff.mpr ⟨hL, hR⟩
private theorem reachesL12_cons_L01 (d : ℕ) (rest : List (TokL × ℕ)) :
    reachesL12 ((.L01, d) :: rest) = reachesL12Tail rest := by
  cases rest with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨t, k⟩; cases t with
      | L01 | L001 => rfl
      | L1 =>
          cases k with
          | zero => rfl
          | succ k1 => cases k1 with
            | zero => rfl
            | succ k2 => cases k2 with
              | succ _ => rfl
              | zero =>
                  cases r with
                  | nil => rfl
                  | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl

private theorem goodRD_not_badR {R : List (TokR × ℕ)} (hd : goodRD R = true) :
    startsR1_0_bad R = false ∧ startsR01_bad R = false ∧
    startsR001_R1_0_R001s R = false ∧ startsR0001_bad R = false := by
  rcases goodRD_shape hd with ⟨_, _, rfl, hnb, _⟩ | ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, rfl, _⟩
  · exact ⟨rfl, rfl, rfl, hnb⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem consume00R_not_R001_bad {R : List (TokR × ℕ)}
    (hn1 : headR1 R = false) (hn01 : headR01 R = false) :
    startsR001_R1_0_R001s (consume00R R) = false := by
  cases R with
  | nil => rfl
  | cons g rr =>
      rcases g with ⟨tg, _⟩; cases tg with
      | R1 => simp [headR1] at hn1
      | R01 => simp [headR01] at hn01
      | R0001 => rfl
      | R001 => cases rr with | nil => rfl | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> rfl

private theorem consume00R_bad_props {R : List (TokR × ℕ)}
    (hn1 : headR1 R = false) (hn01 : headR01 R = false) (hra : goodRA R = true) :
    startsR1_0_bad (consume00R R) = false ∧
    startsR01_bad (consume00R R) = startsR0001_bad R ∧
    (isSingleR1_1 (consume00R R) || startsR1_1_R0001 (consume00R R) ||
      startsR1_0_R01_or_R001s (consume00R R)) = isR001s_R1_0 R := by
  cases R with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons g rr =>
      rcases g with ⟨tg, dg⟩; cases tg with
      | R1 => simp [headR1] at hn1
      | R01 => simp [headR01] at hn01
      | R0001 => exact ⟨rfl, rfl, rfl⟩
      | R001 =>
          dsimp [goodRA, goodRTail, isR01_R1_1, pureR] at hra
          cases rr with
          | nil => exact ⟨rfl, rfl, rfl⟩
          | cons g2 rr2 =>
              rcases g2 with ⟨tg2, d2⟩; cases tg2 with
              | R01 | R0001 => simp [pureR] at hra
              | R001 => exact ⟨rfl, rfl, rfl⟩
              | R1 =>
                  dsimp [consume00R, pushR1, pushRun]
                  refine ⟨rfl, rfl, ?_⟩
                  cases d2 with
                  | succ _ => exact Bool.or_false _
                  | zero =>
                      cases rr2 with
                      | nil => rfl
                      | cons g3 _ =>
                          rcases g3 with ⟨tg3, _⟩; cases tg3 <;>
                            first | rfl | simp [pureR] at hra
private theorem not_startsR0001R01_imp_pureR {d : ℕ} {rt : List (TokR × ℕ)}
    (hrt : goodRTail rt = true) (hns : startsR0001R01 ((.R0001, d) :: rt) = false) :
    pureR rt = true := by
  apply goodRTail_not_R01_imp_pureR hrt
  cases rt with
  | nil => rfl
  | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [startsR0001R01] at hns

private theorem validMode_sweepD_after_L1 {d m d₂ : ℕ} {lr : List (TokL × ℕ)} {rt : List (TokR × ℕ)}
    (hnaL : noAdjL1 ((.L1, d) :: lr) = true)
    (hnaR' : noAdjR1 ((.R1, m) :: (.R0001, d₂) :: rt) = true)
    (hg : goodLTop2 lr = true)
    (hrd' : goodRD ((.R1, m) :: (.R0001, d₂) :: rt) = true)
    (hbf1 : lr = [] → m = 1 → isR001Star_R1_0 rt = false)
    (hbf2 : ∀ dL lr', lr = (.L01, dL) :: lr' →
      (lr' = [(.L1, 1)] ∨ reachesEndL12 lr' = true) → ¬(m = 1 ∧ rt = []))
    (hl001 : headL001 lr = true → m ≠ 1) :
    validMode .SweepD lr ((.R1, m) :: (.R0001, d₂) :: rt) = true := by
  have hnaL' : noAdjL1 lr = true := noAdjL1_tail hnaL
  have hnb : isBadFin .SweepD lr ((.R1, m) :: (.R0001, d₂) :: rt) = false := by
    apply Bool.eq_false_iff.mpr; intro h
    rcases badFinSweepD_iff h with
      ⟨_, _, hL, hR, hs⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, _, hR, _⟩ |
      ⟨dL, _, hL, hR⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩ |
      ⟨_, _, _, hL, _⟩ | ⟨dL, lr', _, hL, hR, hre⟩ | ⟨_, _, hR, _⟩
    · injection hR with hm hrt; injection hm with _ hm; injection hrt with _ hrt'
      subst hL hm hrt'; rw [hbf1 rfl rfl] at hs; nomatch hs
    · subst hL; simp [noAdjL1] at hnaL
    · subst hL; simp [noAdjL1] at hnaL
    · nomatch hR
    · injection hR with hm hrt; injection hm with _ hm; injection hrt with _ hrt'
      exact hbf2 dL [(.L1, 1)] hL (Or.inl rfl) ⟨hm, hrt'⟩
    · subst hL; simp [noAdjL1] at hnaL
    · subst hL; simp [noAdjL1] at hnaL
    · subst hL; simp [noAdjL1] at hnaL
    · subst hL; simp [noAdjL1] at hnaL
    · injection hR with hm hrt; injection hm with _ hm; injection hrt with _ hrt'
      exact hbf2 dL lr' hL (Or.inr hre) ⟨hm, hrt'⟩
    · nomatch hR
  cases lr with
  | nil =>
      simp [validMode, validSweepD, noAdjL1, strictL2, isDoubleL01, headR1, goodLTop2,
        startsR0001R01, hnaR', hnb, hrd']
  | cons f₂ lr₂ =>
      rcases f₂ with ⟨t₂, dL₂⟩; cases t₂ with
      | L1 => simp [noAdjL1] at hnaL
      | L01 =>
          simp [validMode, validSweepD, headR1, startsR0001R01, isR0001_R1_1, headR0001,
            hnaL', hnaR', hnb, hg, hrd']
      | L001 =>
          have hm1 : m ≠ 1 := hl001 rfl
          have hns11 : startsR1_1_R0001 ((.R1, m) :: (.R0001, d₂) :: rt) = false := by
            cases m with
            | zero => rfl
            | succ m0 => cases m0 with | zero => exact absurd rfl hm1 | succ _ => rfl
          simp [validMode, validSweepD, isDoubleL01, headR1, startsR0001R01,
            hnaL', hnaR', hnb, hg, hrd', hns11]

private theorem sweepD_L1_validMode (d : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hnaL : noAdjL1 ((.L1, d) :: lr) = true) (hnaR : noAdjR1 R = true)
    (hbad : isBadFin .SweepD ((.L1, d) :: lr) R = false)
    (hvs : validSweepD ((.L1, d) :: lr) R = true) :
    validMode .SweepD lr (pushR1 d R) = true := by
  have hnaR' := noAdjR1_pushR1 d hnaR
  simp only [validSweepD, isDoubleL01, Bool.false_and, Bool.not_false, Bool.and_true,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvs
  rcases hvs with ⟨hd, h1, h2, _, h4, hg⟩
  rcases goodRD_shape hd with ⟨d₁, rt, rfl, hnb, hrt⟩ | ⟨d₂, rt, rfl, _, hrt⟩ | ⟨kR, d₂, rt, rfl,
    hrt⟩
  · refine validMode_sweepD_after_L1 hnaL hnaR' hg ?_ ?_ ?_ ?_
    · cases d with
      | zero => simp [goodRD, hnb, hrt]
      | succ k =>
          simp [decide_true] at h1
          exact not_startsR0001R01_imp_pureR hrt h1
    · rintro rfl rfl; exact hbad
    · rintro dL lr' rfl hlr ⟨rfl, rfl⟩
      rcases hlr with rfl | hre
      · rw [bfSD_L11_1] at hbad; nomatch hbad
      · rw [bfSD_L11_re dL d₁ hre] at hbad; nomatch hbad
    · intro hl; rintro rfl; simp [hl, headR1] at h4
  · refine validMode_sweepD_after_L1 hnaL hnaR' hg ?_ ?_ ?_ ?_
    · simp [headR1, List.tail] at h2
      exact not_startsR0001R01_imp_pureR hrt h2
    · rintro rfl hm
      have hd0 : d = 0 := by omega
      subst hd0; exact hbad
    · rintro dL lr' rfl hlr ⟨hm, rfl⟩
      have hd0 : d = 0 := by omega
      subst hd0
      rcases hlr with rfl | hre
      · rw [bfSD_L10_1] at hbad; nomatch hbad
      · rw [bfSD_L10_re dL d₂ hre] at hbad; nomatch hbad
    · intro hl hm
      have hd0 : d = 0 := by omega
      subst hd0; simp [hl, startsR1_0_R0001] at h4
  · dsimp [pushR1, pushRun] at hnaR' ⊢
    exact validMode_sweepD_after_L1 hnaL hnaR' hg hrt
      (fun _ hm => by omega) (fun _ _ _ _ ⟨hm, _⟩ => by omega) (fun _ hm => by omega)
private theorem sweepD_L01_validMode (dL : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hnaL : noAdjL1 ((.L01, dL) :: lr) = true) (hnaR : noAdjR1 R = true)
    (hbad : isBadFin .SweepD ((.L01, dL) :: lr) R = false)
    (hvs : validSweepD ((.L01, dL) :: lr) R = true) :
    validMode .ModeB (pushL1 1 lr) R = true := by
  have hnaL' : noAdjL1 (pushL1 1 lr) = true := noAdjL1_pushL1 1 (noAdjL1_tail hnaL)
  simp only [validSweepD, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvs
  rcases hvs with ⟨hd, hndbl, hg, hns, hns_l12, hl01⟩
  rcases goodRD_not_badR hd with ⟨hnb10, hnb01, hnb001, _⟩
  have hnr0101 : startsR01R01 R = false := by
    rcases goodRD_shape hd with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have hnr001 : headR001 R = false := by
    rcases goodRD_shape hd with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have hrb : goodRB R = true := goodRD_not_R0001R01_goodRB hd hns
  cases lr with
  | nil =>
      simp [headL1] at hl01
      have hbad' : isBadFin .ModeB [(.L1, 1)] R = false := by
        apply Bool.eq_false_iff.mpr; intro hb
        rcases badFinModeB_iff hb with
          ⟨_, _, hL, _⟩ | ⟨hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
          ⟨d₁, rt, _, hR, hs⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨lr', _, hL, _, hre⟩ |
          ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · subst hR; rw [bfSD_L01_s dL d₁ hs] at hbad; nomatch hbad
        · nomatch hL
        · nomatch hL
        · injection hL with _ hlr'; subst hlr'; simp [reachesEndL12] at hre
        · nomatch hL
        · nomatch hL
        · nomatch hL
      simp [pushL1, pushRun, validMode, validModeB, noAdjL1, goodLTop2, strictL2, headL001,
        headL01, reachesL12, isSingleL01, isDoubleL01,
        hnaR, hbad', hrb, hnr0101, hnr001, hnb10, hnb01]
      cases h0 : headR0001 R <;> simp [h0] at hl01 ⊢; exact ⟨hl01.2, hl01.1⟩
  | cons f₂ lr₂ =>
      rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
      | L001 => simp [goodLTop2, strictL2, headL1] at hg
      | L01 =>
          have hhr1 : headR1 R = true := by
            cases h1 : headR1 R; · simp [isDoubleL01, h1] at hndbl
            · rfl
          have hr0001_f : headR0001 R = false := by
            rcases goodRD_shape hd with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
              first | rfl | simp [headR1] at hhr1
          cases lr₂ with
          | nil => simp [goodLTop2, strictL2, headL1] at hg
          | cons f₃ lr₃ =>
              rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
              | L01 | L001 => simp [goodLTop2, strictL2, headL1] at hg
              | L1 =>
                  dsimp [pushL1, pushRun] at hnaL' ⊢
                  dsimp [goodLTop2] at hg
                  rcases Bool.and_eq_true_iff.mp hg with ⟨hnrl, hsl⟩
                  have hnrl' : reachesL12 ((.L01, d₂) :: (.L1, d₃) :: lr₃) = false := by
                    rw [reachesL12_cons_L01]; exact (Bool.not_eq_true' _).mp hnrl
                  have hg' := goodLTop2_cons_L1_L01 1 d₂ (strictL2_imp_goodLTop2 hsl)
                  have hbad' : isBadFin .ModeB ((.L1, 1) :: (.L01, d₂) :: (.L1, d₃) :: lr₃) R
                    = false := by
                    apply Bool.eq_false_iff.mpr; intro hb
                    rcases badFinModeB_iff hb with
                      ⟨_, _, hL, _⟩ | ⟨hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
                      ⟨_, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨lr', dR2, hL, hR, hre⟩ |
                      ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · injection hL with _ hlr'; subst hlr' hR
                      rw [bfSD_L01_re dL dR2 hre] at hbad; nomatch hbad
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                  simp [validMode, validModeB, headL001, isSingleL01, isDoubleL01,
                    hnaL', hnaR, hbad', hg', hrb, hnr0101, hnr001, hr0001_f, hnb10, hnb01, hnrl']
      | L1 =>
          dsimp [pushL1, pushRun] at hnaL' ⊢
          have hg1 : strictL2 ((.L1, d₂) :: lr₂) = true := by
            dsimp [goodLTop2, strictL2, headL1] at hg; exact hg
          have hg' : goodLTop2 ((.L1, d₂ + 2) :: lr₂) = true :=
            goodLTop2_pushL1_succ 0 (L := (.L1, d₂) :: lr₂) (strictL2_imp_goodLTop2 hg1)
              (Or.inr rfl)
          have hbad' : isBadFin .ModeB ((.L1, d₂ + 2) :: lr₂) R = false := by
            apply Bool.eq_false_iff.mpr; intro hb
            rcases badFinModeB_iff hb with
              ⟨_, _, hL, _⟩ | ⟨_, hR⟩ | ⟨_, _, _, _, hR, _⟩ | ⟨_, _, hR⟩ | ⟨d₁, rt, hL, hR, hs⟩ |
              ⟨_, _, hL, _⟩ | ⟨dR2, hL, hR⟩ | ⟨_, _, hR⟩ | ⟨_, _, hL, _⟩ |
              ⟨_, _, _, hR, _⟩ | ⟨_, _, _, hR, _⟩ | ⟨lr', d₁, rt, hL, hR, hre, hs⟩
            · injection hL with h1; injection h1; omega
            · subst hR; simp [goodRD] at hd
            · subst hR; simp [goodRD] at hd
            · subst hR; simp [goodRD] at hd
            · injection hL with h1 hlr; injection h1
              have hd2 : d₂ = 2 := by omega
              subst hd2 hlr hR; rw [bfSD_re_R0001 d₁ rfl hs] at hbad; nomatch hbad
            · injection hL with h1; injection h1; omega
            · injection hL with h1 hlr; injection h1
              have hd1 : d₂ = 1 := by omega
              subst hd1 hlr hR; rw [bfSD_L01_1 dL dR2] at hbad; nomatch hbad
            · subst hR; simp [goodRD] at hd
            · injection hL with h1; injection h1; omega
            · subst hR; simp [goodRD] at hd
            · subst hR; simp [goodRD] at hd
            · injection hL with h1 hlr; injection h1
              have hd0 : d₂ = 0 := by omega
              subst hd0 hlr hR
              have hre' : reachesEndL12 ((.L01, dL) :: (.L1, 0) :: lr₂) = true := hre
              rw [bfSD_re_R0001 d₁ hre' hs] at hbad; nomatch hbad
          have hnsgl : isSingleL01 lr₂ = false := by
            cases lr₂ with | nil => rfl | cons g r3 =>
              rcases g with ⟨tg, _⟩; cases tg <;> cases r3 <;> first | rfl | simp [strictL2,
                headL1] at hg1
          have hnd2 : isDoubleL01 lr₂ = false := by
            cases lr₂ with | nil => rfl | cons g r3 =>
              rcases g with ⟨tg, _⟩; cases tg <;> first | rfl |
                (cases r3 with | nil => rfl | cons g2 _ =>
                  rcases g2 with ⟨tg2, _⟩; cases tg2 <;> first | rfl | simp [strictL2,
                    headL1] at hg1)
          cases d₂ with
          | zero =>
              have hl001_f : headL001 lr₂ = false := by
                cases lr₂ with | nil => rfl | cons g _ =>
                  rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [strictL2] at hg1
              have hrl_ok : headR1 R = false → reachesL12 lr₂ = false := by
                intro h1; simp [reachesL12, h1] at hns_l12; exact hns_l12
              cases hh1 : headR1 R <;>
                simp [validMode, validModeB, hh1, hnaL', hnaR, hbad', hg', hrb, hl001_f,
                  hnr0101, hnr001, hnb10, hnb001, hnsgl, hnd2, hrl_ok]
          | succ n0 =>
              have hl001_ok : headL001 lr₂ = true → 1 ≤ n0 ∧ (n0 = 1 → headR1 R = true) := by
                intro hl; cases lr₂ with | nil => simp [headL001] at hl | cons g r3 =>
                  rcases g with ⟨tg, _⟩; cases tg <;> try simp [headL001] at hl
                  dsimp [strictL2] at hg1
                  rcases Bool.and_eq_true_iff.mp hg1 with ⟨hd2, _⟩
                  have hd2' : 2 ≤ n0 + 1 := of_decide_eq_true hd2
                  refine ⟨by omega, fun hn1 => ?_⟩
                  subst hn1; cases h1 : headR1 R
                  · simp [reachesL12, h1] at hns_l12
                  · rfl
              change validMode .ModeB ((.L1, n0 + 3) :: lr₂) R = true
              cases hl : headL001 lr₂
              · simp [validMode, validModeB, hl, hnaL', hnaR, hbad', hg', hrb,
                  hnr0101, hnr001, hnb10, hnb001, hnsgl, hnd2]
              · rcases hl001_ok hl with ⟨hn01, hn1r⟩
                cases n0 with
                | zero => omega
                | succ m0 =>
                    cases m0 with
                    | zero =>
                        have hh1 := hn1r rfl
                        simp [validMode, validModeB, hl, hh1, hnaL', hnaR, hbad', hg', hrb,
                          hnr0101, hnr001, hnb10, hnb001, hnsgl, hnd2]
                    | succ m1 =>
                        change validMode .ModeB ((.L1, m1 + 5) :: lr₂) R = true
                        simp [validMode, validModeB, hl, hnaL', hnaR, hbad', hg', hrb,
                          hnr0101, hnr001, hnb10, hnb001, hnsgl, hnd2]
private theorem sweepD_validMode (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys)
    (hvm : validMode .SweepD L R = true)
    (hsm : stepMacro (mkSys .SweepD L R) = some s') :
    validMode s'.mode s'.L s'.R = true := by
  simp only [validMode, Bool.and_eq_true, Bool.not_eq_true'] at hvm
  rcases hvm with ⟨⟨⟨hnaL, hnaR⟩, hbad⟩, hvs⟩
  cases L with
  | nil =>
      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'; dsimp only [mkSys]
      simp only [validSweepD, isDoubleL01, Bool.false_and, Bool.not_false, Bool.and_true,
        goodLTop2, strictL2, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hvs
      rcases hvs with ⟨hd, hns⟩
      have hrb := goodRD_not_R0001R01_goodRB hd hns
      have hbad' : isBadFin .ModeB [(.L1, 0)] R = false := by
        apply Bool.eq_false_iff.mpr; intro h
        rcases badFinModeB_iff h with
          ⟨d₂, rt, _, hR, hs⟩ | ⟨hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
          ⟨_, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
          ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩
        · subst hR; simp [isBadFin, badFinSweepD, hs] at hbad
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
      have hnr0101 : startsR01R01 R = false := by
        rcases goodRD_shape hd with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
      have hnr001 : headR001 R = false := by
        rcases goodRD_shape hd with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
      simp [validMode, validModeB, noAdjL1, goodLTop2, strictL2, headL001, reachesL12,
        isSingleL01, cleanHaltL, hnaR, hbad', hrb, hd, hnr0101, hnr001]
  | cons fL lr =>
      rcases fL with ⟨tL, dL⟩; cases tL with
      | L1 =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          exact sweepD_L1_validMode dL lr R hnaL hnaR hbad hvs
      | L01 =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'
          exact sweepD_L01_validMode dL lr R hnaL hnaR hbad hvs
      | L001 =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'; dsimp only [mkSys]
          have hnaL' : noAdjL1 ((.L1, 0) :: (.L01, 0) :: lr) = true := by
            dsimp [noAdjL1]; exact noAdjL1_tail hnaL
          simp only [validSweepD, isDoubleL01, Bool.false_and, Bool.not_false, Bool.and_true,
            goodLTop2, strictL2, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvs
          rcases hvs with ⟨hd, hh1, hnrl, hs2, hns, hr1, hn11⟩
          have hrb := goodRD_not_R0001R01_goodRB hd hns
          have hsl : strictL2 ((.L01, 0) :: lr) = true := by simp [strictL2, hh1, hs2]
          have hg' := goodLTop2_cons_L1_L01 0 0 (strictL2_imp_goodLTop2 hsl)
          have hnsgl : isSingleL01 ((.L01, 0) :: lr) = false := by
            cases lr with | nil => simp [headL1] at hh1 | cons _ _ => rfl
          have hnrl' : reachesL12 ((.L01, 0) :: lr) = false := by
            rw [reachesL12_cons_L01]; exact hnrl
          have hnr0101 : startsR01R01 R = false := by
            rcases goodRD_shape hd with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
          have hnr001 : headR001 R = false := by
            rcases goodRD_shape hd with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
          simp [validMode, validModeB, isBadFin, badFinModeB, headL001, hnaL', hnaR, hg', hrb, hd,
            hr1, hn11, hsl, hnsgl, hnrl', hnr0101, hnr001]
private theorem fwdA_R01_validMode (dR : ℕ) (rr : List (TokR × ℕ)) (L : List (TokL × ℕ))
    (s' : Sys) (hnaL : noAdjL1 L = true) (hnaR : noAdjR1 ((.R01, dR) :: rr) = true)
    (hvf : validFwdA L ((.R01, dR) :: rr) = true)
    (hsm : stepMacro (mkSys .FwdA L ((.R01, dR) :: rr)) = some s') :
    validMode s'.mode s'.L s'.R = true := by
  have hnaR' : noAdjR1 rr = true := noAdjR1_tail hnaR
  simp only [validFwdA, goodRA, goodRTail, startsR0001R01, headR01, Bool.false_and,
    Bool.not_false, Bool.true_and, ite_true, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvf
  rcases hvf with ⟨hn01_1, hhr1, hpr, _, hL⟩
  cases rr with
  | nil => simp [headR1] at hhr1
  | cons g rr₂ =>
      rcases g with ⟨tg, d₂⟩; cases tg with
      | R01 | R001 | R0001 => simp [headR1] at hhr1
      | R1 =>
          dsimp [pureR] at hpr
          have hra' : goodRA ((.R1, d₂) :: rr₂) = true :=
            pureR_imp_goodRA (by dsimp [pureR]; exact hpr)
          have hns11 : isSingleR1_1 ((.R1, d₂) :: rr₂) = false := by
            cases d₂ with | zero => rfl | succ n0 =>
              cases n0 with | succ _ => rfl | zero =>
                cases rr₂ with | nil => simp [isR01_R1_1] at hn01_1 | cons _ _ => rfl
          have hn11_r : startsR1_1_R0001 ((.R1, d₂) :: rr₂) = false := by
            cases d₂ with | zero => rfl | succ n0 =>
              cases n0 with | succ _ => rfl | zero =>
                cases rr₂ with | nil => rfl | cons h _ =>
                  rcases h with ⟨th, _⟩; cases th <;> first | rfl | simp [pureR] at hpr
          have hbad_f : ∀ lr', isBadFin .FwdA ((.L1, 0) :: lr') ((.R1, d₂) :: rr₂) = false := by
            intro lr'; apply Bool.eq_false_iff.mpr; intro hb
            rcases badFinFwdA_iff hb with
              ⟨dR2, _, hR⟩ | ⟨_, _, hR⟩ | ⟨_, _, _, _, hR, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
              ⟨_, _, hR⟩ | ⟨_, hL, _⟩ | ⟨_, _, hR⟩ | ⟨_, hL, _⟩ |
              ⟨_, _, _, hR, _⟩ | ⟨dR2, hR, _⟩
            · injection hR with _ h2; subst h2; simp [pureR] at hpr
            · nomatch hR
            · nomatch hR
            · nomatch hL
            · nomatch hL
            · nomatch hR
            · nomatch hL
            · rw [hR] at hns11; nomatch hns11
            · nomatch hL
            · nomatch hR
            · injection hR with _ h2; subst h2; simp [pureR] at hpr
          cases L with
          | nil => nomatch hsm
          | cons fL lr =>
              rcases fL with ⟨tL, d0⟩; cases tL with
              | L001 => nomatch hsm
              | L1 =>
                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'; dsimp only [mkSys]
                  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hL
                  rcases hL with ⟨hsL, hd1, h3, _⟩
                  have hd1' : 1 ≤ d0 := of_decide_eq_true hd1
                  cases d0 with
                  | zero => omega
                  | succ m =>
                      dsimp [peelL1]
                      have hnaL' : noAdjL1 ((.L1, 0) :: (.L01, 0) :: (.L1, m) :: lr) = true := by
                        dsimp [noAdjL1]; exact noAdjL1_peelL1 (m + 1) hnaL
                      have hsl_m : strictL2 ((.L1, m) :: lr) = true := by
                        dsimp [strictL2] at hsL ⊢
                        rcases Bool.and_eq_true_iff.mp hsL with ⟨htop, hrest⟩
                        refine Bool.and_eq_true_iff.mpr ⟨?_, hrest⟩
                        cases lr with
                        | nil => rfl
                        | cons fl2 _ =>
                            rcases fl2 with ⟨tl2, _⟩; cases tl2 with
                            | L1 => nomatch htop
                            | L01 => rfl
                            | L001 =>
                                simp [headNotL001] at h3
                                exact decide_eq_true (by omega)
                      have hg' : goodLTop2 ((.L01, 0) :: (.L1, m) :: lr) = true :=
                        strictL2_imp_goodLTop2 (by dsimp [strictL2, headL1]; exact hsl_m)
                      simp [validMode, validFwdA, headNotL001, startsR0001R01, headR01, headR0001,
                        headL001, isSingleL01, isDoubleL01, hnaL', hnaR', hbad_f, hra', hg']
              | L01 =>
                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'; dsimp only [mkSys]
                  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hL
                  rcases hL with ⟨hhl1, hsL, hnrl, hnr01_bad⟩
                  have hnaL' : noAdjL1 ((.L1, 0) :: (.L001, 0) :: lr) = true := by
                    dsimp [noAdjL1]; exact noAdjL1_tail hnaL
                  have hnrt : reachesL12Tail lr = false := by
                    rw [← reachesL12_cons_L01 d0 lr]; exact hnrl
                  have hg' : goodLTop2 ((.L001, 0) :: lr) = true := by
                    dsimp [strictL2] at hsL
                    rcases Bool.and_eq_true_iff.mp hsL with ⟨_, hsl_lr⟩
                    simp [goodLTop2, strictL2, hhl1, hnrt, hsl_lr]
                  have hn10_r001s : startsR1_0_R001s ((.R1, d₂) :: rr₂) = false := by
                    cases d₂ <;> exact hnr01_bad
                  simp [validMode, validFwdA, headNotL001, startsR0001R01, headR01, headR1,
                    headR0001,
                    headL001, isSingleL01, isDoubleL01, hnaL', hnaR', hbad_f, hra', hg',
                    hns11, hn11_r, hn10_r001s]
private theorem fwdA_R1_validMode (dR : ℕ) (rr : List (TokR × ℕ)) (L : List (TokL × ℕ))
    (hnaL : noAdjL1 L = true) (hnaR : noAdjR1 ((.R1, dR) :: rr) = true)
    (hbad : isBadFin .FwdA L ((.R1, dR) :: rr) = false)
    (hvf : validFwdA L ((.R1, dR) :: rr) = true) :
    validMode .FwdA (pushL1 dR L) rr = true := by
  have hnaL' := noAdjL1_pushL1 dR hnaL
  have hnaR' := noAdjR1_tail hnaR
  have hnr1_rr : headR1 rr = false := by
    cases rr with | nil => rfl | cons g _ =>
      rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [noAdjR1] at hnaR
  have hra_top : goodRA ((.R1, dR) :: rr) = true := by
    simp only [validFwdA, Bool.and_eq_true, and_assoc] at hvf; exact hvf.1
  have hnr01_rr : headR01 rr = false := by
    cases rr with | nil => rfl | cons g _ =>
      rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [goodRA, goodRTail, pureR] at hra_top
  have hns_rr : startsR0001R01 rr = false := by
    cases rr with | nil => rfl | cons g rt =>
      rcases g with ⟨tg, _⟩; cases tg <;> try rfl
      cases rt with | nil => rfl | cons g2 _ =>
        rcases g2 with ⟨tg2, _⟩; cases tg2 <;>
          first | rfl | (dsimp [goodRA, pureR] at hra_top; nomatch hra_top)
  have hra_rr : goodRA rr = true := by
    cases rr with | nil => rfl | cons g rt =>
      rcases g with ⟨tg, _⟩; cases tg with
      | R1 => simp [headR1] at hnr1_rr
      | R01 => simp [headR01] at hnr01_rr
      | R001 => dsimp [goodRA, goodRTail, isR01_R1_1] at hra_top ⊢; exact hra_top
      | R0001 =>
          have hprt : pureR rt = true := by dsimp [goodRA] at hra_top; exact hra_top
          simp [goodRA, pureR_isR01_bad_false hprt, pureR_imp_goodRTail hprt]
  cases L with
  | nil => simp [validFwdA] at hvf
  | cons fL lr =>
      rcases fL with ⟨tL, d0⟩; cases tL with
      | L001 => simp [validFwdA, headNotL001] at hvf
      | L01 =>
          simp only [validFwdA, headNotL001, startsR0001R01, headR01, headR0001, startsR0001_bad,
            isR001s_R1_0, reduceCtorEq, decide_true, decide_false, Bool.and_false, Bool.or_false,
            Bool.false_and, Bool.not_false, Bool.true_and, ite_false, Bool.and_eq_true,
            Bool.not_eq_true', and_assoc] at hvf
          rcases hvf with ⟨_, _, hn_l12, hrest⟩
          cases hsgl : isSingleL01 ((.L01, d0) :: lr)
          · simp [hsgl] at hrest; rcases hrest with ⟨hgL, hhl⟩
            cases lr with
            | nil => simp [isSingleL01] at hsgl
            | cons f₂ lr₂ =>
                rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                | L01 | L001 => simp [headL1] at hhl
                | L1 =>
                    dsimp [pushL1, pushRun] at hnaL' ⊢
                    have hbad' : isBadFin .FwdA ((.L1, dR) :: (.L01, d0) :: (.L1, d₂) :: lr₂) rr
                      = false := by
                      apply Bool.eq_false_iff.mpr; intro hb
                      rcases badFinFwdA_iff hb with
                        ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
                        ⟨_, hL, hR⟩ | ⟨_, hL, _⟩ | ⟨_, _, hR⟩ | ⟨_, _, hR⟩ |
                        ⟨lr', d₁, hL, hR, hre⟩ | ⟨_, hR, _⟩
                      · nomatch hL
                      · nomatch hL
                      · nomatch hL
                      · nomatch hL
                      · nomatch hL
                      · injection hL with h1 h2; injection h1 with _ hdR; injection h2 with _ h3
                        injection h3 with hd2 hlr2; injection hd2 with _ hd2
                        subst hdR hd2 hlr2 hR; rw [bfFA_L01_1 d0] at hbad; nomatch hbad
                      · nomatch hL
                      · subst hR; simp [headR1] at hnr1_rr
                      · subst hR; simp [headR1] at hnr1_rr
                      · injection hL with h1 hlr'; injection h1 with _ hdR
                        subst hdR hlr' hR; rw [bfFA_re_R10 d₁ hre] at hbad; nomatch hbad
                      · subst hR; simp [headR1] at hnr1_rr
                    have hdR_ok : (decide (dR = 0) && reachesL12 ((.L01, d0) :: (.L1, d₂) :: lr₂) &&
                        (decide (rr = []) || headR0001 rr)) = false := by
                      cases dR with
                      | succ _ => rfl
                      | zero =>
                          cases rr with
                          | nil => simp [isSingleR1_0] at hn_l12; simp [hn_l12]
                          | cons gr _ =>
                              rcases gr with ⟨tgr, _⟩; cases tgr with
                              | R1 | R01 | R001 => simp [headR0001]
                              | R0001 => simp [startsR1_0_R0001] at hn_l12; simp [hn_l12]
                    simp [validMode, validFwdA, headNotL001, headL001, isSingleL01, isDoubleL01,
                      hnaL', hnaR', hbad', hra_rr, hns_rr, hnr01_rr, hgL, hdR_ok]
          · simp [hsgl] at hrest
      | L1 =>
          have hsgl_top : isSingleL01 ((.L1, d0) :: lr) = false := rfl
          simp only [validFwdA, headNotL001, startsR0001R01, headR01, headR0001, hsgl_top,
            reduceCtorEq, decide_true, decide_false, Bool.false_or, Bool.or_false, Bool.and_false,
            Bool.false_and, Bool.not_false, Bool.true_and, ite_false, Bool.and_eq_true,
              and_assoc] at hvf
          rcases hvf with ⟨_, hrest⟩
          cases hsgl : isSingleL01 lr
          · simp [hsgl] at hrest; rcases hrest with ⟨hg_lr, hbody⟩
            dsimp [pushL1, pushRun] at hnaL' ⊢
            have hbad' : isBadFin .FwdA ((.L1, d0 + dR + 1) :: lr) rr = false := by
              apply Bool.eq_false_iff.mpr; intro hb
              rcases badFinFwdA_iff hb with
                ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, _, hR⟩ | ⟨d₁, hL, hR⟩ |
                ⟨dL, hL, hR⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hR⟩ |
                ⟨_, _, hL, _⟩ | ⟨_, hR, _⟩
              · injection hL with h1; injection h1; omega
              · injection hL with h1; injection h1; omega
              · injection hL with h1; injection h1; omega
              · subst hR; simp [headR1] at hnr1_rr
              · injection hL with h1 hlr; injection h1
                subst hlr hR
                rcases (show (d0 = 0 ∧ dR = 1) ∨ (d0 = 1 ∧ dR = 0) by
                  omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [bfFA_L10_R11 d₁] at hbad; nomatch hbad
                · rw [bfFA_L11_R10 d₁] at hbad; nomatch hbad
              · injection hL with h1 hlr; injection h1
                subst hlr hR
                rcases (show (d0 = 0 ∧ dR = 1) ∨ (d0 = 1 ∧ dR = 0) by
                  omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [bfFA_L10_1 dL] at hbad; nomatch hbad
                · rw [bfFA_L11_1 dL] at hbad; nomatch hbad
              · nomatch hL
              · injection hL with h1; injection h1; omega
              · subst hR; simp [headR1] at hnr1_rr
              · injection hL with h1; injection h1; omega
              · subst hR; simp [headR1] at hnr1_rr
            have hbody' : (if isDoubleL01 lr then headR0001 rr || headR1_and_R0001_second rr
                else if headL001 lr then
                  match d0 + dR + 1 with
                  | 0 =>
                      headR1 rr && !isSingleR1_1 rr && !startsR1_1_R0001 rr && !startsR1_0_R001s rr
                  | 1 => !isSingleR1_0 rr && !startsR1_0_R0001 rr && !isR001s_R1_0 rr
                  | 2 => decide (rr ≠ []) && !headR0001 rr
                  | _ + 3 => true
                else true) = true := by
              cases hdbl : isDoubleL01 lr
              · simp [hdbl] at hbody ⊢
                cases hl001 : headL001 lr
                · simp
                · simp [hl001] at hbody ⊢
                  cases hm : d0 + dR with
                  | zero =>
                      have : d0 = 0 ∧ dR = 0 := by omega
                      rcases this with ⟨rfl, rfl⟩
                      simp only [startsR1_0_R001s, Bool.and_eq_true, Bool.not_eq_true',
                        and_assoc] at hbody
                      have hnr001s : isR001s_R1_0 rr = false := hbody.2.2.2
                      dsimp
                      cases rr with
                      | nil => simp [isSingleR1_0, startsR1_0_R0001, hnr001s]
                      | cons gr _ =>
                          rcases gr with ⟨tgr, _⟩; cases tgr with
                          | R1 => simp [headR1] at hnr1_rr
                          | R01 | R001 | R0001 => simp [isSingleR1_0, startsR1_0_R0001, hnr001s]
                  | succ m0 =>
                      cases m0 with
                      | succ n2 => rfl
                      | zero =>
                          cases d0 with
                          | zero =>
                              have hdR1 : dR = 1 := by omega
                              subst hdR1
                              cases rr with
                              | nil => simp [isSingleR1_1] at hbody
                              | cons gr _ =>
                                  rcases gr with ⟨tgr, _⟩; cases tgr <;>
                                    first | rfl | simp [startsR1_1_R0001] at hbody
                          | succ n0 =>
                              have : n0 = 0 ∧ dR = 0 := by omega
                              rcases this with ⟨rfl, rfl⟩
                              cases rr with
                              | nil => simp [isSingleR1_0] at hbody
                              | cons gr _ =>
                                  rcases gr with ⟨tgr, _⟩; cases tgr <;>
                                    first | rfl | simp [startsR1_0_R0001] at hbody
              · simp [hdbl] at hbody ⊢
                have hr0001_rr : headR0001 rr = true := by
                  cases d0 <;> (cases rr with
                    | nil => simp [headR1_and_R0001_second] at hbody
                    | cons gr _ => rcases gr with ⟨tgr, _⟩; cases tgr <;>
                        first | rfl | simp [headR1_and_R0001_second] at hbody)
                simp [hr0001_rr]
            have hnz : d0 + dR + 1 ≠ 0 := by omega
            have hsgl_p : isSingleL01 ((.L1, d0 + dR + 1) :: lr) = false := rfl
            simp only [validMode, validFwdA, headNotL001, hsgl_p, hsgl, hnaL', hnaR', hbad',
              hra_rr, hns_rr, hnr01_rr, hg_lr, hnz, reduceCtorEq, ne_eq, not_false_eq_true,
              decide_true, decide_false, Bool.and_true, Bool.false_and, Bool.and_false,
              Bool.false_or, Bool.not_false, Bool.true_and, ite_false]
            exact hbody'
          · simp [hsgl] at hrest
private theorem consume00R_goodRB {R : List (TokR × ℕ)}
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false) (hra : goodRA R = true) :
    goodRB (consume00R R) = true := by
  cases R with
  | nil => rfl
  | cons g rr =>
      rcases g with ⟨tg, _⟩; cases tg with
      | R1 => simp [headR1] at hnr1
      | R01 => simp [headR01] at hnr01
      | R001 =>
          dsimp [goodRA, goodRTail, isR01_R1_1, pureR] at hra
          exact pureR_pushR1_goodRB 0 hra
      | R0001 => simp only [goodRA, Bool.and_eq_true] at hra; exact hra.2

private theorem consume00R_headR001_f {R : List (TokR × ℕ)}
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false) :
    headR001 (consume00R R) = false ∧ headR0001 (consume00R R) = false := by
  cases R with
  | nil => exact ⟨rfl, rfl⟩
  | cons g rr =>
      rcases g with ⟨tg, _⟩; cases tg with
      | R1 => simp [headR1] at hnr1
      | R01 => simp [headR01] at hnr01
      | R001 =>
          cases rr with
          | nil => exact ⟨rfl, rfl⟩
          | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> exact ⟨rfl, rfl⟩
      | R0001 => exact ⟨rfl, rfl⟩

private theorem consume00R_startsR01R01 {R : List (TokR × ℕ)}
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false) :
    startsR01R01 (consume00R R) = startsR0001R01 R := by
  cases R with
  | nil => rfl
  | cons g rr =>
      rcases g with ⟨tg, _⟩; cases tg with
      | R1 => simp [headR1] at hnr1
      | R01 => simp [headR01] at hnr01
      | R001 =>
          cases rr with
          | nil => rfl
          | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> rfl
      | R0001 =>
          cases rr with
          | nil => rfl
          | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> rfl

private theorem consume00R_not_R1_R0001 {R : List (TokR × ℕ)} {k d₂ : ℕ} {rt : List (TokR × ℕ)}
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false) (hra : goodRA R = true) :
    consume00R R ≠ (.R1, k) :: (.R0001, d₂) :: rt := by
  cases R with
  | nil => intro h; nomatch h
  | cons g rr =>
      rcases g with ⟨tg, _⟩; cases tg with
      | R1 => simp [headR1] at hnr1
      | R01 => simp [headR01] at hnr01
      | R0001 => intro h; nomatch h
      | R001 =>
          dsimp [goodRA, goodRTail, isR01_R1_1, pureR] at hra
          cases rr with
          | nil => intro h; nomatch h
          | cons g2 rr2 =>
              rcases g2 with ⟨tg2, _⟩; cases tg2 with
              | R01 | R0001 => simp [pureR] at hra
              | R001 => intro h; nomatch h
              | R1 =>
                  cases rr2 with
                  | nil => intro h; nomatch h
                  | cons g3 _ =>
                      rcases g3 with ⟨tg3, _⟩; cases tg3 with
                      | R1 | R01 | R001 => intro h; nomatch h
                      | R0001 => simp [pureR] at hra

private theorem consume00R_eq_nil {R : List (TokR × ℕ)}
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false) (hc : consume00R R = []) : R = [] := by
  cases R with
  | nil => rfl
  | cons g rr =>
      rcases g with ⟨tg, _⟩; cases tg with
      | R1 => simp [headR1] at hnr1
      | R01 => simp [headR01] at hnr01
      | R0001 => nomatch hc
      | R001 =>
          cases rr with
          | nil => nomatch hc
          | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> nomatch hc

private theorem consume00R_eq_single_R01 {R : List (TokR × ℕ)} {d₁ : ℕ}
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false)
    (hc : consume00R R = [(.R01, d₁)]) : ∃ dg, R = [(.R0001, dg)] := by
  cases R with
  | nil => nomatch hc
  | cons g rr =>
      rcases g with ⟨tg, dg⟩; cases tg with
      | R1 => simp [headR1] at hnr1
      | R01 => simp [headR01] at hnr01
      | R001 =>
          cases rr with
          | nil => nomatch hc
          | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> nomatch hc
      | R0001 =>
          injection hc with _ hrr; subst hrr; exact ⟨dg, rfl⟩

private theorem consume00R_eq_single_R1_3 {R : List (TokR × ℕ)}
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false)
    (hc : consume00R R = [(.R1, 3)]) : ∃ dg, R = [(.R001, dg), (.R1, 2)] := by
  cases R with
  | nil => nomatch hc
  | cons g rr =>
      rcases g with ⟨tg, dg⟩; cases tg with
      | R1 => simp [headR1] at hnr1
      | R01 => simp [headR01] at hnr01
      | R0001 => nomatch hc
      | R001 =>
          cases rr with
          | nil => nomatch hc
          | cons g2 rr2 =>
              rcases g2 with ⟨tg2, d2⟩; cases tg2 with
              | R01 | R001 | R0001 => nomatch hc
              | R1 =>
                  dsimp [consume00R, pushR1, pushRun] at hc
                  injection hc with h1 hrr2; injection h1; have hd2 : d2 = 2 := by omega
                  subst hd2 hrr2; exact ⟨dg, rfl⟩

private theorem fwdA_other_L01_validMode (d0 : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hnaL : noAdjL1 ((.L01, d0) :: lr) = true) (hnaR : noAdjR1 R = true)
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false)
    (hvf : validFwdA ((.L01, d0) :: lr) R = true) :
    validMode .ModeB (pushL1 1 ((.L01, d0) :: lr)) (consume00R R) = true := by
  have hnaL' := noAdjL1_pushL1 1 hnaL
  have hnaR' := noAdjR1_consume00R hnaR
  have hn10_r : isSingleR1_0 R = false ∧ startsR1_0_R0001 R = false := by
    cases R with
    | nil => exact ⟨rfl, rfl⟩
    | cons g _ =>
        rcases g with ⟨tg, _⟩; cases tg <;> first | exact ⟨rfl, rfl⟩ | simp [headR1] at hnr1
  simp only [validFwdA, headNotL001, hnr01, hn10_r.1, hn10_r.2, reduceCtorEq, ne_eq, eq_self,
    not_true_eq_false, ite_false, decide_true, decide_false, Bool.false_or, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.not_false, Bool.true_and, true_and,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvf
  rcases hvf with ⟨hra, hns0001_bad, hn_l12, hbody⟩
  have hrb := consume00R_goodRB hnr1 hnr01 hra
  rcases consume00R_headR001_f hnr1 hnr01 with ⟨hnr001_c, hnr0001_c⟩
  rcases consume00R_bad_props hnr1 hnr01 hra with ⟨hnb10_c, hnb01_c, hc_r001s⟩
  rw [hns0001_bad] at hnb01_c
  dsimp [pushL1, pushRun] at hnaL' ⊢
  have hbad' : isBadFin .ModeB ((.L1, 1) :: (.L01, d0) :: lr) (consume00R R) = false := by
    apply Bool.eq_false_iff.mpr; intro hb
    rcases badFinModeB_iff hb with
      ⟨_, _, hL, _⟩ | ⟨hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
      ⟨_, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, d₂, _, hR, _⟩ |
      ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩
    · nomatch hL
    · nomatch hL
    · nomatch hL
    · nomatch hL
    · nomatch hL
    · nomatch hL
    · nomatch hL
    · nomatch hL
    · exact consume00R_not_R1_R0001 hnr1 hnr01 hra hR
    · nomatch hL
    · nomatch hL
    · nomatch hL
  cases hsgl : isSingleL01 ((.L01, d0) :: lr)
  · simp [hsgl] at hbody; rcases hbody with ⟨hgL, hhl⟩
    have hg' := goodLTop2_cons_L1_L01 1 d0 hgL
    have hr1_ok : (headR1 (consume00R R) && isDoubleL01 ((.L01, d0) :: lr)) = false := by
      cases hh1 : headR1 (consume00R R)
      · rfl
      · have hr0001_f : headR0001 R = false := by
          cases R with | nil => simp [consume00R, headR1] at hh1 | cons g rr =>
            rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [consume00R, headR1] at hh1
        cases hhl1 : headL1 lr
        · simp [hhl1, hr0001_f] at hhl
        · cases lr with | nil => simp [headL1] at hhl1 | cons f2 _ =>
            rcases f2 with ⟨t2, _⟩; cases t2 <;> first | rfl | simp [headL1] at hhl1
    have hdbl_ok : (if isDoubleL01 ((.L01, d0) :: lr) then headR01 (consume00R R) else true)
      = true := by
      cases hd2 : isDoubleL01 ((.L01, d0) :: lr)
      · rfl
      · have hhl1 : headL1 lr = false := by
          cases lr with | nil => simp [isDoubleL01] at hd2 | cons f2 _ =>
            rcases f2 with ⟨t2, _⟩; cases t2 <;> first | rfl | simp [isDoubleL01] at hd2
        simp [hhl1] at hhl
        cases R with | nil => simp [headR0001] at hhl | cons g rr =>
          rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [headR0001] at hhl
    simp [validMode, validModeB, headL001, hsgl, hnaL', hnaR', hbad', hg', hrb,
      hnr001_c, hnr0001_c, hnb10_c, hnb01_c, hc_r001s, hn_l12, hr1_ok, hdbl_ok]
  · simp [hsgl] at hbody
    cases lr with
    | cons _ _ => simp [isSingleL01] at hsgl
    | nil =>
        have hc01 : headR1 (consume00R R) = false := by
          cases R with | nil => simp [headR0001] at hbody | cons g rr =>
            rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [headR0001] at hbody
        simp [validMode, validModeB, goodLTop2, headL001, reachesL12, isDoubleL01,
          hnaL', hnaR', hbad', hrb, hnr001_c, hnr0001_c, hnb10_c, hnb01_c, hc01]
private theorem reachesEndL12_imp_headL01 {L : List (TokL × ℕ)} (h : reachesEndL12 L = true) :
    headL01 L = true := by
  cases L with
  | nil => nomatch h
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | rfl | nomatch h

private theorem fwdA_other_L1_validMode (d0 : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hnaL : noAdjL1 ((.L1, d0) :: lr) = true) (hnaR : noAdjR1 R = true)
    (hbad : isBadFin .FwdA ((.L1, d0) :: lr) R = false)
    (hnr1 : headR1 R = false) (hnr01 : headR01 R = false)
    (hvf : validFwdA ((.L1, d0) :: lr) R = true) :
    validMode .ModeB (pushL1 1 ((.L1, d0) :: lr)) (consume00R R) = true := by
  have hnaL' := noAdjL1_pushL1 1 hnaL
  have hnaR' := noAdjR1_consume00R hnaR
  have hsgl_top : isSingleL01 ((.L1, d0) :: lr) = false := rfl
  simp only [validFwdA, headNotL001, hsgl_top, hnr01, reduceCtorEq, ne_eq, not_false_eq_true,
    ite_false, decide_true, decide_false, Bool.false_and, Bool.false_or, Bool.true_and,
    Bool.and_true, Bool.not_false, Bool.and_eq_true, Bool.not_eq_true'] at hvf
  rcases hvf with ⟨hra, hns_r, hn_d0_l12, hbody⟩
  have hrb := consume00R_goodRB hnr1 hnr01 hra
  rcases consume00R_headR001_f hnr1 hnr01 with ⟨hnr001_c, hnr0001_c⟩
  rcases consume00R_bad_props hnr1 hnr01 hra with ⟨hnb10_c, _, hc_r001s⟩
  have hnb001_c := consume00R_not_R001_bad hnr1 hnr01
  have hns01_c : startsR01R01 (consume00R R) = false := by
    rw [consume00R_startsR01R01 hnr1 hnr01]; exact hns_r
  dsimp [pushL1, pushRun] at hnaL' ⊢
  cases hsgl : isSingleL01 lr
  · simp [hsgl] at hbody; rcases hbody with ⟨hg_lr, hrest⟩
    have hg' : goodLTop2 ((.L1, d0 + 2) :: lr) = true := by
      cases lr with
      | nil => rfl
      | cons f₂ r₂ =>
          rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
          | L1 => simp [noAdjL1] at hnaL
          | L01 => exact goodLTop2_cons_L1_L01 (d0 + 2) d₂ hg_lr
          | L001 => dsimp [goodLTop2, strictL2] at hg_lr ⊢; simp [hg_lr]
    have hbad' : isBadFin .ModeB ((.L1, d0 + 2) :: lr) (consume00R R) = false := by
      apply Bool.eq_false_iff.mpr; intro hb
      rcases badFinModeB_iff hb with
        ⟨_, _, hL, _⟩ | ⟨hL, hR⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, hR⟩ | ⟨_, _, _, hR, _⟩ |
        ⟨_, _, hL, _⟩ | ⟨_, _, hR⟩ | ⟨dL, hL, hR⟩ | ⟨_, _, hL, _⟩ |
        ⟨_, lr', hL, hR, hre⟩ | ⟨_, _, hL, hR, hre⟩ | ⟨_, _, _, _, hR, _⟩
      · injection hL with h1; injection h1; omega
      · have hd0 : d0 = 0 := by injection hL with h1 _; injection h1; omega
        injection hL with _ hlr
        rcases consume00R_eq_single_R1_3 hnr1 hnr01 hR with ⟨dg, rfl⟩
        subst hd0 hlr; rw [bfFA_L10_R001 dg] at hbad; nomatch hbad
      · injection hL with _ hlr; subst hlr; simp [isSingleL01] at hsgl
      · have hd0 : d0 = 2 := by injection hL with h1 _; injection h1; omega
        injection hL with _ hlr
        rcases consume00R_eq_single_R01 hnr1 hnr01 hR with ⟨dg, rfl⟩
        subst hd0 hlr; rw [bfFA_L12_R0001 dg] at hbad; nomatch hbad
      · rw [hR] at hnr0001_c; nomatch hnr0001_c
      · injection hL with h1; injection h1; omega
      · exact consume00R_not_R1_R0001 hnr1 hnr01 hra hR
      · have hd0 : d0 = 2 := by injection hL with h1 _; injection h1; omega
        injection hL with _ hlr
        have hR0 := consume00R_eq_nil hnr1 hnr01 hR
        subst hd0 hlr hR0; rw [bfFA_L12_1 dL] at hbad; nomatch hbad
      · injection hL with h1; injection h1; omega
      · have hd0 : d0 = 2 := by injection hL with h1 _; injection h1; omega
        injection hL with _ hlr
        have hR0 := consume00R_eq_nil hnr1 hnr01 hR
        have hh01 := reachesEndL12_imp_headL01 hre
        have hdbl : isDoubleL01 lr = true := by
          subst hlr; cases lr' with | nil => nomatch hh01 | cons g _ =>
            rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | nomatch hh01
        subst hd0 hR0; simp [hdbl, headR0001, headR1_and_R0001_second] at hrest
      · have hd0 : d0 = 0 := by injection hL with h1 _; injection h1; omega
        injection hL with _ hlr
        rcases consume00R_eq_single_R01 hnr1 hnr01 hR with ⟨dg, rfl⟩
        subst hd0 hlr; rw [bfFA_L10_re dg hre] at hbad; nomatch hbad
      · rw [hR] at hnr0001_c; nomatch hnr0001_c
    have hl001_ok : (if headL001 lr then
          decide (3 ≤ d0 + 2) && !(decide (d0 + 2 = 4) && !headR1 (consume00R R))
        else true) = true := by
      cases hl : headL001 lr
      · rfl
      · have hd2_f : isDoubleL01 lr = false := by
          cases lr with | nil => simp [headL001] at hl | cons f _ =>
            rcases f with ⟨t, _⟩; cases t <;> first | rfl | simp [headL001] at hl
        simp [hd2_f, hl] at hrest
        cases d0 with
        | zero => simp [hnr1] at hrest
        | succ n0 => cases n0 with
          | zero => rfl
          | succ n1 => cases n1 with
            | succ n2 => simp
            | zero =>
                cases R with
                | nil => simp at hrest
                | cons g rr =>
                    rcases g with ⟨tg, dg⟩; cases tg with
                    | R1 => simp [headR1] at hnr1
                    | R01 => simp [headR01] at hnr01
                    | R0001 => simp [headR0001] at hrest
                    | R001 =>
                        cases rr with
                        | nil => rfl
                        | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> rfl
    have hd3_ok : ((decide (d0 + 2 = 3) && headL001 lr) && isR001s_R1_0 R) = false := by
      cases d0 with
      | zero => rfl
      | succ n0 => cases n0 with
        | succ _ => rfl
        | zero =>
            cases hl : headL001 lr
            · rfl
            · have hd2_f : isDoubleL01 lr = false := by
                cases lr with | nil => simp [headL001] at hl | cons f _ =>
                  rcases f with ⟨t, _⟩; cases t <;> first | rfl | simp [headL001] at hl
              simp [hd2_f, hl] at hrest
              exact hrest.2
    cases hd2 : isDoubleL01 lr
    · cases d0 with
      | zero =>
          have hl001_f : headL001 lr = false := by
            cases h : headL001 lr <;> simp [h] at hl001_ok; rfl
          have hrl_ok : headR1 (consume00R R) = false → reachesL12 lr = false := by
            intro hc1
            have hr_or : (decide (R = []) || headR0001 R) = true := by
              cases R with
              | nil => rfl
              | cons g rr =>
                  rcases g with ⟨tg, _⟩; cases tg with
                  | R1 => simp [headR1] at hnr1
                  | R01 => simp [headR01] at hnr01
                  | R0001 => rfl
                  | R001 =>
                      cases rr with
                      | nil => simp [consume00R, pushR1, pushRun, headR1] at hc1
                      | cons g2 _ =>
                          rcases g2 with ⟨tg2, _⟩; cases tg2 <;>
                            simp [consume00R, pushR1, pushRun, headR1] at hc1
            simp [hr_or] at hn_d0_l12; exact hn_d0_l12
          cases hc1 : headR1 (consume00R R) <;>
            simp [validMode, validModeB, hsgl, hd2, hc1, hl001_f, hnaL', hnaR', hbad', hg', hrb,
              hns01_c, hnr001_c, hnr0001_c, hnb10_c, hnb001_c, hc_r001s, hrl_ok]
      | succ n0 =>
          cases n0 with
          | zero =>
              cases hl : headL001 lr
              · simp [validMode, validModeB, hsgl, hd2, hl, hnaL', hnaR', hbad', hg', hrb,
                  hns01_c, hnr001_c, hnr0001_c, hnb10_c, hnb001_c]
              · simp [hl] at hd3_ok
                simp [validMode, validModeB, hsgl, hd2, hl, hnaL', hnaR', hbad', hg', hrb,
                  hd3_ok, hns01_c, hnr001_c, hnr0001_c, hnb10_c, hnb001_c, hc_r001s]
          | succ m0 =>
              change validMode .ModeB ((.L1, m0 + 4) :: lr) (consume00R R) = true
              change (if headL001 lr then
                  decide (3 ≤ m0 + 4) && !(decide (m0 + 4 = 4) && !headR1 (consume00R R))
                else true) = true at hl001_ok
              cases hl : headL001 lr
              · simp [validMode, validModeB, hsgl, hd2, hl, hnaL', hnaR', hbad', hg', hrb,
                  hns01_c, hnr001_c, hnr0001_c, hnb10_c, hnb001_c]
              · simp [hl] at hl001_ok
                simp [validMode, validModeB, hsgl, hd2, hl, hnaL', hnaR', hbad', hg', hrb,
                  hl001_ok, hns01_c, hnr001_c, hnr0001_c, hnb10_c, hnb001_c]
    · simp [hd2] at hrest
      have hr12_f : headR1_and_R0001_second R = false := by
        cases R with | nil => rfl | cons g _ =>
          rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [headR1] at hnr1
      cases d0 with
      | zero => simp [hr12_f] at hrest
      | succ n0 =>
          simp [hr12_f] at hrest
          have hc1_f : headR1 (consume00R R) = false := by
            cases R with | nil => simp [headR0001] at hrest | cons g _ =>
              rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [headR0001] at hrest
          change validMode .ModeB ((.L1, n0 + 3) :: lr) (consume00R R) = true
          have hl001_f : headL001 lr = false := by
            cases lr with | nil => simp [isDoubleL01] at hd2 | cons f _ =>
              rcases f with ⟨t, _⟩; cases t <;> first | rfl | simp [isDoubleL01] at hd2
          simp [validMode, validModeB, hsgl, hc1_f, hl001_f, hnaL', hnaR', hbad', hg', hrb,
            hns01_c, hnr001_c, hnr0001_c, hnb10_c, hnb001_c]
  · simp [hsgl] at hbody
    cases lr with
    | nil => simp [isSingleL01] at hsgl
    | cons f₂ r₂ =>
        rcases f₂ with ⟨t₂, d₂⟩; cases t₂ <;> cases r₂ <;> try simp [isSingleL01] at hsgl
        cases R with
        | nil => simp [headR0001] at hbody
        | cons g rr =>
            rcases g with ⟨tg, dg⟩; cases tg <;> try simp [headR0001] at hbody
            have hbad' : isBadFin .ModeB [(.L1, d0 + 2), (.L01, d₂)] ((.R01, 0) :: rr) = false := by
              apply Bool.eq_false_iff.mpr; intro hb
              rcases badFinModeB_iff hb with
                ⟨_, _, hL, _⟩ | ⟨hL, _⟩ | ⟨_, _, _, hL, hR, hs⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
                ⟨_, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
                ⟨_, _, _, hR, _⟩ | ⟨_, _, hL, _, hre⟩ | ⟨_, _, _, _, hR, _⟩
              · nomatch hL
              · nomatch hL
              · have hd0 : d0 = 0 := by injection hL with h1 _; injection h1; omega
                injection hR with _ hrr; subst hd0 hrr
                rw [bfFA_L10_L01 d₂ dg hs] at hbad; nomatch hbad
              · nomatch hL
              · nomatch hL
              · nomatch hL
              · nomatch hL
              · nomatch hL
              · injection hL with h1; injection h1; omega
              · nomatch hR
              · injection hL with _ hlr; subst hlr; simp [reachesEndL12] at hre
              · nomatch hR
            dsimp [consume00R] at hnaR' hrb hns01_c hnr001_c hnr0001_c ⊢
            cases d0 with
            | zero =>
                simp [validMode, validModeB, goodLTop2, headL001, reachesL12,
                  isSingleL01, isDoubleL01, headR1, headR01, startsR1_0_bad, startsR001_R1_0_R001s,
                  hnaL', hnaR', hbad', hrb, hns01_c, hnr001_c, hnr0001_c]
            | succ n0 =>
                change validMode .ModeB [(.L1, n0 + 3), (.L01, d₂)] ((.R01, 0) :: rr) = true
                simp [validMode, validModeB, goodLTop2, headL001, isSingleL01, isDoubleL01,
                  headR1, startsR1_0_bad, startsR001_R1_0_R001s,
                  hnaL', hnaR', hbad', hrb, hns01_c, hnr001_c, hnr0001_c]
private theorem fwdA_validMode (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys)
    (hvm : validMode .FwdA L R = true)
    (hsm : stepMacro (mkSys .FwdA L R) = some s') :
    validMode s'.mode s'.L s'.R = true := by
  simp only [validMode, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvm
  rcases hvm with ⟨hnaL, hnaR, hbad, hvf⟩
  cases R with
  | nil =>
      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'; dsimp only [mkSys]
      cases L with
      | nil => simp [validFwdA] at hvf
      | cons fL lr =>
          rcases fL with ⟨tL, d0⟩; cases tL with
          | L001 => simp [validFwdA, headNotL001] at hvf
          | L01 => exact fwdA_other_L01_validMode d0 lr [] hnaL hnaR rfl rfl hvf
          | L1 => exact fwdA_other_L1_validMode d0 lr [] hnaL hnaR hbad rfl rfl hvf
  | cons g rr =>
      rcases g with ⟨tg, dR⟩; cases tg with
      | R1 =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'; dsimp only [mkSys]
          exact fwdA_R1_validMode dR rr L hnaL hnaR hbad hvf
      | R01 => exact fwdA_R01_validMode dR rr L s' hnaL hnaR hvf hsm
      | R001 | R0001 =>
          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'; dsimp only [mkSys]
          cases L with
          | nil => simp [validFwdA] at hvf
          | cons fL lr =>
              rcases fL with ⟨tL, d0⟩; cases tL with
              | L001 => simp [validFwdA, headNotL001] at hvf
              | L01 => exact fwdA_other_L01_validMode d0 lr _ hnaL hnaR rfl rfl hvf
              | L1 => exact fwdA_other_L1_validMode d0 lr _ hnaL hnaR hbad rfl rfl hvf
private theorem goodRA_startsR0001_bad_f {R : List (TokR × ℕ)} (hra : goodRA R = true) :
    startsR0001_bad R = false := by
  cases R with
  | nil => rfl
  | cons g rt =>
      rcases g with ⟨tg, _⟩; cases tg <;>
        first | rfl | (simp only [goodRA, Bool.and_eq_true, Bool.not_eq_true'] at hra; exact hra.1)

private theorem reachesL12_base_imp {m : ℕ} {lr : List (TokL × ℕ)}
    (h : reachesL12 ((.L01, 0) :: (.L1, m) :: lr) = true) :
    (m = 2 ∧ headL001 lr = true) ∨ (m = 0 ∧ reachesL12 lr = true) := by
  cases m with
  | zero => exact Or.inr ⟨rfl, h⟩
  | succ m1 => cases m1 with
    | zero => nomatch h
    | succ m2 => cases m2 with
      | succ _ => nomatch h
      | zero =>
          cases lr with
          | nil => nomatch h
          | cons f _ =>
              rcases f with ⟨t, _⟩; cases t <;> first | exact Or.inl ⟨rfl, rfl⟩ | nomatch h

private theorem reachesEndL12_base_imp {m : ℕ} {lr : List (TokL × ℕ)}
    (h : reachesEndL12 ((.L01, 0) :: (.L1, m) :: lr) = true) :
    (m = 2 ∧ lr = []) ∨ (m = 0 ∧ reachesEndL12 lr = true) := by
  cases m with
  | zero => exact Or.inr ⟨rfl, h⟩
  | succ m1 => cases m1 with
    | zero => nomatch h
    | succ m2 => cases m2 with
      | succ _ => nomatch h
      | zero => cases lr with | nil => exact Or.inl ⟨rfl, rfl⟩ | cons _ _ => nomatch h

private theorem modeB_R1_validMode (dL dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ))
    (hnaL : noAdjL1 ((.L1, dL) :: lr) = true) (hnaR : noAdjR1 ((.R1, dR) :: rr) = true)
    (hbad : isBadFin .ModeB ((.L1, dL) :: lr) ((.R1, dR) :: rr) = false)
    (hvb : validModeB ((.L1, dL) :: lr) ((.R1, dR) :: rr) = true) :
    validMode .FwdA (peelL1 dR ((.L01, 0) :: peelL1 dL lr)) rr = true := by
  have hnaR' := noAdjR1_tail hnaR
  have hnr1_rr : headR1 rr = false := by
    cases rr with | nil => rfl | cons g _ =>
      rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [noAdjR1] at hnaR
  have hna_base : noAdjL1 ((.L01, 0) :: peelL1 dL lr) = true := by
    dsimp [noAdjL1]; exact noAdjL1_peelL1 dL hnaL
  have hnaL' : noAdjL1 (peelL1 dR ((.L01, 0) :: peelL1 dL lr)) = true := by
    cases dR <;> exact hna_base
  simp only [validModeB, startsR01R01, headR001, headR0001, headR1, startsR01_bad,
    startsR001_R1_0_R001s, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
    Bool.true_and, Bool.and_true, ite_true, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvb
  rcases hvb with ⟨hgL, hrb, hl001, hnd12, hn_r10_bad, hn_l12_3, hd_case⟩
  cases dL with
  | zero =>
      dsimp [peelL1] at hnaL' ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hd_case
      rcases hd_case with ⟨hnre_lr, hn11, hd, hsl_lr⟩
      have hrr_r0001 : ∃ d₂ rt, rr = (.R0001, d₂) :: rt := by
        cases rr with
        | nil => simp [goodRD] at hd
        | cons g rt =>
            rcases g with ⟨tg, d₂⟩; cases tg with
            | R0001 => exact ⟨d₂, rt, rfl⟩
            | R1 | R01 | R001 => cases dR <;> simp [goodRD] at hd
      rcases hrr_r0001 with ⟨d₂, rt, rfl⟩
      have hg_base : goodLTop2 ((.L01, 0) :: lr) = true := by
        cases lr with
        | nil => rfl
        | cons f₂ r₂ =>
            rcases f₂ with ⟨t₂, d₃⟩; cases t₂ with
            | L1 => simp [noAdjL1] at hnaL
            | L001 => nomatch hl001
            | L01 =>
                have hnrt : reachesL12Tail r₂ = false := by
                  cases r₂ with
                  | nil => rfl
                  | cons f₃ r₃ =>
                      rcases f₃ with ⟨t₃, k₃⟩; cases t₃ with
                      | L01 | L001 => rfl
                      | L1 => cases k₃ with
                        | zero => exact hnre_lr
                        | succ n1 => cases n1 with
                          | zero => rfl
                          | succ n2 => cases n2 with
                            | succ _ => rfl
                            | zero =>
                                cases r₃ with
                                | nil => rfl
                                | cons f₄ _ => rcases f₄ with ⟨t₄, _⟩; cases t₄ <;> exact hnre_lr
                dsimp [goodLTop2]; simp [hnrt, hsl_lr]
      have hnrl_base : reachesL12 ((.L01, 0) :: lr) = false := by
        cases lr with
        | nil => rfl
        | cons f₂ _ => rcases f₂ with ⟨t₂, _⟩; cases t₂ <;> first | rfl | simp [noAdjL1] at hnaL
      cases dR with
      | zero =>
          dsimp [peelL1, goodRB] at hnaL' hrb ⊢
          have hnb0001 := goodRA_startsR0001_bad_f hrb
          have hbad' : isBadFin .FwdA ((.L01, 0) :: lr) ((.R0001, d₂) :: rt) = false := by
            apply Bool.eq_false_iff.mpr; intro hb
            rcases badFinFwdA_iff hb with
              ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
              ⟨_, hL, _⟩ | ⟨_, _, hR⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, hR, _⟩
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hR
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hR
          simp [validMode, validFwdA, headNotL001, headR01, headR0001,
            hnaL', hnaR', hbad', hrb, hnb0001, hnrl_base, hg_base]
      | succ kR =>
          dsimp [peelL1, goodRB] at hnaL' hrb ⊢
          simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hrb
          rcases hrb with ⟨_, hns_rr, hra_rr⟩
          cases lr with
          | nil =>
              have hbad' : isBadFin .FwdA [(.L1, kR), (.L01, 0)] ((.R0001, d₂) :: rt) = false := by
                apply Bool.eq_false_iff.mpr; intro hb
                rcases badFinFwdA_iff hb with
                  ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, _, hL, hR, hs⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
                  ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
                  ⟨_, _, hL, _, hre⟩ | ⟨_, hR, _⟩
                · nomatch hL
                · nomatch hL
                · injection hL with hkR _; injection hkR with _ hkR0
                  injection hR with _ hrt; subst hkR0 hrt
                  rw [bfMB_L10_R11 d₂ hs] at hbad; nomatch hbad
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · injection hL with _ hlr; subst hlr; simp [reachesEndL12] at hre
                · nomatch hR
              simp [validMode, validFwdA, headNotL001, headR01, headR0001, reachesL12, isSingleL01,
                hnaL', hnaR', hbad', hns_rr, hra_rr]
          | cons f₂ r₂ =>
              rcases f₂ with ⟨t₂, d₃⟩; cases t₂ with
              | L1 => simp [noAdjL1] at hnaL
              | L001 => nomatch hl001
              | L01 =>
                  have hkR : kR ≠ 0 := by
                    rintro rfl; simp [startsR1_1_R0001] at hn11
                  have hbad' : isBadFin .FwdA
                      ((.L1, kR) :: (.L01, 0) :: (.L01, d₃) :: r₂) ((.R0001, d₂) :: rt)
                        = false := by
                    apply Bool.eq_false_iff.mpr; intro hb
                    rcases badFinFwdA_iff hb with
                      ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
                      ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
                      ⟨_, _, hL, _, hre⟩ | ⟨_, hR, _⟩
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · nomatch hL
                    · injection hL with hk0 _; injection hk0 with _ hk0'; exact hkR hk0'
                    · nomatch hR
                  simp [validMode, validFwdA, headNotL001, headR01, headR0001, isSingleL01,
                    isDoubleL01, hnaL', hnaR', hbad', hns_rr, hra_rr, hg_base, hkR]
  | succ m =>
      dsimp [peelL1] at hnaL' ⊢
      have hsgl_f : isSingleL01 lr = false := by simp at hnd12; exact hnd12.1
      have hdbl_f : isDoubleL01 lr = false := by simp at hnd12; exact hnd12.2
      have hsl_base : strictL2 ((.L01, 0) :: (.L1, m) :: lr) = true := by
        change (true && strictL2 ((.L1, m) :: lr)) = true
        rw [Bool.true_and]
        cases lr with
        | nil => rfl
        | cons f₂ r₂ =>
            rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
            | L1 => simp [noAdjL1] at hnaL
            | L001 =>
                have hm2 : 2 ≤ m := by simp [headL001] at hl001; omega
                dsimp only [goodLTop2, strictL2] at hgL ⊢
                rcases Bool.and_eq_true_iff.mp hgL with ⟨_, hs2⟩
                simp [hm2, hs2]
            | L01 =>
                cases r₂ with
                | nil => simp [isSingleL01] at hsgl_f
                | cons f₃ r₃ =>
                    rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                    | L01 => simp [isDoubleL01] at hdbl_f
                    | L001 => simp [goodLTop2, strictL2, headL1] at hgL
                    | L1 => dsimp only [goodLTop2, strictL2] at hgL ⊢; exact hgL
      have hg_base := strictL2_imp_goodLTop2 hsl_base
      cases dR with
      | zero =>
          dsimp [peelL1, goodRB] at hnaL' hrb ⊢
          have hbad' : isBadFin .FwdA ((.L01, 0) :: (.L1, m) :: lr) rr = false := by
            apply Bool.eq_false_iff.mpr; intro hb
            rcases badFinFwdA_iff hb with
              ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
              ⟨_, hL, _⟩ | ⟨_, _, hR⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, hR, _⟩
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · subst hR; simp [headR1] at hnr1_rr
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · subst hR; simp [headR1] at hnr1_rr
          cases hh01 : headR01 rr
          · have hnb0001 := goodRA_startsR0001_bad_f hrb
            have hn10_rr : isSingleR1_0 rr = false ∧ startsR1_0_R0001 rr = false := by
              cases rr with | nil => exact ⟨rfl, rfl⟩ | cons g _ =>
                rcases g with ⟨tg, _⟩; cases tg <;>
                  first | exact ⟨rfl, rfl⟩ | simp [headR1] at hnr1_rr
            have hnr_s : (reachesL12 ((.L01, 0) :: (.L1, m) :: lr) && isR001s_R1_0 rr) = false := by
              apply Bool.eq_false_iff.mpr; intro h
              rcases Bool.and_eq_true_iff.mp h with ⟨hre, hs⟩
              rcases reachesL12_base_imp hre with ⟨rfl, hl⟩ | ⟨rfl, hr⟩
              · simp [hl, startsR1_0_R01_or_R001s, hh01, hs] at hn_l12_3
              · simp [hr, startsR1_0_R01_or_R001s, hh01, hs] at hn_l12_3
            simp [validMode, validFwdA, headNotL001, headL1, isSingleL01, hh01,
              hnaL', hnaR', hbad', hrb, hnb0001, hn10_rr.1, hn10_rr.2, hnr_s, hg_base]
          · have hnr01_bad : isR01_R1_0_R001s rr = false := by
              simp [startsR1_0_bad] at hn_r10_bad; exact hn_r10_bad
            have hnre : reachesL12 ((.L01, 0) :: (.L1, m) :: lr) = false := by
              apply Bool.eq_false_iff.mpr; intro hre
              rcases reachesL12_base_imp hre with ⟨rfl, hl⟩ | ⟨rfl, hr⟩
              · simp [hl, startsR1_0_R01_or_R001s, hh01] at hn_l12_3
              · simp [hr, startsR1_0_R01_or_R001s, hh01] at hn_l12_3
            simp [validMode, validFwdA, headNotL001, headL1, hh01,
              hnaL', hnaR', hbad', hrb, hsl_base, hnre, hnr01_bad]
      | succ kR =>
          dsimp [peelL1, goodRB] at hnaL' hrb ⊢
          simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hrb
          rcases hrb with ⟨hn01_rr, hns_rr, hra_rr⟩
          have hh01_f : headR01 rr = false := by
            cases rr with | nil => rfl | cons g _ =>
              rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [headNotR01] at hn01_rr
          have hbad' : isBadFin .FwdA ((.L1, kR) :: (.L01, 0) :: (.L1, m) :: lr) rr = false := by
            apply Bool.eq_false_iff.mpr; intro hb
            rcases badFinFwdA_iff hb with
              ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ |
              ⟨_, hL, hR⟩ | ⟨_, hL, _⟩ | ⟨_, _, hR⟩ | ⟨_, _, hR⟩ |
              ⟨_, d₂, hL, hR, hre⟩ | ⟨_, hR, _⟩
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · nomatch hL
            · injection hL with hk h2; injection hk with _ hk2; injection h2 with _ h3
              injection h3 with hm1 hlr; injection hm1 with _ hm1
              subst hk2 hm1 hlr hR; rw [bfMB_L12_R13] at hbad; nomatch hbad
            · nomatch hL
            · subst hR; simp [headR1] at hnr1_rr
            · subst hR; simp [headR1] at hnr1_rr
            · injection hL with hk hbase; injection hk with _ hk0
              subst hk0 hR; rw [← hbase] at hre
              rcases reachesEndL12_base_imp hre with ⟨rfl, rfl⟩ | ⟨rfl, hre'⟩
              · rw [bfMB_L13_R11 d₂] at hbad; nomatch hbad
              · rw [bfMB_L11_re d₂ hre'] at hbad; nomatch hbad
            · subst hR; simp [headR1] at hnr1_rr
          have hkR_ok : (decide (kR = 0) && reachesL12 ((.L01, 0) :: (.L1, m) :: lr) &&
              (decide (rr = []) || headR0001 rr)) = false := by
            cases kR with
            | succ _ => rfl
            | zero =>
                apply Bool.eq_false_iff.mpr; intro h
                simp only [decide_true, Bool.true_and, Bool.and_eq_true] at h
                have hr_or : (isSingleR1_1 ((.R1, 1) :: rr) || startsR1_1_R0001 ((.R1, 1) :: rr) ||
                    startsR1_0_R01_or_R001s ((.R1, 1) :: rr)) = true := by
                  cases rr with
                  | nil => rfl
                  | cons g _ =>
                      rcases g with ⟨tg, _⟩; cases tg with
                      | R0001 => rfl
                      | R1 | R01 | R001 => simp [headR0001] at h
                rcases reachesL12_base_imp h.1 with ⟨rfl, hl⟩ | ⟨rfl, hr⟩
                · simp [hl, hr_or] at hn_l12_3
                · simp [hr, hr_or] at hn_l12_3
          simp [validMode, validFwdA, headNotL001, headL001, isSingleL01, isDoubleL01, hh01_f,
            hnaL', hnaR', hbad', hra_rr, hns_rr, hg_base, hkR_ok]
private theorem consume0R_dL1_props {R : List (TokR × ℕ)}
    (hnr1 : headR1 R = false) (hrb : goodRB R = true) (hnb01 : startsR01_bad R = false)
    (hr0001_ok : headR0001 R = true → headR1 R.tail = true ∧ isR0001_R1_1 R = false) :
    goodRB (consume0R R) = true ∧
    headR0001 (consume0R R) = false ∧
    startsR01R01 (consume0R R) = false ∧
    startsR1_0_bad (consume0R R) = false ∧
    (headR0001 R = false →
      headR001 (consume0R R) = false ∧ startsR001_R1_0_R001s (consume0R R) = false) ∧
    (∀ d₂, consume0R R ≠ [(.R1, 1), (.R0001, d₂)]) ∧
    (∀ d₁, consume0R R ≠ [(.R01, d₁)]) := by
  rcases goodRB_nonR1_shape hrb hnr1 with
    rfl | ⟨d₁, rr, rfl, hrr⟩ | ⟨d₁, rr, rfl, h1, hn11, hpr⟩ | ⟨d₁, rr, rfl, hpr⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  · cases rr with
    | nil =>
        exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, (fun _ h => nomatch h),
          (fun _ h => nomatch h)⟩
    | cons g rest =>
        rcases g with ⟨tg, dg⟩; cases tg with
        | R0001 => simp [goodRTail] at hrr
        | R01 =>
            exact ⟨hrr, rfl, rfl, hnb01, fun _ => ⟨rfl, rfl⟩,
              (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        | R001 =>
            have hp0 : pureR ((.R001, dg) :: rest) = true := by
              dsimp [goodRTail, isR01_R1_1, pureR] at hrr ⊢; exact hrr
            exact ⟨pureR_pushR1_goodRB 0 hp0, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
              (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        | R1 =>
            have hp0 : pureR ((.R1, dg) :: rest) = true := by
              dsimp [goodRTail, isR01_R1_1, pureR] at hrr ⊢; exact hrr
            refine ⟨pureR_pushR1_goodRB 0 hp0, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_,
              (fun _ h => nomatch h)⟩
            intro d₂ hc; dsimp [consume0R, pushR1, pushRun] at hc
            injection hc with _ hrest; subst hrest; simp [pureR] at hp0
  · refine ⟨pureR_imp_goodRTail hpr, rfl, ?_, rfl, fun _ => ⟨rfl, rfl⟩,
      (fun _ h => nomatch h), ?_⟩
    · cases rr with | nil => simp [headR1] at h1 | cons g _ =>
        rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [headR1] at h1
    · intro d₂ hc; injection hc with _ hrr; subst hrr; simp [headR1] at h1
  · rcases hr0001_ok rfl with ⟨h1, hn11⟩
    dsimp at h1
    have hn11' : isSingleR1_1 rr = false := by
      cases rr with
      | nil => rfl
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩; cases tg with
          | R01 | R001 | R0001 => rfl
          | R1 =>
              cases dg with
              | zero => rfl
              | succ k =>
                  cases k with
                  | succ _ => rfl
                  | zero => cases r2 with | cons _ _ => rfl | nil => exact hn11
    exact ⟨by simp [consume0R, goodRB, h1, hn11', hpr], rfl, rfl, rfl, (fun h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem consume0R_dL23_props {R : List (TokR × ℕ)}
    (hnr1 : headR1 R = false) (hrb : goodRB R = true)
    (hns01 : startsR01R01 R = false) (hns001 : startsR001_R1_0_R001s R = false) :
    goodRTail (consume0R R) = true ∧
    isR01_R1_0_R001s (consume0R R) = false ∧
    (headR001 R = false → pureR (consume0R R) = true) ∧
    (consume0R R = [] → R = []) ∧
    (headR001 R = false → isR001Star_R1_0 (consume0R R) = true →
      (∃ d₁, R = [(.R01, d₁)]) ∨ (∃ d₁ rt, R = (.R0001, d₁) :: rt ∧ isR001Star_R1_0 rt = true)) ∧
    (∀ rt, consume0R R = (.R1, 0) :: rt → isR001s_R1_0 rt = true →
      ∃ d₁, R = (.R01, d₁) :: rt ∧ isR001Star_R1_0 rt = true) := by
  rcases goodRB_nonR1_shape hrb hnr1 with
    rfl | ⟨d₁, rr, rfl, hrr⟩ | ⟨d₁, rr, rfl, h1, hn11, hpr⟩ | ⟨d₁, rr, rfl, hpr⟩
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, (fun _ h => nomatch h), (fun _ h _ => nomatch h)⟩
  · have hn01_rr : headR01 rr = false := by
      cases rr with | nil => rfl | cons g _ =>
        rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [startsR01R01] at hns01
    have hpr : pureR rr = true := goodRTail_not_R01_imp_pureR hrr hn01_rr
    have hp_c : pureR (pushR1 0 rr) = true := pureR_pushR1 0 hpr
    refine ⟨pureR_imp_goodRTail hp_c, pureR_isR01_bad_false hp_c, fun _ => hp_c, ?_, ?_, ?_⟩
    · intro hc; cases rr with | nil => nomatch hc | cons g _ =>
        rcases g with ⟨tg, _⟩; cases tg <;> nomatch hc
    · intro _ hs; cases rr with
      | nil => exact Or.inl ⟨d₁, rfl⟩
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩; cases tg <;> nomatch hs
    · intro rt hc hs; cases rr with
      | nil => injection hc with _ hrt; subst hrt; nomatch hs
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩; cases tg with
          | R1 =>
              dsimp [consume0R, pushR1, pushRun] at hc; injection hc with h1; injection h1; omega
          | R01 | R0001 => injection hc with _ hrt; subst hrt; nomatch hs
          | R001 => injection hc with _ hrt; subst hrt; exact ⟨d₁, rfl, hs⟩
  · have hn01_1 : isR01_R1_1 ((.R01, 0) :: rr) = false := by
      cases rr with
      | nil => rfl
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩; cases tg with
          | R01 | R001 | R0001 => rfl
          | R1 =>
              cases dg with
              | zero => rfl
              | succ k =>
                  cases k with
                  | succ _ => rfl
                  | zero => cases r2 with | cons _ _ => rfl | nil => exact hn11
    have hgt : goodRTail ((.R01, 0) :: rr) = true := by simp [goodRTail, hn01_1, h1, hpr]
    have hnb_c : isR01_R1_0_R001s ((.R01, 0) :: rr) = false := by
      cases rr with
      | nil => rfl
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩; cases tg with
          | R01 | R001 | R0001 => rfl
          | R1 => cases dg with | succ _ => rfl | zero => exact hns001
    exact ⟨hgt, hnb_c, (fun h => nomatch h), (fun h => nomatch h),
      (fun h _ => nomatch h), (fun _ h _ => nomatch h)⟩
  · exact ⟨pureR_imp_goodRTail hpr, rfl, fun _ => hpr, (fun h => nomatch h),
      fun _ hs => Or.inr ⟨d₁, rr, rfl, hs⟩, (fun _ h _ => nomatch h)⟩
private theorem modeB_dL1_validMode (lr : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys)
    (hnaL : noAdjL1 ((.L1, 1) :: lr) = true) (hnaR : noAdjR1 R = true)
    (hnr1 : headR1 R = false) (hbad : isBadFin .ModeB ((.L1, 1) :: lr) R = false)
    (hvb : validModeB ((.L1, 1) :: lr) R = true)
    (hsm : stepMacro (mkSys .ModeB ((.L1, 1) :: lr) R) = some s') :
    validMode s'.mode s'.L s'.R = true := by
  have hnaR' := noAdjR1_consume0R hnaR
  have hd1 : decide (3 ≤ 1) = false := rfl
  have hd2 : decide (1 ≠ 1) = false := rfl
  have hd3 : decide (3 < 1) = false := rfl
  have hd5 : decide (1 ≤ 1) = true := rfl
  have hd6 : decide (2 ≤ 1) = false := rfl
  have hd7 : decide (1 = 3) = false := rfl
  dsimp only [validModeB] at hvb
  simp only [hnr1, hd1, hd2, hd3, decide_true, hd5, hd6, hd7,
    Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_and,
    Bool.and_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvb
  rcases hvb with ⟨hgL, hrb, hl001, hr0001_cond, hnb10, hnb01, _, hdbl_cond⟩
  have hr0001_ok : headR0001 R = true → headR1 R.tail = true ∧ isR0001_R1_1 R = false := by
    intro h0; simp [h0] at hr0001_cond; exact hr0001_cond.1
  rcases consume0R_dL1_props hnr1 hrb hnb01 hr0001_ok with
    ⟨hrb_c, hnr0001_c, hns01_c, hnb10_c, hn0001_imp, hne_r11, hne_r01⟩
  cases lr with
  | nil =>
      have hs' : s' = mkSys .ModeB [(.L1, 3)] (consume0R R) := by
        cases R with
        | nil => dsimp [stepMacro] at hsm; injection hsm with h; exact h.symm
        | cons g _ =>
            rcases g with ⟨tg, _⟩; cases tg with
            | R1 => simp [headR1] at hnr1
            | R01 | R001 | R0001 => dsimp [stepMacro] at hsm; injection hsm with h; exact h.symm
      subst hs'; dsimp only [mkSys]
      have hnb001_c : startsR001_R1_0_R001s (consume0R R) = false := by
        cases h0 : headR0001 R
        · exact (hn0001_imp h0).2
        · cases R with
          | nil => nomatch h0
          | cons g rr =>
              rcases g with ⟨tg, dg⟩; cases tg with
              | R1 | R01 | R001 => nomatch h0
              | R0001 =>
                  dsimp [consume0R]
                  cases rr with
                  | nil => rfl
                  | cons g2 rt =>
                      rcases g2 with ⟨tg2, dg2⟩; cases tg2 with
                      | R01 | R001 | R0001 => rfl
                      | R1 =>
                          cases dg2 with
                          | succ _ => rfl
                          | zero =>
                              apply Bool.eq_false_iff.mpr; intro hs
                              rw [bfMB_L11_s dg hs] at hbad; nomatch hbad
      have hbad' : isBadFin .ModeB [(.L1, 3)] (consume0R R) = false := by
        apply Bool.eq_false_iff.mpr; intro hb
        rcases badFinModeB_iff hb with
          ⟨_, _, hL, _⟩ | ⟨hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
          ⟨_, _, hL, _⟩ | ⟨d₂, _, hR⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _, hre⟩ |
          ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · exact hne_r11 d₂ hR
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
        · nomatch hL
      simp [validMode, validModeB, noAdjL1, goodLTop2, strictL2, headL001, reachesL12,
        isSingleL01, isDoubleL01, hnaR', hbad', hrb_c, hns01_c, hnb10_c, hnb001_c]
  | cons f₂ lr₂ =>
      rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
      | L1 => simp [noAdjL1] at hnaL
      | L001 => simp [headL001] at hl001
      | L01 =>
          have hs' : s' = mkSys .ModeB (pushL1 4 lr₂) (consume0R R) := by
            cases R with
            | nil => dsimp [stepMacro] at hsm; injection hsm with h; exact h.symm
            | cons g _ =>
                rcases g with ⟨tg, _⟩; cases tg with
                | R1 => simp [headR1] at hnr1
                | R01 | R001 | R0001 => dsimp [stepMacro] at hsm; injection hsm with h; exact h.symm
          subst hs'; dsimp only [mkSys]
          have hnaL' : noAdjL1 (pushL1 4 lr₂) = true := noAdjL1_pushL1 4 (by
            dsimp [noAdjL1] at hnaL; exact hnaL)
          have hr0001_f : headR0001 R = false := by
            cases h0 : headR0001 R; · rfl
            · simp [h0, headL01] at hr0001_cond
          rcases hn0001_imp hr0001_f with ⟨hnr001_c, hnb001_c⟩
          cases lr₂ with
          | nil =>
              have hbad' : isBadFin .ModeB [(.L1, 4)] (consume0R R) = false := by
                apply Bool.eq_false_iff.mpr; intro hb
                rcases badFinModeB_iff hb with
                  ⟨_, _, hL, _⟩ | ⟨hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨d₁, _, hR⟩ | ⟨_, _, _, hR, _⟩ |
                  ⟨_, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL, _⟩ |
                  ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · exact hne_r01 d₁ hR
                · rw [hR] at hnr0001_c; nomatch hnr0001_c
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · nomatch hL
                · nomatch hL
              simp [pushL1, pushRun, validMode, validModeB, noAdjL1, goodLTop2, strictL2, headL001,
                isSingleL01, isDoubleL01, hnaR', hbad', hrb_c, hns01_c, hnr001_c, hnb10_c, hnb001_c]
          | cons f₃ lr₃ =>
              rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
              | L001 => simp [goodLTop2, strictL2, headL1] at hgL
              | L01 =>
                  simp [isDoubleL01] at hdbl_cond
                  have hc1_t : headR1 (consume0R R) = true := by
                    cases R with
                    | nil => nomatch hdbl_cond
                    | cons g rr =>
                        rcases g with ⟨tg, _⟩; cases tg with
                        | R1 | R001 | R0001 => nomatch hdbl_cond
                        | R01 =>
                            cases rr with
                            | nil => rfl
                            | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> rfl
                  dsimp [goodLTop2] at hgL
                  rcases Bool.and_eq_true_iff.mp hgL with ⟨_, hsl3⟩
                  cases lr₃ with
                  | nil => simp [strictL2, headL1] at hsl3
                  | cons f₄ lr₄ =>
                      rcases f₄ with ⟨t₄, d₄⟩; cases t₄ with
                      | L01 | L001 => simp [strictL2, headL1] at hsl3
                      | L1 =>
                          dsimp [pushL1, pushRun] at hnaL' ⊢
                          have hg' := goodLTop2_cons_L1_L01 4 d₃ (strictL2_imp_goodLTop2 hsl3)
                          have hbad' : isBadFin .ModeB ((.L1, 4) :: (.L01, d₃) :: (.L1, d₄) :: lr₄)
                            (consume0R R) = false := by
                            apply Bool.eq_false_iff.mpr; intro hb
                            rcases badFinModeB_iff hb with
                              ⟨_, _, hL, _⟩ | ⟨hL, _⟩ | ⟨_, _, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hL,
                                _⟩ |
                              ⟨_, _, hL, _⟩ | ⟨_, hL, _⟩ | ⟨_, _, hR⟩ | ⟨_, _, hL, _⟩ |
                              ⟨_, _, _, hR, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩
                            · nomatch hL
                            · nomatch hL
                            · nomatch hL
                            · nomatch hL
                            · nomatch hL
                            · nomatch hL
                            · nomatch hL
                            · rw [hR] at hc1_t; nomatch hc1_t
                            · nomatch hL
                            · rw [hR] at hc1_t; nomatch hc1_t
                            · nomatch hL
                            · nomatch hL
                          simp [validMode, validModeB, headL001, isSingleL01, isDoubleL01,
                            hc1_t, hnaL', hnaR', hbad', hg', hrb_c, hns01_c, hnr001_c, hnb10_c,
                              hnb001_c]
              | L1 =>
                  dsimp [pushL1, pushRun] at hnaL' ⊢
                  dsimp [goodLTop2, strictL2, headL1] at hgL
                  have hg' : goodLTop2 ((.L1, d₃ + 5) :: lr₃) = true :=
                    goodLTop2_pushL1_succ 3 (L := (.L1, d₃) :: lr₃) (strictL2_imp_goodLTop2 hgL)
                      (Or.inl (by omega))
                  have hnsgl3 : isSingleL01 lr₃ = false := by
                    cases lr₃ with | nil => rfl | cons g r4 =>
                      rcases g with ⟨tg, _⟩; cases tg <;> cases r4 <;> first | rfl | simp [strictL2,
                        headL1] at hgL
                  have hndbl3 : isDoubleL01 lr₃ = false := by
                    cases lr₃ with | nil => rfl | cons g r4 =>
                      rcases g with ⟨tg, _⟩; cases tg <;> first | rfl |
                        (cases r4 with | nil => rfl | cons g2 _ =>
                          rcases g2 with ⟨tg2, _⟩; cases tg2 <;> first | rfl | simp [strictL2,
                            headL1] at hgL)
                  have hbad' : isBadFin .ModeB ((.L1, d₃ + 5) :: lr₃) (consume0R R) = false := rfl
                  have hle3 : 3 ≤ d₃ + 5 := by omega
                  have hge1 : 1 ≤ d₃ + 5 := by omega
                  have hge2 : 2 ≤ d₃ + 5 := by omega
                  have hgt3 : 3 < d₃ + 5 := by omega
                  have hne4 : d₃ + 5 ≠ 4 := by omega
                  have hne3 : d₃ + 5 ≠ 3 := by omega
                  simp [validMode, validModeB, hnaL', hnaR', hbad', hg', hrb_c,
                    hns01_c, hnr001_c, hnb10_c, hnb001_c, hnsgl3, hndbl3,
                    hle3, hge1, hge2, hne4, hne3]
private theorem goodLTop2_tail_of_L1 (d : ℕ) {lr : List (TokL × ℕ)}
    (hnaL : noAdjL1 ((.L1, d) :: lr) = true) (hg : goodLTop2 ((.L1, d) :: lr) = true) :
    goodLTop2 lr = true := by
  cases lr with
  | nil => rfl
  | cons f₂ r₂ =>
      rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
      | L1 => simp [noAdjL1] at hnaL
      | L001 => dsimp [goodLTop2, strictL2] at hg; exact (Bool.and_eq_true_iff.mp hg).2
      | L01 =>
          cases r₂ with
          | nil => rfl
          | cons f₃ r₃ =>
              rcases f₃ with ⟨t₃, _⟩; cases t₃ <;> dsimp [goodLTop2, strictL2] at hg ⊢ <;> exact hg

private theorem modeB_dL2_validMode (lr : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hnaL : noAdjL1 ((.L1, 2) :: lr) = true) (hnaR : noAdjR1 R = true)
    (hnr1 : headR1 R = false) (hbad : isBadFin .ModeB ((.L1, 2) :: lr) R = false)
    (hvb : validModeB ((.L1, 2) :: lr) R = true) :
    validMode .SweepD lr ((.R0001, 0) :: consume0R R) = true := by
  have hnaL' := noAdjL1_tail hnaL
  have hnaR' : noAdjR1 ((.R0001, 0) :: consume0R R) = true := noAdjR1_consume0R hnaR
  have hnl1 : headL1 lr = false := by
    cases lr with | nil => rfl | cons f _ =>
      rcases f with ⟨t, _⟩; cases t <;> first | rfl | simp [noAdjL1] at hnaL
  have hd1 : decide (3 ≤ 2) = false := rfl
  have hd2 : decide (2 ≠ 1) = true := rfl
  have hd3 : decide (3 < 2) = false := rfl
  have hd4 : decide (2 = 1) = false := rfl
  have hd5 : decide (1 ≤ 2) = true := rfl
  have hd6 : decide (2 ≤ 2) = true := rfl
  have hd7 : decide (2 = 3) = false := rfl
  dsimp only [validModeB] at hvb
  simp only [hnr1, hd1, hd2, hd3, hd4, hd5, hd6, hd7,
    Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_and,
    Bool.and_true, Bool.or_false, ite_true, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvb
  rcases hvb with ⟨hgL, hrb, hl001, hns01, _, hns001, hnre, hnr001, hndbl, hsgl_cond⟩
  have hg_lr := goodLTop2_tail_of_L1 2 hnaL hgL
  rcases consume0R_dL23_props hnr1 hrb hns01 hns001 with
    ⟨hgt_c, hnb_c, hp_imp, _, hstar_imp, h10_imp⟩
  have hp_c := hp_imp hnr001
  have hd' : goodRD ((.R0001, 0) :: consume0R R) = true := by simp [goodRD, hnb_c, hgt_c]
  have hns_r' : startsR0001R01 ((.R0001, 0) :: consume0R R) = false := by
    cases h : consume0R R with
    | nil => rfl
    | cons g _ =>
        rw [h] at hp_c; rcases g with ⟨tg, _⟩; cases tg <;> first | rfl | simp [pureR] at hp_c
  have hbad' : isBadFin .SweepD lr ((.R0001, 0) :: consume0R R) = false := by
    apply Bool.eq_false_iff.mpr; intro hb
    rcases badFinSweepD_iff hb with
      ⟨_, _, _, hR, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨d₂, _, rt, hL, hR, hs⟩ |
      ⟨_, _, _, hR⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩ |
      ⟨_, _, _, hL, _⟩ | ⟨_, _, _, _, hR, _⟩ | ⟨_, rt, hR, hre, hs⟩
    · nomatch hR
    · subst hL; nomatch hnl1
    · subst hL; nomatch hnl1
    · injection hR with _ hc; rcases h10_imp rt hc hs with ⟨d₁, rfl, hsr⟩
      subst hL; rw [bfMB_L12_L01 d₂ d₁ hsr] at hbad; nomatch hbad
    · nomatch hR
    · subst hL; nomatch hnl1
    · subst hL; nomatch hnl1
    · subst hL; nomatch hnl1
    · subst hL; nomatch hnl1
    · nomatch hR
    · injection hR with _ hc; rw [← hc] at hs
      rcases hstar_imp hnr001 hs with ⟨d₁, rfl⟩ | ⟨d₁, rt', rfl, hsr⟩
      · rw [bfMB_L12_re_R01 d₁ hre] at hbad; nomatch hbad
      · rw [bfMB_L12_re_R0001 d₁ hre hsr] at hbad; nomatch hbad
  cases lr with
  | nil =>
      simp [validMode, validSweepD, noAdjL1, isDoubleL01, goodLTop2, strictL2, hnaR', hbad', hd',
        hns_r']
  | cons f₂ lr₂ =>
      rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
      | L1 => nomatch hnl1
      | L001 => simp [headL001] at hl001
      | L01 =>
          cases h1 : headL1 lr₂
          · have hsgl_t : isSingleL01 ((.L01, d₂) :: lr₂) = true := by
              cases lr₂ with | nil => rfl | cons f₃ _ =>
                rcases f₃ with ⟨t₃, _⟩; cases t₃ with
                | L1 => nomatch h1
                | L01 => nomatch hndbl
                | L001 => simp [goodLTop2, strictL2, headL1] at hg_lr
            simp [hsgl_t] at hsgl_cond
            cases R with
            | nil => nomatch hsgl_cond
            | cons g rr =>
                rcases g with ⟨tg, d₁⟩; cases tg with
                | R1 | R001 | R0001 => nomatch hsgl_cond
                | R01 =>
                    have hc1 : headR1 (consume0R ((.R01, d₁) :: rr)) = true := by
                      cases rr with
                        | nil => rfl | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> rfl
                    have hn11' : isR0001_R1_1 ((.R0001, 0) :: consume0R ((.R01, d₁) :: rr))
                      = false := by
                      apply Bool.eq_false_iff.mpr; intro h11
                      cases rr with
                      | nil => nomatch h11
                      | cons g2 r2 =>
                          rcases g2 with ⟨tg2, dg2⟩; cases tg2 with
                          | R01 | R001 | R0001 => nomatch h11
                          | R1 =>
                              dsimp [consume0R, pushR1, pushRun] at h11
                              cases dg2 with
                              | succ _ => nomatch h11
                              | zero =>
                                  cases r2 with
                                  | cons _ _ => nomatch h11
                                  | nil =>
                                      cases lr₂ with
                                      | cons _ _ => nomatch hsgl_t
                                      | nil =>
                                          rw [bfMB_L12_L01 d₂ d₁ (rt := [(.R1, 0)]) rfl] at hbad;
                                          nomatch hbad
                    have hnr1' : headR1 ((.R0001, 0) :: consume0R ((.R01, d₁) :: rr)) = false := rfl
                    simp [validMode, validSweepD, hnr1', headR0001, h1, hndbl, hnre,
                      hnaL', hnaR', hbad', hd', hg_lr, hns_r', hc1, hn11']
          · simp [validMode, validSweepD, headR1, h1, hndbl, hnre,
              hnaL', hnaR', hbad', hd', hg_lr, hns_r']
private theorem modeB_dL3_validMode (k : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hnaL : noAdjL1 ((.L1, k + 3) :: lr) = true) (hnaR : noAdjR1 R = true)
    (hnr1 : headR1 R = false) (hbad : isBadFin .ModeB ((.L1, k + 3) :: lr) R = false)
    (hvb : validModeB ((.L1, k + 3) :: lr) R = true) :
    validMode .SweepD lr ((.R1, k) :: (.R0001, 0) :: consume0R R) = true := by
  have hnaL' := noAdjL1_tail hnaL
  have hnaR' : noAdjR1 ((.R1, k) :: (.R0001, 0) :: consume0R R) = true := noAdjR1_consume0R hnaR
  have hnl1 : headL1 lr = false := by
    cases lr with | nil => rfl | cons f _ =>
      rcases f with ⟨t, _⟩; cases t <;> first | rfl | simp [noAdjL1] at hnaL
  have hd_le3 : decide (3 ≤ k + 3) = true := decide_eq_true (by omega)
  have hd_ne1 : decide (k + 3 ≠ 1) = true := decide_eq_true (by omega)
  have hd_eq1 : decide (k + 3 = 1) = false := decide_eq_false (by omega)
  have hd_ge1 : decide (1 ≤ k + 3) = true := decide_eq_true (by omega)
  have hd_ge2 : decide (2 ≤ k + 3) = true := decide_eq_true (by omega)
  dsimp only [validModeB] at hvb
  simp only [hnr1, hd_le3, hd_ne1, hd_eq1, hd_ge1, hd_ge2,
    Bool.false_and, Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_false,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvb
  rcases hvb with ⟨hgL, hrb, hl001, hns01, hn_r001_gt3, _, hns001, _⟩
  have hg_lr := goodLTop2_tail_of_L1 (k + 3) hnaL hgL
  rcases consume0R_dL23_props hnr1 hrb hns01 hns001 with
    ⟨hgt_c, hnb_c, hp_imp, hnil_imp, hstar_imp, _⟩
  cases k with
  | zero =>
      have hd' : goodRD ((.R1, 0) :: (.R0001, 0) :: consume0R R) = true := by
        simp [goodRD, hnb_c, hgt_c]
      have hbad' : isBadFin .SweepD lr ((.R1, 0) :: (.R0001, 0) :: consume0R R) = false := by
        apply Bool.eq_false_iff.mpr; intro hb
        rcases badFinSweepD_iff hb with
          ⟨_, _, _, hR, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, _, hR, _⟩ |
          ⟨_, _, _, hR⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩ |
          ⟨_, _, _, hL, _⟩ | ⟨_, _, _, _, hR, _⟩ | ⟨_, _, hR, _⟩
        · nomatch hR
        · subst hL; nomatch hnl1
        · subst hL; nomatch hnl1
        · nomatch hR
        · nomatch hR
        · subst hL; nomatch hnl1
        · subst hL; nomatch hnl1
        · subst hL; nomatch hnl1
        · subst hL; nomatch hnl1
        · nomatch hR
        · nomatch hR
      cases lr with
      | nil =>
          simp [validMode, validSweepD, noAdjL1, isDoubleL01, goodLTop2, strictL2, startsR0001R01,
          hnaR', hbad', hd']
      | cons f₂ lr₂ =>
          rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
          | L1 => nomatch hnl1
          | L001 =>
              simp [validMode, validSweepD, isDoubleL01, headR1, startsR0001R01, startsR1_1_R0001,
                hnaL', hnaR', hbad', hd', hg_lr]
          | L01 =>
              simp [validMode, validSweepD, headR1, headR0001, startsR0001R01, isR0001_R1_1,
                hnaL', hnaR', hbad', hd', hg_lr]
  | succ m =>
      have hgt3 : 3 < m + 1 + 3 := by omega
      simp at hn_r001_gt3
      have hp_c := hp_imp hn_r001_gt3
      have hd' : goodRD ((.R1, m + 1) :: (.R0001, 0) :: consume0R R) = true := hp_c
      have hbad' : isBadFin .SweepD lr ((.R1, m + 1) :: (.R0001, 0) :: consume0R R) = false := by
        apply Bool.eq_false_iff.mpr; intro hb
        rcases badFinSweepD_iff hb with
          ⟨_, rt, hL, hR, hs⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, _, hR, _⟩ |
          ⟨d₂, _, hL, hR⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, hL, _⟩ | ⟨_, _, _, hL, _⟩ |
          ⟨_, _, _, hL, _⟩ | ⟨d₂, lr₂, _, hL, hR, hre⟩ | ⟨_, _, hR, _⟩
        · injection hR with hm h2; injection hm with _ hm0; injection h2 with _ hc
          have hm0' : m = 0 := by omega
          subst hm0' hL; rw [← hc] at hs
          rcases hstar_imp hn_r001_gt3 hs with ⟨d₁, rfl⟩ | ⟨d₁, rt', rfl, hsr⟩
          · rw [bfMB_L14_R01 d₁] at hbad; nomatch hbad
          · rw [bfMB_L14_R0001 d₁ hsr] at hbad; nomatch hbad
        · subst hL; nomatch hnl1
        · subst hL; nomatch hnl1
        · nomatch hR
        · injection hR with hm h2; injection hm with _ hm0; injection h2 with _ hc
          have hm0' : m = 0 := by omega
          have hR0 := hnil_imp hc; subst hm0' hL hR0
          rw [bfMB_L14_1 d₂] at hbad; nomatch hbad
        · subst hL; nomatch hnl1
        · subst hL; nomatch hnl1
        · subst hL; nomatch hnl1
        · subst hL; nomatch hnl1
        · injection hR with hm h2; injection hm with _ hm0; injection h2 with _ hc
          have hm0' : m = 0 := by omega
          have hR0 := hnil_imp hc; subst hm0' hL hR0
          rw [bfMB_L14_re d₂ hre] at hbad; nomatch hbad
        · nomatch hR
      cases lr with
      | nil =>
          simp [validMode, validSweepD, noAdjL1, isDoubleL01, goodLTop2, strictL2, startsR0001R01,
          hnaR', hbad', hd']
      | cons f₂ lr₂ =>
          rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
          | L1 => nomatch hnl1
          | L01 =>
              simp [validMode, validSweepD, headR1, headR0001, startsR0001R01, isR0001_R1_1,
                hnaL', hnaR', hbad', hd', hg_lr]
          | L001 =>
              have hm_ne0 : m ≠ 0 := by rintro rfl; simp [headL001] at hl001
              have hn11' : startsR1_1_R0001 ((.R1, m + 1) :: (.R0001, 0) :: consume0R R)
                = false := by
                cases m with | zero => exact False.elim (hm_ne0 rfl) | succ _ => rfl
              simp [validMode, validSweepD, isDoubleL01, headR1, startsR0001R01, hn11',
                hnaL', hnaR', hbad', hd', hg_lr]

private theorem modeB_validMode (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys)
    (hvm : validMode .ModeB L R = true)
    (hsm : stepMacro (mkSys .ModeB L R) = some s') :
    validMode s'.mode s'.L s'.R = true := by
  simp only [validMode, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hvm
  rcases hvm with ⟨hnaL, hnaR, hbad, hvb⟩
  cases L with
  | nil => nomatch hsm
  | cons fL lr =>
      rcases fL with ⟨tL, dL⟩; cases tL with
      | L01 | L001 => nomatch hsm
      | L1 =>
          cases R with
          | cons fR rr =>
              rcases fR with ⟨tR, dR⟩; cases tR with
              | R1 =>
                  dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs'; dsimp only [mkSys]
                  exact modeB_R1_validMode dL dR lr rr hnaL hnaR hbad hvb
              | R01 | R001 | R0001 =>
                  cases dL with
                  | zero => nomatch hsm
                  | succ n0 => cases n0 with
                    | zero => exact modeB_dL1_validMode lr _ s' hnaL hnaR rfl hbad hvb hsm
                    | succ n1 => cases n1 with
                      | zero =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs';
                          dsimp only [mkSys]
                          exact modeB_dL2_validMode lr _ hnaL hnaR rfl hbad hvb
                      | succ k =>
                          dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs';
                          dsimp only [mkSys]
                          exact modeB_dL3_validMode k lr _ hnaL hnaR rfl hbad hvb
          | nil =>
              cases dL with
              | zero => nomatch hsm
              | succ n0 => cases n0 with
                | zero => exact modeB_dL1_validMode lr [] s' hnaL hnaR rfl hbad hvb hsm
                | succ n1 => cases n1 with
                  | zero =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs';
                      dsimp only [mkSys]
                      exact modeB_dL2_validMode lr [] hnaL hnaR rfl hbad hvb
                  | succ k =>
                      dsimp [stepMacro] at hsm; injection hsm with hs'; subst hs';
                      dsimp only [mkSys]
                      exact modeB_dL3_validMode k lr [] hnaL hnaR rfl hbad hvb

private theorem stepMacro_validMode (s s' : Sys)
    (hvm : validMode s.mode s.L s.R = true) (hsm : stepMacro s = some s') :
    validMode s'.mode s'.L s'.R = true := by
  rcases s with ⟨m, rL, rR, L, R⟩
  cases m with
  | SweepD => exact sweepD_validMode L R s' hvm hsm
  | FwdA => exact fwdA_validMode L R s' hvm hsm
  | ModeB => exact modeB_validMode L R s' hvm hsm
private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  rcases hv with ⟨hmL, hmR, hvm⟩
  rcases stepMacro_raw_mrg s s' hmL hmR hsm with ⟨hmL', hmR', n, hprog, hstep⟩
  exact ⟨⟨hmL', hmR', stepMacro_validMode s s' hvm hsm⟩, n, hprog, hstep⟩
private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h)
        ∧ (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, rL, rR, L, R⟩; rcases hv with ⟨_, _, hvm⟩
  cases m with
  | SweepD =>
      cases L with
      | nil => nomatch hsm
      | cons f _ => rcases f with ⟨t, _⟩; cases t <;> nomatch hsm
  | FwdA =>
      cases R with
      | nil => nomatch hsm
      | cons fR rr =>
          rcases fR with ⟨tR, _⟩; cases tR with
          | R1 | R001 | R0001 => nomatch hsm
          | R01 =>
              cases L with
              | nil => simp [validMode, validFwdA] at hvm
              | cons fL _ =>
                  rcases fL with ⟨tL, _⟩; cases tL with
                  | L1 | L01 => nomatch hsm
                  | L001 => simp [validMode, validFwdA, headNotL001] at hvm
  | ModeB =>
      rw [fin0_eq rL, fin0_eq rR] at hsm ⊢
      cases L with
      | nil => simp [validMode, validModeB] at hvm
      | cons fL lr =>
          rcases fL with ⟨tL, dL⟩; cases tL with
          | L01 | L001 => simp [validMode, validModeB] at hvm
          | L1 =>
              have hnotR1 : headR1 R = false := by
                cases R with
                | nil => rfl
                | cons fR _ =>
                    rcases fR with ⟨tR, _⟩; cases tR with
                    | R1 => nomatch hsm
                    | R01 | R001 | R0001 => rfl
              rw [stepModeB_nonR1_eq dL lr R hnotR1] at hsm
              cases dL with
              | succ dL' =>
                  cases dL' with
                  | zero =>
                      cases lr with
                      | nil => nomatch hsm
                      | cons f₂ _ =>
                          rcases f₂ with ⟨t₂, _⟩; cases t₂ with
                          | L01 | L001 => nomatch hsm
                          | L1 => simp [validMode, noAdjL1] at hvm
                  | succ dL'' => cases dL'' <;> nomatch hsm
              | zero =>
                  have hch : cleanHaltL lr = true := by
                    simp_all [validMode, validModeB]
                  let cR := consume0R R
                  have heR : ([] +> eR R : ListBlank (Fin 2)) = [0] +> eR cR := eR_consume0R hnotR1
                  cases lr with
                  | nil =>
                      refine ⟨4, ([] +> default) {{5}}> ([0, 0, 0, 0, 1] +> eR cR), by decide, by
                        decide, ?_, by simp [step, target_tm]⟩
                      rw [evalCfg_ModeB, heR, eL_L1]; dsimp [eL]
                      exact chkL 4 1 5 [0, 1] [0] [] [0, 0, 0, 0, 1] (eR cR) rfl rfl (by decide)
                  | cons f₂ lr₂ =>
                      rcases f₂ with ⟨t₂, d₂⟩; cases t₂ with
                      | L1 => simp [cleanHaltL] at hch
                      | L001 =>
                          refine ⟨4, ([1] +> eL lr₂) {{5}}> ([0, 0, 0, 0, 1] +> eR cR), by
                            decide, by decide, ?_, by simp [step, target_tm]⟩
                          rw [evalCfg_ModeB, heR, eL_L1, eL_f d₂ lr₂]; dsimp [specL]
                          exact chk 4 1 5 [0, 1, 0, 0, 1] [0] [1] [0, 0, 0, 0,
                            1] (eL lr₂) (eR cR) rfl rfl (by decide)
                      | L01 =>
                          cases lr₂ with
                          | nil =>
                              refine ⟨6, ([] +> default) {{5}}> ([0, 0, 0, 0, 0, 0, 1] +> eR cR), by
                                decide, by decide, ?_, by simp [step, target_tm]⟩
                              rw [evalCfg_ModeB, heR, eL_L1, eL_f d₂ []]; dsimp [specL, eL]
                              exact chkL 6 1 5 [0, 1, 0, 1] [0] [] [0, 0, 0, 0, 0, 0,
                                1] (eR cR) rfl rfl (by decide)
                          | cons f₃ lr₃ =>
                              rcases f₃ with ⟨t₃, d₃⟩; cases t₃ with
                              | L1 | L01 => simp [cleanHaltL] at hch
                              | L001 =>
                                  refine ⟨6, ([1] +> eL lr₃) {{5}}>
                                    ([0, 0, 0, 0, 0, 0, 1] +> eR cR), by decide, by decide, ?_, by
                                      simp [step, target_tm]⟩
                                  rw [evalCfg_ModeB, heR, eL_L1, eL_f d₂ _, eL_f d₃ lr₃];
                                  dsimp [specL]
                                  exact chk 6 1 5 [0, 1, 0, 1, 0, 0, 1] [0] [1] [0, 0, 0, 0, 0, 0,
                                    1] (eL lr₃) (eR cR) rfl rfl (by decide)
private theorem mrgR_rep_r001 : ∀ D : ℕ, MergedRunFrames specR (List.replicate D (.R001, 0))
  | 0 => trivial
  | 1 => fun _ => rfl
  | D + 2 => mergedRunFrames_cons_fixed rfl (mrgR_rep_r001 (D + 1))

private theorem pureR_rep_r001 : ∀ D : ℕ, pureR (List.replicate D (.R001, 0)) = true
  | 0 => rfl
  | D + 1 => pureR_rep_r001 D

private theorem noAdjR1_rep_r001 : ∀ D : ℕ, noAdjR1 (List.replicate D (.R001, 0)) = true
  | 0 => rfl
  | 1 => rfl
  | D + 2 => noAdjR1_rep_r001 (D + 1)

private theorem valid_depth (D : ℕ) :
    ValidState (mkSys .SweepD [] ((.R0001, 0) :: List.replicate D (.R001, 0))) := by
  refine ⟨trivial, mergedRunFrames_cons_fixed rfl (mrgR_rep_r001 D), ?_⟩
  cases D with
  | zero => rfl
  | succ D' =>
      rw [List.replicate_succ]
      simp [validMode, noAdjL1, noAdjR1, isBadFin, badFinSweepD, reachesEndL12,
        validSweepD, goodRD, isR01_R1_0_R001s, goodRTail, isR01_R1_1,
        isDoubleL01, headR1, goodLTop2, strictL2, startsR0001R01,
        noAdjR1_rep_r001, pureR_rep_r001]

private theorem valid_fam (d : ℕ) :
    ValidState (mkSys .SweepD [(.L1, d)] [(.R0001, 0)]) := by
  refine ⟨(fun h => nomatch h), (fun _ => rfl), ?_⟩
  cases d with
  | zero => rfl
  | succ k => cases k <;> rfl

private theorem anchoredL_all (L : List (TokL × ℕ)) : AnchoredFrames specL L :=
  anchoredFrames_of_all_nonzero specL (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) L

private theorem anchoredR_all (R : List (TokR × ℕ)) : AnchoredFrames specR R :=
  anchoredFrames_of_all_nonzero specR (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) R

private def s₀ : Sys := mkSys .ModeB [(.L1, 1)] []
private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private theorem iterChunk {m n : ℕ} {s s₁ s₂ : Sys}
    (h₁ : iterWordMacro stepMacro m s = some s₁)
    (h₂ : iterWordMacro stepMacro n s₁ = some s₂) :
    iterWordMacro stepMacro (m + n) s = some s₂ := by
  rw [iterWordMacro_add, h₁, Option.bind_some, h₂]

private def s83 : Sys := mkSys .FwdA [(.L1, 0), (.L001, 0), (.L1, 3)] [(.R1, 0), (.R001, 0),
    (.R1, 3), (.R001, 0), (.R001, 0)]
private def s151 : Sys := mkSys .ModeB [(.L1, 10), (.L01, 0), (.L1, 3), (.L01, 0), (.L1, 6),
    (.L01, 0), (.L1, 3)] []
private def s215 : Sys := mkSys .ModeB [(.L1, 5), (.L01, 0), (.L1, 17), (.L01, 0),
    (.L1, 3)] [(.R01, 0), (.R1, 1), (.R001, 0)]
private def s254 : Sys := mkSys .ModeB [(.L1, 34), (.L01, 0), (.L1, 3)] [(.R0001, 0), (.R1, 0)]
private def s256 : Sys := mkSys .ModeB [(.L1, 5)] [(.R1, 31), (.R0001, 0), (.R001, 0), (.R1, 0)]
private def s320 : Sys := mkSys .ModeB [(.L1, 21)] [(.R0001, 0), (.R1, 15), (.R001, 0), (.R1, 0)]
private def s384 : Sys := mkSys .FwdA [(.L1, 8), (.L01, 0), (.L1, 13), (.L01, 0),
    (.L1, 12)] [(.R0001, 0), (.R1, 2), (.R001, 0)]
private def s448 : Sys := mkSys .SweepD [(.L01, 0), (.L1, 8), (.L01, 0), (.L1, 25)] [(.R1, 10),
    (.R0001, 0)]
private def s512 : Sys := mkSys .ModeB [(.L1, 8), (.L01, 0), (.L1, 32)] [(.R01, 0), (.R1, 5),
    (.R001, 0), (.R1, 1)]
private def s526 : Sys := mkSys .ModeB [(.L1, 37)] [(.R0001, 0), (.R1, 9), (.R001, 0), (.R1, 1)]
private def s590 : Sys := mkSys .ModeB [(.L1, 5), (.L01, 0), (.L1, 14)] [(.R01, 0), (.R1, 14),
    (.R001, 0), (.R1, 9), (.R001, 0), (.R1, 1)]
private def s613 : Sys := mkSys .ModeB [(.L1, 20), (.L01, 0), (.L1, 17), (.L01, 0), (.L1, 20)] []

private theorem r83 : iterWordMacro stepMacro 83 s₀ = some s83 := rfl
private theorem r151 : iterWordMacro stepMacro 151 s₀ = some s151 := iterChunk (n := 68) r83 rfl
private theorem r215 : iterWordMacro stepMacro 215 s₀ = some s215 := iterChunk (n := 64) r151 rfl
private theorem r254 : iterWordMacro stepMacro 254 s₀ = some s254 := iterChunk (n := 39) r215 rfl
private theorem r256 : iterWordMacro stepMacro 256 s₀ = some s256 := iterChunk (n := 2) r254 rfl
private theorem r320 : iterWordMacro stepMacro 320 s₀ = some s320 := iterChunk (n := 64) r256 rfl
private theorem r384 : iterWordMacro stepMacro 384 s₀ = some s384 := iterChunk (n := 64) r320 rfl
private theorem r448 : iterWordMacro stepMacro 448 s₀ = some s448 := iterChunk (n := 64) r384 rfl
private theorem r512 : iterWordMacro stepMacro 512 s₀ = some s512 := iterChunk (n := 64) r448 rfl
private theorem r526 : iterWordMacro stepMacro 526 s₀ = some s526 := iterChunk (n := 14) r512 rfl
private theorem r590 : iterWordMacro stepMacro 590 s₀ = some s590 := iterChunk (n := 64) r526 rfl
private theorem r613 : iterWordMacro stepMacro 613 s₀ = some s613 := iterChunk (n := 23) r590 rfl

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.FwdA, .ModeB, .SweepD], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.L1, .L01, .L001], [.R1, .R01, .R001, .R0001],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .L1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .L01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .L001 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩),
      (fun t => match t with
        | .R1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun h => by
              contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .R01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .R001 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩
        | .R0001 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by
              decide, fun _ => rfl, fun h => by contradiction⟩)⟩,
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      match m with
      | .FwdA => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .ModeB => Or.inr (Or.inr fun _ _ _ _ => rfl)
      | .SweepD => Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, anchoredL_all s.L, anchoredR_all s.R⟩),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.L1, .L01, .L001] 3
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.R1, .R01, .R001, .R0001] 4
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨fun D => mkSys .SweepD [] ((.R0001, 0) :: List.replicate D (.R001, 0)),
      fun D => ⟨valid_depth D, by simp⟩⟩,
    ⟨s₀, ⟨(fun h => nomatch h), trivial, rfl⟩,
    by decide,
    ⟨6, by decide, chkLR 6 0 1 [] [] [0, 1, 1] [] rfl rfl (by decide)⟩,
    ⟨151, 613, s151, s613, by decide, by decide, by decide, r151, r613,
      by decide, by decide, by decide, by decide⟩,
    ⟨254, 526, 35, 38, s254, iterVal 1 s254, s526, iterVal 1 s526,
      by decide, by decide, by decide, by decide, by decide, r254, rfl, r526, rfl,
      Or.inl ⟨fin0_eq _, ⟨(.L1, 34), rfl⟩, by decide⟩,
      Or.inl ⟨fin0_eq _, ⟨(.L1, 37), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨254, s254, iterVal 1 s254, by decide, by decide, r254, rfl,
      fin0_eq _, ⟨(.L1, 34), rfl⟩, by decide⟩),
    (fun _ => ⟨256, s256, iterVal 1 s256, by decide, by decide, r256, rfl,
      fin0_eq _, ⟨(.R1, 31), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .ModeB => ⟨0, s₀, by decide, rfl, rfl⟩
      | .SweepD => ⟨2, iterVal 2 s₀, by decide, rfl, rfl⟩
      | .FwdA => ⟨4, iterVal 4 s₀, by decide, rfl, rfl⟩),
    (fun t => match t with
      | .L1 => ⟨0, s₀, 1, by decide, rfl, by decide⟩
      | .L01 => ⟨4, iterVal 4 s₀, 0, by decide, rfl, by decide⟩
      | .L001 => ⟨83, s83, 0, by decide, r83, by decide⟩),
    (fun t => match t with
      | .R1 => ⟨2, iterVal 2 s₀, 0, by decide, rfl, by decide⟩
      | .R0001 => ⟨2, iterVal 2 s₀, 0, by decide, rfl, by decide⟩
      | .R01 => ⟨5, iterVal 5 s₀, 0, by decide, rfl, by decide⟩
      | .R001 => ⟨24, iterVal 24 s₀, 0, by decide, rfl, by decide⟩),
    Or.inl ⟨.L1, fun d => mkSys .SweepD [(.L1, d)] [(.R0001, 0)], by decide,
      ⟨0, s₀, 1, by decide, rfl, by decide, by decide⟩,
      fun d => ⟨valid_fam d,
        ⟨d, [], le_rfl, rfl⟩,
        ⟨mkSys .SweepD [] [(.R1, d), (.R0001, 0)], rfl, ⟨(.L1, d), rfl⟩, by
          simp [topFrameBitLen, totalSystemBitLen, stackBitLen,
            frameBitLen, regsBitLenAux, specL, specR]⟩⟩⟩⟩⟩

end BusyBeaver.M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC
