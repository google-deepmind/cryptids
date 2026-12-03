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
public import BusyBeaver.BB6.Accelerations.WordRunReduction.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH.Part0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Shared Proof Module `Part4` for `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver
open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction

namespace BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH


/-! ### Basic Utilities, Anchoring, and Kraft–McMillan Nowhere-Density -/

theorem anchoredL_all : ∀ L : List (TokL × ℕ), AnchoredFrames specL L
  | [] => trivial
  | [(t, _)] => Or.inl (by cases t <;> exact ⟨1, by decide, by decide⟩)
  | _ :: f2 :: rest => anchoredL_all (f2 :: rest)

theorem anchoredR_all : ∀ R : List (TokR × ℕ), AnchoredFrames specR R
  | [] => trivial
  | [(t, _)] => Or.inl (by cases t <;> exact ⟨1, by decide, by decide⟩)
  | _ :: f2 :: rest => anchoredR_all (f2 :: rest)

def sysToBase (s : Sys) : BaseState :=
  match s.mode with
  | .sARB => (.sARB, tokLToBase s.L, tokRToBase s.R)
  | .sEL1 => (.sEL1, tokLToBase s.L, tokRToBase s.R)
  | .sEL1_10 => (.sEL1, (1, 0) :: tokLToBase s.L, tokRToBase s.R)
  | .sARA => (.sARA, tokLToBase s.L, tokRToBase s.R)

theorem evalCfg_eq_baseEncode (s : Sys) : evalCfg s = baseEncode (sysToBase s) := by
  cases s with
  | mk m rL rR L R =>
    cases m
    · exact evalCfg_sARB rL rR L R
    · exact evalCfg_sEL1 rL rR L R
    · exact evalCfg_sEL1_10 rL rR L R
    · exact evalCfg_sARA rL rR L R

/-! ### Tail Families (`NFam`, `ZFam`) and Direct Pattern-Matching Decoders -/

inductive NFam where
  | S1
  | S (k' : ℕ)
  | M1 (k' : ℕ)
  | M2 (k' : ℕ)
  | M3 (k' : ℕ)
deriving DecidableEq

inductive ZFam where
  | Z1
  | Z (k' : ℕ)
  | M1Z (k' : ℕ)
  | M2Z (k' : ℕ)
  | M3Z (k' : ℕ)
deriving DecidableEq

def sFamOf : ℕ → NFam
  | 0 => .S1
  | k' + 1 => .S k'

def zFamOf : ℕ → ZFam
  | 0 => .Z1
  | k' + 1 => .Z k'

def buildTW : ℕ → List (TokR × ℕ)
  | 0 => [(.r12, 0), (.r2, 0)]
  | 1 => [(.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
  | k + 2 => (.r13, fibB (k + 2) - 1) :: (.r12, 0) :: (.r3, 0) :: buildTW k

def NFam.tailW : NFam → List (TokR × ℕ)
  | .S1 => [(.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]
  | .S k' => (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r3, 0) :: buildTW k'
  | .M1 k' =>
      (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, fibB (k' + 1) + 1) :: (.r12, 0) :: (.r3, 0) ::
        buildTW (k' + 1)
  | .M2 k' =>
      (.r13, fibB (k' + 4) - 1) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) ::
        buildTW (k' + 2)
  | .M3 k' =>
      (.r13, fibB (k' + 3)) :: (.r12, 0) :: (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, 0) ::
        (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2)

def NFam.tailM1W : NFam → List (TokR × ℕ)
  | .S1 => [(.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
  | .S k' => (.r13, fibB (k' + 2) - 1) :: (.r12, 0) :: (.r3, 0) :: buildTW k'
  | .M1 k' =>
      (.r13, fibB (k' + 2) - 1) :: (.r12, 0) :: (.r13, fibB (k' + 1) + 1) :: (.r12, 0) ::
        (.r3, 0) :: buildTW (k' + 1)
  | .M2 k' =>
      (.r13, fibB (k' + 4) - 2) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) ::
        buildTW (k' + 2)
  | .M3 k' =>
      (.r13, fibB (k' + 3) - 1) :: (.r12, 0) :: (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, 0) ::
        (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2)

def ZFam.tailRestW : ZFam → List (TokR × ℕ)
  | .Z1 => (.r3, 0) :: buildTW 1
  | .Z k' => (.r3, 0) :: buildTW (k' + 2)
  | .M1Z k' => (.r13, fibB (k' + 1) + 1) :: (.r12, 0) :: (.r3, 0) :: buildTW (k' + 1)
  | .M2Z k' => (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2)
  | .M3Z k' =>
      (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2)

def ZFam.tailW (f : ZFam) : List (TokR × ℕ) :=
  (.r12, 0) :: f.tailRestW

def pushOptR13 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | m + 1, R => (.r13, m) :: R

def pushOptQ : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | m + 1, L => (.q, m) :: L

def buildTailTkM3W (k' : ℕ) : List (TokR × ℕ) :=
  pushOptR13 (fibB (k' + 2) - 3) ((.r12, 0) :: (.r3, 0) :: buildTW k')

/-! ### Word-Stack Encoders, Push-Merge Helpers, and Decoders -/

def pushMergeL (t : TokL) (cnt : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] =>
      match cnt with
      | 0 => []
      | c + 1 => [(t, c)]
  | (t0, d0) :: rest =>
      match cnt with
      | 0 => (t0, d0) :: rest
      | c + 1 =>
          if t == t0 && specL.stride t != 0 then (t0, d0 + c + 1) :: rest
          else (t, c) :: (t0, d0) :: rest

def pushMergeR (t : TokR) (cnt : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] =>
      match cnt with
      | 0 => []
      | c + 1 => [(t, c)]
  | (t0, d0) :: rest =>
      match cnt with
      | 0 => (t0, d0) :: rest
      | c + 1 =>
          if t == t0 && specR.stride t != 0 then (t0, d0 + c + 1) :: rest
          else (t, c) :: (t0, d0) :: rest

def encBlocksW : List ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | [], tail => tail
  | a :: as, tail => (.p, a - 1) :: (.r3, 0) :: encBlocksW as tail

def encNonZPre (A : List ℕ) (x : ℕ) : List (TokR × ℕ) :=
  encBlocksW A [(.p, x - 1)]

def revLW : List ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | [], L => L
  | a :: as, L => revLW as ((.l20, 0) :: (.q, a - 1) :: L)

def afterTurnL (A : List ℕ) : ℕ → List (TokL × ℕ)
  | 0 => []
  | 1 => pushMergeL .l20 1 (revLW A [])
  | x' + 2 => (.l20, 0) :: (.q, x') :: revLW A []

def encStreamW : List ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | [], tail => tail
  | a :: as, tail => (.r13, a - 1) :: (.r12, 0) :: encStreamW as tail

def encStreamEnd1W : List ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | [], tail => tail
  | [a], tail => (.r13, a - 1) :: (.r12, 1) :: tail
  | a :: b :: rest, tail => (.r13, a - 1) :: (.r12, 0) :: encStreamEnd1W (b :: rest) tail

def encSARAR (f : NFam) (A : List ℕ) : ℕ → List (TokR × ℕ)
  | 0 => []
  | 1 =>
      match A with
      | [] => (.r12, 1) :: (.r3, 0) :: f.tailM1W
      | a :: as => (.r12, 0) :: encStreamEnd1W (a :: as) ((.r3, 0) :: f.tailM1W)
  | x' + 2 => (.r12, 0) :: encStreamW (A ++ [x' + 1]) ((.r3, 0) :: f.tailM1W)

def revFlipARB : List (TokR × ℕ) → List (TokL × ℕ) → List (TokL × ℕ)
  | [], L => L
  | (.p, d) :: xs, L => revFlipARB xs ((.q, d) :: L)
  | (.r3, 0) :: xs, L => revFlipARB xs ((.l20, 0) :: L)
  | _ :: xs, L => revFlipARB xs L

def revFlipEL1 : List (TokL × ℕ) → List (TokR × ℕ) → List (TokR × ℕ)
  | [], R => R
  | (.q, d) :: xs, R => revFlipEL1 xs (pushMergeR .r13 (d + 1) R)
  | (.l20, d) :: xs, R => revFlipEL1 xs (pushMergeR .r12 (d + 1) R)
  | _ :: xs, R => revFlipEL1 xs R

def splitLast : List ℕ → Option (List ℕ × ℕ)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match splitLast (y :: rest) with
      | some (pre, last) => some (x :: pre, last)
      | none => none

def matchTW : List (TokR × ℕ) → Option ℕ
  | [(.r12, 0), (.r2, 0)] => some 0
  | [(.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)] => some 1
  | (.r13, m) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some k => if m == fibB (k + 2) - 1 then some (k + 2) else none
      | none => none
  | _ => none

def matchNFamTailM1W : List (TokR × ℕ) → Option NFam
  | (.r13, m) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW ((.r13, m) :: (.r12, 0) :: (.r3, 0) :: rest) with
      | some 1 => some .S1
      | some (k' + 2) => some (.S k')
      | _ => none
  | (.r13, m) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 2) => if m == fibB (k' + 4) - 2 then some (.M2 k') else none
      | _ => none
  | (.r13, m) :: (.r12, 0) :: (.r13, d + 1) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 1) =>
          if m == fibB (k' + 2) - 1 && d == fibB (k' + 1) then some (.M1 k') else none
      | _ => none
  | (.r13, m) :: (.r12, 0) :: (.r13, d) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0)
      :: rest =>
      match matchTW rest with
      | some (k' + 2) =>
          if m == fibB (k' + 3) - 1 && d == fibB (k' + 2) then some (.M3 k') else none
      | _ => none
  | _ => none

def matchZFamTailRestW : List (TokR × ℕ) → Option ZFam
  | (.r3, 0) :: rest =>
      match matchTW rest with
      | some 1 => some .Z1
      | some (k' + 2) => some (.Z k')
      | _ => none
  | (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 2) => some (.M2Z k')
      | _ => none
  | (.r13, d + 1) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 1) => if d == fibB (k' + 1) then some (.M1Z k') else none
      | _ => none
  | (.r13, d) :: (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0) :: rest =>
      match matchTW rest with
      | some (k' + 2) => if d == fibB (k' + 2) then some (.M3Z k') else none
      | _ => none
  | _ => none

def decodeBody : List (TokR × ℕ) → Option (List ℕ × ℕ × NFam)
  | (.r13, d) :: (.r12, 0) :: (.r3, 0) :: tail =>
      match matchNFamTailM1W tail with
      | some f => some ([], d + 2, f)
      | none => none
  | (.r13, d) :: (.r12, 1) :: (.r3, 0) :: tail =>
      match matchNFamTailM1W tail with
      | some f => some ([d + 1], 1, f)
      | none => none
  | (.r13, d) :: (.r12, 0) :: (.r13, d2) :: rest =>
      match decodeBody ((.r13, d2) :: rest) with
      | some (A, x, f) => some ((d + 1) :: A, x, f)
      | none => none
  | _ => none

def decodeSARAR : List (TokR × ℕ) → Option (NFam × List ℕ × ℕ)
  | (.r12, 1) :: (.r3, 0) :: tail =>
      match matchNFamTailM1W tail with
      | some .S1 => none
      | some f => some (f, [], 1)
      | none => none
  | (.r12, 0) :: rest =>
      match decodeBody rest with
      | some (A, x, f) =>
          match f with
          | .S1 => if 3 ≤ x then some (.S1, A, x) else none
          | _ => some (f, A, x)
      | none => none
  | _ => none

def decodeRevLW : List (TokL × ℕ) → List ℕ → Option (List ℕ)
  | [], acc => some acc
  | (.l20, 0) :: (.q, d) :: rest, acc => decodeRevLW rest ((d + 1) :: acc)
  | _, _ => none

def decodeZMid (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Option (ZFam × List ℕ × ℕ) :=
  match L, R with
  | (.l01, 0) :: (.q, d) :: L_rest, (.p, 0) :: R_rest =>
      match matchZFamTailRestW R_rest, decodeRevLW L_rest [] with
      | some f, some A =>
          match f with
          | .Z1 => if 2 ≤ d + 1 then some (.Z1, A, d + 1) else none
          | _ => some (f, A, d + 1)
      | _, _ => none
  | _, _ => none

/-! ### Bounce Predictors, `stepMacro`, and `ValidState` -/

abbrev mkNonZ (f : NFam) (A : List ℕ) (x : ℕ) : Sys :=
  mkSys .sARB [] (encNonZPre A x ++ f.tailW)

abbrev mkZ (f : ZFam) (A : List ℕ) (a : ℕ) : Sys :=
  mkSys .sARB [] (encBlocksW (A ++ [a]) [] ++ f.tailW)

def predictBounceNonZ (f : NFam) (A : List ℕ) (x : ℕ) : Sys :=
  match f with
  | .S1 =>
      mkNonZ (.S 0) ((A.sum + x - 1) :: A) (x - 2)
  | .S k' =>
      let bk := fibB (k' + 2)
      if bk + 2 ≤ x then
        mkNonZ (.S (k' + 1)) ((A.sum + x - 1) :: A) (x - bk - 1)
      else if x == bk + 1 then
        match splitLast A with
        | none => mkZ (zFamOf k') [] (fibB (k' + 4) + fibB (k' + 3))
        | some (A_pre, aLast) =>
            mkZ (zFamOf k') ((A.sum + fibB (k' + 4) - 1) :: A_pre) (aLast + fibB (k' + 3) + 1)
      else if 2 ≤ x then
        mkNonZ (sFamOf k') ((3 * A.sum + bk + x - 3) :: A) (x + fibB (k' + 1) + 3)
      else
        match splitLast A with
        | none => mkNonZ (sFamOf k') [bk + 1] (fibB (k' + 1) + 3)
        | some (A_pre, a) =>
            if bk + 1 ≤ a then
              mkNonZ (.M1 k') ((A_pre.sum + a) :: A_pre) (a - bk)
            else if a == bk then
              match splitLast A_pre with
              | none => mkZ (.M1Z k') [] (3 * bk + 2)
              | some (A_pre', aLast) =>
                  mkZ (.M1Z k') ((A_pre.sum + 2 * bk + 1) :: A_pre') (aLast + bk + 1)
            else
              mkNonZ (sFamOf k') ((3 * A_pre.sum + bk + a - 2) :: (A_pre ++ [a + 1]))
                (fibB (k' + 1) + 3)
  | .M1 k' =>
      let bk1 := fibB (k' + 3)
      if bk1 + 2 ≤ x then
        mkNonZ (.M2 k') ((A.sum + x - 1) :: A) (x - bk1 - 1)
      else if x == bk1 + 1 then
        match splitLast A with
        | none => mkZ (.M2Z k') [] (2 * fibB (k' + 4) + bk1)
        | some (A_pre, aLast) =>
            mkZ (.M2Z k') ((A.sum + fibB (k' + 4) + bk1) :: A_pre) (aLast + fibB (k' + 4))
      else if 2 ≤ x then
        mkNonZ (.S k') ((3 * A.sum + bk1 + x - 3) :: (A ++ [x + fibB (k' + 2) + 1])) 2
      else
        match splitLast A with
        | none => mkNonZ (.S k') [bk1 + 1, fibB (k' + 2) + 1] 2
        | some (A_pre, a) =>
            if bk1 + 1 ≤ a then
              mkNonZ (.M3 k') ((A_pre.sum + a) :: A_pre) (a - bk1)
            else if a == bk1 then
              match splitLast A_pre with
              | none => mkZ (.M3Z k') [] (3 * bk1 + 2)
              | some (A_pre', aLast) =>
                  mkZ (.M3Z k') ((A_pre.sum + 2 * bk1 + 1) :: A_pre') (aLast + bk1 + 1)
            else
              mkNonZ (.S k') ((3 * A_pre.sum + bk1 + a - 2) :: (A_pre ++ [a + 1,
                fibB (k' + 2) + 1])) 2
  | .M2 k' =>
      let bk2 := fibB (k' + 4)
      if bk2 + 1 ≤ x then
        mkSys .sARA
          ((.l01, 0) :: pushOptQ (x - bk2 - 1) (revLW A ((.l20, 0) :: [(.q, A.sum + x - 3)])))
          ((.p, 2 * bk2 - 1) :: (.r2, 0) :: (.r12, 0) :: (.p, 4) :: (.r3, 0) :: buildTailTkM3W k')
      else if x == bk2 then
        mkNonZ (sFamOf k')
          ((4 * A.sum + 4 * bk2 + fibB (k' + 2) - 8) ::
            (((2 * A.sum + bk2 - 3) :: (A.sum + bk2 - 2) :: A) ++ [2 * bk2]))
          (fibB (k' + 1) + 5)
      else if 2 ≤ x then
        mkNonZ (sFamOf k')
          ((7 * A.sum + 3 * bk2 + fibB (k' + 2) + 3 * x - 9) :: (A ++ [bk2 + x]))
          (fibB (k' + 1) + 5)
      else
        match splitLast A with
        | none =>
            mkNonZ (sFamOf k') [3 * bk2 + fibB (k' + 2) - 1, bk2] (fibB (k' + 1) + 5)
        | some (A_pre, a) =>
            if bk2 ≤ a then
              mkSys .sARA
                ((.l01, 0) :: pushOptQ (a - bk2) (revLW A_pre ((.l20, 0)
                  :: [(.q, A_pre.sum + a - 2)])))
                ((.p, bk2 - 1) :: (.r2, 0) :: (.r11, 0) :: (.r13, bk2 - 1) :: (.p, 5) :: (.r3, 0) ::
                  buildTailTkM3W k')
            else if a == bk2 - 1 then
              mkNonZ (sFamOf k')
                ((4 * A_pre.sum + 4 * bk2 + fibB (k' + 2) - 8) ::
                  (((2 * A_pre.sum + bk2 - 3) :: (A_pre.sum + bk2 - 2) :: A_pre) ++ [bk2, bk2]))
                (fibB (k' + 1) + 5)
            else
              mkNonZ (sFamOf k')
                ((7 * A_pre.sum + 3 * bk2 + fibB (k' + 2) + 3 * a - 6) :: (A_pre ++ [a + 1, bk2]))
                (fibB (k' + 1) + 5)
  | .M3 k' =>
      let bk2 := fibB (k' + 4)
      if bk2 + 1 ≤ x then
        mkSys .sARA
          ((.l01, 0) :: pushOptQ (x - bk2 - 1) (revLW A ((.l20, 0) :: [(.q, A.sum + x - 3)])))
          ((.p, bk2 + fibB (k' + 3)) :: (.r2, 0) :: (.r11, 0) :: (.r13, fibB (k' + 2)) :: (.p, 5) ::
            (.r3, 0) :: buildTailTkM3W k')
      else if x == bk2 then
        mkNonZ (sFamOf k')
          ((4 * A.sum + 4 * bk2 + fibB (k' + 2) - 8) ::
            (((2 * A.sum + bk2 - 3) :: (A.sum + bk2 - 2) :: A) ++
              [bk2 + fibB (k' + 3) + 1, fibB (k' + 2) + 1]))
          (fibB (k' + 1) + 5)
      else if 2 ≤ x then
        mkNonZ (sFamOf k')
          ((7 * A.sum + 3 * bk2 + fibB (k' + 2) + 3 * x - 9) ::
            (A ++ [fibB (k' + 3) + 1 + x, fibB (k' + 2) + 1]))
          (fibB (k' + 1) + 5)
      else
        match splitLast A with
        | none =>
            mkNonZ (sFamOf k')
              [3 * bk2 + fibB (k' + 2) - 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1]
              (fibB (k' + 1) + 5)
        | some (A_pre, a) =>
            if bk2 ≤ a then
              mkSys .sARA
                ((.l01, 0) :: pushOptQ (a - bk2) (revLW A_pre ((.l20, 0)
                  :: [(.q, A_pre.sum + a - 2)])))
                ((.p, bk2 - 1) :: (.r2, 0) :: (.r11, 0) :: (.r13, fibB (k' + 3)) :: (.r3, 0) ::
                  (.r13, fibB (k' + 2)) :: (.p, 5) :: (.r3, 0) :: buildTailTkM3W k')
            else if a == bk2 - 1 then
              mkNonZ (sFamOf k')
                ((4 * A_pre.sum + 4 * bk2 + fibB (k' + 2) - 8) ::
                  (((2 * A_pre.sum + bk2 - 3) :: (A_pre.sum + bk2 - 2) :: A_pre) ++
                    [bk2, fibB (k' + 3) + 1, fibB (k' + 2) + 1]))
                (fibB (k' + 1) + 5)
            else
              mkNonZ (sFamOf k')
                ((7 * A_pre.sum + 3 * bk2 + fibB (k' + 2) + 3 * a - 6) ::
                  (A_pre ++ [a + 1, fibB (k' + 3) + 1, fibB (k' + 2) + 1]))
                (fibB (k' + 1) + 5)

def predictBounceZ (f : ZFam) (A : List ℕ) (a : ℕ) : Sys :=
  match f with
  | .Z1 =>
      match A with
      | [] => mkNonZ (.S 0) [] a
      | a0 :: A_rest => mkNonZ (.S 0) ((a0 + 1) :: A_rest) (a - 1)
  | .Z k' =>
      let bk := fibB (k' + 2)
      if bk + 1 ≤ a then
        match A with
        | [] => mkNonZ (.S (k' + 1)) [] (a - bk + 1)
        | a0 :: A_rest => mkNonZ (.S (k' + 1)) ((a0 + 1) :: A_rest) (a - bk)
      else if a == bk then
        match A with
        | [] => mkNonZ (sFamOf k') [] (fibB (k' + 3) + 2)
        | a0 :: A_rest =>
            match splitLast A_rest with
            | none => mkZ (zFamOf k') [] (a0 + fibB (k' + 4) + fibB (k' + 1) + 3)
            | some (A_mid, aLast) =>
                mkZ (zFamOf k') ((a0 + fibB (k' + 3) + 2) :: A_mid) (aLast + fibB (k' + 3) + 1)
      else
        match A with
        | [] => mkNonZ (sFamOf k') [] (fibB (k' + 3) + 2)
        | a0 :: A_rest =>
            mkNonZ (sFamOf k') ((2 * a0 + A_rest.sum + bk - a) :: A_rest) (a + fibB (k' + 1) + 4)
  | .M1Z k' =>
      match A with
      | [] => mkNonZ (.S k') [a + fibB (k' + 1) + 3] 2
      | a0 :: A_rest => mkNonZ (.S k') ((a0 + fibB (k' + 1) + 3) :: (A_rest ++ [a])) 2
  | .M2Z k' =>
      match A with
      | [] => mkNonZ (sFamOf k') [2 * a + fibB (k' + 2) + 1] (fibB (k' + 1) + 5)
      | a0 :: A_rest =>
          mkNonZ (sFamOf k') ((2 * a0 + A_rest.sum + a + fibB (k' + 2) + 1) :: (A_rest ++ [a]))
            (fibB (k' + 1) + 5)
  | .M3Z k' =>
      match A with
      | [] =>
          mkNonZ (sFamOf k')
            [2 * a + 2 * (fibB (k' + 3) + fibB (k' + 2) - fibB (k' + 1)), fibB (k' + 2) + 1]
            (fibB (k' + 1) + 5)
      | a0 :: A_rest =>
          mkNonZ (sFamOf k')
            ((2 * a0 + A_rest.sum + a + 2 * (fibB (k' + 3) + fibB (k' + 2) - fibB (k' + 1))) ::
              (A_rest ++ [a, fibB (k' + 2) + 1]))
            (fibB (k' + 1) + 5)

def s0R : List (TokR × ℕ) := [(.r3, 0)]

def s0 : Sys := mkSys .sARB [] s0R

def s1R : List (TokR × ℕ) :=
  [(.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
    (.p, 2), (.r3, 0), (.p, 4), (.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]

def stepMacro (s : Sys) : Option Sys :=
  match s.mode, s.L, s.R with
  | .sARB, [], [(.r3, 0)] =>
      some (mkSys .sARB [] s1R)
  | .sARB, (.l01, 0) :: L_rest, R =>
      match decodeZMid ((.l01, 0) :: L_rest) R with
      | some (f, A, a) => some (predictBounceZ f A a)
      | none => none
  | .sARB, L, (.p, d) :: R_rest =>
      some (mkSys .sARB ((.q, d) :: L) R_rest)
  | .sARB, L, (.r3, 0) :: R_rest =>
      some (mkSys .sARB ((.l20, 0) :: L) R_rest)
  | .sARB, L, (.r13, m) :: R_rest =>
      let R_rem := match m with | 0 => R_rest | m' + 1 => (.r13, m') :: R_rest
      some (mkSys .sEL1 L ((.r2, 0) :: (.r11, 0) :: R_rem))
  | .sARB, (.l20, 0) :: L_rest, (.r12, 0) :: R_rest =>
      some (mkSys .sARB ((.l01, 0) :: L_rest) ((.p, 0) :: R_rest))
  | .sEL1, (.q, d) :: L_rest, (.r2, 0) :: (.r11, 0) :: R_rest =>
      let L_new := match d with
        | 0 => pushMergeL .l20 1 L_rest
        | d' + 1 => (.l20, 0) :: (.q, d') :: L_rest
      some (mkSys .sEL1_10 L_new ((.r3, 0) :: R_rest))
  | .sEL1_10, (.q, d) :: L_rest, R =>
      some (mkSys .sEL1_10 L_rest (pushMergeR .r13 (d + 1) R))
  | .sEL1_10, (.l20, d) :: L_rest, R =>
      some (mkSys .sEL1_10 L_rest (pushMergeR .r12 (d + 1) R))
  | .sEL1_10, [], R =>
      some (mkSys .sARA [] (pushMergeR .r12 1 R))
  | .sARA, [], R =>
      match decodeSARAR R with
      | some (f, A, x) => some (predictBounceNonZ f A x)
      | none => none
  | _, _, _ => none

inductive ValidState : Sys → Prop where
  | start (rL rR : Fin 0 → ℕ) :
      ValidState ⟨.sARB, rL, rR, [], s0R⟩
  | arbNonZ (rL rR : Fin 0 → ℕ) (f : NFam) (A : List ℕ) (x : ℕ)
      (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x)
      (pref suff : List (TokR × ℕ)) (hsplit : pref ++ suff = encNonZPre A x) :
      ValidState ⟨.sARB, rL, rR, revFlipARB pref [], suff ++ f.tailW⟩
  | el1 (rL rR : Fin 0 → ℕ) (f : NFam) (A : List ℕ) (x : ℕ)
      (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x) :
      ValidState ⟨.sEL1, rL, rR, (.q, x - 1) :: revLW A [], (.r2, 0) :: (.r11, 0) :: f.tailM1W⟩
  | el10 (rL rR : Fin 0 → ℕ) (f : NFam) (A : List ℕ) (x : ℕ)
      (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x)
      (pref suff : List (TokL × ℕ)) (hsplit : pref ++ suff = afterTurnL A x) :
      ValidState ⟨.sEL1_10, rL, rR, suff, revFlipEL1 pref ((.r3, 0) :: f.tailM1W)⟩
  | araBounce (rL rR : Fin 0 → ℕ) (f : NFam) (A : List ℕ) (x : ℕ)
      (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x) :
      ValidState ⟨.sARA, rL, rR, [], encSARAR f A x⟩
  | arbZ (rL rR : Fin 0 → ℕ) (f : ZFam) (A : List ℕ) (a : ℕ)
      (hA : AllPos A) (ha : 1 ≤ a) (hZ1 : f = .Z1 → 2 ≤ a)
      (pref suff : List (TokR × ℕ)) (hsplit : pref ++ suff = encBlocksW (A ++ [a]) []) :
      ValidState ⟨.sARB, rL, rR, revFlipARB pref [], suff ++ f.tailW⟩
  | zMid (rL rR : Fin 0 → ℕ) (f : ZFam) (A : List ℕ) (a : ℕ)
      (hA : AllPos A) (ha : 1 ≤ a) (hZ1 : f = .Z1 → 2 ≤ a) :
      ValidState ⟨.sARB, rL, rR, (.l01, 0) :: (.q, a - 1) :: revLW A [], (.p, 0) :: f.tailRestW⟩
  | preHalt (rL rR : Fin 0 → ℕ) (L_rest : List (TokL × ℕ)) (R : List (TokR × ℕ))
      (hL : MergedRunFrames specL ((.l01, 0) :: L_rest)) (hR : MergedRunFrames specR R) :
      ValidState ⟨.sARA, rL, rR, (.l01, 0) :: L_rest, R⟩

theorem nd_L : IsNowhereDenseFamily ValidState (fun s => encHalf specL s.regsL s.L) :=
  encHalf_isNowhereDenseFamily_of_kraft ValidState (·.regsL) (·.L) specL [.q, .l20, .l01] 5
    (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide) (by decide)
    (fun t => by cases t <;> decide) (by decide)

theorem nd_R : IsNowhereDenseFamily ValidState (fun s => encHalf specR s.regsR s.R) :=
  encHalf_isNowhereDenseFamily_of_kraft ValidState (·.regsR) (·.R) specR
    [.p, .r3, .r2, .r11, .r12, .r13] 5
    (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide) (by decide)
    (fun t => by cases t <;> decide) (by decide)

/-! ### Algebraic Lemmas Connecting Word-Run Stacks & `BaseState` -/

theorem splitLast_none : ∀ {A : List ℕ}, splitLast A = none → A = []
  | [], _ => rfl
  | [_], h => by simp [splitLast] at h
  | x :: y :: rest, h => by
      simp only [splitLast] at h
      cases hs : splitLast (y :: rest) with
      | none => exact absurd (splitLast_none hs) (List.cons_ne_nil y rest)
      | some p => simp [hs] at h

theorem splitLast_some : ∀ {A pre : List ℕ} {last : ℕ},
    splitLast A = some (pre, last) → A = pre ++ [last]
  | [], _, _, h => by simp [splitLast] at h
  | [x], pre, last, h => by
      simp only [splitLast, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | x :: y :: rest, pre, last, h => by
      simp only [splitLast] at h
      cases hs : splitLast (y :: rest) with
      | none => simp [hs] at h
      | some p =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact congrArg (x :: ·) (splitLast_some hs)

theorem allPos_split_append : ∀ {A B : List ℕ}, AllPos (A ++ B) → AllPos A ∧ AllPos B
  | [], _, h => ⟨trivial, h⟩
  | _a :: _as, _B, ⟨ha, has⟩ =>
      let ⟨h1, h2⟩ := allPos_split_append has
      ⟨⟨ha, h1⟩, h2⟩

theorem allPos_replicate_one : ∀ D : ℕ, AllPos (List.replicate D 1)
  | 0 => trivial
  | D + 1 => ⟨le_rfl, allPos_replicate_one D⟩

theorem tokRToBase_buildTW : ∀ k : ℕ, tokRToBase (buildTW k) = baseT k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      have h3 := fibB_ge_three (k + 2) (by omega)
      simp only [buildTW, tokRToBase, baseT, tokRToBase_buildTW k,
        show fibB (k + 2) - 1 + 1 = fibB (k + 2) by omega]
      rfl

theorem tokRToBase_sFamOf_tailW (k' : ℕ) :
    tokRToBase (sFamOf k').tailW = .r1 3 :: baseT (k' + 1) := by
  cases k' with
  | zero => rfl
  | succ k'' =>
      simp only [sFamOf, NFam.tailW, tokRToBase, baseT, tokRToBase_buildTW k'', repCons]

theorem tokRToBase_zFamOf_tailW (k' : ℕ) :
    tokRToBase (zFamOf k').tailW = .r1 2 :: .r3 :: baseT (k' + 1) := by
  cases k' with
  | zero => rfl
  | succ k'' =>
      simp only [zFamOf, ZFam.tailW, ZFam.tailRestW, tokRToBase, tokRToBase_buildTW (k'' + 2)]
      rfl

theorem tokRToBase_pushOptR13 (n : ℕ) (R : List (TokR × ℕ)) :
    tokRToBase (pushOptR13 n R) = repCons (.r1 3) n (tokRToBase R) := by
  cases n <;> rfl

theorem tokLToBase_pushOptQ (n : ℕ) (L : List (TokL × ℕ)) :
    tokLToBase (pushOptQ n L) = repQ n (tokLToBase L) := by
  cases n <;> rfl

theorem tokRToBase_buildTailTkM3W (k' : ℕ) :
    tokRToBase (buildTailTkM3W k') = repCons (.r1 3) (fibB (k' + 2) - 3)
      (.r1 2 :: .r3 :: baseT k') := by
  simp only [buildTailTkM3W, tokRToBase_pushOptR13, tokRToBase, tokRToBase_buildTW]
  rfl

theorem encBlocksW_append : ∀ (A : List ℕ) (u v : List (TokR × ℕ)),
    encBlocksW A (u ++ v) = encBlocksW A u ++ v
  | [], _, _ => rfl
  | a :: as, u, v => by
      simp only [encBlocksW, List.cons_append, encBlocksW_append as u v]

theorem tokRToBase_encBlocksW : ∀ (A : List ℕ), AllPos A → ∀ (tail : List (TokR × ℕ)),
    tokRToBase (encBlocksW A tail) = encBlocks A (tokRToBase tail)
  | [], _, _ => rfl
  | a :: as, ⟨ha, has⟩, tail => by
      simp only [encBlocksW, tokRToBase, encBlocks, repCons,
        show a - 1 + 1 = a by omega, tokRToBase_encBlocksW as has tail]

theorem tokRToBase_encNonZPre (A : List ℕ) (hA : AllPos A) (x : ℕ) (hx : 1 ≤ x)
    (tail : List (TokR × ℕ)) :
    tokRToBase (encNonZPre A x ++ tail) = encBlocks A (repP x (tokRToBase tail)) := by
  rw [encNonZPre, ← encBlocksW_append, tokRToBase_encBlocksW A hA]
  simp only [List.cons_append, List.nil_append, tokRToBase, show x - 1 + 1 = x by omega]

theorem tokLToBase_revLW : ∀ (A : List ℕ), AllPos A → ∀ (L : List (TokL × ℕ)),
    tokLToBase (revLW A L) = revL A (tokLToBase L)
  | [], _, _ => rfl
  | a :: as, ⟨ha, has⟩, L => by
      simp only [revLW, revL]
      rw [tokLToBase_revLW as has]
      simp only [tokLToBase, repCons, show a - 1 + 1 = a by omega]

theorem revLW_append : ∀ (A B : List ℕ) (L : List (TokL × ℕ)),
    revLW (A ++ B) L = revLW B (revLW A L)
  | [], _, _ => rfl
  | _a :: as, B, _L => revLW_append as B _

theorem revLW_tail_append : ∀ (A : List ℕ) (u v : List (TokL × ℕ)),
    revLW A (u ++ v) = revLW A u ++ v
  | [], _, _ => rfl
  | a :: as, u, v => by
      simpa only [revLW, List.cons_append] using revLW_tail_append as
        ((.l20, 0) :: (.q, a - 1) :: u) v

theorem tokRToBase_encStreamW : ∀ (A : List ℕ), AllPos A → ∀ (tail : List (TokR × ℕ)),
    tokRToBase (encStreamW A tail) = encStream A (tokRToBase tail)
  | [], _, _ => rfl
  | a :: as, ⟨ha, has⟩, tail => by
      simp only [encStreamW, tokRToBase, encStream, tokRToBase_encStreamW as has tail]
      rw [show a - 1 + 1 = a by omega]
      rfl

theorem encStreamEnd1W_eq : ∀ (A : List ℕ) (a : ℕ) (tail : List (TokR × ℕ)),
    encStreamEnd1W (A ++ [a]) tail = encStreamW A ((.r13, a - 1) :: (.r12, 1) :: tail)
  | [], _, _ => rfl
  | b :: bs, a, tail => by
      cases bs with
      | nil => rfl
      | cons c cs =>
          simp only [List.cons_append, encStreamEnd1W, encStreamW]
          exact congrArg (fun r => (.r13, b - 1) :: (.r12, 0) :: r)
            (encStreamEnd1W_eq (c :: cs) a tail)

theorem tokRToBase_encSARAR_ge2 (f : NFam) (A : List ℕ) (hA : AllPos A) (x : ℕ) (hx : 2 ≤ x) :
    tokRToBase (encSARAR f A x) =
      .r1 2 :: encStream (A ++ [x - 1]) (.r3 :: tokRToBase f.tailM1W) := by
  rcases Nat.exists_eq_add_of_le hx with ⟨m, rfl⟩
  have hpos : AllPos (A ++ [2 + m - 1]) := allPos_append hA ⟨by omega, trivial⟩
  have hform : 2 + m = m + 2 := by omega
  rw [hform]
  simp only [encSARAR, tokRToBase, repCons]
  rw [tokRToBase_encStreamW (A ++ [m + 1]) (by simpa [hform] using hpos)]
  simp only [tokRToBase, repCons, show m + 2 - 1 = m + 1 by omega]

theorem tokRToBase_encSARAR_x1_nil (f : NFam) :
    tokRToBase (encSARAR f [] 1) = .r1 2 :: .r1 2 :: .r3 :: tokRToBase f.tailM1W := rfl

theorem tokRToBase_encSARAR_x1_snoc (f : NFam) (A_pre : List ℕ) (hA : AllPos A_pre)
    (a : ℕ) (ha : 1 ≤ a) :
    tokRToBase (encSARAR f (A_pre ++ [a]) 1) =
      .r1 2 :: encStream (A_pre ++ [a]) (.r1 2 :: .r3 :: tokRToBase f.tailM1W) := by
  have hne : ∃ b bs, A_pre ++ [a] = b :: bs := by
    cases A_pre with
    | nil => exact ⟨a, [], rfl⟩
    | cons b bs => exact ⟨b, bs ++ [a], rfl⟩
  rcases hne with ⟨b, bs, hbb⟩
  simp only [encSARAR]
  rw [hbb, tokRToBase, repCons, ← hbb, encStreamEnd1W_eq, tokRToBase_encStreamW A_pre hA]
  rw [encStream_append]
  simp only [encStream, tokRToBase]
  rw [show a - 1 + 1 = a by omega]
  rfl

theorem tokRToBase_pushMergeR_r13 (c : ℕ) (R : List (TokR × ℕ)) :
    tokRToBase (pushMergeR .r13 (c + 1) R) = repCons (.r1 3) (c + 1) (tokRToBase R) := by
  rcases R with _ | ⟨⟨t0, d0⟩, rest⟩
  · rfl
  · cases t0 with
    | r13 =>
        change tokRToBase ((.r13, d0 + c + 1) :: rest) = _
        simp only [tokRToBase]
        rw [← repCons_add]
        congr 1; omega
    | p | r3 | r2 | r11 | r12 => rfl

theorem tokRToBase_pushMergeR_r12 (c : ℕ) (R : List (TokR × ℕ)) :
    tokRToBase (pushMergeR .r12 (c + 1) R) = repCons (.r1 2) (c + 1) (tokRToBase R) := by
  rcases R with _ | ⟨⟨t0, d0⟩, rest⟩
  · rfl
  · cases t0 with
    | r12 =>
        change tokRToBase ((.r12, d0 + c + 1) :: rest) = _
        simp only [tokRToBase]
        rw [← repCons_add]
        congr 1; omega
    | p | r3 | r2 | r11 | r13 => rfl

theorem tokLToBase_pushMergeL_l20 (L : List (TokL × ℕ)) :
    tokLToBase (pushMergeL .l20 1 L) = (2, 0) :: tokLToBase L := by
  rcases L with _ | ⟨⟨t0, d0⟩, rest⟩
  · rfl
  · cases t0 with
    | l20 =>
        change tokLToBase ((.l20, d0 + 0 + 1) :: rest) = _
        simp only [tokLToBase, repCons]
    | q | l01 => rfl

/-! ### Decoder Left-Inverse & Soundness Lemmas -/

private theorem buildTW_len_ge2 : ∀ k : ℕ, 2 ≤ (buildTW k).length
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by simp [buildTW]

theorem matchTW_buildTW : ∀ k : ℕ, matchTW (buildTW k) = some k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      have hlen := buildTW_len_ge2 k
      rcases hbt : buildTW k with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp [hbt] at hlen
      · simp [hbt] at hlen
      · have ih := matchTW_buildTW k
        rw [hbt] at ih
        rw [buildTW, hbt]
        change (match matchTW (a :: b :: rest) with
          | some k0 =>
              if (fibB (k + 2) - 1 == fibB (k0 + 2) - 1) = true then some (k0 + 2) else none
          | none => none) = some (k + 2)
        rw [ih]
        simp

theorem matchNFamTailM1W_self (f : NFam) : matchNFamTailM1W f.tailM1W = some f := by
  cases f with
  | S1 => rfl
  | S k' =>
      have hbt : buildTW (k' + 2) = (.r13, fibB (k' + 2) - 1) :: (.r12, 0) :: (.r3, 0)
        :: buildTW k' := rfl
      have hm := matchTW_buildTW (k' + 2)
      rw [hbt] at hm
      simp only [NFam.tailM1W, matchNFamTailM1W, hm]
  | M1 k' =>
      simp only [NFam.tailM1W, matchNFamTailM1W, matchTW_buildTW (k' + 1), beq_self_eq_true,
        Bool.and_self, ↓reduceIte]
  | M2 k' =>
      simp only [NFam.tailM1W, matchNFamTailM1W, matchTW_buildTW (k' + 2), beq_self_eq_true,
        ↓reduceIte]
  | M3 k' =>
      simp only [NFam.tailM1W, matchNFamTailM1W, matchTW_buildTW (k' + 2), beq_self_eq_true,
        Bool.and_self, ↓reduceIte]

theorem matchZFamTailRestW_self (f : ZFam) : matchZFamTailRestW f.tailRestW = some f := by
  cases f with
  | Z1 => rfl
  | Z k' =>
      simp only [ZFam.tailRestW, matchZFamTailRestW, matchTW_buildTW (k' + 2)]
  | M1Z k' =>
      simp only [ZFam.tailRestW, matchZFamTailRestW, matchTW_buildTW (k' + 1), beq_self_eq_true,
        ↓reduceIte]
  | M2Z k' =>
      simp only [ZFam.tailRestW, matchZFamTailRestW, matchTW_buildTW (k' + 2)]
  | M3Z k' =>
      simp only [ZFam.tailRestW, matchZFamTailRestW, matchTW_buildTW (k' + 2), beq_self_eq_true,
        ↓reduceIte]

private theorem decodeBody_encStreamW (f : NFam) : ∀ (A : List ℕ), AllPos A → ∀ (x' : ℕ),
    decodeBody (encStreamW (A ++ [x' + 1]) ((.r3, 0) :: f.tailM1W)) = some (A, x' + 2, f)
  | [], _, x' => by
      simp only [List.nil_append, encStreamW, decodeBody, matchNFamTailM1W_self,
        Nat.add_sub_cancel]
  | a :: as, ⟨ha, has⟩, x' => by
      have ih := decodeBody_encStreamW f as has x'
      rcases as with _ | ⟨b, bs⟩
      · simp only [List.cons_append, List.nil_append, encStreamW, decodeBody,
          matchNFamTailM1W_self, Nat.add_sub_cancel, show a - 1 + 1 = a by omega]
      · simp only [List.cons_append, encStreamW] at ih ⊢
        simp only [decodeBody, ih, show a - 1 + 1 = a by omega]

private theorem decodeBody_encStreamEnd1W (f : NFam) : ∀ (A : List ℕ), AllPos A → A ≠ [] →
    decodeBody (encStreamEnd1W A ((.r3, 0) :: f.tailM1W)) = some (A, 1, f)
  | [], _, hne => absurd rfl hne
  | [a], ⟨ha, _⟩, _ => by
      simp only [encStreamEnd1W, decodeBody, matchNFamTailM1W_self, show a - 1 + 1 = a by omega]
  | a :: b :: rest, ⟨ha, hb, hrest⟩, _ => by
      have ih := decodeBody_encStreamEnd1W f (b :: rest) ⟨hb, hrest⟩ (List.cons_ne_nil b rest)
      cases rest with
      | nil =>
          simp only [encStreamEnd1W, decodeBody, matchNFamTailM1W_self,
            show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
      | cons c cs =>
          simp only [encStreamEnd1W] at ih ⊢
          simp only [decodeBody, ih, show a - 1 + 1 = a by omega]

theorem decodeSARAR_encSARAR (f : NFam) (A : List ℕ) (x : ℕ)
    (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x) :
    decodeSARAR (encSARAR f A x) = some (f, A, x) := by
  rcases x with _ | _ | x'
  · omega
  · cases A with
    | nil =>
        cases f with
        | S1 => exact absurd (hS1 rfl) (by omega)
        | S _ | M1 _ | M2 _ | M3 _ =>
            simp only [encSARAR, decodeSARAR, matchNFamTailM1W_self]
    | cons a as =>
        have hdb := decodeBody_encStreamEnd1W f (a :: as) hA (List.cons_ne_nil a as)
        cases f with
        | S1 => exact absurd (hS1 rfl) (by omega)
        | S _ | M1 _ | M2 _ | M3 _ =>
            simp only [encSARAR, decodeSARAR, hdb]
  · have hdb := decodeBody_encStreamW f A hA x'
    cases f with
    | S1 =>
        have h3 : 3 ≤ x' + 2 := hS1 rfl
        simp only [encSARAR, decodeSARAR, hdb, h3, ↓reduceIte]
    | S _ | M1 _ | M2 _ | M3 _ =>
        simp only [encSARAR, decodeSARAR, hdb]

theorem decodeRevLW_revLW : ∀ (A : List ℕ), AllPos A → ∀ (B : List ℕ) (L : List (TokL × ℕ)),
    decodeRevLW (revLW A L) B = decodeRevLW L (A ++ B)
  | [], _, _, _ => rfl
  | a :: as, ⟨ha, has⟩, B, L => by
      simp only [revLW]
      rw [decodeRevLW_revLW as has B ((.l20, 0) :: (.q, a - 1) :: L)]
      simp only [decodeRevLW, show a - 1 + 1 = a by omega, List.cons_append]

theorem decodeZMid_self (f : ZFam) (A : List ℕ) (a : ℕ)
    (hA : AllPos A) (ha : 1 ≤ a) (hZ1 : f = .Z1 → 2 ≤ a) :
    decodeZMid ((.l01, 0) :: (.q, a - 1) :: revLW A []) ((.p, 0) :: f.tailRestW) = some (f, A,
      a) := by
  have hrev := decodeRevLW_revLW A hA [] []
  simp only [decodeRevLW, List.append_nil] at hrev
  have ha1 : a - 1 + 1 = a := by omega
  cases f with
  | Z1 =>
      have h2 : 2 ≤ a := hZ1 rfl
      simp only [decodeZMid, matchZFamTailRestW_self, hrev, ha1, h2, ↓reduceIte]
  | Z _ | M1Z _ | M2Z _ | M3Z _ =>
      simp only [decodeZMid, matchZFamTailRestW_self, hrev, ha1]

/-! ### `revFlipARB` and `revFlipEL1` Invariant Lemmas -/

theorem revFlipARB_append : ∀ (u v : List (TokR × ℕ)) (L : List (TokL × ℕ)),
    revFlipARB (u ++ v) L = revFlipARB v (revFlipARB u L)
  | [], _, _ => rfl
  | (.p, d) :: us, v, L => revFlipARB_append us v ((.q, d) :: L)
  | (.r3, 0) :: us, v, L => revFlipARB_append us v ((.l20, 0) :: L)
  | (.r3, _ + 1) :: us, v, L => revFlipARB_append us v L
  | (.r2, _) :: us, v, L => revFlipARB_append us v L
  | (.r11, _) :: us, v, L => revFlipARB_append us v L
  | (.r12, _) :: us, v, L => revFlipARB_append us v L
  | (.r13, _) :: us, v, L => revFlipARB_append us v L

theorem revFlipARB_encBlocksW : ∀ (A : List ℕ) (L : List (TokL × ℕ)),
    revFlipARB (encBlocksW A []) L = revLW A L
  | [], _ => rfl
  | a :: as, L => revFlipARB_encBlocksW as ((.l20, 0) :: (.q, a - 1) :: L)

theorem revFlipARB_encNonZPre (A : List ℕ) (x : ℕ) :
    revFlipARB (encNonZPre A x) [] = (.q, x - 1) :: revLW A [] := by
  have h : encNonZPre A x = encBlocksW A [] ++ [(.p, x - 1)] := by
    rw [encNonZPre, ← encBlocksW_append]; rfl
  rw [h, revFlipARB_append, revFlipARB_encBlocksW]
  rfl

theorem revFlipEL1_append : ∀ (u v : List (TokL × ℕ)) (R : List (TokR × ℕ)),
    revFlipEL1 (u ++ v) R = revFlipEL1 v (revFlipEL1 u R)
  | [], _, _ => rfl
  | (.q, d) :: us, v, R => revFlipEL1_append us v (pushMergeR .r13 (d + 1) R)
  | (.l20, d) :: us, v, R => revFlipEL1_append us v (pushMergeR .r12 (d + 1) R)
  | (.l01, _) :: us, v, R => revFlipEL1_append us v R

private theorem pushMergeR_r12_of_ne (c : ℕ) (R : List (TokR × ℕ))
    (hR : R.head?.map Prod.fst ≠ some .r12) :
    pushMergeR .r12 (c + 1) R = (.r12, c) :: R := by
  rcases R with _ | ⟨⟨t0, d0⟩, rest⟩
  · rfl
  · cases t0 with
    | r12 => simp at hR
    | p | r3 | r2 | r11 | r13 => rfl

private theorem revFlipEL1_revLW : ∀ (A : List ℕ), AllPos A →
    ∀ (R : List (TokR × ℕ)), R.head?.map Prod.fst ≠ some .r12 →
      revFlipEL1 (revLW A []) R = encStreamW A R
  | [], _, _, _ => rfl
  | a :: as, ⟨ha, has⟩, R, hR => by
      have hsplit : revLW (a :: as) [] = revLW as [] ++ [(.l20, 0), (.q, a - 1)] := by
        simpa [revLW] using revLW_tail_append as [] [(.l20, 0), (.q, a - 1)]
      rw [hsplit, revFlipEL1_append, revFlipEL1_revLW as has R hR]
      have hne : (encStreamW as R).head?.map Prod.fst ≠ some .r12 := by
        cases as with
        | nil => exact hR
        | cons b bs => simp [encStreamW]
      simp only [revFlipEL1, pushMergeR_r12_of_ne 0 _ hne]
      change (.r13, a - 1) :: (.r12, 0) :: encStreamW as R = encStreamW (a :: as) R
      rfl

theorem pushMergeR_revFlipEL1_afterTurnL (f : NFam) (A : List ℕ) (hA : AllPos A) (x : ℕ)
    (hx : 1 ≤ x) :
    pushMergeR .r12 1 (revFlipEL1 (afterTurnL A x) ((.r3, 0) :: f.tailM1W)) = encSARAR f A x := by
  rcases x with _ | _ | x'
  · omega
  · rcases list_eq_nil_or_snoc A with rfl | ⟨A_pre, a, rfl⟩
    · rfl
    · have ⟨hpre, ha, _⟩ := allPos_split_append hA
      have hne : ∃ b bs, A_pre ++ [a] = b :: bs := by
        cases A_pre with
        | nil => exact ⟨a, [], rfl⟩
        | cons b bs => exact ⟨b, bs ++ [a], rfl⟩
      rcases hne with ⟨b, bs, hbb⟩
      have hrev : revLW (A_pre ++ [a]) [] = (.l20, 0) :: (.q, a - 1) :: revLW A_pre [] := by
        rw [revLW_append]; rfl
      have hturn : afterTurnL (A_pre ++ [a]) 1 = (.l20, 1) :: (.q, a - 1) :: revLW A_pre [] := by
        rw [afterTurnL, hrev]; rfl
      rw [hturn]
      change pushMergeR .r12 1 (revFlipEL1 (revLW A_pre []) ((.r13, a - 1) :: (.r12, 1) :: (.r3, 0)
        :: f.tailM1W)) = _
      rw [revFlipEL1_revLW A_pre hpre _ (by simp)]
      have hhead : (encStreamW A_pre ((.r13, a - 1) :: (.r12, 1) :: (.r3, 0)
        :: f.tailM1W)).head?.map Prod.fst ≠ some .r12 := by
        cases A_pre <;> simp [encStreamW]
      rw [pushMergeR_r12_of_ne 0 _ hhead]
      rw [← encStreamEnd1W_eq]
      simp only [encSARAR]
      rw [hbb]
  · change pushMergeR .r12 1 (revFlipEL1 (revLW A []) ((.r13, x') :: (.r12, 0) :: (.r3, 0)
      :: f.tailM1W)) = _
    rw [revFlipEL1_revLW A hA _ (by simp)]
    have hhead : (encStreamW A ((.r13, x') :: (.r12, 0) :: (.r3, 0) :: f.tailM1W)).head?.map
      Prod.fst ≠ some .r12 := by
      cases A <;> simp [encStreamW]
    rw [pushMergeR_r12_of_ne 0 _ hhead]
    have hst : ∀ B : List ℕ, encStreamW (B ++ [x' + 1]) ((.r3, 0) :: f.tailM1W) =
        encStreamW B ((.r13, x') :: (.r12, 0) :: (.r3, 0) :: f.tailM1W) := by
      intro B
      induction B with
      | nil => rfl
      | cons b bs ih => simp only [List.cons_append, encStreamW, ih]
    simp only [encSARAR, hst A]

/-! ### `MergedRunFrames` Preservation Across All 8 `ValidState` Constructors -/

private theorem merged_buildTW : ∀ k : ℕ, MergedRunFrames specR (buildTW k)
  | 0 => by simp [buildTW, MergedRunFrames, specR]
  | 1 => by simp [buildTW, MergedRunFrames, specR]
  | k + 2 => by
      have ih := merged_buildTW k
      cases k with
      | zero => simp [buildTW, MergedRunFrames, specR]
      | succ k1 =>
          cases k1 with
          | zero => simp [buildTW, MergedRunFrames, specR]
          | succ k2 =>
              simp only [buildTW, MergedRunFrames, specR, one_ne_zero, false_implies, true_and,
                ne_eq, reduceCtorEq, not_false_eq_true, le_refl, true_implies] at ih ⊢
              exact ih

private theorem merged_cons_r3_buildTW (k : ℕ) :
    MergedRunFrames specR ((.r3, 0) :: buildTW k) := by
  have hm := merged_buildTW k
  cases k with
  | zero => exact ⟨fun h => by simp [specR] at h, fun _ => by decide, hm⟩
  | succ k1 =>
      cases k1 with
      | zero => exact ⟨fun h => by simp [specR] at h, fun _ => by decide, hm⟩
      | succ k2 => exact ⟨fun h => by simp [specR] at h, fun _ => by decide, hm⟩

private theorem merged_tailW (f : NFam) : MergedRunFrames specR f.tailW := by
  cases f with
  | S1 => simp [NFam.tailW, MergedRunFrames, specR]
  | S k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW k'⟩
  | M1 k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 1)⟩
  | M2 k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 2)⟩
  | M3 k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 2)⟩

private theorem merged_tailM1W (f : NFam) : MergedRunFrames specR f.tailM1W := by
  cases f with
  | S1 => simp [NFam.tailM1W, MergedRunFrames, specR]
  | S k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW k'⟩
  | M1 k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 1)⟩
  | M2 k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 2)⟩
  | M3 k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 2)⟩

private theorem merged_zTailRestW (f : ZFam) : MergedRunFrames specR f.tailRestW := by
  cases f with
  | Z1 => exact merged_cons_r3_buildTW 1
  | Z k' => exact merged_cons_r3_buildTW (k' + 2)
  | M1Z k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 1)⟩
  | M2Z k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 2)⟩
  | M3Z k' =>
      refine ⟨fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide,
        fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW (k' + 2)⟩

private theorem merged_zTailW (f : ZFam) : MergedRunFrames specR f.tailW := by
  have hm := merged_zTailRestW f
  cases f <;> exact ⟨fun h => by simp [specR] at h, fun _ => by decide, hm⟩

private theorem merged_cons_R {t : TokR} {d : ℕ} {R : List (TokR × ℕ)}
    (hs0 : specR.stride t = 0 → d = 0)
    (hne : 1 ≤ specR.stride t → R.head?.map Prod.fst ≠ some t)
    (hR : MergedRunFrames specR R) : MergedRunFrames specR ((t, d) :: R) := by
  rcases R with _ | ⟨⟨t2, d2⟩, rest⟩
  · exact hs0
  · refine ⟨hs0, fun h1 heq => ?_, hR⟩
    subst heq
    exact hne h1 rfl

private theorem merged_cons_L {t : TokL} {d : ℕ} {L : List (TokL × ℕ)}
    (hs0 : specL.stride t = 0 → d = 0)
    (hne : 1 ≤ specL.stride t → L.head?.map Prod.fst ≠ some t)
    (hL : MergedRunFrames specL L) : MergedRunFrames specL ((t, d) :: L) := by
  rcases L with _ | ⟨⟨t2, d2⟩, rest⟩
  · exact hs0
  · refine ⟨hs0, fun h1 heq => ?_, hL⟩
    subst heq
    exact hne h1 rfl

private theorem merged_pushMergeR_r13 (c : ℕ) {R : List (TokR × ℕ)}
    (hR : MergedRunFrames specR R) : MergedRunFrames specR (pushMergeR .r13 (c + 1) R) := by
  rcases R with _ | ⟨⟨t0, d0⟩, rest⟩
  · simp [pushMergeR, MergedRunFrames, specR]
  · cases t0 with
    | r13 =>
        simp only [pushMergeR, specR, beq_self_eq_true]
        rcases rest with _ | ⟨⟨t2, d2⟩, rest2⟩
        · simp [MergedRunFrames]
        · exact ⟨fun h => by simp at h, hR.2.1, hR.2.2⟩
    | p | r3 | r2 | r11 | r12 =>
        exact ⟨fun h => by simp [specR] at h, fun _ => by decide, hR⟩

private theorem merged_pushMergeR_r12 (c : ℕ) {R : List (TokR × ℕ)}
    (hR : MergedRunFrames specR R) : MergedRunFrames specR (pushMergeR .r12 (c + 1) R) := by
  rcases R with _ | ⟨⟨t0, d0⟩, rest⟩
  · simp [pushMergeR, MergedRunFrames, specR]
  · cases t0 with
    | r12 =>
        simp only [pushMergeR, specR, beq_self_eq_true]
        rcases rest with _ | ⟨⟨t2, d2⟩, rest2⟩
        · simp [MergedRunFrames]
        · exact ⟨fun h => by simp at h, hR.2.1, hR.2.2⟩
    | p | r3 | r2 | r11 | r13 =>
        exact ⟨fun h => by simp [specR] at h, fun _ => by decide, hR⟩

private theorem merged_pushMergeL_l20 {L : List (TokL × ℕ)}
    (hL : MergedRunFrames specL L) : MergedRunFrames specL (pushMergeL .l20 1 L) := by
  rcases L with _ | ⟨⟨t0, d0⟩, rest⟩
  · simp [pushMergeL, MergedRunFrames, specL]
  · cases t0 with
    | l20 =>
        simp only [pushMergeL, specL, beq_self_eq_true]
        rcases rest with _ | ⟨⟨t2, d2⟩, rest2⟩
        · simp [MergedRunFrames]
        · exact ⟨fun h => by simp at h, hL.2.1, hL.2.2⟩
    | q | l01 =>
        exact ⟨fun h => by simp [specL] at h, fun _ => by decide, hL⟩

private theorem merged_tail_of_append_L : ∀ (u v : List (TokL × ℕ)),
    MergedRunFrames specL (u ++ v) → MergedRunFrames specL v
  | [], _, h => h
  | [x], v, h => by
      cases v with
      | nil => trivial
      | cons y ys => exact h.2.2
  | x :: y :: rest, v, h => merged_tail_of_append_L (y :: rest) v h.2.2

private theorem merged_tail_of_append_R : ∀ (u v : List (TokR × ℕ)),
    MergedRunFrames specR (u ++ v) → MergedRunFrames specR v
  | [], _, h => h
  | [x], v, h => by
      cases v with
      | nil => trivial
      | cons y ys => exact h.2.2
  | x :: y :: rest, v, h => merged_tail_of_append_R (y :: rest) v h.2.2

private theorem merged_encBlocksW : ∀ (A : List ℕ) (tail : List (TokR × ℕ)),
    tail.head?.map Prod.fst ≠ some .r3 → MergedRunFrames specR tail →
      MergedRunFrames specR (encBlocksW A tail)
  | [], _, _, ht => ht
  | a :: as, tail, hne, ht => by
      have ih := merged_encBlocksW as tail hne ht
      have hne3 : (encBlocksW as tail).head?.map Prod.fst ≠ some .r3 := by
        cases as with
        | nil => exact hne
        | cons _ _ => simp [encBlocksW]
      exact merged_cons_R (fun h => by simp [specR] at h) (fun _ => by simp)
        (merged_cons_R (fun h => by simp [specR] at h) (fun _ => hne3) ih)

private theorem merged_revLW : ∀ (A : List ℕ) (L : List (TokL × ℕ)),
    L.head?.map Prod.fst ≠ some .q → MergedRunFrames specL L →
      MergedRunFrames specL (revLW A L)
  | [], _, _, hL => hL
  | a :: as, L, hne, hL =>
      merged_revLW as ((.l20, 0) :: (.q, a - 1) :: L) (by simp)
        (merged_cons_L (fun h => by simp [specL] at h) (fun _ => by simp)
          (merged_cons_L (fun h => by simp [specL] at h) (fun _ => hne) hL))

private theorem revLW_head_ne_q : ∀ (A : List ℕ) (L : List (TokL × ℕ)),
    L.head?.map Prod.fst ≠ some .q → (revLW A L).head?.map Prod.fst ≠ some .q
  | [], _, hL => hL
  | a :: as, L, _ => revLW_head_ne_q as ((.l20, 0) :: (.q, a - 1) :: L) (by simp)

private theorem merged_afterTurnL (A : List ℕ) (x : ℕ) :
    MergedRunFrames specL (afterTurnL A x) := by
  rcases x with _ | _ | x'
  · trivial
  · exact merged_pushMergeL_l20 (merged_revLW A [] (by simp) trivial)
  · exact merged_cons_L (fun h => by simp [specL] at h) (fun _ => by simp)
      (merged_cons_L (fun h => by simp [specL] at h)
        (fun _ => revLW_head_ne_q A [] (by simp))
        (merged_revLW A [] (by simp) trivial))

private theorem merged_revFlipEL1 : ∀ (u : List (TokL × ℕ)) (R : List (TokR × ℕ)),
    MergedRunFrames specR R → MergedRunFrames specR (revFlipEL1 u R)
  | [], _, hR => hR
  | (.q, d) :: us, _R, hR => merged_revFlipEL1 us _ (merged_pushMergeR_r13 d hR)
  | (.l20, d) :: us, _R, hR => merged_revFlipEL1 us _ (merged_pushMergeR_r12 d hR)
  | (.l01, _) :: us, R, hR => merged_revFlipEL1 us R hR

private theorem merged_revFlipARB_aux : ∀ (u : List (TokR × ℕ)) (L : List (TokL × ℕ)),
    (∀ f ∈ u, (∃ d, f = (.p, d)) ∨ f = (.r3, 0)) →
    MergedRunFrames specR u →
    MergedRunFrames specL L →
    (u.head?.map Prod.fst = some .p → L.head?.map Prod.fst ≠ some .q) →
    (u.head?.map Prod.fst = some .r3 → L.head?.map Prod.fst ≠ some .l20) →
    MergedRunFrames specL (revFlipARB u L)
  | [], _, _, _, hL, _, _ => hL
  | f :: us, L, hall, hmu, hL, hp, hr3 => by
      have hf := hall f (List.Mem.head _)
      have hus : ∀ g ∈ us, (∃ d, g = (.p, d)) ∨ g = (.r3, 0) :=
        fun g hg => hall g (List.Mem.tail _ hg)
      have hmus : MergedRunFrames specR us := merged_tail_of_append_R [f] us hmu
      rcases hf with ⟨d, rfl⟩ | rfl
      · apply merged_revFlipARB_aux us ((.q, d) :: L) hus hmus
          (merged_cons_L (fun h => by simp [specL] at h) (fun _ => hp rfl) hL)
          (fun hu => by
            cases us with
            | nil => simp at hu
            | cons g gs =>
                simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hu
                rcases g with ⟨gt, gd⟩
                dsimp only at hu; subst hu
                exact absurd rfl (hmu.2.1 (by decide)))
          (fun _ => by simp)
      · apply merged_revFlipARB_aux us ((.l20, 0) :: L) hus hmus
          (merged_cons_L (fun h => by simp [specL] at h) (fun _ => hr3 rfl) hL)
          (fun _ => by simp)
          (fun hu => by
            cases us with
            | nil => simp at hu
            | cons g gs =>
                simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hu
                rcases g with ⟨gt, gd⟩
                dsimp only at hu; subst hu
                exact absurd rfl (hmu.2.1 (by decide)))

private theorem mem_encBlocksW_kinds : ∀ (A : List ℕ) (tail : List (TokR × ℕ)),
    (∀ f ∈ tail, (∃ d, f = (.p, d)) ∨ f = (.r3, 0)) →
    ∀ f ∈ encBlocksW A tail, (∃ d, f = (.p, d)) ∨ f = (.r3, 0)
  | [], _, ht, f, hf => ht f hf
  | a :: as, tail, ht, f, hf => by
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact Or.inl ⟨a - 1, rfl⟩
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · exact Or.inr rfl
        · exact mem_encBlocksW_kinds as tail ht f hf2

private theorem merged_prefix_of_append_R : ∀ (u v : List (TokR × ℕ)),
    MergedRunFrames specR (u ++ v) → MergedRunFrames specR u
  | [], _, _ => trivial
  | [f], v, h => by
      cases v with
      | nil => exact h
      | cons g gs => exact h.1
  | f1 :: f2 :: rest, v, h => ⟨h.1, h.2.1, merged_prefix_of_append_R (f2 :: rest) v h.2.2⟩

private theorem merged_buildTailTkM3W (k' : ℕ) :
    MergedRunFrames specR (buildTailTkM3W k') := by
  have hbase : MergedRunFrames specR ((.r12, 0) :: (.r3, 0) :: buildTW k') :=
    ⟨fun h => by simp [specR] at h, fun _ => by decide, merged_cons_r3_buildTW k'⟩
  unfold buildTailTkM3W
  cases fibB (k' + 2) - 3 with
  | zero => exact hbase
  | succ m => exact ⟨fun h => by simp [specR] at h, fun _ => by decide, hbase⟩

private theorem merged_haltL (n : ℕ) (A : List ℕ) (H : ℕ) :
    MergedRunFrames specL ((.l01, 0) :: pushOptQ n (revLW A ((.l20, 0) :: [(.q, H)]))) := by
  have hbase : MergedRunFrames specL ((.l20, 0) :: [(.q, H)]) :=
    ⟨fun h => by simp [specL] at h, fun _ => by decide, fun h => by simp [specL] at h⟩
  have hrev := merged_revLW A ((.l20, 0) :: [(.q, H)]) (by simp) hbase
  have hneq : (revLW A ((.l20, 0) :: [(.q, H)])).head?.map Prod.fst ≠ some .q :=
    revLW_head_ne_q A _ (by simp)
  have hpush : MergedRunFrames specL (pushOptQ n (revLW A ((.l20, 0) :: [(.q, H)]))) := by
    cases n with
    | zero => exact hrev
    | succ m => exact merged_cons_L (fun h => by simp [specL] at h) (fun _ => hneq) hrev
  exact merged_cons_L (fun _ => rfl) (fun h => by simp [specL] at h) hpush

theorem merged_of_valid (s : Sys) (hv : ValidState s) :
    MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R := by
  cases hv with
  | start _ _ =>
      exact ⟨trivial, by simp [s0R, MergedRunFrames, specR]⟩
  | arbNonZ _ _ f A x hA hx _ pref suff hsplit =>
      have hfull : MergedRunFrames specR (encNonZPre A x ++ f.tailW) := by
        rw [encNonZPre, ← encBlocksW_append]
        apply merged_encBlocksW A ((.p, x - 1) :: f.tailW) (by simp)
        apply merged_cons_R (fun h => by simp [specR] at h)
        · intro _; cases f <;> simp [NFam.tailW]
        · exact merged_tailW f
      have hsplit2 : pref ++ (suff ++ f.tailW) = encNonZPre A x ++ f.tailW := by
        rw [← List.append_assoc, hsplit]
      have hmpref : MergedRunFrames specR pref :=
        merged_prefix_of_append_R pref (suff ++ f.tailW) (hsplit2 ▸ hfull)
      have hall : ∀ g ∈ pref, (∃ d, g = (.p, d)) ∨ g = (.r3, 0) := by
        intro g hg
        have hg' : g ∈ encNonZPre A x := hsplit ▸ List.mem_append_left suff hg
        exact mem_encBlocksW_kinds A [(.p, x - 1)]
          (fun z hz => by simp only [List.mem_singleton] at hz; exact Or.inl ⟨x - 1, hz⟩) g hg'
      refine ⟨merged_revFlipARB_aux pref [] hall hmpref trivial (fun _ => by simp) (fun _ => by
        simp),
        merged_tail_of_append_R pref (suff ++ f.tailW) (hsplit2 ▸ hfull)⟩
  | el1 _ _ f A x _ _ _ =>
      refine ⟨merged_cons_L (fun h => by simp [specL] at h)
          (fun _ => revLW_head_ne_q A [] (by simp))
          (merged_revLW A [] (by simp) trivial), ?_⟩
      exact merged_cons_R (fun _ => rfl) (fun h => by simp [specR] at h)
        (merged_cons_R (fun _ => rfl) (fun h => by simp [specR] at h) (merged_tailM1W f))
  | el10 _ _ f A x _ _ _ pref suff hsplit =>
      have hmL := merged_tail_of_append_L pref suff (hsplit ▸ merged_afterTurnL A x)
      have hR0 : MergedRunFrames specR ((.r3, 0) :: f.tailM1W) := by
        refine merged_cons_R (fun h => by simp [specR] at h) ?_ (merged_tailM1W f)
        intro _; cases f <;> simp [NFam.tailM1W]
      exact ⟨hmL, merged_revFlipEL1 pref _ hR0⟩
  | araBounce _ _ f A x hA hx _ =>
      have hR0 : MergedRunFrames specR ((.r3, 0) :: f.tailM1W) := by
        refine merged_cons_R (fun h => by simp [specR] at h) ?_ (merged_tailM1W f)
        intro _; cases f <;> simp [NFam.tailM1W]
      rw [← pushMergeR_revFlipEL1_afterTurnL f A hA x hx]
      exact ⟨trivial, merged_pushMergeR_r12 0 (merged_revFlipEL1 _ _ hR0)⟩
  | arbZ _ _ f A a _ _ _ pref suff hsplit =>
      have hfull : MergedRunFrames specR (encBlocksW (A ++ [a]) [] ++ f.tailW) := by
        rw [← encBlocksW_append, List.nil_append]
        apply merged_encBlocksW (A ++ [a]) f.tailW (by simp [ZFam.tailW]) (merged_zTailW f)
      have hsplit2 : pref ++ (suff ++ f.tailW) = encBlocksW (A ++ [a]) [] ++ f.tailW := by
        rw [← List.append_assoc, hsplit]
      have hmpref : MergedRunFrames specR pref :=
        merged_prefix_of_append_R pref (suff ++ f.tailW) (hsplit2 ▸ hfull)
      have hall : ∀ g ∈ pref, (∃ d, g = (.p, d)) ∨ g = (.r3, 0) := by
        intro g hg
        have hg' : g ∈ encBlocksW (A ++ [a]) [] := hsplit ▸ List.mem_append_left suff hg
        exact mem_encBlocksW_kinds (A ++ [a]) [] (fun _ h => nomatch h) g hg'
      refine ⟨merged_revFlipARB_aux pref [] hall hmpref trivial (fun _ => by simp) (fun _ => by
        simp),
        merged_tail_of_append_R pref (suff ++ f.tailW) (hsplit2 ▸ hfull)⟩
  | zMid _ _ f A a _ _ _ =>
      refine ⟨merged_cons_L (fun _ => rfl) (fun h => by simp [specL] at h)
          (merged_cons_L (fun h => by simp [specL] at h)
            (fun _ => revLW_head_ne_q A [] (by simp))
            (merged_revLW A [] (by simp) trivial)), ?_⟩
      apply merged_cons_R (fun h => by simp [specR] at h)
      · intro _; cases f <;> simp [ZFam.tailRestW]
      · exact merged_zTailRestW f
  | preHalt _ _ _ _ hL hR => exact ⟨hL, hR⟩

/-! ### `predictBounceNonZ` / `predictBounceZ` Validity and Head-Token Lemmas -/

private theorem head_encNonZPre_append (A : List ℕ) (x : ℕ) (tail : List (TokR × ℕ)) :
    (encNonZPre A x ++ tail).head?.map Prod.fst = some .p := by
  cases A <;> simp [encNonZPre, encBlocksW]

private theorem head_encBlocksW_snoc_append (A : List ℕ) (a : ℕ) (tail : List (TokR × ℕ)) :
    (encBlocksW (A ++ [a]) [] ++ tail).head?.map Prod.fst = some .p := by
  cases A <;> simp [encBlocksW]

private theorem mkNonZ_valid (f : NFam) (A : List ℕ) (x : ℕ)
    (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x) :
    ValidState (mkNonZ f A x) ∧ (mkNonZ f A x).R.head?.map Prod.fst = some .p :=
  ⟨ValidState.arbNonZ Fin.elim0 Fin.elim0 f A x hA hx hS1 [] (encNonZPre A x) rfl,
    head_encNonZPre_append A x f.tailW⟩

private theorem mkZ_valid (f : ZFam) (A : List ℕ) (a : ℕ)
    (hA : AllPos A) (ha : 1 ≤ a) (hZ1 : f = .Z1 → 2 ≤ a) :
    ValidState (mkZ f A a) ∧ (mkZ f A a).R.head?.map Prod.fst = some .p :=
  ⟨ValidState.arbZ Fin.elim0 Fin.elim0 f A a hA ha hZ1 [] (encBlocksW (A ++ [a]) []) rfl,
    head_encBlocksW_snoc_append A a f.tailW⟩

private theorem mkNonZ_validZ (f : NFam) (A : List ℕ) (x : ℕ)
    (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x) :
    ValidState (mkNonZ f A x) ∧ (mkNonZ f A x).L = [] ∧
      (mkNonZ f A x).R.head?.map Prod.fst = some .p :=
  ⟨ValidState.arbNonZ Fin.elim0 Fin.elim0 f A x hA hx hS1 [] (encNonZPre A x) rfl,
    rfl, head_encNonZPre_append A x f.tailW⟩

private theorem mkZ_validZ (f : ZFam) (A : List ℕ) (a : ℕ)
    (hA : AllPos A) (ha : 1 ≤ a) (hZ1 : f = .Z1 → 2 ≤ a) :
    ValidState (mkZ f A a) ∧ (mkZ f A a).L = [] ∧
      (mkZ f A a).R.head?.map Prod.fst = some .p :=
  ⟨ValidState.arbZ Fin.elim0 Fin.elim0 f A a hA ha hZ1 [] (encBlocksW (A ++ [a]) []) rfl,
    rfl, head_encBlocksW_snoc_append A a f.tailW⟩

theorem predictBounceNonZ_valid (f : NFam) (A : List ℕ) (x : ℕ)
    (hA : AllPos A) (hx : 1 ≤ x) (hS1 : f = .S1 → 3 ≤ x) :
    ValidState (predictBounceNonZ f A x) ∧
      (predictBounceNonZ f A x).R.head?.map Prod.fst = some .p := by
  cases f with
  | S1 =>
      have h3 := hS1 rfl
      refine mkNonZ_valid _ _ _ ?_ ?_ ?_
      · exact ⟨by omega, hA⟩
      · omega
      · intro h; nomatch h
  | S k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 := fibB_ge_three (k' + 3) (by omega)
      have hf4 := fibB_ge_three (k' + 4) (by omega)
      dsimp only [predictBounceNonZ]
      split_ifs with hgt heq h2
      · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
        · exact ⟨by omega, hA⟩
        · omega
        · intro h; nomatch h
      · rcases hsl : splitLast A with _ | ⟨A_pre, aLast⟩
        · refine mkZ_valid _ _ _ trivial ?_ ?_ <;> omega
        · have hAeq := splitLast_some hsl
          rw [hAeq] at hA
          have ⟨hpre, haL, _⟩ := allPos_split_append hA
          refine mkZ_valid _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, hpre⟩
          · omega
          · intro _; omega
      · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
        · exact ⟨by omega, hA⟩
        · omega
        · intro _; omega
      · rcases hsl : splitLast A with _ | ⟨A_pre, a⟩
        · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, trivial⟩
          · omega
          · intro _; omega
        · have hAeq := splitLast_some hsl
          rw [hAeq] at hA
          have ⟨hpre, ha, _⟩ := allPos_split_append hA
          dsimp only
          split_ifs with hagt haeq
          · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, hpre⟩
            · omega
            · intro h; nomatch h
          · rcases hsl2 : splitLast A_pre with _ | ⟨A_pre', aLast⟩
            · refine mkZ_valid _ _ _ trivial ?_ ?_
              · omega
              · intro h; nomatch h
            · have hpreEq := splitLast_some hsl2
              rw [hpreEq] at hpre
              have ⟨hpre', haL, _⟩ := allPos_split_append hpre
              refine mkZ_valid _ _ _ ?_ ?_ ?_
              · exact ⟨by omega, hpre'⟩
              · omega
              · intro h; nomatch h
          · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, allPos_append hpre ⟨by omega, trivial⟩⟩
            · omega
            · intro _; omega
  | M1 k' =>
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 := fibB_ge_three (k' + 3) (by omega)
      have hf4 := fibB_ge_three (k' + 4) (by omega)
      dsimp only [predictBounceNonZ]
      split_ifs with hgt heq h2
      · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
        · exact ⟨by omega, hA⟩
        · omega
        · intro h; nomatch h
      · rcases hsl : splitLast A with _ | ⟨A_pre, aLast⟩
        · refine mkZ_valid _ _ _ trivial ?_ ?_
          · omega
          · intro h; nomatch h
        · have hAeq := splitLast_some hsl
          rw [hAeq] at hA
          have ⟨hpre, haL, _⟩ := allPos_split_append hA
          refine mkZ_valid _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, hpre⟩
          · omega
          · intro h; nomatch h
      · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
        · exact ⟨by omega, allPos_append hA ⟨by omega, trivial⟩⟩
        · omega
        · intro h; nomatch h
      · rcases hsl : splitLast A with _ | ⟨A_pre, a⟩
        · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, by omega, trivial⟩
          · omega
          · intro h; nomatch h
        · have hAeq := splitLast_some hsl
          rw [hAeq] at hA
          have ⟨hpre, ha, _⟩ := allPos_split_append hA
          dsimp only
          split_ifs with hagt haeq
          · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, hpre⟩
            · omega
            · intro h; nomatch h
          · rcases hsl2 : splitLast A_pre with _ | ⟨A_pre', aLast⟩
            · refine mkZ_valid _ _ _ trivial ?_ ?_
              · omega
              · intro h; nomatch h
            · have hpreEq := splitLast_some hsl2
              rw [hpreEq] at hpre
              have ⟨hpre', haL, _⟩ := allPos_split_append hpre
              refine mkZ_valid _ _ _ ?_ ?_ ?_
              · exact ⟨by omega, hpre'⟩
              · omega
              · intro h; nomatch h
          · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, allPos_append hpre ⟨by omega, by omega, trivial⟩⟩
            · omega
            · intro h; nomatch h
  | M2 k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 := fibB_ge_three (k' + 3) (by omega)
      have hf4 : 11 ≤ fibB (k' + 4) := by
        have h3 : 6 ≤ fibB (k' + 3) := by
          have : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
          omega
        have : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
        omega
      dsimp only [predictBounceNonZ]
      split_ifs with hgt heq h2
      · refine ⟨ValidState.preHalt Fin.elim0 Fin.elim0 _ _ (merged_haltL _ A _) ?_, rfl⟩
        have htk := merged_buildTailTkM3W k'
        have hr3 : MergedRunFrames specR ((.r3, 0) :: buildTailTkM3W k') := by
          apply merged_cons_R (fun h => by simp [specR] at h) _ htk
          intro _; unfold buildTailTkM3W; cases fibB (k' + 2) - 3 <;> simp [pushOptR13]
        exact ⟨fun h => by simp [specR] at h, fun _ => by decide,
          fun _ => rfl, fun h => by simp [specR] at h,
          fun h => by simp [specR] at h, fun _ => by decide,
          fun h => by simp [specR] at h, fun _ => by decide, hr3⟩
      · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
        · exact ⟨by omega, allPos_append ⟨by omega, by omega, hA⟩ ⟨by omega, trivial⟩⟩
        · omega
        · intro _; omega
      · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
        · exact ⟨by omega, allPos_append hA ⟨by omega, trivial⟩⟩
        · omega
        · intro _; omega
      · rcases hsl : splitLast A with _ | ⟨A_pre, a⟩
        · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, by omega, trivial⟩
          · omega
          · intro _; omega
        · have hAeq := splitLast_some hsl
          rw [hAeq] at hA
          have ⟨hpre, ha, _⟩ := allPos_split_append hA
          dsimp only
          split_ifs with hagt haeq
          · refine ⟨ValidState.preHalt Fin.elim0 Fin.elim0 _ _ (merged_haltL _ A_pre _) ?_, rfl⟩
            have htk := merged_buildTailTkM3W k'
            have hr3 : MergedRunFrames specR ((.r3, 0) :: buildTailTkM3W k') := by
              apply merged_cons_R (fun h => by simp [specR] at h) _ htk
              intro _; unfold buildTailTkM3W; cases fibB (k' + 2) - 3 <;> simp [pushOptR13]
            exact ⟨fun h => by simp [specR] at h, fun _ => by decide,
              fun _ => rfl, fun h => by simp [specR] at h,
              fun _ => rfl, fun h => by simp [specR] at h,
              fun h => by simp [specR] at h, fun _ => by decide,
              fun h => by simp [specR] at h, fun _ => by decide, hr3⟩
          · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, allPos_append ⟨by omega, by omega, hpre⟩ ⟨by omega, by
                omega, trivial⟩⟩
            · omega
            · intro _; omega
          · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, allPos_append hpre ⟨by omega, by omega, trivial⟩⟩
            · omega
            · intro _; omega
  | M3 k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 : 6 ≤ fibB (k' + 3) := by
        have : fibB (k' + 3) = fibB (k' + 2) + fibB (k' + 1) + 2 := rfl
        omega
      have hf4 : 11 ≤ fibB (k' + 4) := by
        have : fibB (k' + 4) = fibB (k' + 3) + fibB (k' + 2) + 2 := rfl
        omega
      dsimp only [predictBounceNonZ]
      split_ifs with hgt heq h2
      · refine ⟨ValidState.preHalt Fin.elim0 Fin.elim0 _ _ (merged_haltL _ A _) ?_, rfl⟩
        have htk := merged_buildTailTkM3W k'
        have hr3 : MergedRunFrames specR ((.r3, 0) :: buildTailTkM3W k') := by
          apply merged_cons_R (fun h => by simp [specR] at h) _ htk
          intro _; unfold buildTailTkM3W; cases fibB (k' + 2) - 3 <;> simp [pushOptR13]
        exact ⟨fun h => by simp [specR] at h, fun _ => by decide,
          fun _ => rfl, fun h => by simp [specR] at h,
          fun _ => rfl, fun h => by simp [specR] at h,
          fun h => by simp [specR] at h, fun _ => by decide,
          fun h => by simp [specR] at h, fun _ => by decide, hr3⟩
      · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
        · exact ⟨by omega, allPos_append ⟨by omega, by omega, hA⟩ ⟨by omega, by omega, trivial⟩⟩
        · omega
        · intro _; omega
      · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
        · exact ⟨by omega, allPos_append hA ⟨by omega, by omega, trivial⟩⟩
        · omega
        · intro _; omega
      · rcases hsl : splitLast A with _ | ⟨A_pre, a⟩
        · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, by omega, by omega, trivial⟩
          · omega
          · intro _; omega
        · have hAeq := splitLast_some hsl
          rw [hAeq] at hA
          have ⟨hpre, ha, _⟩ := allPos_split_append hA
          dsimp only
          split_ifs with hagt haeq
          · refine ⟨ValidState.preHalt Fin.elim0 Fin.elim0 _ _ (merged_haltL _ A_pre _) ?_, rfl⟩
            have htk := merged_buildTailTkM3W k'
            have hr3 : MergedRunFrames specR ((.r3, 0) :: buildTailTkM3W k') := by
              apply merged_cons_R (fun h => by simp [specR] at h) _ htk
              intro _; unfold buildTailTkM3W; cases fibB (k' + 2) - 3 <;> simp [pushOptR13]
            exact ⟨fun h => by simp [specR] at h, fun _ => by decide,
              fun _ => rfl, fun h => by simp [specR] at h,
              fun _ => rfl, fun h => by simp [specR] at h,
              fun h => by simp [specR] at h, fun _ => by decide,
              fun h => by simp [specR] at h, fun _ => by decide,
              fun h => by simp [specR] at h, fun _ => by decide,
              fun h => by simp [specR] at h, fun _ => by decide, hr3⟩
          · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, allPos_append ⟨by omega, by omega, hpre⟩
                ⟨by omega, by omega, by omega, trivial⟩⟩
            · omega
            · intro _; omega
          · refine mkNonZ_valid _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, allPos_append hpre ⟨by omega, by omega, by omega, trivial⟩⟩
            · omega
            · intro _; omega

theorem predictBounceZ_valid (f : ZFam) (A : List ℕ) (a : ℕ)
    (hA : AllPos A) (ha : 1 ≤ a) (hZ1 : f = .Z1 → 2 ≤ a) :
    ValidState (predictBounceZ f A a) ∧ (predictBounceZ f A a).L = [] ∧
      (predictBounceZ f A a).R.head?.map Prod.fst = some .p := by
  cases f with
  | Z1 =>
      have h2 := hZ1 rfl
      cases A with
      | nil =>
          refine mkNonZ_validZ _ _ _ trivial ?_ ?_
          · omega
          · intro h; nomatch h
      | cons a0 A_rest =>
          have ⟨ha0, hrest⟩ := hA
          refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, hrest⟩
          · omega
          · intro h; nomatch h
  | Z k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hf3 := fibB_ge_three (k' + 3) (by omega)
      have hf4 := fibB_ge_three (k' + 4) (by omega)
      dsimp only [predictBounceZ]
      split_ifs with hgt heq
      · cases A with
        | nil =>
            refine mkNonZ_validZ _ _ _ trivial ?_ ?_
            · omega
            · intro h; nomatch h
        | cons a0 A_rest =>
            have ⟨ha0, hrest⟩ := hA
            refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, hrest⟩
            · omega
            · intro h; nomatch h
      · cases A with
        | nil =>
            refine mkNonZ_validZ _ _ _ trivial ?_ ?_ <;> omega
        | cons a0 A_rest =>
            have ⟨ha0, hrest⟩ := hA
            dsimp only
            rcases hsl : splitLast A_rest with _ | ⟨A_mid, aLast⟩
            · dsimp only
              refine mkZ_validZ _ _ _ trivial ?_ ?_ <;> omega
            · dsimp only
              have hrestEq := splitLast_some hsl
              rw [hrestEq] at hrest
              have ⟨hmid, haL, _⟩ := allPos_split_append hrest
              refine mkZ_validZ _ _ _ ?_ ?_ ?_
              · exact ⟨by omega, hmid⟩
              · omega
              · intro _; omega
      · cases A with
        | nil =>
            refine mkNonZ_validZ _ _ _ trivial ?_ ?_ <;> omega
        | cons a0 A_rest =>
            have ⟨ha0, hrest⟩ := hA
            refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
            · exact ⟨by omega, hrest⟩
            · omega
            · intro _; omega
  | M1Z k' =>
      cases A with
      | nil =>
          refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, trivial⟩
          · omega
          · intro h; nomatch h
      | cons a0 A_rest =>
          have ⟨ha0, hrest⟩ := hA
          refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, allPos_append hrest ⟨ha, trivial⟩⟩
          · omega
          · intro h; nomatch h
  | M2Z k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      cases A with
      | nil =>
          refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, trivial⟩
          · omega
          · intro _; omega
      | cons a0 A_rest =>
          have ⟨ha0, hrest⟩ := hA
          refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, allPos_append hrest ⟨ha, trivial⟩⟩
          · omega
          · intro _; omega
  | M3Z k' =>
      have hf1 := fibB_pos (k' + 1) (by omega)
      have hf2 := fibB_ge_three (k' + 2) (by omega)
      have hlt := fibB_succ_gt (k' + 1)
      cases A with
      | nil =>
          refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, by omega, trivial⟩
          · omega
          · intro _; omega
      | cons a0 A_rest =>
          have ⟨ha0, hrest⟩ := hA
          refine mkNonZ_validZ _ _ _ ?_ ?_ ?_
          · exact ⟨by omega, allPos_append hrest ⟨ha, by omega, trivial⟩⟩
          · omega
          · intro _; omega

/-! ### Local TM Step Lemmas & Strict Frame-Length Progress -/

private theorem local_sARB_zTurn (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 13
      (baseEncode (.sARB, (2, 0) :: bL, .r1 2 :: bR))
      (baseEncode (.sARB, (0, 1) :: bL, .r2 :: .r1 0 :: bR)) := by
  have h1 := base_sARB_r1_s2 0 ((2, 0) :: bL) bR
  have h2 := base_sEL1_succ 1 0 bL (.r2 :: .r1 0 :: bR)
  have h3 := base_sARA_succ 0 0 bL (.r2 :: .r1 0 :: bR)
  exact reachesIn_trans_eq (reachesIn_trans_eq h1 h2 rfl) h3 rfl

private theorem local_sEL1_turn (d : ℕ) (bL : BaseL) (bR : BaseR) :
    ReachesIn tm 16
      (baseEncode (.sEL1, repQ (d + 1) bL, .r2 :: .r1 1 :: bR))
      (baseEncode (.sEL1, (1, 0) :: (2, 0) :: repQ d bL, .r3 :: bR)) := by
  have h1 := base_sEL1_0_0 ((1, 0) :: repQ d bL) (.r2 :: .r1 1 :: bR)
  have h2 := base_sARB_r2_clean ((2, 0) :: repQ d bL) (.r1 1 :: bR)
  have h3 := base_sARB_r1_1 ((1, 0) :: (2, 0) :: repQ d bL) bR
  exact reachesIn_trans_eq (reachesIn_trans_eq h1 h2 rfl) h3 rfl

private theorem local_sEL1_10_nil (bR : BaseR) :
    ReachesIn tm 7
      (baseEncode (.sEL1, [(1, 0)], bR))
      (baseEncode (.sARA, [], .r1 2 :: bR)) :=
  reachesIn_trans_eq (sEL1_10_nil_r12_exit bR) (base_sEL1_nil (.r1 2 :: bR)) rfl

private theorem strict_of_no_pops {s s' : Sys} {n : ℕ}
    (hn : 2 ≤ n) (hL : ¬ PopsTop s.L s'.L) (hR : ¬ PopsTop s.R s'.R) :
    StrictFrameProgress specL specR s s' n :=
  ⟨by omega, fun _ _ => hn, fun _ _ => hn, fun hp => absurd hp hL, fun hp => absurd hp hR⟩

private theorem not_popsTop_of_len_le {Tok : Type*} {xs xs' : List (Tok × ℕ)}
    (h : xs.length ≤ xs'.length) : ¬ PopsTop xs xs' := by
  rintro ⟨f, rfl⟩
  simp at h

private theorem not_popsTop_nil {Tok : Type*} (xs' : List (Tok × ℕ)) : ¬ PopsTop
    ([] : List (Tok × ℕ)) xs' := by
  rintro ⟨f, h⟩; cases h

private theorem pushMergeR_len_ge (t : TokR) (c : ℕ) (R : List (TokR × ℕ)) :
    R.length ≤ (pushMergeR t (c + 1) R).length := by
  rcases R with _ | ⟨⟨t0, d0⟩, rest⟩
  · simp [pushMergeR]
  · simp only [pushMergeR]
    split_ifs <;> simp

private theorem revFlipARB_head_ne_l01 : ∀ (u : List (TokR × ℕ)) (L : List (TokL × ℕ)),
    L.head?.map Prod.fst ≠ some .l01 → (revFlipARB u L).head?.map Prod.fst ≠ some .l01
  | [], _, hL => hL
  | (.p, d) :: us, L, _ => revFlipARB_head_ne_l01 us ((.q, d) :: L) (by simp)
  | (.r3, 0) :: us, L, _ => revFlipARB_head_ne_l01 us ((.l20, 0) :: L) (by simp)
  | (.r3, _ + 1) :: us, L, hL => revFlipARB_head_ne_l01 us L hL
  | (.r2, _) :: us, L, hL => revFlipARB_head_ne_l01 us L hL
  | (.r11, _) :: us, L, hL => revFlipARB_head_ne_l01 us L hL
  | (.r12, _) :: us, L, hL => revFlipARB_head_ne_l01 us L hL
  | (.r13, _) :: us, L, hL => revFlipARB_head_ne_l01 us L hL

private theorem tailW_len_ge4 (f : NFam) : 4 ≤ f.tailW.length := by
  cases f with
  | S1 => decide
  | S k' => have := buildTW_len_ge2 k'; simp [NFam.tailW]; omega
  | M1 k' => simp [NFam.tailW]
  | M2 k' => simp [NFam.tailW]
  | M3 k' => simp [NFam.tailW]

private theorem zTailW_len_ge4 (f : ZFam) : 4 ≤ f.tailW.length := by
  cases f with
  | Z1 => decide
  | Z k' => have := buildTW_len_ge2 (k' + 2); simp [ZFam.tailW, ZFam.tailRestW]; omega
  | M1Z k' => simp [ZFam.tailW, ZFam.tailRestW]
  | M2Z k' => simp [ZFam.tailW, ZFam.tailRestW]
  | M3Z k' => simp [ZFam.tailW, ZFam.tailRestW]

private theorem suff_tailW_ne_s0R {suff tail : List (TokR × ℕ)} (ht : 4 ≤ tail.length) :
    suff ++ tail ≠ [(.r3, 0)] := by
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

private theorem tailW_cons_r13 (f : NFam) : ∃ m rest, f.tailW = (.r13, m + 1) :: rest ∧ (.r13, m)
    :: rest = f.tailM1W := by
  cases f with
  | S1 => exact ⟨0, [(.r12, 0), (.r3, 0), (.r2, 0)], rfl, rfl⟩
  | S k' =>
      have h3 := fibB_ge_three (k' + 2) (by omega)
      refine ⟨fibB (k' + 2) - 1, (.r12, 0) :: (.r3, 0) :: buildTW k', ?_, rfl⟩
      simp [NFam.tailW]; omega
  | M1 k' =>
      have h3 := fibB_ge_three (k' + 2) (by omega)
      refine ⟨fibB (k' + 2) - 1, (.r12, 0) :: (.r13, fibB (k' + 1) + 1) :: (.r12, 0) :: (.r3, 0)
        :: buildTW (k' + 1), ?_, rfl⟩
      simp [NFam.tailW]; omega
  | M2 k' =>
      have h3 := fibB_ge_three (k' + 4) (by omega)
      refine ⟨fibB (k' + 4) - 2, (.r12, 0) :: (.r13, 0) :: (.r12, 0) :: (.r3, 0)
        :: buildTW (k' + 2), ?_, rfl⟩
      simp [NFam.tailW]; omega
  | M3 k' =>
      have h3 := fibB_ge_three (k' + 3) (by omega)
      refine ⟨fibB (k' + 3) - 1, (.r12, 0) :: (.r13, fibB (k' + 2)) :: (.r12, 0) :: (.r13, 0)
        :: (.r12, 0) :: (.r3, 0) :: buildTW (k' + 2), ?_, rfl⟩
      simp [NFam.tailW]; omega

private theorem encSARAR_tail_ne_p (f : NFam) (A : List ℕ) (x : ℕ) (hx : 1 ≤ x) :
    ((encSARAR f A x).tail).head?.map Prod.fst ≠ some .p := by
  rcases x with _ | _ | x'
  · omega
  · cases A with
    | nil => simp [encSARAR]
    | cons a as =>
        cases as <;> simp [encSARAR, encStreamEnd1W]
  · cases A <;> simp [encSARAR, encStreamW]

private theorem mem_afterTurnL_kinds (A : List ℕ) (x : ℕ) :
    ∀ g ∈ afterTurnL A x, (∃ d, g = (.q, d)) ∨ (∃ d, g = (.l20, d)) := by
  have hrev : ∀ (B : List ℕ) (L : List (TokL × ℕ)),
      (∀ g ∈ L, (∃ d, g = (.q, d)) ∨ (∃ d, g = (.l20, d))) →
      ∀ g ∈ revLW B L, (∃ d, g = (.q, d)) ∨ (∃ d, g = (.l20, d)) := by
    intro B; induction B with
    | nil => intro L hL; exact hL
    | cons b bs ih =>
        intro L hL
        apply ih
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg1
        · exact Or.inr ⟨0, rfl⟩
        · rcases List.mem_cons.mp hg1 with rfl | hg2
          · exact Or.inl ⟨b - 1, rfl⟩
          · exact hL g hg2
  have hbase := hrev A [] (fun _ h => nomatch h)
  rcases x with _ | _ | x'
  · intro _ h; cases h
  · intro g hg
    simp only [afterTurnL] at hg
    rcases hL : revLW A [] with _ | ⟨⟨t0, d0⟩, rest⟩
    · rw [hL] at hg; simp only [pushMergeL, List.mem_singleton] at hg; exact Or.inr ⟨0, hg⟩
    · rw [hL] at hg
      cases t0 with
      | l20 =>
          change g ∈ (.l20, d0 + 0 + 1) :: rest at hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Or.inr ⟨d0 + 0 + 1, rfl⟩
          · exact hbase g (hL ▸ List.Mem.tail _ hg')
      | q =>
          change g ∈ (.l20, 0) :: (.q, d0) :: rest at hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Or.inr ⟨0, rfl⟩
          · exact hbase g (hL ▸ hg')
      | l01 =>
          change g ∈ (.l20, 0) :: (.l01, d0) :: rest at hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Or.inr ⟨0, rfl⟩
          · exact hbase g (hL ▸ hg')
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact Or.inr ⟨0, rfl⟩
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · exact Or.inl ⟨x', rfl⟩
      · exact hbase g hg2

/-! ### Parameterized Main Step Soundness & Halting Exit Gate -/

private theorem stepMacro_sARB_p (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (d : ℕ)
    (R' : List (TokR × ℕ))
    (hL : L.head?.map Prod.fst ≠ some .l01) :
    stepMacro ⟨.sARB, rL, rR, L, (.p, d) :: R'⟩ = some (mkSys .sARB ((.q, d) :: L) R') := by
  cases L with
  | nil => rfl
  | cons a L_rest =>
      rcases a with ⟨ta, da⟩
      cases ta with
      | l01 => simp at hL
      | q | l20 => rfl

private theorem stepMacro_sARB_r3 (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R' : List (TokR × ℕ))
    (hL : L.head?.map Prod.fst ≠ some .l01) (hne : (.r3, 0) :: R' ≠ [(.r3, 0)]) :
    stepMacro ⟨.sARB, rL, rR, L, (.r3, 0) :: R'⟩ = some (mkSys .sARB ((.l20, 0) :: L) R') := by
  cases L with
  | nil =>
      cases R' with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
  | cons a L_rest =>
      rcases a with ⟨ta, da⟩
      cases ta with
      | l01 => simp at hL
      | q | l20 => rfl

theorem stepMacro_sound_of_bounces
    (h_s0 : BR 100 (sysToBase s0) (sysToBase (mkSys .sARB [] s1R)))
    (h_nonZ : ∀ (f : NFam) (A : List ℕ) (x : ℕ),
      AllPos A → 1 ≤ x → (f = .S1 → 3 ≤ x) →
      BR 40 (.sARA, [], tokRToBase (encSARAR f A x)) (sysToBase (predictBounceNonZ f A x)))
    (h_Z : ∀ (f : ZFam) (A : List ℕ) (a : ℕ),
      AllPos A → 1 ≤ a → (f = .Z1 → 2 ≤ a) →
      BR 40 (.sARB, (0, 1) :: repQ a (revL A []), repP 1 (tokRToBase f.tailRestW))
        (sysToBase (predictBounceZ f A a))) :
    ∀ s s', ValidState s → stepMacro s = some s' →
      ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
        ((evalCfg s) [tm]⊢^{n} evalCfg s') := by
  intro s s' hv hsm
  cases hv with
  | start rL rR =>
      simp only [stepMacro, s0R, Option.some.injEq] at hsm
      subst hsm
      have hv1 : ValidState (mkSys .sARB [] s1R) :=
        ValidState.arbNonZ Fin.elim0 Fin.elim0 .S1 [28, 12, 6, 3] 5
          ⟨by decide, by decide, by decide, by decide, trivial⟩ (by decide) (fun _ => by decide)
          [] (encNonZPre [28, 12, 6, 3] 5) rfl
      rcases h_s0 with ⟨n, hn, hreach⟩
      refine ⟨hv1, n, strict_of_no_pops (by omega) (not_popsTop_nil _) (not_popsTop_of_len_le (by
        dsimp only; decide)), ?_⟩
      simpa only [evalCfg_eq_baseEncode, sysToBase, s0, mkSys, ReachesIn] using hreach
  | arbNonZ rL rR f A x hA hx hS1 pref suff hsplit =>
      have hne0 := suff_tailW_ne_s0R (suff := suff) (tailW_len_ge4 f)
      have hnel01 := revFlipARB_head_ne_l01 pref [] (by simp)
      cases suff with
      | nil =>
          simp only [List.append_nil, List.nil_append] at hsplit hsm ⊢
          subst hsplit
          rcases tailW_cons_r13 f with ⟨m, rest, htw, htm1⟩
          have hrev := revFlipARB_encNonZPre A x
          have hstep : stepMacro ⟨.sARB, rL, rR, revFlipARB (encNonZPre A x) [], f.tailW⟩ =
              some (mkSys .sEL1 ((.q, x - 1) :: revLW A []) ((.r2, 0) :: (.r11, 0)
                :: f.tailM1W)) := by
            rw [hrev, htw]
            simp only [stepMacro, ← htm1]
          rw [hstep, Option.some.injEq] at hsm
          subst hsm
          refine ⟨ValidState.el1 Fin.elim0 Fin.elim0 f A x hA hx hS1, 6, ?_, ?_⟩
          · refine strict_of_no_pops (by omega) (not_popsTop_of_len_le (by rw [hrev])) ?_
            rw [htw]; apply not_popsTop_of_len_le; simp [← htm1]
          · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
            simp only [sysToBase, hrev, htw, ← htm1, tokRToBase, repCons]
            exact base_sARB_r1_s2 1 _ _
      | cons g suff' =>
          have hg_mem : g ∈ encNonZPre A x := hsplit ▸ List.mem_append_right pref (List.Mem.head _)
          have hgk := mem_encBlocksW_kinds A [(.p, x - 1)]
            (fun z hz => by simp only [List.mem_singleton] at hz; exact Or.inl ⟨x - 1, hz⟩) g hg_mem
          rcases hgk with ⟨d, rfl⟩ | rfl
          · have hstep := stepMacro_sARB_p rL rR (revFlipARB pref []) d (suff' ++ f.tailW) hnel01
            simp only [List.cons_append] at hsm
            rw [hstep, Option.some.injEq] at hsm
            subst hsm
            have hv' : ValidState (mkSys .sARB ((.q, d) :: revFlipARB pref [])
              (suff' ++ f.tailW)) := by
              have hrf : revFlipARB (pref ++ [(.p, d)]) [] = (.q, d) :: revFlipARB pref [] := by
                rw [revFlipARB_append]; rfl
              rw [← hrf]
              exact ValidState.arbNonZ Fin.elim0 Fin.elim0 f A x hA hx hS1
                (pref ++ [(.p, d)]) suff' (by rw [List.append_assoc]; exact hsplit)
            refine ⟨hv', 13 * (d + 1), ?_, ?_⟩
            · refine ⟨by omega, fun _ _ => by omega, fun _ _ => by omega,
                fun hp => absurd hp (not_popsTop_of_len_le (by simp)), ?_⟩
              intro _; simp [topFrameBitLen, frameBitLen, specR]
            · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
              simp only [sysToBase, List.cons_append, tokLToBase, tokRToBase]
              exact sARB_sweep_P (d + 1) _ _
          · have hstep := stepMacro_sARB_r3 rL rR (revFlipARB pref [])
              (suff' ++ f.tailW) hnel01 hne0
            simp only [List.cons_append] at hsm
            rw [hstep, Option.some.injEq] at hsm
            subst hsm
            have hv' : ValidState (mkSys .sARB ((.l20, 0) :: revFlipARB pref [])
              (suff' ++ f.tailW)) := by
              have hrf : revFlipARB (pref ++ [(.r3, 0)]) [] = (.l20, 0) :: revFlipARB pref [] := by
                rw [revFlipARB_append]; rfl
              rw [← hrf]
              exact ValidState.arbNonZ Fin.elim0 Fin.elim0 f A x hA hx hS1
                (pref ++ [(.r3, 0)]) suff' (by rw [List.append_assoc]; exact hsplit)
            refine ⟨hv', 8, ?_, ?_⟩
            · refine ⟨by omega, fun _ _ => by omega, fun _ _ => by omega,
                fun hp => absurd hp (not_popsTop_of_len_le (by simp)), ?_⟩
              intro _; simp [topFrameBitLen, frameBitLen, specR]
            · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
              simp only [sysToBase, List.cons_append, tokLToBase, tokRToBase, repCons]
              exact base_sARB_r3_clean _ _
  | el1 rL rR f A x hA hx hS1 =>
      have hturn : afterTurnL A x =
          (match x - 1 with
           | 0 => pushMergeL .l20 1 (revLW A [])
           | d' + 1 => (.l20, 0) :: (.q, d') :: revLW A []) := by
        rcases x with _ | _ | x'
        · omega
        · rfl
        · rfl
      simp only [stepMacro, Option.some.injEq] at hsm
      subst hsm
      have hv' : ValidState (mkSys .sEL1_10
          (match x - 1 with
           | 0 => pushMergeL .l20 1 (revLW A [])
           | d' + 1 => (.l20, 0) :: (.q, d') :: revLW A [])
          ((.r3, 0) :: f.tailM1W)) := by
        rw [← hturn]
        exact ValidState.el10 Fin.elim0 Fin.elim0 f A x hA hx hS1 [] (afterTurnL A x) rfl
      refine ⟨hv', 16, ?_, ?_⟩
      · refine strict_of_no_pops (by omega) ?_ ?_
        · rcases hx1 : x - 1 with _ | d'
          · rintro ⟨f0, hf0⟩
            simp only [List.cons.injEq] at hf0
            have hEq := hf0.2
            rcases hL : revLW A [] with _ | ⟨⟨t0, d0⟩, rest⟩
            · rw [hL] at hEq; simp [pushMergeL] at hEq
            · rw [hL] at hEq
              cases t0 with
              | l20 =>
                  change ((.l20, d0) :: rest) = (.l20, d0 + 0 + 1) :: rest at hEq
                  simp only [List.cons.injEq, Prod.mk.injEq] at hEq
                  omega
              | q =>
                  change ((.q, d0) :: rest) = (.l20, 0) :: (.q, d0) :: rest at hEq
                  have hlen := congrArg List.length hEq
                  simp at hlen
              | l01 =>
                  change ((.l01, d0) :: rest) = (.l20, 0) :: (.l01, d0) :: rest at hEq
                  have hlen := congrArg List.length hEq
                  simp at hlen
          · exact not_popsTop_of_len_le (by simp)
        · rintro ⟨f0, hf0⟩; simp at hf0
      · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
        simp only [sysToBase, tokLToBase, tokRToBase, repCons]
        rcases hx1 : x - 1 with _ | d'
        · simp only [tokLToBase_pushMergeL_l20]
          exact local_sEL1_turn 0 (tokLToBase (revLW A [])) (tokRToBase f.tailM1W)
        · simp only [tokLToBase, repCons]
          exact local_sEL1_turn (d' + 1) (tokLToBase (revLW A [])) (tokRToBase f.tailM1W)
  | el10 rL rR f A x hA hx hS1 pref suff hsplit =>
      cases suff with
      | nil =>
          simp only [List.append_nil] at hsplit
          subst hsplit
          simp only [stepMacro, Option.some.injEq] at hsm
          subst hsm
          have heqR := pushMergeR_revFlipEL1_afterTurnL f A hA x hx
          refine ⟨heqR ▸ ValidState.araBounce Fin.elim0 Fin.elim0 f A x hA hx hS1, 7, ?_, ?_⟩
          · exact strict_of_no_pops (by omega) (not_popsTop_nil _)
              (not_popsTop_of_len_le (pushMergeR_len_ge .r12 0 _))
          · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
            simp only [sysToBase, tokLToBase, tokRToBase_pushMergeR_r12 0, repCons]
            exact local_sEL1_10_nil _
      | cons g suff' =>
          have hg_mem : g ∈ afterTurnL A x := hsplit ▸ List.mem_append_right pref (List.Mem.head _)
          rcases mem_afterTurnL_kinds A x g hg_mem with ⟨d, rfl⟩ | ⟨d, rfl⟩
          · simp only [stepMacro, Option.some.injEq] at hsm
            subst hsm
            have hv' : ValidState (mkSys .sEL1_10 suff'
                (pushMergeR .r13 (d + 1) (revFlipEL1 pref ((.r3, 0) :: f.tailM1W)))) := by
              have hrf : revFlipEL1 (pref ++ [(.q, d)]) ((.r3, 0) :: f.tailM1W) =
                  pushMergeR .r13 (d + 1) (revFlipEL1 pref ((.r3, 0) :: f.tailM1W)) := by
                rw [revFlipEL1_append]; rfl
              rw [← hrf]
              exact ValidState.el10 Fin.elim0 Fin.elim0 f A x hA hx hS1
                (pref ++ [(.q, d)]) suff' (by rw [List.append_assoc]; exact hsplit)
            refine ⟨hv', 7 * (d + 1), ?_, ?_⟩
            · refine ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_,
                fun hp => absurd hp (not_popsTop_of_len_le (pushMergeR_len_ge .r13 d _))⟩
              intro _; simp [topFrameBitLen, frameBitLen, specL]
            · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
              simp only [sysToBase, tokLToBase, tokRToBase_pushMergeR_r13]
              exact sEL1_10_sweep_Q (d + 1) _ _
          · simp only [stepMacro, Option.some.injEq] at hsm
            subst hsm
            have hv' : ValidState (mkSys .sEL1_10 suff'
                (pushMergeR .r12 (d + 1) (revFlipEL1 pref ((.r3, 0) :: f.tailM1W)))) := by
              have hrf : revFlipEL1 (pref ++ [(.l20, d)]) ((.r3, 0) :: f.tailM1W) =
                  pushMergeR .r12 (d + 1) (revFlipEL1 pref ((.r3, 0) :: f.tailM1W)) := by
                rw [revFlipEL1_append]; rfl
              rw [← hrf]
              exact ValidState.el10 Fin.elim0 Fin.elim0 f A x hA hx hS1
                (pref ++ [(.l20, d)]) suff' (by rw [List.append_assoc]; exact hsplit)
            refine ⟨hv', 6 * (d + 1), ?_, ?_⟩
            · refine ⟨by omega, fun _ _ => by omega, fun _ _ => by omega, ?_,
                fun hp => absurd hp (not_popsTop_of_len_le (pushMergeR_len_ge .r12 d _))⟩
              intro _; simp [topFrameBitLen, frameBitLen, specL]
            · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
              simp only [sysToBase, tokLToBase, tokRToBase_pushMergeR_r12]
              exact sEL1_10_sweep_20 (d + 1) _ _
  | araBounce rL rR f A x hA hx hS1 =>
      have hdec := decodeSARAR_encSARAR f A x hA hx hS1
      simp only [stepMacro, hdec, Option.some.injEq] at hsm
      subst hsm
      have ⟨hv', hhead⟩ := predictBounceNonZ_valid f A x hA hx hS1
      rcases h_nonZ f A x hA hx hS1 with ⟨n, hn, hreach⟩
      refine ⟨hv', n, strict_of_no_pops (by omega) (not_popsTop_nil _) ?_, ?_⟩
      · rintro ⟨f0, hf0⟩
        dsimp only at hf0
        have htl : (encSARAR f A x).tail = (predictBounceNonZ f A x).R := by
          rw [hf0]; rfl
        have hne := encSARAR_tail_ne_p f A x hx
        rw [htl] at hne
        exact hne hhead
      · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
        simpa only [sysToBase, tokLToBase, ReachesIn] using hreach
  | arbZ rL rR f A a hA ha hZ1 pref suff hsplit =>
      have hne0 := suff_tailW_ne_s0R (suff := suff) (zTailW_len_ge4 f)
      have hnel01 := revFlipARB_head_ne_l01 pref [] (by simp)
      cases suff with
      | nil =>
          simp only [List.append_nil, List.nil_append] at hsplit hsm ⊢
          subst hsplit
          have hrev : revFlipARB (encBlocksW (A ++ [a]) []) [] = (.l20, 0) :: (.q, a - 1)
            :: revLW A [] := by
            rw [revFlipARB_encBlocksW, revLW_append]; rfl
          have hstep : stepMacro ⟨.sARB, rL, rR, revFlipARB (encBlocksW (A ++ [a]) []) [], f.tailW⟩
            =
              some (mkSys .sARB ((.l01, 0) :: (.q, a - 1) :: revLW A [])
                ((.p, 0) :: f.tailRestW)) := by
            rw [hrev]; rfl
          rw [hstep, Option.some.injEq] at hsm
          subst hsm
          refine ⟨ValidState.zMid Fin.elim0 Fin.elim0 f A a hA ha hZ1, 13, ?_, ?_⟩
          · refine strict_of_no_pops (by omega) ?_ ?_
            · exact not_popsTop_of_len_le (by rw [hrev]; simp)
            · exact not_popsTop_of_len_le (by simp [ZFam.tailW])
          · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
            simp only [sysToBase, hrev, ZFam.tailW, tokLToBase, tokRToBase, repCons, repP]
            exact local_sARB_zTurn _ _
      | cons g suff' =>
          have hg_mem : g ∈ encBlocksW (A ++ [a]) [] :=
            hsplit ▸ List.mem_append_right pref (List.Mem.head _)
          have hgk := mem_encBlocksW_kinds (A ++ [a]) [] (fun _ h => nomatch h) g hg_mem
          rcases hgk with ⟨d, rfl⟩ | rfl
          · have hstep := stepMacro_sARB_p rL rR (revFlipARB pref []) d (suff' ++ f.tailW) hnel01
            simp only [List.cons_append] at hsm
            rw [hstep, Option.some.injEq] at hsm
            subst hsm
            have hv' : ValidState (mkSys .sARB ((.q, d) :: revFlipARB pref [])
              (suff' ++ f.tailW)) := by
              have hrf : revFlipARB (pref ++ [(.p, d)]) [] = (.q, d) :: revFlipARB pref [] := by
                rw [revFlipARB_append]; rfl
              rw [← hrf]
              exact ValidState.arbZ Fin.elim0 Fin.elim0 f A a hA ha hZ1
                (pref ++ [(.p, d)]) suff' (by rw [List.append_assoc]; exact hsplit)
            refine ⟨hv', 13 * (d + 1), ?_, ?_⟩
            · refine ⟨by omega, fun _ _ => by omega, fun _ _ => by omega,
                fun hp => absurd hp (not_popsTop_of_len_le (by simp)), ?_⟩
              intro _; simp [topFrameBitLen, frameBitLen, specR]
            · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
              simp only [sysToBase, List.cons_append, tokLToBase, tokRToBase]
              exact sARB_sweep_P (d + 1) _ _
          · have hstep := stepMacro_sARB_r3 rL rR (revFlipARB pref [])
              (suff' ++ f.tailW) hnel01 hne0
            simp only [List.cons_append] at hsm
            rw [hstep, Option.some.injEq] at hsm
            subst hsm
            have hv' : ValidState (mkSys .sARB ((.l20, 0) :: revFlipARB pref [])
              (suff' ++ f.tailW)) := by
              have hrf : revFlipARB (pref ++ [(.r3, 0)]) [] = (.l20, 0) :: revFlipARB pref [] := by
                rw [revFlipARB_append]; rfl
              rw [← hrf]
              exact ValidState.arbZ Fin.elim0 Fin.elim0 f A a hA ha hZ1
                (pref ++ [(.r3, 0)]) suff' (by rw [List.append_assoc]; exact hsplit)
            refine ⟨hv', 8, ?_, ?_⟩
            · refine ⟨by omega, fun _ _ => by omega, fun _ _ => by omega,
                fun hp => absurd hp (not_popsTop_of_len_le (by simp)), ?_⟩
              intro _; simp [topFrameBitLen, frameBitLen, specR]
            · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
              simp only [sysToBase, List.cons_append, tokLToBase, tokRToBase, repCons]
              exact base_sARB_r3_clean _ _
  | zMid rL rR f A a hA ha hZ1 =>
      have hdec := decodeZMid_self f A a hA ha hZ1
      simp only [stepMacro, hdec, Option.some.injEq] at hsm
      subst hsm
      have ⟨hv', hL', hhead⟩ := predictBounceZ_valid f A a hA ha hZ1
      rcases h_Z f A a hA ha hZ1 with ⟨n, hn, hreach⟩
      refine ⟨hv', n, strict_of_no_pops (by omega) ?_ ?_, ?_⟩
      · rintro ⟨f0, hf0⟩
        rw [hL'] at hf0; cases hf0
      · rintro ⟨f0, hf0⟩
        simp only [List.cons.injEq] at hf0
        have hne : f.tailRestW.head?.map Prod.fst ≠ some .p := by
          cases f <;> simp [ZFam.tailRestW]
        rw [hf0.2] at hne
        exact hne hhead
      · rw [evalCfg_eq_baseEncode, evalCfg_eq_baseEncode]
        simp only [sysToBase, tokLToBase, tokRToBase, tokLToBase_revLW A hA,
          show a - 1 + 1 = a by omega]
        exact hreach
  | preHalt rL rR L_rest R _ _ =>
      simp only [stepMacro] at hsm
      cases hsm

theorem stepMacro_tm_none_halts :
    ∀ s, ValidState s → stepMacro s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone := by
  intro s hv hsm
  cases hv with
  | start rL rR => simp [stepMacro, s0R] at hsm
  | arbNonZ rL rR f A x hA hx hS1 pref suff hsplit =>
      have hne0 := suff_tailW_ne_s0R (suff := suff) (tailW_len_ge4 f)
      have hnel01 := revFlipARB_head_ne_l01 pref [] (by simp)
      cases suff with
      | nil =>
          simp only [List.append_nil] at hsplit hsm
          subst hsplit
          rcases tailW_cons_r13 f with ⟨m, rest, htw, _⟩
          have hrev := revFlipARB_encNonZPre A x
          rw [hrev, htw] at hsm
          simp [stepMacro] at hsm
      | cons g suff' =>
          have hg_mem : g ∈ encNonZPre A x := hsplit ▸ List.mem_append_right pref (List.Mem.head _)
          have hgk := mem_encBlocksW_kinds A [(.p, x - 1)]
            (fun z hz => by simp only [List.mem_singleton] at hz; exact Or.inl ⟨x - 1, hz⟩) g hg_mem
          simp only [List.cons_append] at hsm
          rcases hgk with ⟨d, rfl⟩ | rfl
          · rw [stepMacro_sARB_p rL rR (revFlipARB pref []) d (suff' ++ f.tailW) hnel01] at hsm
            cases hsm
          · rw [stepMacro_sARB_r3 rL rR (revFlipARB pref []) (suff' ++ f.tailW) hnel01 hne0] at hsm
            cases hsm
  | el1 rL rR f A x _ _ _ => simp [stepMacro] at hsm
  | el10 rL rR f A x _ _ _ pref suff hsplit =>
      cases suff with
      | nil => simp [stepMacro] at hsm
      | cons g suff' =>
          have hg_mem : g ∈ afterTurnL A x := hsplit ▸ List.mem_append_right pref (List.Mem.head _)
          rcases mem_afterTurnL_kinds A x g hg_mem with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
            simp [stepMacro] at hsm
  | araBounce rL rR f A x hA hx hS1 =>
      simp only [stepMacro, decodeSARAR_encSARAR f A x hA hx hS1] at hsm
      cases hsm
  | arbZ rL rR f A a hA ha hZ1 pref suff hsplit =>
      have hne0 := suff_tailW_ne_s0R (suff := suff) (zTailW_len_ge4 f)
      have hnel01 := revFlipARB_head_ne_l01 pref [] (by simp)
      cases suff with
      | nil =>
          simp only [List.append_nil] at hsplit hsm
          subst hsplit
          have hrev : revFlipARB (encBlocksW (A ++ [a]) []) [] = (.l20, 0) :: (.q, a - 1)
            :: revLW A [] := by
            rw [revFlipARB_encBlocksW, revLW_append]; rfl
          rw [hrev] at hsm
          simp [stepMacro, ZFam.tailW] at hsm
      | cons g suff' =>
          have hg_mem : g ∈ encBlocksW (A ++ [a]) [] :=
            hsplit ▸ List.mem_append_right pref (List.Mem.head _)
          have hgk := mem_encBlocksW_kinds (A ++ [a]) [] (fun _ h => nomatch h) g hg_mem
          simp only [List.cons_append] at hsm
          rcases hgk with ⟨d, rfl⟩ | rfl
          · rw [stepMacro_sARB_p rL rR (revFlipARB pref []) d (suff' ++ f.tailW) hnel01] at hsm
            cases hsm
          · rw [stepMacro_sARB_r3 rL rR (revFlipARB pref []) (suff' ++ f.tailW) hnel01 hne0] at hsm
            cases hsm
  | zMid rL rR f A a hA ha hZ1 =>
      simp only [stepMacro, decodeZMid_self f A a hA ha hZ1] at hsm
      cases hsm
  | preHalt rL rR L_rest R _ _ =>
      refine ⟨1, baseEncode (.sHalt, push0L (tokLToBase L_rest), tokRToBase R),
        by decide, by decide, ?_, ?_⟩
      · rw [evalCfg_eq_baseEncode]
        simp only [sysToBase, tokLToBase]
        exact base_sARA_0_1 (tokLToBase L_rest) (tokRToBase R)
      · rfl

/-! ### Unbounded Stack Depth, Unbounded Run-Drain Family, and Startup Reachability -/

theorem valid_s0 : ValidState s0 :=
  ValidState.start Fin.elim0 Fin.elim0

def s_depth (D : ℕ) : Sys :=
  mkSys .sARB [] (encNonZPre (List.replicate D 1) 3 ++ NFam.S1.tailW)

private theorem encBlocksW_len : ∀ (A : List ℕ) (tail : List (TokR × ℕ)),
    (encBlocksW A tail).length = 2 * A.length + tail.length
  | [], _ => by simp [encBlocksW]
  | _ :: as, tail => by simp [encBlocksW, encBlocksW_len as tail]; omega

theorem valid_s_depth (D : ℕ) :
    ValidState (s_depth D) ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨ValidState.arbNonZ Fin.elim0 Fin.elim0 .S1 (List.replicate D 1) 3
    (allPos_replicate_one D) (by decide) (fun _ => by decide)
    [] (encNonZPre (List.replicate D 1) 3) rfl, ?_⟩
  simp [s_depth, encNonZPre, encBlocksW_len]
  omega

def s_fam (d : ℕ) : Sys :=
  mkSys .sARB [] ((.p, d + 2) :: NFam.S1.tailW)

theorem valid_s_fam (d : ℕ) : ValidState (s_fam d) :=
  ValidState.arbNonZ Fin.elim0 Fin.elim0 .S1 [] (d + 3)
    trivial (by omega) (fun _ => by omega) [] [(.p, d + 2)] rfl

theorem step_s_fam (d : ℕ) :
    stepMacro (s_fam d) = some (mkSys .sARB [(.q, d + 2)] NFam.S1.tailW) := rfl

theorem bitlen_s_fam (d : ℕ) :
    topFrameBitLen specR (s_fam d).R ≤
      totalSystemBitLen specL specR (mkSys .sARB [(.q, d + 2)] NFam.S1.tailW) + 8 := by
  simp only [s_fam, topFrameBitLen, totalSystemBitLen, stackBitLen, frameBitLen, specL, specR,
    NFam.tailW, regsBitLenAux, List.length_cons, List.length_nil]
  omega

theorem init_reaches_s0_tm : ((init ([] : List (Fin 2))) [tm]⊢^{5} evalCfg s0) := by
  have h := checkHeadRight_sound (bL := true) (bR := true) (M := tm)
    5 (0 : Fin 6) [] [] (4 : Fin 6) [] [0, 0, 1, 1, 1]
    default default (fun _ => rfl) (fun _ => rfl) (by decide)
  have h0 : ((([] : List (Fin 2)) +> default) {{(0 : Fin 6)}}> (([] : List (Fin 2)) +> default)) =
      init ([] : List (Fin 2)) := rfl
  have h1 : ((([] : List (Fin 2)) +> default) {{(4 : Fin 6)}}>
      ([0, 0, 1, 1, 1] +> default)) = evalCfg s0 := by
    rw [s0, evalCfg_sARB]
    simp only [baseEncode, mkCfg, s0R, tokLToBase, tokRToBase, expandBaseL, expandBaseR,
      repCons, rWord, List.cons_append, List.nil_append, ListBlank.append,
      ListBlank.cons_zero_default]
    rfl
  rw [h0, h1] at h
  exact h

/-! ### Orbit Witnesses `s1`..`s1956` -/

def s1 : Sys := mkSys .sARB [] [(.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2),
    (.r3, 0), (.p, 4), (.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]
def s2 : Sys := mkSys .sARB [(.q, 27)] [(.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2),
    (.r3, 0), (.p, 4), (.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]
def s3 : Sys := mkSys .sARB [(.l20, 0), (.q, 27)] [(.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2),
    (.r3, 0), (.p, 4), (.r13, 1), (.r12, 0), (.r3, 0), (.r2, 0)]
def s11 : Sys := mkSys .sEL1 [(.q, 4), (.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27)] [(.r2, 0), (.r11, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
def s12 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 3), (.l20, 0), (.q, 2), (.l20, 0), (.q, 5),
    (.l20, 0), (.q, 11), (.l20, 0), (.q, 27)] [(.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s16 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 5), (.l20, 0), (.q, 11), (.l20, 0),
    (.q, 27)] [(.r13, 2), (.r12, 0), (.r13, 3), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
      (.r2, 0)]
def s23 : Sys := mkSys .sARA [] [(.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
    (.r12, 0), (.r13, 2), (.r12, 0), (.r13, 3), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
      (.r2, 0)]
private def s32 : Sys := mkSys .sARB [(.l20, 0), (.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27),
    (.l20, 0), (.q, 52)] [(.p, 2), (.r3, 0), (.p, 2), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0),
      (.r2, 0)]
private def s48 : Sys := mkSys .sEL1_10 [(.q, 52)] [(.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
    (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2), (.r12, 0), (.r13, 1), (.r12, 0), (.r3, 0),
      (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
def s64 : Sys := mkSys .sARB [(.q, 6), (.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308)] [(.r13, 1), (.r12, 0), (.r3, 0),
      (.r2, 0)]
def s67 : Sys := mkSys .sEL1_10 [(.q, 5), (.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
      (.q, 308)] [(.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
def s68 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308)] [(.r13, 5), (.r12, 0), (.r3, 0),
      (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
def s73 : Sys := mkSys .sEL1_10 [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308)] [(.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2), (.r12, 0), (.r13, 5), (.r12, 0),
      (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
def s74 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308)] [(.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2), (.r12, 0), (.r13, 5),
      (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s80 : Sys := mkSys .sEL1_10 [] [(.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
    (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2), (.r12, 0),
      (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
def s82 : Sys := mkSys .sARB [] [(.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0),
    (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2), (.r3, 0), (.p, 4),
      (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
def s83 : Sys := mkSys .sARB [(.q, 416)] [(.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0),
    (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 2), (.r3, 0), (.p, 4),
      (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s96 : Sys := mkSys .sARB [(.l20, 0), (.q, 2), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
      (.q, 416)] [(.p, 4), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s112 : Sys := mkSys .sEL1_10 [(.q, 308), (.l20, 0), (.q, 416)] [(.r12, 0), (.r13, 52),
    (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 2),
      (.r12, 0), (.r13, 3), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0),
        (.r2, 0)]
private def s128 : Sys := mkSys .sARB [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831)] [(.r3, 0), (.p, 5), (.r3, 0),
      (.p, 2), (.r3, 0), (.p, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
        (.r2, 0)]
private def s144 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
    (.q, 416), (.l20, 0), (.q, 831)] [(.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
      (.r12, 0), (.r13, 2), (.r12, 1), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
        (.r12, 0), (.r3, 0), (.r2, 0)]
private def s160 : Sys := mkSys .sARB [(.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
    (.q, 4977)] [(.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
      (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 5), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0),
        (.r2, 0)]
private def s176 : Sys := mkSys .sEL1_10 [(.q, 4), (.l20, 0), (.q, 3), (.l20, 0), (.q, 5),
    (.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
      (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977)] [(.r12, 0), (.r3, 0), (.r13, 2),
        (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s192 : Sys := mkSys .sEL1_10 [(.q, 831), (.l20, 0), (.q, 4977)] [(.r12, 0), (.r13, 416),
    (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
      (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 4), (.r12, 0), (.r3, 0),
        (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s208 : Sys := mkSys .sARB [(.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
    (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643)] [(.r3, 0), (.p, 27),
      (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 1), (.r13, 6),
        (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s224 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 5), (.l20, 0), (.q, 11), (.l20, 0),
    (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643)] [(.r13, 3), (.r12, 0), (.r13, 0), (.r12, 0),
        (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s240 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 6643)] [(.r13, 4977), (.r12, 0),
    (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
      (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0),
        (.r13, 0), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
          (.r3, 0), (.r2, 0)]
private def s256 : Sys := mkSys .sARB [(.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
    (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
      (.q, 39853)] [(.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
        (.p, 3), (.r3, 0), (.p, 7), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s272 : Sys := mkSys .sEL1_10 [(.q, 3), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
      (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
        (.q, 39853)] [(.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0),
          (.r12, 0), (.r2, 0)]
private def s288 : Sys := mkSys .sEL1_10 [(.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853)] [(.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
      (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0),
        (.r13, 3), (.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0),
          (.r12, 0), (.r2, 0)]
private def s304 : Sys := mkSys .sARB [(.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
    (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143)] [(.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
      (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
        (.p, 3), (.r3, 0), (.p, 3), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
          (.r2, 0)]
private def s320 : Sys := mkSys .sARB [(.q, 3), (.l20, 0), (.q, 3), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143)] [(.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
          (.r2, 0)]
private def s336 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
    (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
      (.q, 53143)] [(.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
        (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 2), (.r12, 0),
          (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s352 : Sys := mkSys .sARB [(.l20, 0), (.q, 318849)] [(.p, 53143), (.r3, 0), (.p, 39853),
    (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
      (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
        (.r3, 0), (.p, 3), (.r3, 0), (.p, 9), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s368 : Sys := mkSys .sARB [(.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
    (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
      (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849)] [(.p, 27), (.r3, 0), (.p, 11),
        (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 9), (.r13, 3), (.r12, 0), (.r3, 0),
          (.r12, 0), (.r2, 0)]
private def s384 : Sys := mkSys .sEL1_10 [(.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27),
    (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
        (.l20, 0), (.q, 318849)] [(.r12, 0), (.r13, 3), (.r12, 0), (.r13, 8), (.r12, 0), (.r3, 0),
          (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s400 : Sys := mkSys .sEL1_10 [(.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
    (.q, 53143), (.l20, 0), (.q, 318849)] [(.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831),
      (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
        (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 8),
          (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s416 : Sys := mkSys .sARB [(.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
    (.l20, 0), (.q, 425139)] [(.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831),
      (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
        (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 5), (.r13, 6), (.r12, 0),
          (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s432 : Sys := mkSys .sARB [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
      (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139)] [(.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0),
          (.p, 5), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s448 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
      (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
        (.l20, 0), (.q, 425139)] [(.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0),
          (.r13, 4), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
            (.r3, 0), (.r2, 0)]
private def s464 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
    (.l20, 0), (.q, 425139)] [(.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
      (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
        (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3),
          (.r12, 0), (.r13, 4), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
            (.r12, 0), (.r3, 0), (.r2, 0)]
private def s480 : Sys := mkSys .sARB [(.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
    (.q, 425139), (.l20, 0), (.q, 2550821)] [(.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0),
      (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
        (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0),
          (.p, 11), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s496 : Sys := mkSys .sARB [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
      (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
        (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821)] [(.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
          (.p, 3), (.r3, 0), (.p, 11), (.r13, 3), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s512 : Sys := mkSys .sEL1_10 [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
      (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821)] [(.r12, 0), (.r13, 5),
          (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
            (.r3, 0), (.r12, 0), (.r2, 0)]
private def s528 : Sys := mkSys .sEL1_10 [(.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
    (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821)] [(.r12, 0), (.r13, 6643),
      (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0),
        (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0),
          (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
            (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s544 : Sys := mkSys .sARB [(.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
    (.q, 3401103)] [(.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
      (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
        (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
          (.r3, 0), (.p, 3), (.r3, 0), (.p, 7), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0),
            (.r12, 0), (.r3, 0), (.r2, 0)]
private def s560 : Sys := mkSys .sARB [(.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
    (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
      (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
        (.q, 3401103)] [(.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
          (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 7), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0),
            (.r12, 0), (.r3, 0), (.r2, 0)]
private def s576 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 3), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
          (.q, 2550821), (.l20, 0), (.q, 3401103)] [(.r13, 6), (.r12, 0), (.r3, 0), (.r13, 5),
            (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s592 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
      (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103)] [(.r13, 831), (.r12, 0), (.r13, 416),
        (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
          (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0),
            (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s608 : Sys := mkSys .sEL1_10 [] [(.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0),
    (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853),
      (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
        (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
          (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 0), (.r13, 6),
            (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
              (.r2, 0)]
private def s624 : Sys := mkSys .sARB [(.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
    (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
      (.l20, 0), (.q, 6802203)] [(.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
        (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11),
          (.r3, 0), (.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 0), (.r13, 11), (.r12, 0), (.r3, 0),
            (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s640 : Sys := mkSys .sARB [(.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0),
    (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
      (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
          (.l20, 0), (.q, 6802203)] [(.p, 5), (.r3, 0), (.p, 3), (.r3, 0), (.p, 0), (.r13, 11),
            (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s656 : Sys := mkSys .sEL1_10 [(.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
    (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
      (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
        (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203)] [(.r12, 0), (.r13, 27),
          (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3), (.r12, 1), (.r3, 0),
            (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s672 : Sys := mkSys .sEL1_10 [(.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
    (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203)] [(.r12, 0), (.r13, 53143),
      (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0),
        (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
          (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 3),
            (.r12, 1), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0),
              (.r12, 0), (.r2, 0)]
private def s688 : Sys := mkSys .sARB [(.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
    (.q, 40813203)] [(.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849),
      (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
        (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0),
          (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 8),
            (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s704 : Sys := mkSys .sARB [(.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
    (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
      (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
        (.l20, 0), (.q, 40813203)] [(.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
          (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0),
            (.p, 8), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s720 : Sys := mkSys .sARB [(.q, 8), (.l20, 0), (.q, 4), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
          (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
            (.q, 40813203)] [(.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
              (.r2, 0)]
private def s736 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
    (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
      (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
        (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203)] [(.r13, 308), (.r12, 0), (.r13, 52),
          (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4),
            (.r12, 0), (.r13, 7), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
              (.r12, 0), (.r3, 0), (.r2, 0)]
private def s752 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
    (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203)] [(.r13, 425139), (.r12, 0), (.r13, 318849),
      (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0),
        (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308),
          (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
            (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 7), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
              (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s768 : Sys := mkSys .sARB [(.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203),
    (.l20, 0), (.q, 54417613)] [(.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139),
      (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643),
        (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
          (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
            (.p, 4), (.r3, 0), (.p, 1), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
              (.r3, 0), (.r12, 0), (.r2, 0)]
private def s784 : Sys := mkSys .sARB [(.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
      (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
        (.q, 40813203), (.l20, 0), (.q, 54417613)] [(.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
          (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
            (.r3, 0), (.p, 4), (.r3, 0), (.p, 1), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2),
              (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s800 : Sys := mkSys .sARB [(.l20, 0), (.q, 4), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
      (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
        (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
          (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613)] [(.p, 1), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
              (.r3, 0), (.r12, 0), (.r2, 0)]
private def s816 : Sys := mkSys .sEL1_10 [(.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
    (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
      (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
        (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
          (.q, 54417613)] [(.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
            (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 0), (.r12, 0), (.r3, 0),
              (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s832 : Sys := mkSys .sEL1_10 [(.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
    (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
      (.q, 54417613)] [(.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
        (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831),
          (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
            (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4),
              (.r12, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s848 : Sys := mkSys .sARB [(.q, 54417613), (.l20, 0), (.q, 326505669)] [(.r3, 0),
    (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821),
      (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853),
        (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416),
          (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
            (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 10), (.r13, 6), (.r12, 0), (.r3, 0),
              (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s864 : Sys := mkSys .sARB [(.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
    (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
      (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
        (.q, 326505669)] [(.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
          (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
            (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 10), (.r13, 6),
              (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s880 : Sys := mkSys .sARB [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
      (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
          (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669)] [(.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 10), (.r13, 6),
              (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s896 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
      (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
        (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
          (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669)] [(.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
              (.r13, 9), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                (.r3, 0), (.r2, 0)]
private def s912 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
    (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
      (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
        (.q, 326505669)] [(.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
          (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
            (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
              (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 9), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s928 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 326505669)] [(.r13, 54417613), (.r12, 0),
    (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0), (.r13, 3401103), (.r12, 0),
      (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0),
        (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
          (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
            (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
              (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 9), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s944 : Sys := mkSys .sARB [(.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
    (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
      (.q, 435340899)] [(.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0),
        (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0),
          (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0),
            (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 3),
              (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s960 : Sys := mkSys .sARB [(.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
    (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
      (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
        (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899)] [(.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27),
            (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 3), (.r13, 11),
              (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s976 : Sys := mkSys .sEL1 [(.q, 3), (.l20, 0), (.q, 4), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
          (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
            (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
              (.q, 435340899)] [(.r2, 0), (.r11, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s992 : Sys := mkSys .sEL1_10 [(.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
    (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
      (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
        (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
          (.q, 326505669), (.l20, 0), (.q, 435340899)] [(.r12, 0), (.r13, 308), (.r12, 0),
            (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
              (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r13, 10),
                (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1008 : Sys := mkSys .sEL1_10 [(.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
    (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669),
      (.l20, 0), (.q, 435340899)] [(.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0),
        (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
          (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
            (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
              (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r13, 10),
                (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1024 : Sys := mkSys .sARB [(.q, 2612045381)] [(.r3, 0), (.p, 435340899), (.r3, 0),
    (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0), (.p, 6802203),
      (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0),
        (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0),
          (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0),
            (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
              (.r3, 0), (.p, 12), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                (.r2, 0)]
private def s1040 : Sys := mkSys .sARB [(.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
    (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613),
      (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
        (.q, 2612045381)] [(.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853),
          (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416),
            (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11),
              (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 12), (.r13, 6), (.r12, 0),
                (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1056 : Sys := mkSys .sARB [(.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
    (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
      (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
        (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
          (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
            (.q, 2612045381)] [(.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
              (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 12), (.r13, 6), (.r12, 0), (.r3, 0),
                (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1072 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 4), (.l20, 0), (.q, 5), (.l20, 0),
    (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416),
      (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
        (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
          (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
            (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
              (.q, 435340899), (.l20, 0), (.q, 2612045381)] [(.r13, 11), (.r12, 0), (.r3, 0),
                (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1088 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
      (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
        (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899), (.l20, 0), (.q, 2612045381)] [(.r13, 831), (.r12, 0), (.r13, 416),
            (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
              (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 11),
                (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                  (.r2, 0)]
private def s1104 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203),
    (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
      (.q, 2612045381)] [(.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139),
        (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
          (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
            (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
              (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 11),
                (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                  (.r2, 0)]
private def s1120 : Sys := mkSys .sARB [(.l20, 0), (.q, 3482727183)] [(.p, 2612045381), (.r3, 0),
    (.p, 435340899), (.r3, 0), (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203),
      (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0),
        (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853),
          (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416),
            (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11),
              (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 5), (.r13, 11), (.r12, 0),
                (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1136 : Sys := mkSys .sARB [(.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
    (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
      (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
        (.q, 3482727183)] [(.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0),
          (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
            (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
              (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 5), (.r13, 11),
                (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1152 : Sys := mkSys .sARB [(.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
    (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
      (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
        (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
          (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
            (.q, 3482727183)] [(.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
              (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 5), (.r13, 11),
                (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1168 : Sys := mkSys .sEL1_10 [(.q, 4), (.l20, 0), (.q, 4), (.l20, 0), (.q, 5),
    (.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
      (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
        (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
          (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
            (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
              (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
                (.q, 3482727183)] [(.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                  (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1184 : Sys := mkSys .sEL1_10 [(.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
    (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
      (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
        (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
            (.q, 3482727183)] [(.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
              (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
                (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 4), (.r12, 0), (.r3, 0), (.r13, 10),
                  (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1200 : Sys := mkSys .sEL1_10 [(.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
    (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
      (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183)] [(.r12, 0),
        (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0),
          (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
            (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
              (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
                (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 4), (.r12, 0), (.r3, 0), (.r13, 10),
                  (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1216 : Sys := mkSys .sARA [] [(.r12, 0), (.r13, 3482727183), (.r12, 0),
    (.r13, 2612045381), (.r12, 0), (.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0),
      (.r13, 54417613), (.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
        (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
          (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
            (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
              (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 4),
                  (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                    (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1232 : Sys := mkSys .sARB [(.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
    (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
      (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081)] [(.r3, 0),
        (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849),
          (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
            (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
              (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                (.r3, 0), (.p, 14), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                  (.r2, 0)]
private def s1248 : Sys := mkSys .sARB [(.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853),
    (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
      (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203),
        (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899),
          (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
            (.q, 20896363081)] [(.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
              (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
                (.r3, 0), (.p, 4), (.r3, 0), (.p, 14), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0),
                  (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1264 : Sys := mkSys .sARB [(.q, 4), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11), (.l20, 0),
    (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
        (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
          (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
                (.q, 20896363081)] [(.r3, 0), (.p, 14), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0),
                  (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1280 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
    (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
      (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
        (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
          (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
            (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
              (.q, 20896363081)] [(.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
                (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 13), (.r12, 0),
                  (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                    (.r2, 0)]
private def s1296 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
    (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
      (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
        (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
          (.q, 20896363081)] [(.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853),
            (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
              (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                  (.r13, 13), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
                    (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1312 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183),
    (.l20, 0), (.q, 20896363081)] [(.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0),
      (.r13, 54417613), (.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
        (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
          (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
            (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
              (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 13),
                  (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                    (.r3, 0), (.r2, 0)]
private def s1328 : Sys := mkSys .sARB [(.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183),
    (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451)] [(.p, 435340899), (.r3, 0),
      (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0), (.p, 6802203),
        (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0),
          (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643),
            (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
              (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
                (.r3, 0), (.p, 4), (.r3, 0), (.p, 7), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2),
                  (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1344 : Sys := mkSys .sARB [(.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
    (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
      (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
        (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
          (.q, 27861817451)] [(.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
            (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
              (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
                (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 7), (.r13, 11), (.r12, 0), (.r3, 0),
                  (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1360 : Sys := mkSys .sARB [(.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
    (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
      (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
        (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
          (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
            (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
              (.q, 27861817451)] [(.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
                (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 7), (.r13, 11), (.r12, 0), (.r3, 0),
                  (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1376 : Sys := mkSys .sEL1_10 [(.q, 4), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
      (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
        (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
          (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
                (.l20, 0), (.q, 27861817451)] [(.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0),
                  (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0),
                    (.r2, 0)]
private def s1392 : Sys := mkSys .sEL1_10 [(.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
    (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
      (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
        (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
            (.q, 20896363081), (.l20, 0), (.q, 27861817451)] [(.r12, 0), (.r13, 831), (.r12, 0),
              (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                  (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                    (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1408 : Sys := mkSys .sEL1_10 [(.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
    (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
      (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
        (.q, 27861817451)] [(.r12, 0), (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0),
          (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
            (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831),
              (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
                (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4),
                  (.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0),
                    (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1424 : Sys := mkSys .sEL1_10 [(.q, 27861817451)] [(.r12, 0), (.r13, 20896363081),
    (.r12, 0), (.r13, 3482727183), (.r12, 0), (.r13, 2612045381), (.r12, 0), (.r13, 435340899),
      (.r12, 0), (.r13, 326505669), (.r12, 0), (.r13, 54417613), (.r12, 0), (.r13, 40813203),
        (.r12, 0), (.r13, 6802203), (.r12, 0), (.r13, 3401103), (.r12, 0), (.r13, 2550821),
          (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
            (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831),
              (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0),
                (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4),
                  (.r12, 0), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0),
                    (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1440 : Sys := mkSys .sARB [(.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
    (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
      (.q, 27861817451), (.l20, 0), (.q, 167170904685)] [(.r3, 0), (.p, 54417613), (.r3, 0),
        (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821),
          (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0),
            (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
              (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
                (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 16), (.r13, 6),
                  (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1456 : Sys := mkSys .sARB [(.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
    (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
      (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
        (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
          (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
            (.q, 167170904685)] [(.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
              (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
                (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                  (.r3, 0), (.p, 16), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                    (.r3, 0), (.r2, 0)]
private def s1472 : Sys := mkSys .sARB [(.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308),
    (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
      (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
        (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
          (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669),
            (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183),
              (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
                (.q, 167170904685)] [(.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                  (.r3, 0), (.p, 16), (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                    (.r3, 0), (.r2, 0)]
private def s1488 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0),
    (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0),
      (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
          (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
              (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
                (.l20, 0), (.q, 167170904685)] [(.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                  (.r13, 15), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
                    (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1504 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
    (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
      (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613),
        (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381),
          (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
            (.l20, 0), (.q, 167170904685)] [(.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0),
              (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
                (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0),
                  (.r13, 4), (.r12, 0), (.r13, 15), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                    (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1520 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669),
    (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
      (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
        (.q, 167170904685)] [(.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
          (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
            (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
              (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
                (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                  (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 15),
                    (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                      (.r3, 0), (.r2, 0)]
private def s1536 : Sys := mkSys .sEL1_10 [] [(.r13, 167170904685), (.r12, 0), (.r13, 27861817451),
    (.r12, 0), (.r13, 20896363081), (.r12, 0), (.r13, 3482727183), (.r12, 0), (.r13, 2612045381),
      (.r12, 0), (.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0), (.r13, 54417613),
        (.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0), (.r13, 3401103),
          (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849),
            (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0),
              (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308),
                (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0),
                  (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 15), (.r12, 0), (.r3, 0),
                    (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1552 : Sys := mkSys .sARB [(.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381),
    (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
      (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591)] [(.p, 326505669), (.r3, 0),
        (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103),
          (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0),
            (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
              (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
                (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                  (.r3, 0), (.p, 9), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                    (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1568 : Sys := mkSys .sARB [(.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0),
    (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203),
      (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
        (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
          (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
            (.q, 222894539591)] [(.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0),
              (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0),
                (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
                  (.p, 4), (.r3, 0), (.p, 9), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                    (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1584 : Sys := mkSys .sARB [(.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0),
    (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0),
      (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139),
        (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0),
          (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
            (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
              (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685),
                (.l20, 0), (.q, 222894539591)] [(.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
                  (.r3, 0), (.p, 4), (.r3, 0), (.p, 9), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2),
                    (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1600 : Sys := mkSys .sEL1_10 [(.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27),
    (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
        (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
          (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
                (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
                  (.q, 222894539591)] [(.r12, 0), (.r13, 4), (.r12, 0), (.r13, 8), (.r12, 0),
                    (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0),
                      (.r12, 0), (.r2, 0)]
private def s1616 : Sys := mkSys .sEL1_10 [(.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
    (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
      (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
        (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
          (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
            (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
              (.q, 222894539591)] [(.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
                (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                  (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                    (.r13, 8), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                      (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1632 : Sys := mkSys .sEL1_10 [(.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
    (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
      (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
        (.q, 167170904685), (.l20, 0), (.q, 222894539591)] [(.r12, 0), (.r13, 6802203), (.r12, 0),
          (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
            (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
              (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416),
                (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                  (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 8),
                    (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                      (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1648 : Sys := mkSys .sEL1_10 [(.q, 167170904685), (.l20, 0),
    (.q, 222894539591)] [(.r12, 0), (.r13, 27861817451), (.r12, 0), (.r13, 20896363081), (.r12, 0),
      (.r13, 3482727183), (.r12, 0), (.r13, 2612045381), (.r12, 0), (.r13, 435340899), (.r12, 0),
        (.r13, 326505669), (.r12, 0), (.r13, 54417613), (.r12, 0), (.r13, 40813203), (.r12, 0),
          (.r13, 6802203), (.r12, 0), (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0),
            (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
              (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0),
                (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
                  (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0),
                    (.r13, 4), (.r12, 0), (.r13, 8), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0),
                      (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1664 : Sys := mkSys .sARB [(.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0),
    (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
      (.q, 1337367237521)] [(.r3, 0), (.p, 2612045381), (.r3, 0), (.p, 435340899), (.r3, 0),
        (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0),
          (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139),
            (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
              (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
                (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
                  (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 18), (.r13, 6), (.r12, 0), (.r3, 0),
                    (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1680 : Sys := mkSys .sARB [(.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
    (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669),
      (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183),
        (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685),
          (.l20, 0), (.q, 222894539591), (.l20, 0), (.q, 1337367237521)] [(.r3, 0), (.p, 425139),
            (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
              (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0),
                (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0),
                  (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 18), (.r13, 6), (.r12, 0), (.r3, 0),
                    (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1696 : Sys := mkSys .sARB [(.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
    (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
      (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
        (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
          (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
            (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
              (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
                (.q, 1337367237521)] [(.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27),
                  (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 18),
                    (.r13, 6), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1712 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 17), (.l20, 0), (.q, 4), (.l20, 0),
    (.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308),
      (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643),
        (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
          (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
            (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
              (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
                (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
                  (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
                    (.q, 1337367237521)] [(.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
                      (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1728 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
    (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
      (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
        (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
          (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
            (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685),
              (.l20, 0), (.q, 222894539591), (.l20, 0), (.q, 1337367237521)] [(.r13, 416),
                (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0),
                  (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 17),
                    (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0),
                      (.r3, 0), (.r2, 0)]
private def s1744 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
    (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
      (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
        (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
          (.q, 222894539591), (.l20, 0), (.q, 1337367237521)] [(.r13, 2550821), (.r12, 0),
            (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0),
              (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0),
                (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52),
                  (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0),
                    (.r13, 4), (.r12, 0), (.r13, 17), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                      (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1760 : Sys := mkSys .sEL1_10 [(.l20, 0), (.q, 20896363081), (.l20, 0),
    (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
      (.q, 1337367237521)] [(.r13, 3482727183), (.r12, 0), (.r13, 2612045381), (.r12, 0),
        (.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0), (.r13, 54417613), (.r12, 0),
          (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0), (.r13, 3401103), (.r12, 0),
            (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0), (.r13, 318849), (.r12, 0),
              (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0), (.r13, 6643), (.r12, 0),
                (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0),
                  (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11),
                    (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 17), (.r12, 0),
                      (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0),
                        (.r2, 0)]
private def s1776 : Sys := mkSys .sARB [(.l20, 0), (.q, 1337367237521), (.l20, 0),
    (.q, 1783156316707)] [(.p, 222894539591), (.r3, 0), (.p, 167170904685), (.r3, 0),
      (.p, 27861817451), (.r3, 0), (.p, 20896363081), (.r3, 0), (.p, 3482727183), (.r3, 0),
        (.p, 2612045381), (.r3, 0), (.p, 435340899), (.r3, 0), (.p, 326505669), (.r3, 0),
          (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0),
            (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849),
              (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0),
                (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0),
                  (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0),
                    (.p, 4), (.r3, 0), (.p, 11), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2),
                      (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1792 : Sys := mkSys .sARB [(.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899),
    (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
      (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591),
        (.l20, 0), (.q, 1337367237521), (.l20, 0), (.q, 1783156316707)] [(.p, 54417613), (.r3, 0),
          (.p, 40813203), (.r3, 0), (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821),
            (.r3, 0), (.p, 425139), (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0),
              (.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831),
                (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27),
                  (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4), (.r3, 0), (.p, 11),
                    (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0),
                      (.r2, 0)]
private def s1808 : Sys := mkSys .sARB [(.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0),
    (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203),
      (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
        (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
          (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
            (.q, 222894539591), (.l20, 0), (.q, 1337367237521), (.l20, 0),
              (.q, 1783156316707)] [(.p, 39853), (.r3, 0), (.p, 6643), (.r3, 0), (.p, 4977),
                (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52),
                  (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 4),
                    (.r3, 0), (.p, 11), (.r13, 11), (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0),
                      (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1824 : Sys := mkSys .sARB [(.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0),
    (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0),
      (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0), (.q, 318849),
        (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103), (.l20, 0),
          (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
              (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
                (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
                  (.q, 1337367237521), (.l20, 0), (.q, 1783156316707)] [(.p, 11), (.r3, 0), (.p, 5),
                    (.r3, 0), (.p, 4), (.r3, 0), (.p, 11), (.r13, 11), (.r12, 0), (.r3, 0),
                      (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1840 : Sys := mkSys .sEL1_10 [(.q, 11), (.l20, 0), (.q, 27), (.l20, 0), (.q, 52),
    (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831), (.l20, 0), (.q, 4977),
      (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
        (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
          (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
            (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
              (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
                (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
                  (.q, 1337367237521), (.l20, 0), (.q, 1783156316707)] [(.r12, 0), (.r13, 5),
                    (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 10),
                      (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1856 : Sys := mkSys .sEL1_10 [(.q, 39853), (.l20, 0), (.q, 53143), (.l20, 0),
    (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0), (.q, 3401103),
      (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
        (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
          (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
            (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0), (.q, 1337367237521),
              (.l20, 0), (.q, 1783156316707)] [(.r12, 0), (.r13, 6643), (.r12, 0), (.r13, 4977),
                (.r12, 0), (.r13, 831), (.r12, 0), (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0),
                  (.r13, 52), (.r12, 0), (.r13, 27), (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5),
                    (.r12, 0), (.r13, 4), (.r12, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 10),
                      (.r12, 0), (.r3, 0), (.r13, 2), (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1872 : Sys := mkSys .sEL1_10 [(.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0),
    (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0),
      (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
        (.q, 222894539591), (.l20, 0), (.q, 1337367237521), (.l20, 0),
          (.q, 1783156316707)] [(.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
            (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
              (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
                (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
                  (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                    (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                      (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                        (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1888 : Sys := mkSys .sEL1_10 [(.q, 222894539591), (.l20, 0), (.q, 1337367237521),
    (.l20, 0), (.q, 1783156316707)] [(.r12, 0), (.r13, 167170904685), (.r12, 0),
      (.r13, 27861817451), (.r12, 0), (.r13, 20896363081), (.r12, 0), (.r13, 3482727183), (.r12, 0),
        (.r13, 2612045381), (.r12, 0), (.r13, 435340899), (.r12, 0), (.r13, 326505669), (.r12, 0),
          (.r13, 54417613), (.r12, 0), (.r13, 40813203), (.r12, 0), (.r13, 6802203), (.r12, 0),
            (.r13, 3401103), (.r12, 0), (.r13, 2550821), (.r12, 0), (.r13, 425139), (.r12, 0),
              (.r13, 318849), (.r12, 0), (.r13, 53143), (.r12, 0), (.r13, 39853), (.r12, 0),
                (.r13, 6643), (.r12, 0), (.r13, 4977), (.r12, 0), (.r13, 831), (.r12, 0),
                  (.r13, 416), (.r12, 0), (.r13, 308), (.r12, 0), (.r13, 52), (.r12, 0), (.r13, 27),
                    (.r12, 0), (.r13, 11), (.r12, 0), (.r13, 5), (.r12, 0), (.r13, 4), (.r12, 0),
                      (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 10), (.r12, 0), (.r3, 0), (.r13, 2),
                        (.r12, 0), (.r3, 0), (.r12, 0), (.r2, 0)]
private def s1904 : Sys := mkSys .sARB [(.q, 167170904685), (.l20, 0), (.q, 222894539591),
    (.l20, 0), (.q, 1337367237521), (.l20, 0), (.q, 1783156316707), (.l20, 0),
      (.q, 3566312633428)] [(.r3, 0), (.p, 27861817451), (.r3, 0), (.p, 20896363081), (.r3, 0),
        (.p, 3482727183), (.r3, 0), (.p, 2612045381), (.r3, 0), (.p, 435340899), (.r3, 0),
          (.p, 326505669), (.r3, 0), (.p, 54417613), (.r3, 0), (.p, 40813203), (.r3, 0),
            (.p, 6802203), (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139),
              (.r3, 0), (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0),
                (.p, 6643), (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416),
                  (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11),
                    (.r3, 0), (.p, 5), (.r3, 0), (.p, 24), (.r3, 0), (.r12, 0), (.r3, 0), (.r13, 5),
                      (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1920 : Sys := mkSys .sARB [(.q, 40813203), (.l20, 0), (.q, 54417613), (.l20, 0),
    (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381), (.l20, 0),
      (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451), (.l20, 0),
        (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0), (.q, 1337367237521),
          (.l20, 0), (.q, 1783156316707), (.l20, 0), (.q, 3566312633428)] [(.r3, 0), (.p, 6802203),
            (.r3, 0), (.p, 3401103), (.r3, 0), (.p, 2550821), (.r3, 0), (.p, 425139), (.r3, 0),
              (.p, 318849), (.r3, 0), (.p, 53143), (.r3, 0), (.p, 39853), (.r3, 0), (.p, 6643),
                (.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0), (.p, 416), (.r3, 0), (.p, 308),
                  (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0), (.p, 11), (.r3, 0), (.p, 5),
                    (.r3, 0), (.p, 24), (.r3, 0), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0),
                      (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1936 : Sys := mkSys .sARB [(.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
    (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
      (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0), (.q, 54417613),
        (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0), (.q, 2612045381),
          (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081), (.l20, 0), (.q, 27861817451),
            (.l20, 0), (.q, 167170904685), (.l20, 0), (.q, 222894539591), (.l20, 0),
              (.q, 1337367237521), (.l20, 0), (.q, 1783156316707), (.l20, 0),
                (.q, 3566312633428)] [(.r3, 0), (.p, 4977), (.r3, 0), (.p, 831), (.r3, 0),
                  (.p, 416), (.r3, 0), (.p, 308), (.r3, 0), (.p, 52), (.r3, 0), (.p, 27), (.r3, 0),
                    (.p, 11), (.r3, 0), (.p, 5), (.r3, 0), (.p, 24), (.r3, 0), (.r12, 0), (.r3, 0),
                      (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]
private def s1952 : Sys := mkSys .sARB [(.q, 5), (.l20, 0), (.q, 11), (.l20, 0), (.q, 27),
    (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0), (.q, 831),
      (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0), (.q, 53143),
        (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821), (.l20, 0),
          (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
                (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
                  (.q, 222894539591), (.l20, 0), (.q, 1337367237521), (.l20, 0),
                    (.q, 1783156316707), (.l20, 0), (.q, 3566312633428)] [(.r3, 0), (.p, 24),
                      (.r3, 0), (.r12, 0), (.r3, 0), (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0),
                        (.r12, 0), (.r3, 0), (.r2, 0)]
def s1956 : Sys := mkSys .sARB [(.l01, 0), (.q, 24), (.l20, 0), (.q, 5), (.l20, 0), (.q, 11),
    (.l20, 0), (.q, 27), (.l20, 0), (.q, 52), (.l20, 0), (.q, 308), (.l20, 0), (.q, 416), (.l20, 0),
      (.q, 831), (.l20, 0), (.q, 4977), (.l20, 0), (.q, 6643), (.l20, 0), (.q, 39853), (.l20, 0),
        (.q, 53143), (.l20, 0), (.q, 318849), (.l20, 0), (.q, 425139), (.l20, 0), (.q, 2550821),
          (.l20, 0), (.q, 3401103), (.l20, 0), (.q, 6802203), (.l20, 0), (.q, 40813203), (.l20, 0),
            (.q, 54417613), (.l20, 0), (.q, 326505669), (.l20, 0), (.q, 435340899), (.l20, 0),
              (.q, 2612045381), (.l20, 0), (.q, 3482727183), (.l20, 0), (.q, 20896363081),
                (.l20, 0), (.q, 27861817451), (.l20, 0), (.q, 167170904685), (.l20, 0),
                  (.q, 222894539591), (.l20, 0), (.q, 1337367237521), (.l20, 0),
                    (.q, 1783156316707), (.l20, 0), (.q, 3566312633428)] [(.p, 0), (.r3, 0),
                      (.r13, 5), (.r12, 0), (.r3, 0), (.r13, 0), (.r12, 0), (.r3, 0), (.r2, 0)]

private theorem reach_step {m n k : ℕ} {a b c : Sys}
    (h1 : iterWordMacro stepMacro m a = some b)
    (h2 : iterWordMacro stepMacro n b = some c)
    (hk : m + n = k) :
    iterWordMacro stepMacro k a = some c := by
  subst hk; rw [iterWordMacro_add, h1]; exact h2

theorem reach_s1 : iterWordMacro stepMacro 1 s0 = some s1 := rfl
theorem reach_s2 : iterWordMacro stepMacro 2 s0 = some s2 :=
  reach_step reach_s1 (rfl : iterWordMacro stepMacro 1 s1 = some s2) rfl
theorem reach_s3 : iterWordMacro stepMacro 3 s0 = some s3 :=
  reach_step reach_s2 (rfl : iterWordMacro stepMacro 1 s2 = some s3) rfl
theorem reach_s11 : iterWordMacro stepMacro 11 s0 = some s11 :=
  reach_step reach_s3 (rfl : iterWordMacro stepMacro 8 s3 = some s11) rfl
theorem reach_s12 : iterWordMacro stepMacro 12 s0 = some s12 :=
  reach_step reach_s11 (rfl : iterWordMacro stepMacro 1 s11 = some s12) rfl
private theorem reach_s16 : iterWordMacro stepMacro 16 s0 = some s16 :=
  reach_step reach_s12 (rfl : iterWordMacro stepMacro 4 s12 = some s16) rfl
theorem reach_s23 : iterWordMacro stepMacro 23 s0 = some s23 :=
  reach_step reach_s16 (rfl : iterWordMacro stepMacro 7 s16 = some s23) rfl
private theorem reach_s32 : iterWordMacro stepMacro 32 s0 = some s32 :=
  reach_step reach_s23 (rfl : iterWordMacro stepMacro 9 s23 = some s32) rfl
private theorem reach_s48 : iterWordMacro stepMacro 48 s0 = some s48 :=
  reach_step reach_s32 (rfl : iterWordMacro stepMacro 16 s32 = some s48) rfl
theorem reach_s64 : iterWordMacro stepMacro 64 s0 = some s64 :=
  reach_step reach_s48 (rfl : iterWordMacro stepMacro 16 s48 = some s64) rfl
theorem reach_s67 : iterWordMacro stepMacro 67 s0 = some s67 :=
  reach_step reach_s64 (rfl : iterWordMacro stepMacro 3 s64 = some s67) rfl
theorem reach_s68 : iterWordMacro stepMacro 68 s0 = some s68 :=
  reach_step reach_s67 (rfl : iterWordMacro stepMacro 1 s67 = some s68) rfl
theorem reach_s73 : iterWordMacro stepMacro 73 s0 = some s73 :=
  reach_step reach_s68 (rfl : iterWordMacro stepMacro 5 s68 = some s73) rfl
theorem reach_s74 : iterWordMacro stepMacro 74 s0 = some s74 :=
  reach_step reach_s73 (rfl : iterWordMacro stepMacro 1 s73 = some s74) rfl
private theorem reach_s80 : iterWordMacro stepMacro 80 s0 = some s80 :=
  reach_step reach_s74 (rfl : iterWordMacro stepMacro 6 s74 = some s80) rfl
theorem reach_s82 : iterWordMacro stepMacro 82 s0 = some s82 :=
  reach_step reach_s80 (rfl : iterWordMacro stepMacro 2 s80 = some s82) rfl
theorem reach_s83 : iterWordMacro stepMacro 83 s0 = some s83 :=
  reach_step reach_s82 (rfl : iterWordMacro stepMacro 1 s82 = some s83) rfl
private theorem reach_s96 : iterWordMacro stepMacro 96 s0 = some s96 :=
  reach_step reach_s83 (rfl : iterWordMacro stepMacro 13 s83 = some s96) rfl
private theorem reach_s112 : iterWordMacro stepMacro 112 s0 = some s112 :=
  reach_step reach_s96 (rfl : iterWordMacro stepMacro 16 s96 = some s112) rfl
private theorem reach_s128 : iterWordMacro stepMacro 128 s0 = some s128 :=
  reach_step reach_s112 (rfl : iterWordMacro stepMacro 16 s112 = some s128) rfl
private theorem reach_s144 : iterWordMacro stepMacro 144 s0 = some s144 :=
  reach_step reach_s128 (rfl : iterWordMacro stepMacro 16 s128 = some s144) rfl
private theorem reach_s160 : iterWordMacro stepMacro 160 s0 = some s160 :=
  reach_step reach_s144 (rfl : iterWordMacro stepMacro 16 s144 = some s160) rfl
private theorem reach_s176 : iterWordMacro stepMacro 176 s0 = some s176 :=
  reach_step reach_s160 (rfl : iterWordMacro stepMacro 16 s160 = some s176) rfl
private theorem reach_s192 : iterWordMacro stepMacro 192 s0 = some s192 :=
  reach_step reach_s176 (rfl : iterWordMacro stepMacro 16 s176 = some s192) rfl
private theorem reach_s208 : iterWordMacro stepMacro 208 s0 = some s208 :=
  reach_step reach_s192 (rfl : iterWordMacro stepMacro 16 s192 = some s208) rfl
private theorem reach_s224 : iterWordMacro stepMacro 224 s0 = some s224 :=
  reach_step reach_s208 (rfl : iterWordMacro stepMacro 16 s208 = some s224) rfl
private theorem reach_s240 : iterWordMacro stepMacro 240 s0 = some s240 :=
  reach_step reach_s224 (rfl : iterWordMacro stepMacro 16 s224 = some s240) rfl
private theorem reach_s256 : iterWordMacro stepMacro 256 s0 = some s256 :=
  reach_step reach_s240 (rfl : iterWordMacro stepMacro 16 s240 = some s256) rfl
private theorem reach_s272 : iterWordMacro stepMacro 272 s0 = some s272 :=
  reach_step reach_s256 (rfl : iterWordMacro stepMacro 16 s256 = some s272) rfl
private theorem reach_s288 : iterWordMacro stepMacro 288 s0 = some s288 :=
  reach_step reach_s272 (rfl : iterWordMacro stepMacro 16 s272 = some s288) rfl
private theorem reach_s304 : iterWordMacro stepMacro 304 s0 = some s304 :=
  reach_step reach_s288 (rfl : iterWordMacro stepMacro 16 s288 = some s304) rfl
private theorem reach_s320 : iterWordMacro stepMacro 320 s0 = some s320 :=
  reach_step reach_s304 (rfl : iterWordMacro stepMacro 16 s304 = some s320) rfl
private theorem reach_s336 : iterWordMacro stepMacro 336 s0 = some s336 :=
  reach_step reach_s320 (rfl : iterWordMacro stepMacro 16 s320 = some s336) rfl
private theorem reach_s352 : iterWordMacro stepMacro 352 s0 = some s352 :=
  reach_step reach_s336 (rfl : iterWordMacro stepMacro 16 s336 = some s352) rfl
private theorem reach_s368 : iterWordMacro stepMacro 368 s0 = some s368 :=
  reach_step reach_s352 (rfl : iterWordMacro stepMacro 16 s352 = some s368) rfl
private theorem reach_s384 : iterWordMacro stepMacro 384 s0 = some s384 :=
  reach_step reach_s368 (rfl : iterWordMacro stepMacro 16 s368 = some s384) rfl
private theorem reach_s400 : iterWordMacro stepMacro 400 s0 = some s400 :=
  reach_step reach_s384 (rfl : iterWordMacro stepMacro 16 s384 = some s400) rfl
private theorem reach_s416 : iterWordMacro stepMacro 416 s0 = some s416 :=
  reach_step reach_s400 (rfl : iterWordMacro stepMacro 16 s400 = some s416) rfl
private theorem reach_s432 : iterWordMacro stepMacro 432 s0 = some s432 :=
  reach_step reach_s416 (rfl : iterWordMacro stepMacro 16 s416 = some s432) rfl
private theorem reach_s448 : iterWordMacro stepMacro 448 s0 = some s448 :=
  reach_step reach_s432 (rfl : iterWordMacro stepMacro 16 s432 = some s448) rfl
private theorem reach_s464 : iterWordMacro stepMacro 464 s0 = some s464 :=
  reach_step reach_s448 (rfl : iterWordMacro stepMacro 16 s448 = some s464) rfl
private theorem reach_s480 : iterWordMacro stepMacro 480 s0 = some s480 :=
  reach_step reach_s464 (rfl : iterWordMacro stepMacro 16 s464 = some s480) rfl
private theorem reach_s496 : iterWordMacro stepMacro 496 s0 = some s496 :=
  reach_step reach_s480 (rfl : iterWordMacro stepMacro 16 s480 = some s496) rfl
private theorem reach_s512 : iterWordMacro stepMacro 512 s0 = some s512 :=
  reach_step reach_s496 (rfl : iterWordMacro stepMacro 16 s496 = some s512) rfl
private theorem reach_s528 : iterWordMacro stepMacro 528 s0 = some s528 :=
  reach_step reach_s512 (rfl : iterWordMacro stepMacro 16 s512 = some s528) rfl
private theorem reach_s544 : iterWordMacro stepMacro 544 s0 = some s544 :=
  reach_step reach_s528 (rfl : iterWordMacro stepMacro 16 s528 = some s544) rfl
private theorem reach_s560 : iterWordMacro stepMacro 560 s0 = some s560 :=
  reach_step reach_s544 (rfl : iterWordMacro stepMacro 16 s544 = some s560) rfl
private theorem reach_s576 : iterWordMacro stepMacro 576 s0 = some s576 :=
  reach_step reach_s560 (rfl : iterWordMacro stepMacro 16 s560 = some s576) rfl
private theorem reach_s592 : iterWordMacro stepMacro 592 s0 = some s592 :=
  reach_step reach_s576 (rfl : iterWordMacro stepMacro 16 s576 = some s592) rfl
private theorem reach_s608 : iterWordMacro stepMacro 608 s0 = some s608 :=
  reach_step reach_s592 (rfl : iterWordMacro stepMacro 16 s592 = some s608) rfl
private theorem reach_s624 : iterWordMacro stepMacro 624 s0 = some s624 :=
  reach_step reach_s608 (rfl : iterWordMacro stepMacro 16 s608 = some s624) rfl
private theorem reach_s640 : iterWordMacro stepMacro 640 s0 = some s640 :=
  reach_step reach_s624 (rfl : iterWordMacro stepMacro 16 s624 = some s640) rfl
private theorem reach_s656 : iterWordMacro stepMacro 656 s0 = some s656 :=
  reach_step reach_s640 (rfl : iterWordMacro stepMacro 16 s640 = some s656) rfl
private theorem reach_s672 : iterWordMacro stepMacro 672 s0 = some s672 :=
  reach_step reach_s656 (rfl : iterWordMacro stepMacro 16 s656 = some s672) rfl
private theorem reach_s688 : iterWordMacro stepMacro 688 s0 = some s688 :=
  reach_step reach_s672 (rfl : iterWordMacro stepMacro 16 s672 = some s688) rfl
private theorem reach_s704 : iterWordMacro stepMacro 704 s0 = some s704 :=
  reach_step reach_s688 (rfl : iterWordMacro stepMacro 16 s688 = some s704) rfl
private theorem reach_s720 : iterWordMacro stepMacro 720 s0 = some s720 :=
  reach_step reach_s704 (rfl : iterWordMacro stepMacro 16 s704 = some s720) rfl
private theorem reach_s736 : iterWordMacro stepMacro 736 s0 = some s736 :=
  reach_step reach_s720 (rfl : iterWordMacro stepMacro 16 s720 = some s736) rfl
private theorem reach_s752 : iterWordMacro stepMacro 752 s0 = some s752 :=
  reach_step reach_s736 (rfl : iterWordMacro stepMacro 16 s736 = some s752) rfl
private theorem reach_s768 : iterWordMacro stepMacro 768 s0 = some s768 :=
  reach_step reach_s752 (rfl : iterWordMacro stepMacro 16 s752 = some s768) rfl
private theorem reach_s784 : iterWordMacro stepMacro 784 s0 = some s784 :=
  reach_step reach_s768 (rfl : iterWordMacro stepMacro 16 s768 = some s784) rfl
private theorem reach_s800 : iterWordMacro stepMacro 800 s0 = some s800 :=
  reach_step reach_s784 (rfl : iterWordMacro stepMacro 16 s784 = some s800) rfl
private theorem reach_s816 : iterWordMacro stepMacro 816 s0 = some s816 :=
  reach_step reach_s800 (rfl : iterWordMacro stepMacro 16 s800 = some s816) rfl
private theorem reach_s832 : iterWordMacro stepMacro 832 s0 = some s832 :=
  reach_step reach_s816 (rfl : iterWordMacro stepMacro 16 s816 = some s832) rfl
private theorem reach_s848 : iterWordMacro stepMacro 848 s0 = some s848 :=
  reach_step reach_s832 (rfl : iterWordMacro stepMacro 16 s832 = some s848) rfl
private theorem reach_s864 : iterWordMacro stepMacro 864 s0 = some s864 :=
  reach_step reach_s848 (rfl : iterWordMacro stepMacro 16 s848 = some s864) rfl
private theorem reach_s880 : iterWordMacro stepMacro 880 s0 = some s880 :=
  reach_step reach_s864 (rfl : iterWordMacro stepMacro 16 s864 = some s880) rfl
private theorem reach_s896 : iterWordMacro stepMacro 896 s0 = some s896 :=
  reach_step reach_s880 (rfl : iterWordMacro stepMacro 16 s880 = some s896) rfl
private theorem reach_s912 : iterWordMacro stepMacro 912 s0 = some s912 :=
  reach_step reach_s896 (rfl : iterWordMacro stepMacro 16 s896 = some s912) rfl
private theorem reach_s928 : iterWordMacro stepMacro 928 s0 = some s928 :=
  reach_step reach_s912 (rfl : iterWordMacro stepMacro 16 s912 = some s928) rfl
private theorem reach_s944 : iterWordMacro stepMacro 944 s0 = some s944 :=
  reach_step reach_s928 (rfl : iterWordMacro stepMacro 16 s928 = some s944) rfl
private theorem reach_s960 : iterWordMacro stepMacro 960 s0 = some s960 :=
  reach_step reach_s944 (rfl : iterWordMacro stepMacro 16 s944 = some s960) rfl
private theorem reach_s976 : iterWordMacro stepMacro 976 s0 = some s976 :=
  reach_step reach_s960 (rfl : iterWordMacro stepMacro 16 s960 = some s976) rfl
private theorem reach_s992 : iterWordMacro stepMacro 992 s0 = some s992 :=
  reach_step reach_s976 (rfl : iterWordMacro stepMacro 16 s976 = some s992) rfl
private theorem reach_s1008 : iterWordMacro stepMacro 1008 s0 = some s1008 :=
  reach_step reach_s992 (rfl : iterWordMacro stepMacro 16 s992 = some s1008) rfl
private theorem reach_s1024 : iterWordMacro stepMacro 1024 s0 = some s1024 :=
  reach_step reach_s1008 (rfl : iterWordMacro stepMacro 16 s1008 = some s1024) rfl
private theorem reach_s1040 : iterWordMacro stepMacro 1040 s0 = some s1040 :=
  reach_step reach_s1024 (rfl : iterWordMacro stepMacro 16 s1024 = some s1040) rfl
private theorem reach_s1056 : iterWordMacro stepMacro 1056 s0 = some s1056 :=
  reach_step reach_s1040 (rfl : iterWordMacro stepMacro 16 s1040 = some s1056) rfl
private theorem reach_s1072 : iterWordMacro stepMacro 1072 s0 = some s1072 :=
  reach_step reach_s1056 (rfl : iterWordMacro stepMacro 16 s1056 = some s1072) rfl
private theorem reach_s1088 : iterWordMacro stepMacro 1088 s0 = some s1088 :=
  reach_step reach_s1072 (rfl : iterWordMacro stepMacro 16 s1072 = some s1088) rfl
private theorem reach_s1104 : iterWordMacro stepMacro 1104 s0 = some s1104 :=
  reach_step reach_s1088 (rfl : iterWordMacro stepMacro 16 s1088 = some s1104) rfl
private theorem reach_s1120 : iterWordMacro stepMacro 1120 s0 = some s1120 :=
  reach_step reach_s1104 (rfl : iterWordMacro stepMacro 16 s1104 = some s1120) rfl
private theorem reach_s1136 : iterWordMacro stepMacro 1136 s0 = some s1136 :=
  reach_step reach_s1120 (rfl : iterWordMacro stepMacro 16 s1120 = some s1136) rfl
private theorem reach_s1152 : iterWordMacro stepMacro 1152 s0 = some s1152 :=
  reach_step reach_s1136 (rfl : iterWordMacro stepMacro 16 s1136 = some s1152) rfl
private theorem reach_s1168 : iterWordMacro stepMacro 1168 s0 = some s1168 :=
  reach_step reach_s1152 (rfl : iterWordMacro stepMacro 16 s1152 = some s1168) rfl
private theorem reach_s1184 : iterWordMacro stepMacro 1184 s0 = some s1184 :=
  reach_step reach_s1168 (rfl : iterWordMacro stepMacro 16 s1168 = some s1184) rfl
private theorem reach_s1200 : iterWordMacro stepMacro 1200 s0 = some s1200 :=
  reach_step reach_s1184 (rfl : iterWordMacro stepMacro 16 s1184 = some s1200) rfl
private theorem reach_s1216 : iterWordMacro stepMacro 1216 s0 = some s1216 :=
  reach_step reach_s1200 (rfl : iterWordMacro stepMacro 16 s1200 = some s1216) rfl
private theorem reach_s1232 : iterWordMacro stepMacro 1232 s0 = some s1232 :=
  reach_step reach_s1216 (rfl : iterWordMacro stepMacro 16 s1216 = some s1232) rfl
private theorem reach_s1248 : iterWordMacro stepMacro 1248 s0 = some s1248 :=
  reach_step reach_s1232 (rfl : iterWordMacro stepMacro 16 s1232 = some s1248) rfl
private theorem reach_s1264 : iterWordMacro stepMacro 1264 s0 = some s1264 :=
  reach_step reach_s1248 (rfl : iterWordMacro stepMacro 16 s1248 = some s1264) rfl
private theorem reach_s1280 : iterWordMacro stepMacro 1280 s0 = some s1280 :=
  reach_step reach_s1264 (rfl : iterWordMacro stepMacro 16 s1264 = some s1280) rfl
private theorem reach_s1296 : iterWordMacro stepMacro 1296 s0 = some s1296 :=
  reach_step reach_s1280 (rfl : iterWordMacro stepMacro 16 s1280 = some s1296) rfl
private theorem reach_s1312 : iterWordMacro stepMacro 1312 s0 = some s1312 :=
  reach_step reach_s1296 (rfl : iterWordMacro stepMacro 16 s1296 = some s1312) rfl
private theorem reach_s1328 : iterWordMacro stepMacro 1328 s0 = some s1328 :=
  reach_step reach_s1312 (rfl : iterWordMacro stepMacro 16 s1312 = some s1328) rfl
private theorem reach_s1344 : iterWordMacro stepMacro 1344 s0 = some s1344 :=
  reach_step reach_s1328 (rfl : iterWordMacro stepMacro 16 s1328 = some s1344) rfl
private theorem reach_s1360 : iterWordMacro stepMacro 1360 s0 = some s1360 :=
  reach_step reach_s1344 (rfl : iterWordMacro stepMacro 16 s1344 = some s1360) rfl
private theorem reach_s1376 : iterWordMacro stepMacro 1376 s0 = some s1376 :=
  reach_step reach_s1360 (rfl : iterWordMacro stepMacro 16 s1360 = some s1376) rfl
private theorem reach_s1392 : iterWordMacro stepMacro 1392 s0 = some s1392 :=
  reach_step reach_s1376 (rfl : iterWordMacro stepMacro 16 s1376 = some s1392) rfl
private theorem reach_s1408 : iterWordMacro stepMacro 1408 s0 = some s1408 :=
  reach_step reach_s1392 (rfl : iterWordMacro stepMacro 16 s1392 = some s1408) rfl
private theorem reach_s1424 : iterWordMacro stepMacro 1424 s0 = some s1424 :=
  reach_step reach_s1408 (rfl : iterWordMacro stepMacro 16 s1408 = some s1424) rfl
private theorem reach_s1440 : iterWordMacro stepMacro 1440 s0 = some s1440 :=
  reach_step reach_s1424 (rfl : iterWordMacro stepMacro 16 s1424 = some s1440) rfl
private theorem reach_s1456 : iterWordMacro stepMacro 1456 s0 = some s1456 :=
  reach_step reach_s1440 (rfl : iterWordMacro stepMacro 16 s1440 = some s1456) rfl
private theorem reach_s1472 : iterWordMacro stepMacro 1472 s0 = some s1472 :=
  reach_step reach_s1456 (rfl : iterWordMacro stepMacro 16 s1456 = some s1472) rfl
private theorem reach_s1488 : iterWordMacro stepMacro 1488 s0 = some s1488 :=
  reach_step reach_s1472 (rfl : iterWordMacro stepMacro 16 s1472 = some s1488) rfl
private theorem reach_s1504 : iterWordMacro stepMacro 1504 s0 = some s1504 :=
  reach_step reach_s1488 (rfl : iterWordMacro stepMacro 16 s1488 = some s1504) rfl
private theorem reach_s1520 : iterWordMacro stepMacro 1520 s0 = some s1520 :=
  reach_step reach_s1504 (rfl : iterWordMacro stepMacro 16 s1504 = some s1520) rfl
private theorem reach_s1536 : iterWordMacro stepMacro 1536 s0 = some s1536 :=
  reach_step reach_s1520 (rfl : iterWordMacro stepMacro 16 s1520 = some s1536) rfl
private theorem reach_s1552 : iterWordMacro stepMacro 1552 s0 = some s1552 :=
  reach_step reach_s1536 (rfl : iterWordMacro stepMacro 16 s1536 = some s1552) rfl
private theorem reach_s1568 : iterWordMacro stepMacro 1568 s0 = some s1568 :=
  reach_step reach_s1552 (rfl : iterWordMacro stepMacro 16 s1552 = some s1568) rfl
private theorem reach_s1584 : iterWordMacro stepMacro 1584 s0 = some s1584 :=
  reach_step reach_s1568 (rfl : iterWordMacro stepMacro 16 s1568 = some s1584) rfl
private theorem reach_s1600 : iterWordMacro stepMacro 1600 s0 = some s1600 :=
  reach_step reach_s1584 (rfl : iterWordMacro stepMacro 16 s1584 = some s1600) rfl
private theorem reach_s1616 : iterWordMacro stepMacro 1616 s0 = some s1616 :=
  reach_step reach_s1600 (rfl : iterWordMacro stepMacro 16 s1600 = some s1616) rfl
private theorem reach_s1632 : iterWordMacro stepMacro 1632 s0 = some s1632 :=
  reach_step reach_s1616 (rfl : iterWordMacro stepMacro 16 s1616 = some s1632) rfl
private theorem reach_s1648 : iterWordMacro stepMacro 1648 s0 = some s1648 :=
  reach_step reach_s1632 (rfl : iterWordMacro stepMacro 16 s1632 = some s1648) rfl
private theorem reach_s1664 : iterWordMacro stepMacro 1664 s0 = some s1664 :=
  reach_step reach_s1648 (rfl : iterWordMacro stepMacro 16 s1648 = some s1664) rfl
private theorem reach_s1680 : iterWordMacro stepMacro 1680 s0 = some s1680 :=
  reach_step reach_s1664 (rfl : iterWordMacro stepMacro 16 s1664 = some s1680) rfl
private theorem reach_s1696 : iterWordMacro stepMacro 1696 s0 = some s1696 :=
  reach_step reach_s1680 (rfl : iterWordMacro stepMacro 16 s1680 = some s1696) rfl
private theorem reach_s1712 : iterWordMacro stepMacro 1712 s0 = some s1712 :=
  reach_step reach_s1696 (rfl : iterWordMacro stepMacro 16 s1696 = some s1712) rfl
private theorem reach_s1728 : iterWordMacro stepMacro 1728 s0 = some s1728 :=
  reach_step reach_s1712 (rfl : iterWordMacro stepMacro 16 s1712 = some s1728) rfl
private theorem reach_s1744 : iterWordMacro stepMacro 1744 s0 = some s1744 :=
  reach_step reach_s1728 (rfl : iterWordMacro stepMacro 16 s1728 = some s1744) rfl
private theorem reach_s1760 : iterWordMacro stepMacro 1760 s0 = some s1760 :=
  reach_step reach_s1744 (rfl : iterWordMacro stepMacro 16 s1744 = some s1760) rfl
private theorem reach_s1776 : iterWordMacro stepMacro 1776 s0 = some s1776 :=
  reach_step reach_s1760 (rfl : iterWordMacro stepMacro 16 s1760 = some s1776) rfl
private theorem reach_s1792 : iterWordMacro stepMacro 1792 s0 = some s1792 :=
  reach_step reach_s1776 (rfl : iterWordMacro stepMacro 16 s1776 = some s1792) rfl
private theorem reach_s1808 : iterWordMacro stepMacro 1808 s0 = some s1808 :=
  reach_step reach_s1792 (rfl : iterWordMacro stepMacro 16 s1792 = some s1808) rfl
private theorem reach_s1824 : iterWordMacro stepMacro 1824 s0 = some s1824 :=
  reach_step reach_s1808 (rfl : iterWordMacro stepMacro 16 s1808 = some s1824) rfl
private theorem reach_s1840 : iterWordMacro stepMacro 1840 s0 = some s1840 :=
  reach_step reach_s1824 (rfl : iterWordMacro stepMacro 16 s1824 = some s1840) rfl
private theorem reach_s1856 : iterWordMacro stepMacro 1856 s0 = some s1856 :=
  reach_step reach_s1840 (rfl : iterWordMacro stepMacro 16 s1840 = some s1856) rfl
private theorem reach_s1872 : iterWordMacro stepMacro 1872 s0 = some s1872 :=
  reach_step reach_s1856 (rfl : iterWordMacro stepMacro 16 s1856 = some s1872) rfl
private theorem reach_s1888 : iterWordMacro stepMacro 1888 s0 = some s1888 :=
  reach_step reach_s1872 (rfl : iterWordMacro stepMacro 16 s1872 = some s1888) rfl
private theorem reach_s1904 : iterWordMacro stepMacro 1904 s0 = some s1904 :=
  reach_step reach_s1888 (rfl : iterWordMacro stepMacro 16 s1888 = some s1904) rfl
private theorem reach_s1920 : iterWordMacro stepMacro 1920 s0 = some s1920 :=
  reach_step reach_s1904 (rfl : iterWordMacro stepMacro 16 s1904 = some s1920) rfl
private theorem reach_s1936 : iterWordMacro stepMacro 1936 s0 = some s1936 :=
  reach_step reach_s1920 (rfl : iterWordMacro stepMacro 16 s1920 = some s1936) rfl
private theorem reach_s1952 : iterWordMacro stepMacro 1952 s0 = some s1952 :=
  reach_step reach_s1936 (rfl : iterWordMacro stepMacro 16 s1936 = some s1952) rfl
theorem reach_s1956 : iterWordMacro stepMacro 1956 s0 = some s1956 :=
  reach_step reach_s1952 (rfl : iterWordMacro stepMacro 4 s1952 = some s1956) rfl

theorem step_s67 : stepMacro s67 = some s68 := rfl
theorem step_s73 : stepMacro s73 = some s74 := rfl
theorem step_s82 : stepMacro s82 = some s83 := rfl

end BusyBeaver.M_1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RCHHH
