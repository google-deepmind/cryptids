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
# Busy Beaver Holdout `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD`

Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
`1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD

/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)


private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  fin_cases q <;> fin_cases s <;> rfl

open BusyBeaver.WordRunStack BusyBeaver.WordRunReduction


private inductive WordMode where
  | mB0
  | mER
  | mDR
  deriving DecidableEq

private inductive TokL where
  | L1
  | Z01
  | Z000
  | Z0011
  deriving DecidableEq

private inductive TokR where
  | R1
  | R01
  deriving DecidableEq

private def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L1 => [1]
    | .Z01 => [0, 1]
    | .Z000 => [0, 0, 0]
    | .Z0011 => [0, 0, 1, 1]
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
  stride
    | .R1 => 1
    | .R01 => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

private abbrev Sys := WordSysState WordMode TokL TokR 0 0

private abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

private def qMode : WordMode → Fin 6
  | .mB0 => 1
  | .mER => 4
  | .mDR => 3

private def vL : WordMode → HalfTapeView (Fin 2) := fun _ => .id []

private def vR : WordMode → HalfTapeView (Fin 2)
  | .mB0 => .id [0]
  | .mER => .id [1]
  | .mDR => .id []

private def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  (applyView (vL s.mode) (encHalf specL s.regsL s.L)) {{qMode s.mode}}>
    (applyView (vR s.mode) (encHalf specR s.regsR s.R))

private theorem fin0_eq (r : Fin 0 → ℕ) : r = Fin.elim0 := funext fun i => i.elim0
private abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encHalf specL Fin.elim0 L
private abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encHalf specR Fin.elim0 R

private theorem evalCfg_mk (m : WordMode) (rL rR : Fin 0 → ℕ)
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalCfg ⟨m, rL, rR, L, R⟩ =
      (applyView (vL m) (eL L)) {{qMode m}}> (applyView (vR m) (eR R)) := by
  rw [fin0_eq rL, fin0_eq rR]; rfl

private theorem zero_cons_default : ([0] : List (Fin 2)) +> (default : ListBlank (Fin 2))
    = default := by
  ext n; cases n <;> rfl

private theorem eL_f {t : TokL} (d : ℕ) (L : List (TokL × ℕ)) (ht : specL.stride t
    = 0 := by decide) :
    eL ((t, d) :: L) = specL.word t +> eL L := by
  rw [eL, encHalf_cons, ht, Nat.zero_mul]; cases t <;> first | contradiction | rfl

private theorem eR_f {t : TokR} (d : ℕ) (R : List (TokR × ℕ)) (ht : specR.stride t
    = 0 := by decide) :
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

private theorem eL_l1_succ (d : ℕ) (L : List (TokL × ℕ)) :
    eL ((.L1, d + 1) :: L) = [1] +> eL ((.L1, d) :: L) := by
  rw [eL_L1 (d + 1), eL_L1 d, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split,
    append_assoc_blank]
  rfl

private theorem eR_r1_succ (d : ℕ) (R : List (TokR × ℕ)) :
    eR ((.R1, d + 1) :: R) = [1] +> eR ((.R1, d) :: R) := by
  rw [eR_R1 (d + 1), eR_R1 d, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_split,
    append_assoc_blank]
  rfl

private abbrev pushL1 (k : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .L1 k L
private abbrev pushR1 (k : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .R1 k R

private theorem eL_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushL1 n L) = (([1] : List (Fin 2)) ^ (n + 1)) +> eL L :=
  encHalf_pushRun specL rfl rfl Fin.elim0 n L

private theorem eR_pushR1 (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushR1 n R) = (([1] : List (Fin 2)) ^ (n + 1)) +> eR R :=
  encHalf_pushRun specR rfl rfl Fin.elim0 n R

private theorem fblL :
    (∀ d, frameBitLen specL (.L1, d) = d + 1) ∧
    (∀ d, frameBitLen specL (.Z01, d) = 2) ∧
    (∀ d, frameBitLen specL (.Z000, d) = 3) ∧
    (∀ d, frameBitLen specL (.Z0011, d) = 4) :=
  ⟨fun d => by simp [frameBitLen, specL],
   fun d => by simp [frameBitLen, specL],
   fun d => by simp [frameBitLen, specL],
   fun d => by simp [frameBitLen, specL]⟩

private theorem fblR :
    (∀ d, frameBitLen specR (.R1, d) = d + 1) ∧
    (∀ d, frameBitLen specR (.R01, d) = 2) :=
  ⟨fun d => by simp [frameBitLen, specR],
   fun d => by simp [frameBitLen, specR]⟩

private theorem stackBitLen_pushL1 (n : ℕ) (L : List (TokL × ℕ)) :
    stackBitLen specL (pushL1 n L) = (n + 1) + stackBitLen specL L := by
  have h := stackBitLen_pushRun_eq specL (t := .L1) rfl rfl n L
  change stackBitLen specL (pushL1 n L) = 1 * (n + 1) + stackBitLen specL L at h
  omega

private theorem stackBitLen_pushR1 (n : ℕ) (R : List (TokR × ℕ)) :
    stackBitLen specR (pushR1 n R) = (n + 1) + stackBitLen specR R := by
  have h := stackBitLen_pushRun_eq specR (t := .R1) rfl rfl n R
  change stackBitLen specR (pushR1 n R) = 1 * (n + 1) + stackBitLen specR R at h
  omega

private def bL0 (q : Fin 31) : Fin 31 :=
  match q.val with
  | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 0 | 4 => 6 | 5 => 8 | 6 => 10 | 7 => 12 | 8 => 0 | 9 => 14
  | 10 => 10 | 11 => 17 | 12 => 0 | 13 => 18 | 14 => 20 | 15 => 21 | 16 => 23 | 17 => 0 | 18 => 0
  | 19 => 25 | 20 => 20 | 21 => 27 | 22 => 21 | 23 => 0 | 24 => 28 | 25 => 0 | 26 => 6 | 27 => 27
  | 28 => 0 | 29 => 12 | 30 => 0 | _ => 0
private def bL1 (q : Fin 31) : Fin 31 :=
  match q.val with
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 9 | 6 => 11 | 7 => 4 | 8 => 13 | 9 => 15
  | 10 => 16 | 11 => 9 | 12 => 5 | 13 => 19 | 14 => 11 | 15 => 22 | 16 => 4 | 17 => 13 | 18 => 24
  | 19 => 26 | 20 => 16 | 21 => 11 | 22 => 15 | 23 => 5 | 24 => 0 | 25 => 5 | 26 => 29 | 27 => 16
  | 28 => 30 | 29 => 26 | 30 => 0 | _ => 0
private def pZL (q : Fin 31) : Fin 31 := if q = 1 then 1 else bL0 q

private def bR0 (q : Fin 21) : Fin 21 :=
  match q.val with
  | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 0 | 4 => 6 | 5 => 8 | 6 => 0 | 7 => 10 | 8 => 0 | 9 => 0
  | 10 => 0 | 11 => 14 | 12 => 15 | 13 => 17 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => 0 | 18 => 0
  | 19 => 20 | 20 => 0 | _ => 0
private def bR1 (q : Fin 21) : Fin 21 :=
  match q.val with
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 9 | 6 => 5 | 7 => 11 | 8 => 5 | 9 => 12
  | 10 => 13 | 11 => 7 | 12 => 16 | 13 => 18 | 14 => 5 | 15 => 13 | 16 => 12 | 17 => 5 | 18 => 19
  | 19 => 16 | 20 => 13 | _ => 0
private def pZR (q : Fin 21) : Fin 21 := if q = 1 then 1 else bR0 q

private def iterB1L : ℕ → Fin 31 → Fin 31
  | 0, q => bL1 q
  | d + 1, q => bL1 (iterB1L d q)

private def dfaL : List (TokL × ℕ) → Fin 31
  | [] => 1
  | (.L1, d) :: rest => iterB1L d (dfaL rest)
  | (.Z01, _) :: rest => bL0 (bL1 (dfaL rest))
  | (.Z0011, _) :: rest => bL0 (bL0 (bL1 (bL1 (dfaL rest))))
  | (.Z000, _) :: rest => bL0 (bL0 (bL0 (dfaL rest)))

private def iterB1R : ℕ → Fin 21 → Fin 21
  | 0, q => bR1 q
  | d + 1, q => bR1 (iterB1R d q)

private def dfaR : List (TokR × ℕ) → Fin 21
  | [] => 1
  | (.R1, d) :: rest => iterB1R d (dfaR rest)
  | (.R01, _) :: rest => bR0 (bR1 (dfaR rest))

private def validTuple : WordMode → Fin 31 → Fin 21 → Bool
  | .mB0, ql, qr =>
      match ql.val, qr.val with
      | 1, 8 => true | 1, 9 => true | 1, 15 => true | 1, 16 => true | 1, 17 => true | 1, 18 => true
      | 1, 20 => true | 2, 3 => true | 2, 8 => true | 2, 9 => true | 2, 10 => true | 2, 14 => true
      | 2, 15 => true | 2, 16 => true | 2, 17 => true | 2, 18 => true | 2, 20 => true | 3, 4 => true
      | 3, 9 => true | 3, 16 => true | 3, 18 => true | 4, 8 => true | 4, 9 => true | 4, 10 => true
      | 4, 14 => true | 4, 15 => true | 4, 16 => true | 4, 17 => true | 4, 18 => true
      | 4, 20 => true | 5, 1 => true | 5, 3 => true | 5, 4 => true | 5, 6 => true | 5, 7 => true
      | 5, 8 => true | 5, 9 => true | 5, 10 => true | 5, 11 => true | 5, 14 => true | 5, 15 => true
      | 5, 16 => true | 5, 17 => true | 5, 18 => true | 5, 20 => true | 6, 4 => true | 6, 8 => true
      | 6, 9 => true | 6, 15 => true | 6, 16 => true | 6, 17 => true | 6, 18 => true | 6, 20 => true
      | 7, 3 => true | 7, 8 => true | 7, 9 => true | 7, 10 => true | 7, 14 => true | 7, 15 => true
      | 7, 16 => true | 7, 17 => true | 7, 18 => true | 7, 20 => true | 8, 4 => true | 8, 9 => true
      | 8, 16 => true | 8, 18 => true | 9, 1 => true | 9, 8 => true | 9, 9 => true | 9, 10 => true
      | 9, 14 => true | 9, 15 => true | 9, 16 => true | 9, 17 => true | 9, 18 => true
      | 9, 20 => true | 10, 8 => true | 10, 9 => true | 10, 15 => true | 10, 16 => true
      | 10, 17 => true | 10, 18 => true | 10, 20 => true | 11, 3 => true | 11, 4 => true
      | 11, 7 => true | 11, 8 => true | 11, 9 => true | 11, 10 => true | 11, 11 => true
      | 11, 14 => true | 11, 15 => true | 11, 16 => true | 11, 17 => true | 11, 18 => true
      | 11, 20 => true | 12, 4 => true | 12, 9 => true | 12, 16 => true | 12, 18 => true
      | 13, 1 => true | 13, 3 => true | 13, 4 => true | 13, 6 => true | 13, 7 => true
      | 13, 8 => true | 13, 9 => true | 13, 10 => true | 13, 11 => true | 13, 14 => true
      | 13, 15 => true | 13, 16 => true | 13, 17 => true | 13, 18 => true | 13, 20 => true
      | 14, 4 => true | 14, 8 => true | 14, 9 => true | 14, 15 => true | 14, 16 => true
      | 14, 17 => true | 14, 18 => true | 14, 20 => true | 15, 1 => true | 15, 2 => true
      | 15, 4 => true | 15, 7 => true | 15, 8 => true | 15, 9 => true | 15, 10 => true
      | 15, 11 => true | 15, 14 => true | 15, 15 => true | 15, 16 => true | 15, 17 => true
      | 15, 18 => true | 15, 20 => true | 16, 3 => true | 16, 8 => true | 16, 9 => true
      | 16, 10 => true | 16, 14 => true | 16, 15 => true | 16, 16 => true | 16, 17 => true
      | 16, 18 => true | 16, 20 => true | 17, 4 => true | 17, 9 => true | 17, 16 => true
      | 17, 18 => true | 19, 1 => true | 19, 3 => true | 19, 8 => true | 19, 9 => true
      | 19, 10 => true | 19, 14 => true | 19, 15 => true | 19, 16 => true | 19, 17 => true
      | 19, 18 => true | 19, 20 => true | 20, 8 => true | 20, 9 => true | 20, 15 => true
      | 20, 16 => true | 20, 17 => true | 20, 18 => true | 20, 20 => true | 21, 4 => true
      | 21, 8 => true | 21, 9 => true | 21, 15 => true | 21, 16 => true | 21, 17 => true
      | 21, 18 => true | 21, 20 => true | 22, 8 => true | 22, 9 => true | 22, 10 => true
      | 22, 14 => true | 22, 15 => true | 22, 16 => true | 22, 17 => true | 22, 18 => true
      | 22, 20 => true | 23, 4 => true | 23, 9 => true | 23, 16 => true | 23, 18 => true
      | 24, 3 => true | 24, 8 => true | 24, 10 => true | 24, 15 => true | 24, 17 => true
      | 24, 20 => true | 25, 4 => true | 25, 9 => true | 25, 16 => true | 25, 18 => true
      | 26, 1 => true | 26, 2 => true | 26, 4 => true | 26, 7 => true | 26, 8 => true
      | 26, 9 => true | 26, 10 => true | 26, 11 => true | 26, 14 => true | 26, 15 => true
      | 26, 16 => true | 26, 17 => true | 26, 18 => true | 26, 20 => true | 27, 8 => true
      | 27, 9 => true | 27, 15 => true | 27, 16 => true | 27, 17 => true | 27, 18 => true
      | 27, 20 => true | 29, 3 => true | 29, 8 => true | 29, 9 => true | 29, 10 => true
      | 29, 14 => true | 29, 15 => true | 29, 16 => true | 29, 17 => true | 29, 18 => true
      | 29, 20 => true | 30, 3 => true | 30, 8 => true | 30, 10 => true | 30, 15 => true
      | 30, 17 => true | 30, 20 => true | _, _ => false
  | .mER, ql, qr =>
      match ql.val, qr.val with
      | 1, 13 => true | 3, 13 => true | 6, 1 => true | 6, 2 => true | 6, 4 => true | 6, 5 => true
      | 6, 7 => true | 6, 11 => true | 6, 12 => true | 6, 13 => true | 6, 19 => true | 8, 13 => true
      | 10, 2 => true | 10, 4 => true | 10, 5 => true | 10, 7 => true | 10, 9 => true
      | 10, 11 => true | 10, 12 => true | 10, 13 => true | 10, 16 => true | 10, 18 => true
      | 10, 19 => true | 12, 13 => true | 14, 5 => true | 14, 12 => true | 14, 13 => true
      | 14, 19 => true | 17, 13 => true | 18, 13 => true | 20, 5 => true | 20, 9 => true
      | 20, 12 => true | 20, 13 => true | 20, 16 => true | 20, 18 => true | 20, 19 => true
      | 21, 1 => true | 21, 2 => true | 21, 4 => true | 21, 5 => true | 21, 7 => true
      | 21, 11 => true | 21, 12 => true | 21, 13 => true | 21, 19 => true | 23, 13 => true
      | 25, 13 => true | 27, 2 => true | 27, 4 => true | 27, 5 => true | 27, 7 => true
      | 27, 9 => true | 27, 11 => true | 27, 12 => true | 27, 13 => true | 27, 16 => true
      | 27, 18 => true | 27, 19 => true | _, _ => false
  | .mDR, ql, qr =>
      match ql.val, qr.val with
      | 3, 10 => true | 3, 15 => true | 3, 20 => true | 8, 10 => true | 8, 15 => true
      | 8, 20 => true | 17, 1 => true | 17, 3 => true | 17, 6 => true | 17, 8 => true
      | 17, 10 => true | 17, 14 => true | 17, 15 => true | 17, 17 => true | 17, 20 => true
      | 18, 10 => true | 18, 15 => true | 18, 20 => true | 23, 1 => true | 23, 3 => true
      | 23, 6 => true | 23, 8 => true | 23, 10 => true | 23, 14 => true | 23, 15 => true
      | 23, 17 => true | 23, 20 => true | 28, 10 => true | 28, 15 => true | 28, 20 => true
      | _, _ => false

private def ValidState (s : Sys) : Prop :=
  MergedRunFrames specL s.L ∧ MergedRunFrames specR s.R ∧
  validTuple s.mode (dfaL s.L) (dfaR s.R) = true
private theorem iterB1L_add (d : ℕ) : ∀ (k : ℕ) (q : Fin 31),
    iterB1L (d + k + 1) q = iterB1L k (iterB1L d q)
  | 0, q => by rw [Nat.add_zero]; rfl
  | k + 1, q => by
      rw [show d + (k + 1) + 1 = (d + k + 1) + 1 by omega, iterB1L, iterB1L_add d k q]; rfl

private theorem dfaL_pushL1 (k : ℕ) (L : List (TokL × ℕ)) :
    dfaL (pushL1 k L) = iterB1L k (dfaL L) := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      dsimp only [pushL1, pushRun]
      split_ifs with h
      · subst h; exact iterB1L_add d k (dfaL rest)
      · rfl

private theorem iterB1R_add (d : ℕ) : ∀ (k : ℕ) (q : Fin 21),
    iterB1R (d + k + 1) q = iterB1R k (iterB1R d q)
  | 0, q => by rw [Nat.add_zero]; rfl
  | k + 1, q => by
      rw [show d + (k + 1) + 1 = (d + k + 1) + 1 by omega, iterB1R, iterB1R_add d k q]; rfl

private theorem dfaR_pushR1 (k : ℕ) (R : List (TokR × ℕ)) :
    dfaR (pushR1 k R) = iterB1R k (dfaR R) := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      dsimp only [pushR1, pushRun]
      split_ifs with h
      · subst h; exact iterB1R_add d k (dfaR rest)
      · rfl

private theorem iterB1L_zero : ∀ d : ℕ, iterB1L d 0 = 0
  | 0 => rfl
  | d + 1 => by rw [iterB1L, iterB1L_zero d]; rfl

private theorem dfaL_zero_step : ∀ (f : TokL × ℕ) (rest : List (TokL × ℕ)),
    dfaL (f :: rest) ≠ 0 → dfaL rest ≠ 0
  | (.L1, d), rest, h, hr => h (by rw [dfaL, hr, iterB1L_zero])
  | (.Z01, _), rest, h, hr => h (by rw [dfaL, hr]; rfl)
  | (.Z0011, _), rest, h, hr => h (by rw [dfaL, hr]; rfl)
  | (.Z000, _), rest, h, hr => h (by rw [dfaL, hr]; rfl)

private theorem valid_dfaL_nz : ∀ (m : WordMode) (ql : Fin 31) (qr : Fin 21),
    validTuple m ql qr = true → ql ≠ 0 := fun m => by cases m <;> decide

private theorem anchoredL_of_dfa : ∀ {L : List (TokL × ℕ)}, dfaL L ≠ 0 → AnchoredFrames specL L
  | [], _ => trivial
  | [(t, d)], h => by
      cases t with
      | L1 | Z01 | Z0011 => exact Or.inl ⟨1, by decide, by decide⟩
      | Z000 => exact absurd rfl h
  | f₁ :: f₂ :: rest, h => @anchoredL_of_dfa (f₂ :: rest) (dfaL_zero_step f₁ (f₂ :: rest) h)

private theorem anchoredR_all (R : List (TokR × ℕ)) : AnchoredFrames specR R :=
  anchoredFrames_of_all_nonzero specR (fun t => by cases t <;> exact ⟨1, by decide, by decide⟩) R

private def NotHeadL1 : List (TokL × ℕ) → Prop
  | (.L1, _) :: _ => False
  | _ => True

private theorem notHeadL1_of_mrgL {d : ℕ} {rest : List (TokL × ℕ)}
    (hm : MergedRunFrames specL ((.L1, d) :: rest)) : NotHeadL1 rest := by
  cases rest with
  | nil => trivial
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | L1 => exact hm.2.1 (by decide) rfl
      | Z01 | Z0011 | Z000 => trivial

private theorem dfaL_notHeadL1_shape : ∀ {L : List (TokL × ℕ)},
    NotHeadL1 L → dfaL L = 1 ∨ ∃ u : Fin 31, dfaL L = bL0 u
  | [], _ => Or.inl rfl
  | (.L1, _) :: _, h => False.elim h
  | (.Z01, _) :: rest, _ => Or.inr ⟨bL1 (dfaL rest), rfl⟩
  | (.Z0011, _) :: rest, _ => Or.inr ⟨bL0 (bL1 (bL1 (dfaL rest))), rfl⟩
  | (.Z000, _) :: rest, _ => Or.inr ⟨bL0 (bL0 (dfaL rest)), rfl⟩

private def NotHeadR1 : List (TokR × ℕ) → Prop
  | (.R1, _) :: _ => False
  | _ => True

private theorem notHeadR1_of_mrgR {d : ℕ} {rest : List (TokR × ℕ)}
    (hm : MergedRunFrames specR ((.R1, d) :: rest)) : NotHeadR1 rest := by
  cases rest with
  | nil => trivial
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | R1 => exact hm.2.1 (by decide) rfl
      | R01 => trivial

private theorem dfaR_notHeadR1_shape : ∀ {R : List (TokR × ℕ)},
    NotHeadR1 R → dfaR R = 1 ∨ ∃ u : Fin 21, dfaR R = bR0 u
  | [], _ => Or.inl rfl
  | (.R1, _) :: _, h => False.elim h
  | (.R01, _) :: rest, _ => Or.inr ⟨bR1 (dfaR rest), rfl⟩

private theorem dfa_basic_props :
    (∀ q : Fin 31, bL0 q ≠ 1 ∧ bL1 q ≠ 1) ∧
    (∀ r : Fin 21, bR1 r ≠ 1 ∧ pZR (bR0 (bR1 r)) = 0) ∧
    (pZL (bL0 (bL1 1)) = 0 ∧ ∀ u : Fin 31, pZL (bL0 (bL1 (bL0 u))) = 0) ∧
    (∀ q : Fin 31, pZL (bL0 (bL0 (bL0 q))) ≠ 0 →
      q ≠ 1 ∧ pZL q ≠ 0 ∧ bL0 (bL0 (bL0 (pZL q))) = pZL (bL0 (bL0 (bL0 q)))) ∧
    (bL0 (bL0 (bL0 (bL1 1))) = 0 ∧ ∀ u : Fin 31, bL0 (bL0 (bL0 (bL1 (bL0 u)))) = 0) := by decide

private def pushZeroL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L1, 0) :: rest => (.Z01, 0) :: rest
  | (.L1, d + 1) :: rest => (.Z01, 0) :: (.L1, d) :: rest
  | (.Z01, _) :: (.L1, 0) :: r2 => (.Z0011, 0) :: r2
  | (.Z01, _) :: (.L1, d2 + 1) :: r2 => (.Z0011, 0) :: (.L1, d2) :: r2
  | (.Z01, _) :: rest => rest
  | (.Z0011, _) :: rest => (.Z000, 0) :: pushL1 1 rest
  | (.Z000, _) :: rest => (.Z000, 0) :: pushZeroL rest

private theorem pZL_of_bL0 (q : Fin 31) : pZL (bL0 q) = bL0 (bL0 q) :=
  ite_eq_right (dfa_basic_props.1 q).1

private theorem pZL_of_bL1 (q : Fin 31) : pZL (bL1 q) = bL0 (bL1 q) :=
  ite_eq_right (dfa_basic_props.1 q).2

private theorem pushZeroL_props : ∀ {L : List (TokL × ℕ)},
    MergedRunFrames specL L → pZL (dfaL L) ≠ 0 →
    MergedRunFrames specL (pushZeroL L) ∧
    dfaL (pushZeroL L) = pZL (dfaL L) ∧
    eL (pushZeroL L) = [0] +> eL L ∧
    (L ≠ [] → pushZeroL L ≠ [] ∧ stackBitLen specL L + 1 ≤ stackBitLen specL (pushZeroL L))
  | [], _, _ => ⟨trivial, rfl, zero_cons_default.symm, fun h => absurd rfl h⟩
  | (.L1, 0) :: rest, hm, _ =>
      ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail hm), (pZL_of_bL1 _).symm,
       by rw [pushZeroL, eL_f, eL_L1]; rfl,
       fun _ => ⟨(fun h => nomatch h), by
         dsimp only [pushZeroL]
         rw [stackBitLen, fblL.1, stackBitLen, fblL.2.1]; omega⟩⟩
  | (.L1, d + 1) :: rest, hm, _ =>
      ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_decrement (by decide) hm),
        (pZL_of_bL1 _).symm,
       by rw [pushZeroL, eL_f, eL_l1_succ]; rfl,
       fun _ => ⟨(fun h => nomatch h), by
         dsimp only [pushZeroL]
         rw [stackBitLen, fblL.1, stackBitLen, fblL.2.1, stackBitLen, fblL.1]; omega⟩⟩
  | (.Z01, _) :: [], _, hpz => False.elim (hpz dfa_basic_props.2.2.1.1)
  | (.Z01, d1) :: (.L1, 0) :: r2, hm, _ =>
      ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail (mergedRunFrames_tail hm)),
       (pZL_of_bL0 _).symm,
       by rw [pushZeroL, eL_f 0 r2, eL_f d1 ((.L1, 0) :: r2), eL_L1 0 r2]; rfl,
       fun _ => ⟨(fun h => nomatch h), by dsimp only [pushZeroL]; rw [stackBitLen, fblL.2.1,
         stackBitLen, fblL.1, stackBitLen, fblL.2.2.2]; omega⟩⟩
  | (.Z01, d1) :: (.L1, d2 + 1) :: r2, hm, _ =>
      ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_decrement (by decide)
        (mergedRunFrames_tail hm)),
       (pZL_of_bL0 _).symm,
       by
         rw [pushZeroL, eL_f 0 ((.L1, d2) :: r2), eL_f d1 ((.L1, d2 + 1) :: r2),
           eL_l1_succ d2 r2]
         rfl,
       fun _ => ⟨(fun h => nomatch h), by dsimp only [pushZeroL]; rw [stackBitLen, fblL.2.1,
         stackBitLen, fblL.1, stackBitLen, fblL.2.2.2, stackBitLen, fblL.1]; omega⟩⟩
  | (.Z01, _) :: (.Z01, _) :: r2, _, hpz => False.elim (hpz (dfa_basic_props.2.2.1.2 _))
  | (.Z01, _) :: (.Z0011, _) :: r2, _, hpz => False.elim (hpz (dfa_basic_props.2.2.1.2 _))
  | (.Z01, _) :: (.Z000, _) :: r2, _, hpz => False.elim (hpz (dfa_basic_props.2.2.1.2 _))
  | (.Z0011, d1) :: rest, hm, _ => by
      refine ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_pushRun (by decide) 1
        (mergedRunFrames_tail hm)),
        ?_, by rw [pushZeroL, eL_f 0 (pushL1 1 rest), eL_pushL1, eL_f d1 rest]; rfl,
        fun _ => ⟨(fun h => nomatch h), ?_⟩⟩
      · dsimp only [pushZeroL, dfaL]; rw [dfaL_pushL1]; exact (pZL_of_bL0 _).symm
      · dsimp only [pushZeroL];
        rw [stackBitLen, fblL.2.2.2, stackBitLen, fblL.2.2.1, stackBitLen_pushL1]; omega
  | (.Z000, d1) :: rest, hm, hpz => by
      rcases dfa_basic_props.2.2.2.1 (dfaL rest) hpz with ⟨hq1, hpzr, heq⟩
      have hne : rest ≠ [] := fun hr => hq1 (by subst hr; rfl)
      rcases pushZeroL_props (mergedRunFrames_tail hm) hpzr with ⟨hm', hd', he', hb'⟩
      rcases hb' hne with ⟨_, hlen⟩
      refine ⟨mergedRunFrames_cons_fixed rfl hm', ?_, by
          rw [pushZeroL, eL_f 0 (pushZeroL rest), he', eL_f d1 rest]
          rfl,
        fun _ => ⟨(fun h => nomatch h), ?_⟩⟩
      · dsimp only [pushZeroL, dfaL]; rw [hd']; exact heq
      · dsimp only [pushZeroL]; rw [stackBitLen, fblL.2.2.1, stackBitLen, fblL.2.2.1]; omega

private def pushZeroR : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R1, 0) :: rest => (.R01, 0) :: rest
  | (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest
  | (.R01, _) :: rest => rest

private theorem pushZeroR_props : ∀ {R : List (TokR × ℕ)},
    MergedRunFrames specR R → pZR (dfaR R) ≠ 0 →
    MergedRunFrames specR (pushZeroR R) ∧
    dfaR (pushZeroR R) = pZR (dfaR R) ∧
    eR (pushZeroR R) = [0] +> eR R
  | [], _, _ => ⟨trivial, rfl, zero_cons_default.symm⟩
  | (.R1, 0) :: rest, hm, _ =>
      ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail hm),
       (ite_eq_right (dfa_basic_props.2.1 _).1).symm,
       by rw [pushZeroR, eR_f, eR_R1]; rfl⟩
  | (.R1, d + 1) :: rest, hm, _ =>
      ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_decrement (by decide) hm),
       (ite_eq_right (dfa_basic_props.2.1 _).1).symm,
       by rw [pushZeroR, eR_f, eR_r1_succ]; rfl⟩
  | (.R01, _) :: rest, _, hpz => False.elim (hpz (dfa_basic_props.2.1 _).2)

private def peel0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.Z01, _) :: rest => pushL1 0 rest
  | (.Z0011, _) :: rest => (.Z01, 0) :: pushL1 0 rest
  | (.Z000, _) :: (.L1, 1) :: r2 => (.Z0011, 0) :: r2
  | (.Z000, _) :: (.L1, d2 + 2) :: r2 => (.Z0011, 0) :: (.L1, d2) :: r2
  | (.Z000, _) :: rest => (.Z000, 0) :: peel0L rest
  | (.L1, _) :: rest => rest

private theorem peel0L_props : ∀ {L : List (TokL × ℕ)},
    MergedRunFrames specL L → NotHeadL1 L → dfaL L ≠ 0 →
    MergedRunFrames specL (peel0L L) ∧
    eL L = [0] +> eL (peel0L L) ∧
    (L ≠ [] → stackBitLen specL L = stackBitLen specL (peel0L L) + 1) ∧
    (L = [] ∧ peel0L L = [] ∨ dfaL (peel0L L) ≠ 1 ∧ bL0 (dfaL (peel0L L)) = dfaL L)
  | [], _, _, _ => ⟨trivial, zero_cons_default.symm, fun h => absurd rfl h, Or.inl ⟨rfl, rfl⟩⟩
  | (.L1, _) :: _, _, hnh, _ => False.elim hnh
  | (.Z01, d1) :: rest, hm, _, _ => by
      refine ⟨mergedRunFrames_pushRun (by decide) 0 (mergedRunFrames_tail hm),
        by rw [peel0L, eL_f d1 rest, eL_pushL1]; rfl, ?_, Or.inr ⟨?_, ?_⟩⟩
      · intro _; dsimp only [peel0L]; rw [stackBitLen, fblL.2.1, stackBitLen_pushL1]; omega
      · rw [peel0L, dfaL_pushL1]; exact (dfa_basic_props.1 _).2
      · rw [peel0L, dfaL_pushL1]; rfl
  | (.Z0011, d1) :: rest, hm, _, _ => by
      refine ⟨mergedRunFrames_cons_fixed rfl
        (mergedRunFrames_pushRun (by decide) 0 (mergedRunFrames_tail hm)),
        by rw [peel0L, eL_f d1 rest, eL_f 0 (pushL1 0 rest), eL_pushL1]; rfl, ?_, Or.inr ⟨?_, ?_⟩⟩
      · intro _; dsimp only [peel0L];
        rw [stackBitLen, fblL.2.2.2, stackBitLen, fblL.2.1, stackBitLen_pushL1]; omega
      · rw [peel0L, dfaL]; exact (dfa_basic_props.1 _).1
      · rw [peel0L, dfaL, dfaL_pushL1]; rfl
  | (.Z000, _) :: [], _, _, hnz => False.elim (hnz rfl)
  | (.Z000, _) :: (.L1, 0) :: r2, hm, _, hnz => by
      have hnh2 := notHeadL1_of_mrgL (mergedRunFrames_tail hm)
      rcases dfaL_notHeadL1_shape hnh2 with hr1 | ⟨u, hru⟩
      · exact False.elim (hnz (by rw [dfaL, dfaL, hr1]; exact dfa_basic_props.2.2.2.2.1))
      · exact False.elim (hnz (by rw [dfaL, dfaL, hru]; exact dfa_basic_props.2.2.2.2.2 u))
  | (.Z000, d1) :: (.L1, 1) :: r2, hm, _, _ =>
      ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail (mergedRunFrames_tail hm)),
       by rw [peel0L, eL_f d1 ((.L1, 1) :: r2), eL_L1 1 r2, eL_f 0 r2]; rfl,
       fun _ => by
         dsimp only [peel0L]
         rw [stackBitLen, fblL.2.2.1, stackBitLen, fblL.1, stackBitLen, fblL.2.2.2]; omega,
       Or.inr ⟨(dfa_basic_props.1 _).1, rfl⟩⟩
  | (.Z000, d1) :: (.L1, d2 + 2) :: r2, hm, _, _ =>
      ⟨mergedRunFrames_cons_fixed rfl (mergedRunFrames_decrement (by decide)
        (mergedRunFrames_tail hm)),
       by
         rw [peel0L, eL_f d1 ((.L1, d2 + 2) :: r2), eL_l1_succ (d2 + 1) r2, eL_l1_succ d2 r2,
           eL_f 0 ((.L1, d2) :: r2)]
         rfl,
       fun _ => by
         dsimp only [peel0L]
         rw [stackBitLen, fblL.2.2.1, stackBitLen, fblL.1, stackBitLen, fblL.2.2.2,
           stackBitLen, fblL.1]
         omega,
       Or.inr ⟨(dfa_basic_props.1 _).1, rfl⟩⟩
  | (.Z000, d1) :: (.Z01, d2) :: r2, hm, _, hnz => by
      rcases peel0L_props (mergedRunFrames_tail hm) trivial (dfaL_zero_step _ _ hnz) with
        ⟨hm', he', hb', hnil | ⟨_, hbeq⟩⟩
      · nomatch hnil.1
      · refine ⟨mergedRunFrames_cons_fixed rfl hm',
          by
            dsimp only [peel0L] at he' ⊢
            rw [eL_f d1 ((.Z01, d2) :: r2), he', eL_f 0 (pushL1 0 r2)]; rfl, ?_,
          Or.inr ⟨(dfa_basic_props.1 _).1, congrArg (fun x => bL0 (bL0 (bL0 x))) hbeq⟩⟩
        intro _; have hbl := hb' (fun h => nomatch h)
        dsimp only [peel0L] at hbl ⊢
        rw [stackBitLen, fblL.2.2.1, hbl, stackBitLen, fblL.2.2.1]; omega
  | (.Z000, d1) :: (.Z0011, d2) :: r2, hm, _, hnz => by
      rcases peel0L_props (mergedRunFrames_tail hm) trivial (dfaL_zero_step _ _ hnz) with
        ⟨hm', he', _, hnil | ⟨_, hbeq⟩⟩
      · nomatch hnil.1
      · refine ⟨mergedRunFrames_cons_fixed rfl hm',
          by
            dsimp only [peel0L] at he' ⊢
            rw [eL_f d1 ((.Z0011, d2) :: r2), he', eL_f 0 ((.Z01, 0) :: pushL1 0 r2)]
            rfl, ?_,
          Or.inr ⟨(dfa_basic_props.1 _).1, congrArg (fun x => bL0 (bL0 (bL0 x))) hbeq⟩⟩
        intro _; dsimp only [peel0L]
        simp only [stackBitLen, fblL.2.1, fblL.2.2.1, fblL.2.2.2, stackBitLen_pushL1]; omega
  | (.Z000, d1) :: (.Z000, d2) :: r2, hm, _, hnz => by
      rcases peel0L_props (mergedRunFrames_tail hm) trivial (dfaL_zero_step _ _ hnz) with
        ⟨hm', he', hb', hnil | ⟨_, hbeq⟩⟩
      · nomatch hnil.1
      · refine ⟨mergedRunFrames_cons_fixed rfl hm',
          by
            dsimp only [peel0L]
            rw [eL_f d1 ((.Z000, d2) :: r2), he', eL_f 0 (peel0L ((.Z000, d2) :: r2))]; rfl, ?_,
          Or.inr ⟨(dfa_basic_props.1 _).1, congrArg (fun x => bL0 (bL0 (bL0 x))) hbeq⟩⟩
        intro _; have hbl := hb' (fun h => nomatch h)
        dsimp only [peel0L]; rw [stackBitLen, fblL.2.2.1, hbl, stackBitLen, fblL.2.2.1]; omega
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

private theorem not_popsTop_of_len_le {Tok : Type*} {xs xs' : List (Tok × ℕ)}
    (h : xs.length ≤ xs'.length) : ¬ PopsTop xs xs' := by
  rintro ⟨_, rfl⟩; simp at h

private theorem progGrowL {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hL : stackBitLen specL s.L ≤ stackBitLen specL s'.L)
    (hpopR : PopsTop s.R s'.R → topFrameBitLen specR s.R ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  strictFrameProgress_of_growL hn
    (fun ⟨t, _⟩ => by cases t <;> (simp only [frameBitLen, specL, List.length]; omega)) hL hpopR

private theorem progGrowR {s s' : Sys} {n : ℕ} (hn : 2 ≤ n)
    (hR : stackBitLen specR s.R ≤ stackBitLen specR s'.R)
    (hpopL : PopsTop s.L s'.L → topFrameBitLen specL s.L ≤ n) :
    StrictFrameProgress specL specR s s' n :=
  strictFrameProgress_of_growR hn
    (fun ⟨t, _⟩ => by cases t <;> (simp only [frameBitLen, specR, List.length]; omega)) hR hpopL

private def validMB1 (ql : Fin 31) (qr : Fin 21) : Bool :=
  match ql.val, qr.val with
  | 1, 8 => true | 1, 15 => true | 1, 17 => true | 1, 18 => true | 1, 20 => true | 2, 8 => true
  | 2, 15 => true | 2, 17 => true | 2, 18 => true | 2, 20 => true | 3, 3 => true | 3, 8 => true
  | 3, 15 => true | 3, 17 => true | 3, 20 => true | 4, 2 => true | 4, 4 => true | 4, 7 => true
  | 4, 8 => true | 4, 9 => true | 4, 11 => true | 4, 15 => true | 4, 16 => true | 4, 17 => true
  | 4, 18 => true | 4, 20 => true | 5, 3 => true | 5, 6 => true | 5, 8 => true | 5, 10 => true
  | 5, 14 => true | 5, 15 => true | 5, 17 => true | 5, 18 => true | 5, 20 => true | 6, 3 => true
  | 6, 4 => true | 6, 7 => true | 6, 8 => true | 6, 9 => true | 6, 11 => true | 6, 12 => true
  | 6, 15 => true | 6, 16 => true | 6, 17 => true | 6, 18 => true | 6, 19 => true | 6, 20 => true
  | 7, 8 => true | 7, 15 => true | 7, 17 => true | 7, 18 => true | 7, 20 => true | 8, 3 => true
  | 8, 8 => true | 8, 15 => true | 8, 17 => true | 8, 20 => true | 9, 8 => true | 9, 9 => true
  | 9, 15 => true | 9, 16 => true | 9, 17 => true | 9, 18 => true | 9, 20 => true | 10, 4 => true
  | 10, 7 => true | 10, 8 => true | 10, 9 => true | 10, 11 => true | 10, 12 => true | 10, 15 => true
  | 10, 16 => true | 10, 17 => true | 10, 18 => true | 10, 19 => true | 10, 20 => true
  | 11, 3 => true | 11, 6 => true | 11, 8 => true | 11, 10 => true | 11, 14 => true | 11, 15 => true
  | 11, 17 => true | 11, 18 => true | 11, 20 => true | 12, 3 => true | 12, 8 => true
  | 12, 15 => true | 12, 17 => true | 12, 20 => true | 13, 3 => true | 13, 6 => true | 13, 8 => true
  | 13, 10 => true | 13, 14 => true | 13, 15 => true | 13, 17 => true | 13, 18 => true
  | 13, 20 => true | 14, 3 => true | 14, 8 => true | 14, 9 => true | 14, 12 => true | 14, 15 => true
  | 14, 16 => true | 14, 17 => true | 14, 18 => true | 14, 19 => true | 14, 20 => true
  | 15, 1 => true | 15, 2 => true | 15, 3 => true | 15, 4 => true | 15, 6 => true | 15, 7 => true
  | 15, 8 => true | 15, 9 => true | 15, 10 => true | 15, 11 => true | 15, 14 => true
  | 15, 15 => true | 15, 16 => true | 15, 17 => true | 15, 18 => true | 15, 20 => true
  | 16, 8 => true | 16, 15 => true | 16, 17 => true | 16, 18 => true | 16, 20 => true
  | 17, 3 => true | 17, 8 => true | 17, 15 => true | 17, 17 => true | 17, 20 => true | 19, 8 => true
  | 19, 15 => true | 19, 17 => true | 19, 18 => true | 19, 20 => true | 20, 8 => true
  | 20, 9 => true | 20, 12 => true | 20, 15 => true | 20, 16 => true | 20, 17 => true
  | 20, 18 => true | 20, 19 => true | 20, 20 => true | 21, 3 => true | 21, 4 => true | 21, 7 => true
  | 21, 8 => true | 21, 9 => true | 21, 11 => true | 21, 12 => true | 21, 15 => true
  | 21, 16 => true | 21, 17 => true | 21, 18 => true | 21, 19 => true | 21, 20 => true
  | 22, 2 => true | 22, 4 => true | 22, 7 => true | 22, 8 => true | 22, 9 => true | 22, 11 => true
  | 22, 15 => true | 22, 16 => true | 22, 17 => true | 22, 18 => true | 22, 20 => true
  | 23, 3 => true | 23, 8 => true | 23, 15 => true | 23, 17 => true | 23, 20 => true | 25, 3 => true
  | 25, 8 => true | 25, 15 => true | 25, 17 => true | 25, 20 => true | 26, 1 => true | 26, 2 => true
  | 26, 3 => true | 26, 4 => true | 26, 6 => true | 26, 7 => true | 26, 8 => true | 26, 9 => true
  | 26, 10 => true | 26, 11 => true | 26, 14 => true | 26, 15 => true | 26, 16 => true
  | 26, 17 => true | 26, 18 => true | 26, 20 => true | 27, 4 => true | 27, 7 => true | 27, 8 => true
  | 27, 9 => true | 27, 11 => true | 27, 12 => true | 27, 15 => true | 27, 16 => true
  | 27, 17 => true | 27, 18 => true | 27, 19 => true | 27, 20 => true | 29, 8 => true
  | 29, 15 => true | 29, 17 => true | 29, 18 => true | 29, 20 => true | _, _ => false

private def validMD0 (ql : Fin 31) (qr : Fin 21) : Bool :=
  match ql.val, qr.val with
  | 1, 4 => true | 1, 9 => true | 1, 11 => true | 1, 16 => true | 1, 18 => true | 1, 20 => true
  | 2, 6 => true | 2, 9 => true | 2, 10 => true | 2, 11 => true | 2, 14 => true | 2, 15 => true
  | 2, 16 => true | 2, 18 => true | 2, 20 => true | 3, 1 => true | 3, 2 => true | 3, 3 => true
  | 3, 4 => true | 3, 6 => true | 3, 7 => true | 3, 8 => true | 3, 9 => true | 3, 10 => true
  | 3, 11 => true | 3, 14 => true | 3, 15 => true | 3, 16 => true | 3, 17 => true | 3, 18 => true
  | 3, 20 => true | 4, 4 => true | 4, 9 => true | 4, 11 => true | 4, 16 => true | 4, 18 => true
  | 4, 20 => true | 5, 2 => true | 5, 6 => true | 5, 9 => true | 5, 10 => true | 5, 11 => true
  | 5, 14 => true | 5, 15 => true | 5, 16 => true | 5, 18 => true | 5, 20 => true | 6, 1 => true
  | 6, 3 => true | 6, 4 => true | 6, 6 => true | 6, 8 => true | 6, 9 => true | 6, 10 => true
  | 6, 11 => true | 6, 14 => true | 6, 15 => true | 6, 16 => true | 6, 17 => true | 6, 18 => true
  | 6, 20 => true | 7, 6 => true | 7, 9 => true | 7, 10 => true | 7, 11 => true | 7, 14 => true
  | 7, 15 => true | 7, 16 => true | 7, 18 => true | 7, 20 => true | 8, 1 => true | 8, 2 => true
  | 8, 3 => true | 8, 4 => true | 8, 6 => true | 8, 7 => true | 8, 8 => true | 8, 9 => true
  | 8, 10 => true | 8, 11 => true | 8, 14 => true | 8, 15 => true | 8, 16 => true | 8, 17 => true
  | 8, 18 => true | 8, 20 => true | 9, 1 => true | 9, 2 => true | 9, 3 => true | 9, 6 => true
  | 9, 8 => true | 9, 9 => true | 9, 10 => true | 9, 11 => true | 9, 14 => true | 9, 15 => true
  | 9, 16 => true | 9, 17 => true | 9, 18 => true | 9, 20 => true | 10, 4 => true | 10, 9 => true
  | 10, 11 => true | 10, 16 => true | 10, 18 => true | 10, 20 => true | 11, 2 => true
  | 11, 6 => true | 11, 9 => true | 11, 10 => true | 11, 11 => true | 11, 14 => true
  | 11, 15 => true | 11, 16 => true | 11, 18 => true | 11, 20 => true | 12, 1 => true
  | 12, 2 => true | 12, 3 => true | 12, 4 => true | 12, 6 => true | 12, 7 => true | 12, 8 => true
  | 12, 9 => true | 12, 10 => true | 12, 11 => true | 12, 14 => true | 12, 15 => true
  | 12, 16 => true | 12, 17 => true | 12, 18 => true | 12, 20 => true | 13, 2 => true
  | 13, 4 => true | 13, 9 => true | 13, 11 => true | 13, 16 => true | 13, 18 => true
  | 13, 20 => true | 14, 1 => true | 14, 3 => true | 14, 4 => true | 14, 6 => true | 14, 8 => true
  | 14, 9 => true | 14, 10 => true | 14, 11 => true | 14, 14 => true | 14, 15 => true
  | 14, 16 => true | 14, 17 => true | 14, 18 => true | 14, 20 => true | 15, 6 => true
  | 15, 9 => true | 15, 10 => true | 15, 11 => true | 15, 14 => true | 15, 15 => true
  | 15, 16 => true | 15, 18 => true | 15, 20 => true | 16, 6 => true | 16, 9 => true
  | 16, 10 => true | 16, 11 => true | 16, 14 => true | 16, 15 => true | 16, 16 => true
  | 16, 18 => true | 16, 20 => true | 17, 1 => true | 17, 2 => true | 17, 3 => true | 17, 4 => true
  | 17, 6 => true | 17, 7 => true | 17, 8 => true | 17, 9 => true | 17, 10 => true | 17, 11 => true
  | 17, 14 => true | 17, 15 => true | 17, 16 => true | 17, 17 => true | 17, 18 => true
  | 17, 20 => true | 18, 4 => true | 18, 9 => true | 18, 11 => true | 18, 16 => true
  | 18, 18 => true | 19, 1 => true | 19, 2 => true | 19, 3 => true | 19, 6 => true | 19, 8 => true
  | 19, 9 => true | 19, 10 => true | 19, 11 => true | 19, 14 => true | 19, 15 => true
  | 19, 16 => true | 19, 17 => true | 19, 18 => true | 19, 20 => true | 20, 4 => true
  | 20, 9 => true | 20, 11 => true | 20, 16 => true | 20, 18 => true | 20, 20 => true
  | 21, 1 => true | 21, 3 => true | 21, 4 => true | 21, 6 => true | 21, 8 => true | 21, 9 => true
  | 21, 10 => true | 21, 11 => true | 21, 14 => true | 21, 15 => true | 21, 16 => true
  | 21, 17 => true | 21, 18 => true | 21, 20 => true | 22, 1 => true | 22, 2 => true | 22, 3 => true
  | 22, 6 => true | 22, 8 => true | 22, 9 => true | 22, 10 => true | 22, 11 => true | 22, 14 => true
  | 22, 15 => true | 22, 16 => true | 22, 17 => true | 22, 18 => true | 22, 20 => true
  | 23, 1 => true | 23, 2 => true | 23, 3 => true | 23, 4 => true | 23, 6 => true | 23, 7 => true
  | 23, 8 => true | 23, 9 => true | 23, 10 => true | 23, 11 => true | 23, 14 => true
  | 23, 15 => true | 23, 16 => true | 23, 17 => true | 23, 18 => true | 23, 20 => true
  | 25, 1 => true | 25, 2 => true | 25, 3 => true | 25, 4 => true | 25, 6 => true | 25, 7 => true
  | 25, 8 => true | 25, 9 => true | 25, 10 => true | 25, 11 => true | 25, 14 => true
  | 25, 15 => true | 25, 16 => true | 25, 17 => true | 25, 18 => true | 25, 20 => true
  | 26, 4 => true | 26, 9 => true | 26, 11 => true | 26, 16 => true | 26, 18 => true
  | 26, 20 => true | 27, 4 => true | 27, 9 => true | 27, 11 => true | 27, 16 => true
  | 27, 18 => true | 27, 20 => true | 28, 4 => true | 28, 9 => true | 28, 11 => true
  | 28, 16 => true | 28, 18 => true | 29, 1 => true | 29, 2 => true | 29, 3 => true | 29, 6 => true
  | 29, 8 => true | 29, 9 => true | 29, 10 => true | 29, 11 => true | 29, 14 => true
  | 29, 15 => true | 29, 16 => true | 29, 17 => true | 29, 18 => true | 29, 20 => true
  | _, _ => false

private theorem mB1_cls :
    (∀ ql : Fin 31, validMB1 ql 1 = true → validTuple .mB0 ql (bR1 1) = true) ∧
    (∀ ql : Fin 31, ∀ rrem : Fin 21, rrem ≠ 0 → validMB1 ql (bR1 rrem) = true →
      pZL ql ≠ 0 ∧ validTuple .mER (pZL ql) rrem = true) ∧
    (∀ ql : Fin 31, ∀ rr : Fin 21, rr ≠ 0 → validMB1 ql (bR0 (bR1 rr)) = true →
      validTuple .mB0 ql (bR1 (bR1 rr)) = true) := by decide

private theorem mD0_cls :
    (∀ ql : Fin 31, validMD0 ql 1 = true → validTuple .mB0 (bL1 (bL1 (bL1 ql))) 1 = true) ∧
    (∀ ql : Fin 31, ∀ rrem : Fin 21, rrem ≠ 0 → validMD0 ql (bR1 rrem) = true →
      pZR rrem ≠ 0 ∧ validTuple .mB0 (bL1 ql) (pZR rrem) = true) ∧
    (∀ ql : Fin 31, ∀ rr : Fin 21, rr ≠ 0 → validMD0 ql (bR0 (bR1 rr)) = true →
      validMB1 (bL1 (bL1 (bL1 ql))) rr = true) := by decide

private theorem valid_dfaR_nz : ∀ (m : WordMode) (ql : Fin 31) (qr : Fin 21),
    validTuple m ql qr = true → qr ≠ 0 := fun m => by cases m <;> decide

private theorem dfaR_zero_step : ∀ (f : TokR × ℕ) (rest : List (TokR × ℕ)),
    dfaR (f :: rest) ≠ 0 → dfaR rest ≠ 0
  | (.R1, d), rest, h, hr => by
      have hz : ∀ k : ℕ, iterB1R k 0 = 0 := fun k => by induction k with
        | zero => rfl | succ k ih => rw [iterB1R, ih]; rfl
      exact h (by rw [dfaR, hr, hz])
  | (.R01, _), rest, h, hr => h (by rw [dfaR, hr]; rfl)

private def finishMB1 (L : List (TokL × ℕ)) : List (TokR × ℕ) → Sys
  | [] => mkSys .mB0 L [(.R1, 0)]
  | (.R1, 0) :: rest => mkSys .mER (pushZeroL L) rest
  | (.R1, d + 1) :: rest => mkSys .mER (pushZeroL L) ((.R1, d) :: rest)
  | (.R01, _) :: rest => mkSys .mB0 L (pushR1 1 rest)

private theorem finishMB1_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R)
    (hnzR : R ≠ [] → dfaR R ≠ 0)
    (hv : validMB1 (dfaL L) (dfaR R) = true) :
    ValidState (finishMB1 L R) ∧
    stackBitLen specL L ≤ stackBitLen specL (finishMB1 L R).L ∧
    (PopsTop R (finishMB1 L R).R → topFrameBitLen specR R ≤ 2) ∧
    ∃ n, 1 ≤ n ∧ (((eL L) {{1}}> ([1] +> eR R)) [target_tm]⊢^{n} evalCfg (finishMB1 L R)) := by
  cases R with
  | nil =>
      refine ⟨⟨hmL, (fun h0 => nomatch h0), mB1_cls.1 (dfaL L) hv⟩, le_rfl,
        (fun _ => by decide), 2, by decide, ?_⟩
      dsimp only [finishMB1, mkSys]; rw [evalCfg_mk, eR_R1]; dsimp only [vL, vR, qMode, applyView]
      exact chkR 2 1 1 [] [1] [] [0, 1] (eL L) rfl rfl (by decide)
  | cons f rest =>
      have hr_nz : dfaR rest ≠ 0 := dfaR_zero_step f rest (hnzR (fun h => nomatch h))
      rcases f with ⟨t, d⟩; cases t with
      | R1 =>
          cases d with
          | zero =>
              rcases mB1_cls.2.1 (dfaL L) (dfaR rest) hr_nz hv with ⟨hpz, hvt⟩
              rcases pushZeroL_props hmL hpz with ⟨hmL', hdL', heL', hbL'⟩
              have hlenL : stackBitLen specL L ≤ stackBitLen specL (pushZeroL L) := by
                cases L with
                  | nil => exact le_rfl | cons _ _ => have := (hbL' (fun h => nomatch h)).2; omega
              refine ⟨⟨hmL', mergedRunFrames_tail hmR, by rw [finishMB1, mkSys, hdL']; exact hvt⟩,
                hlenL, (fun _ => by rw [topFrameBitLen, fblR.1]; omega), 1, by decide, ?_⟩
              dsimp only [finishMB1, mkSys]; rw [evalCfg_mk, heL', eR_R1];
              dsimp only [vL, vR, qMode, applyView]
              exact chk 1 1 4 [] [1, 1] [0] [1] (eL L) (eR rest) rfl rfl (by decide)
          | succ k =>
              have hrem_nz : dfaR ((.R1, k) :: rest) ≠ 0 := fun hz =>
                hnzR (fun h => nomatch h) (by
                  change bR1 (dfaR ((.R1, k) :: rest)) = 0; rw [hz]; rfl)
              rcases mB1_cls.2.1 (dfaL L) (dfaR ((.R1, k) :: rest)) hrem_nz hv with ⟨hpz, hvt⟩
              rcases pushZeroL_props hmL hpz with ⟨hmL', hdL', heL', hbL'⟩
              have hlenL : stackBitLen specL L ≤ stackBitLen specL (pushZeroL L) := by
                cases L with
                  | nil => exact le_rfl | cons _ _ => have := (hbL' (fun h => nomatch h)).2; omega
              refine ⟨⟨hmL', mergedRunFrames_decrement (by decide) hmR,
                by rw [finishMB1, mkSys, hdL']; exact hvt⟩, hlenL,
                (fun hp => False.elim (not_popsTop_of_len_le (by simp [finishMB1]) hp)),
                  1, by decide, ?_⟩
              dsimp only [finishMB1, mkSys]; rw [evalCfg_mk, heL', eR_r1_succ];
              dsimp only [vL, vR, qMode, applyView]
              exact chk 1 1 4 [] [1, 1] [0] [1] (eL L) (eR ((.R1, k) :: rest)) rfl rfl (by decide)
        | R01 =>
          have hvt := mB1_cls.2.2 (dfaL L) (dfaR rest) hr_nz hv
          refine ⟨⟨hmL, mergedRunFrames_pushRun (by decide) 1 (mergedRunFrames_tail hmR),
            by rw [finishMB1, mkSys, dfaR_pushR1]; exact hvt⟩, le_rfl,
            (fun _ => by rw [topFrameBitLen, fblR.2]), 2, by decide, ?_⟩
          dsimp only [finishMB1, mkSys]; rw [evalCfg_mk, eR_f, eR_pushR1];
          dsimp only [vL, vR, qMode, applyView]
          exact chk 2 1 1 [] [1, 0, 1] [] [0, 1, 1] (eL L) (eR rest) rfl rfl (by decide)

private def finishMD0 (L : List (TokL × ℕ)) : List (TokR × ℕ) → Sys
  | [] => mkSys .mB0 (pushL1 2 L) []
  | (.R1, 0) :: rest => mkSys .mB0 (pushL1 0 L) (pushZeroR rest)
  | (.R1, d + 1) :: rest => mkSys .mB0 (pushL1 0 L) (pushZeroR ((.R1, d) :: rest))
  | (.R01, _) :: rest => finishMB1 (pushL1 2 L) rest

private theorem finishMD0_sound (L : List (TokL × ℕ)) (R1 : List (TokR × ℕ))
    (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R1)
    (hnzR : R1 ≠ [] → dfaR R1 ≠ 0)
    (hv : validMD0 (dfaL L) (dfaR R1) = true) :
    ValidState (finishMD0 L R1) ∧
    stackBitLen specL L + 1 ≤ stackBitLen specL (finishMD0 L R1).L ∧
    (PopsTop R1 (finishMD0 L R1).R → topFrameBitLen specR R1 ≤ 2) ∧
    ∃ n, 3 ≤ n ∧ (((eL L) {{3}}> ([0, 1] +> eR R1)) [target_tm]⊢^{n} evalCfg (finishMD0 L R1)) := by
  cases R1 with
  | nil =>
      refine ⟨⟨mergedRunFrames_pushRun (by decide) 2 hmL, trivial,
        by rw [finishMD0, mkSys, dfaL_pushL1]; exact mD0_cls.1 (dfaL L) hv⟩, ?_,
        (fun _ => by decide), 5, by decide, ?_⟩
      · dsimp only [finishMD0, mkSys]; rw [stackBitLen_pushL1]; omega
      · dsimp only [finishMD0, mkSys]; rw [evalCfg_mk, eL_pushL1];
        dsimp only [vL, vR, qMode, applyView]
        exact chkR 5 3 1 [] [0, 1] [1, 1, 1] [0] (eL L) rfl rfl (by decide)
  | cons f rest =>
      have hr_nz : dfaR rest ≠ 0 := dfaR_zero_step f rest (hnzR (fun h => nomatch h))
      rcases f with ⟨t, d⟩; cases t with
      | R1 =>
          cases d with
          | zero =>
              rcases mD0_cls.2.1 (dfaL L) (dfaR rest) hr_nz hv with ⟨hpz, hvt⟩
              rcases pushZeroR_props (mergedRunFrames_tail hmR) hpz with ⟨hmR', hdR', heR'⟩
              refine ⟨⟨mergedRunFrames_pushRun (by decide) 0 hmL, hmR',
                by rw [finishMD0, mkSys, dfaL_pushL1, hdR']; exact hvt⟩, ?_,
                (fun _ => by rw [topFrameBitLen, fblR.1]; omega), 3, by decide, ?_⟩
              · dsimp only [finishMD0, mkSys]; rw [stackBitLen_pushL1]; omega
              · dsimp only [finishMD0, mkSys]; rw [evalCfg_mk, eL_pushL1, heR', eR_R1]
                dsimp only [vL, vR, qMode, applyView]
                exact chk 3 3 1 [] [0, 1, 1] [1] [0, 0] (eL L) (eR rest) rfl rfl (by decide)
          | succ k =>
              have hrem_nz : dfaR ((.R1, k) :: rest) ≠ 0 := fun hz =>
                hnzR (fun h => nomatch h) (by
                  change bR1 (dfaR ((.R1, k) :: rest)) = 0; rw [hz]; rfl)
              rcases mD0_cls.2.1 (dfaL L) (dfaR ((.R1, k) :: rest)) hrem_nz hv with ⟨hpz, hvt⟩
              rcases pushZeroR_props (mergedRunFrames_decrement (by decide) hmR) hpz with ⟨hmR',
                hdR', heR'⟩
              have hlen_ge : (((.R1, k + 1) :: rest) : List (TokR × ℕ)).length ≤
                  (pushZeroR ((.R1, k) :: rest)).length := by cases k <;> simp [pushZeroR]
              refine ⟨⟨mergedRunFrames_pushRun (by decide) 0 hmL, hmR',
                by rw [finishMD0, mkSys, dfaL_pushL1, hdR']; exact hvt⟩, ?_,
                (fun hp => False.elim (not_popsTop_of_len_le hlen_ge hp)), 3, by decide, ?_⟩
              · dsimp only [finishMD0, mkSys]; rw [stackBitLen_pushL1]; omega
              · dsimp only [finishMD0, mkSys]; rw [evalCfg_mk, eL_pushL1, heR', eR_r1_succ]
                dsimp only [vL, vR, qMode, applyView]
                exact chk 3 3 1 [] [0, 1, 1] [1] [0, 0] (eL L) (eR ((.R1, k) :: rest)) rfl rfl
                  (by decide)
      | R01 =>
          have hvb1 := mD0_cls.2.2 (dfaL L) (dfaR rest) hr_nz hv
          rcases finishMB1_sound (pushL1 2 L) rest
            (mergedRunFrames_pushRun (by decide) 2 hmL) (mergedRunFrames_tail hmR)
            (fun _ => hr_nz) (by rw [dfaL_pushL1]; exact hvb1) with ⟨hvs, hbl, _, nb1, hnb1, hrb1⟩
          refine ⟨hvs, ?_, (fun _ => by rw [topFrameBitLen, fblR.2]),
            5 + nb1, by omega, ?_⟩
          · rw [stackBitLen_pushL1] at hbl; dsimp only [finishMD0]; omega
          · have hpre : (((eL L) {{3}}> ([0, 1] +> eR ((.R01, d) :: rest)))
                [target_tm]⊢^{5} ((eL (pushL1 2 L)) {{1}}> ([1] +> eR rest))) := by
              rw [eR_f, eL_pushL1]
              exact chk 5 3 1 [] [0, 1, 0, 1] [1, 1, 1] [1] (eL L) (eR rest) rfl rfl (by decide)
            exact ReachesIn.trans hpre hrb1
private theorem mDR_cls :
    (∀ ql : Fin 31, validTuple .mDR ql 1 = true → validTuple .mB0 (bL1 (bL1 ql)) 1 = true) ∧
    (∀ (ql : Fin 31) (rr : Fin 21), validTuple .mDR ql (bR1 rr) = false) ∧
    (∀ (ql : Fin 31) (rr : Fin 21), rr ≠ 0 → validTuple .mDR ql (bR0 (bR1 rr)) = true →
      validMD0 ql rr = true) := by decide

private theorem mER_cls :
    (∀ ql : Fin 31, validTuple .mER ql (bR1 1) = true → validTuple .mDR (bL0 (bL1 ql)) 1 = true) ∧
    (∀ (ql : Fin 31) (u : Fin 21), u ≠ 0 → bR0 u ≠ 0 →
      validTuple .mER ql (bR1 (bR0 u)) = true → validTuple .mDR (bL0 (bL1 ql)) (bR0 u) = true) ∧
    (∀ (ql : Fin 31) (u : Fin 21), u ≠ 0 → validTuple .mER ql (bR1 (bR1 u)) = true →
      pZL ql ≠ 0 ∧ validTuple .mER (pZL ql) (bR1 u) = true) := by decide

private theorem mB0_cls :
    (∀ qr : Fin 21, validTuple .mB0 1 qr = true → validMB1 (bL1 (bL1 1)) qr = true) ∧
    (∀ qr : Fin 21, validTuple .mB0 (bL1 1) qr = true → validTuple .mB0 1 (bR0 (bR1 qr)) = true) ∧
    (∀ (lp : Fin 31) (qr : Fin 21), lp ≠ 0 → lp ≠ 1 → validTuple .mB0 (bL1 (bL0 lp)) qr = true →
      validTuple .mB0 lp (bR0 (bR1 qr)) = true) ∧
    (∀ (q : Fin 31) (qr : Fin 21), q ≠ 0 → validTuple .mB0 (bL1 (bL1 q)) qr = true →
      validTuple .mB0 q (bR1 (bR1 qr)) = true) ∧
    (∀ qr : Fin 21, validTuple .mB0 (bL0 (bL1 1)) qr = true →
      validTuple .mB0 1 (bR1 (bR1 (bR0 (bR1 qr)))) = true) ∧
    (∀ (la : Fin 31) (qr : Fin 21), la ≠ 0 → validTuple .mB0 (bL0 (bL1 (bL1 la))) qr = true →
      validMD0 (bL0 (bL1 la)) qr = true) ∧
    (∀ (r2 : Fin 31) (qr : Fin 21), r2 ≠ 0 → validTuple .mB0 (bL0 (bL1 (bL0 (bL1 r2)))) qr = true →
      validMB1 r2 (bR1 (bR1 (bR0 (bR1 qr)))) = true) ∧
    (∀ (p2 : Fin 31) (qr : Fin 21), p2 ≠ 0 → p2 ≠ 1 →
      validTuple .mB0 (bL0 (bL1 (bL0 (bL0 p2)))) qr = true →
      validTuple .mB0 p2 (bR1 (bR1 (bR0 (bR1 qr)))) = true) ∧
    (∀ (p2 : Fin 31) (qr : Fin 21), p2 ≠ 0 → p2 ≠ 1 → validTuple .mB0 (bL0 (bL0 p2)) qr = true →
      validMB1 (bL1 (bL1 p2)) qr = true) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by
    decide⟩

private theorem eR_r1_head (d : ℕ) (R : List (TokR × ℕ)) :
    ∃ tailR : ListBlank (Fin 2), eR ((.R1, d) :: R) = [1] +> tailR := by
  cases d with
  | zero => exact ⟨eR R, eR_R1 0 R⟩
  | succ k => exact ⟨eR ((.R1, k) :: R), eR_r1_succ k R⟩

private theorem iterB1R_eq_bR1 (d : ℕ) (q : Fin 21) : ∃ w : Fin 21, iterB1R d q = bR1 w := by
  cases d with
  | zero => exact ⟨q, rfl⟩
  | succ k => exact ⟨iterB1R k q, rfl⟩

private theorem mrgR_r1_r01 {R : List (TokR × ℕ)} (hmR : MergedRunFrames specR R) :
    MergedRunFrames specR ((.R1, 1) :: (.R01, 0) :: R) :=
  ⟨by decide, by decide, mergedRunFrames_cons_fixed rfl hmR⟩

private def Starts00 : List (TokL × ℕ) → Prop
  | (.Z0011, _) :: _ => True
  | (.Z000, _) :: _ => True
  | _ => False

private theorem peel0L_starts00_nh : ∀ {X : List (TokL × ℕ)}, Starts00 X → NotHeadL1 (peel0L X)
  | [], h => False.elim h
  | (.L1, _) :: _, h => False.elim h
  | (.Z01, _) :: _, h => False.elim h
  | (.Z0011, _) :: _, _ => trivial
  | (.Z000, _) :: [], _ => trivial
  | (.Z000, _) :: (.L1, 0) :: _, _ => trivial
  | (.Z000, _) :: (.L1, 1) :: _, _ => trivial
  | (.Z000, _) :: (.L1, _ + 2) :: _, _ => trivial
  | (.Z000, _) :: (.Z01, _) :: _, _ => trivial
  | (.Z000, _) :: (.Z0011, _) :: _, _ => trivial
  | (.Z000, _) :: (.Z000, _) :: _, _ => trivial

private theorem peel0L_two_zeros {X : List (TokL × ℕ)}
    (hs : Starts00 X) (hm : MergedRunFrames specL X) (hnz : dfaL X ≠ 0) :
    MergedRunFrames specL (peel0L (peel0L X)) ∧
    eL X = [0, 0] +> eL (peel0L (peel0L X)) ∧
    stackBitLen specL X = stackBitLen specL (peel0L (peel0L X)) + 2 ∧
    dfaL (peel0L (peel0L X)) ≠ 0 ∧ dfaL (peel0L (peel0L X)) ≠ 1 ∧
    bL0 (bL0 (dfaL (peel0L (peel0L X)))) = dfaL X := by
  have hneX : X ≠ [] := by intro h; subst h; exact hs
  have hnhX : NotHeadL1 X := by
    cases X with
    | nil => contradiction
    | cons f _ => rcases f with ⟨t, _⟩; cases t <;> first | exact False.elim hs | trivial
  rcases peel0L_props hm hnhX hnz with ⟨hm1, he1, hb1, hnil1 | ⟨hne1_1, hbeq1⟩⟩
  · exact False.elim (hneX hnil1.1)
  · have hnz1 : dfaL (peel0L X) ≠ 0 := fun hz => hnz (by rw [← hbeq1, hz]; rfl)
    have hne1 : peel0L X ≠ [] := fun h => hne1_1 (by rw [h]; rfl)
    rcases peel0L_props hm1 (peel0L_starts00_nh hs) hnz1 with
      ⟨hm2, he2, hb2, hnil2 | ⟨hne2_1, hbeq2⟩⟩
    · exact False.elim (hne1 hnil2.1)
    · have hnz2 : dfaL (peel0L (peel0L X)) ≠ 0 := fun hz => hnz1 (by rw [← hbeq2, hz]; rfl)
      have hbl1 := hb1 hneX; have hbl2 := hb2 hne1
      exact ⟨hm2, by rw [he1, he2]; rfl, by omega, hnz2, hne2_1, by rw [hbeq2, hbeq1]⟩

private def sweepERR1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Sys
  | 0, L, r_rest => mkSys .mDR ((.Z01, 0) :: L) r_rest
  | d + 1, L, r_rest => sweepERR1 d (pushZeroL L) r_rest

private theorem sweepERR1_sound : ∀ (d : ℕ) (L : List (TokL × ℕ)) (r_rest : List (TokR × ℕ)),
    MergedRunFrames specL L → MergedRunFrames specR ((.R1, d) :: r_rest) →
    validTuple .mER (dfaL L) (dfaR ((.R1, d) :: r_rest)) = true →
    ValidState (sweepERR1 d L r_rest) ∧
    (sweepERR1 d L r_rest).R = r_rest ∧
    stackBitLen specL L ≤ stackBitLen specL (sweepERR1 d L r_rest).L ∧
    (L ≠ [] → stackBitLen specL L + d + 2 ≤ stackBitLen specL (sweepERR1 d L r_rest).L) ∧
    ∃ n, 2 ≤ n ∧ d + 1 ≤ n ∧
      ((evalCfg (mkSys .mER L ((.R1, d) :: r_rest))) [target_tm]⊢^{n}
        evalCfg (sweepERR1 d L r_rest))
  | 0, L, r_rest, hmL, hmR, hvt => by
      have hnzR := valid_dfaR_nz .mER _ _ hvt
      have hrr_nz : dfaR r_rest ≠ 0 := dfaR_zero_step (.R1, 0) r_rest hnzR
      have hvt' : validTuple .mDR (bL0 (bL1 (dfaL L))) (dfaR r_rest) = true := by
        dsimp only [dfaR, iterB1R] at hvt
        rcases dfaR_notHeadR1_shape (notHeadR1_of_mrgR hmR) with hr1 | ⟨u, hru⟩
        · rw [hr1] at hvt ⊢; exact mER_cls.1 (dfaL L) hvt
        · have hu_nz : u ≠ 0 := fun hz => hrr_nz (by rw [hru, hz]; rfl)
          rw [hru] at hrr_nz hvt ⊢; exact mER_cls.2.1 (dfaL L) u hu_nz hrr_nz hvt
      refine ⟨⟨mergedRunFrames_cons_fixed rfl hmL, mergedRunFrames_tail hmR, hvt'⟩, rfl,
        by dsimp only [sweepERR1, mkSys]; rw [stackBitLen, fblL.2.1]; omega,
        fun _ => by dsimp only [sweepERR1, mkSys]; rw [stackBitLen, fblL.2.1]; omega,
        2, by decide, by decide, ?_⟩
      dsimp only [sweepERR1, mkSys]; simp only [evalCfg_mk]
      rw [eR_R1, eL_f]; dsimp only [vL, vR, qMode, applyView]
      exact chk 2 4 3 [] [1, 1] [0, 1] [] (eL L) (eR r_rest) rfl rfl (by decide)
  | d + 1, L, r_rest, hmL, hmR, hvt => by
      have hnzR := valid_dfaR_nz .mER _ _ hvt
      have hrr_nz : dfaR r_rest ≠ 0 := dfaR_zero_step (.R1, d + 1) r_rest hnzR
      rcases iterB1R_eq_bR1 d (dfaR r_rest) with ⟨u, hu⟩
      have hu_nz : u ≠ 0 := fun hz =>
        hnzR (by change bR1 (iterB1R d (dfaR r_rest)) = 0; rw [hu, hz]; rfl)
      have hvt_u : validTuple .mER (dfaL L) (bR1 (bR1 u)) = true := by
        simpa [dfaR, iterB1R, hu] using hvt
      rcases mER_cls.2.2 (dfaL L) u hu_nz hvt_u with ⟨hpz, hvt_next⟩
      rcases pushZeroL_props hmL hpz with ⟨hmL', hdL', heL', hbL'⟩
      have hvt_mid : validTuple .mER (dfaL (pushZeroL L)) (dfaR ((.R1, d) :: r_rest)) = true := by
        rw [hdL', dfaR, hu]; exact hvt_next
      rcases sweepERR1_sound d (pushZeroL L) r_rest hmL'
        (mergedRunFrames_decrement (by decide) hmR) hvt_mid with
        ⟨hvs, hr_eq, _, hgrow_ne, n', _, hdn', hr_sub⟩
      have hgrow_all : stackBitLen specL L ≤ stackBitLen specL (sweepERR1 d
        (pushZeroL L) r_rest).L := by
        cases L with
        | nil => exact Nat.zero_le _
        | cons _ _ =>
            rcases hbL' (fun h => nomatch h) with ⟨hne', hbl1⟩
            have hbl2 := hgrow_ne hne'; omega
      refine ⟨hvs, hr_eq, hgrow_all, (fun hne => by
          rcases hbL' hne with ⟨hne', hbl1⟩; have hbl2 := hgrow_ne hne'; dsimp only [sweepERR1];
          omega),
        5 + n', by omega, by omega, ?_⟩
      rcases eR_r1_head d r_rest with ⟨tailR, htailR⟩
      have hpre : (evalCfg (mkSys .mER L ((.R1, d + 1) :: r_rest))) [target_tm]⊢^{5}
          evalCfg (mkSys .mER (pushZeroL L) ((.R1, d) :: r_rest)) := by
        dsimp only [mkSys]; simp only [evalCfg_mk]
        rw [eR_r1_succ, htailR, heL']; dsimp only [vL, vR, qMode, applyView]
        exact chk 5 4 4 [] [1, 1, 1] [0] [1, 1] (eL L) tailR rfl rfl (by decide)
      exact ReachesIn.trans hpre hr_sub
private def sweepB0L1 : ℕ → List (TokL × ℕ) → List (TokR × ℕ) → Sys
  | 0, rest, R => mkSys .mB0 (peel0L rest) ((.R01, 0) :: R)
  | 1, rest, R => mkSys .mB0 rest (pushR1 1 R)
  | d + 2, rest, R => sweepB0L1 d rest (pushR1 1 R)

private theorem sweepB0L1_sound : ∀ (d : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)),
    MergedRunFrames specL ((.L1, d) :: l_rest) → MergedRunFrames specR R →
    validTuple .mB0 (dfaL ((.L1, d) :: l_rest)) (dfaR R) = true →
    ValidState (sweepB0L1 d l_rest R) ∧
    stackBitLen specR R ≤ stackBitLen specR (sweepB0L1 d l_rest R).R ∧
    ∃ n, 2 ≤ n ∧ d + 1 ≤ n ∧
      ((evalCfg (mkSys .mB0 ((.L1, d) :: l_rest) R)) [target_tm]⊢^{n}
        evalCfg (sweepB0L1 d l_rest R))
  | 0, l_rest, R, hmL, hmR, hvt => by
      have hl_nz : dfaL l_rest ≠ 0 := dfaL_zero_step (.L1, 0) l_rest (valid_dfaL_nz .mB0 _ _ hvt)
      rcases peel0L_props (mergedRunFrames_tail hmL) (notHeadL1_of_mrgL hmL) hl_nz with
        ⟨hmL', heL', _, hnil | ⟨hne1, hbeq⟩⟩
      · rcases hnil with ⟨rfl, _⟩
        refine ⟨⟨hmL', mergedRunFrames_cons_fixed rfl hmR, mB0_cls.2.1 (dfaR R) hvt⟩,
          by dsimp only [sweepB0L1, mkSys]; rw [stackBitLen, fblR.2]; omega,
          2, by decide, by decide, ?_⟩
        dsimp only [sweepB0L1, mkSys]; simp only [evalCfg_mk]
        rw [eL_L1 0 [], heL', eR_f 0 R]; dsimp only [vL, vR, qMode, applyView]
        exact chk 2 1 1 [1, 0] [0] [] [0, 0, 1] (eL (peel0L [])) (eR R) rfl rfl (by decide)
      · have hnzp : dfaL (peel0L l_rest) ≠ 0 := fun hz => hl_nz (by rw [← hbeq, hz]; rfl)
        have hvt_in : validTuple .mB0 (bL1 (bL0 (dfaL (peel0L l_rest)))) (dfaR R) = true := by
          simpa [dfaL, iterB1L, ← hbeq] using hvt
        refine ⟨⟨hmL', mergedRunFrames_cons_fixed rfl hmR,
          mB0_cls.2.2.1 _ (dfaR R) hnzp hne1 hvt_in⟩,
          by dsimp only [sweepB0L1, mkSys]; rw [stackBitLen, fblR.2]; omega,
          2, by decide, by decide, ?_⟩
        dsimp only [sweepB0L1, mkSys]; simp only [evalCfg_mk]
        rw [eL_L1 0 l_rest, heL', eR_f 0 R]; dsimp only [vL, vR, qMode, applyView]
        exact chk 2 1 1 [1, 0] [0] [] [0, 0, 1] (eL (peel0L l_rest)) (eR R) rfl rfl (by decide)
  | 1, l_rest, R, hmL, hmR, hvt => by
      have hl_nz : dfaL l_rest ≠ 0 := dfaL_zero_step (.L1, 1) l_rest (valid_dfaL_nz .mB0 _ _ hvt)
      refine ⟨⟨mergedRunFrames_tail hmL, mergedRunFrames_pushRun (by decide) 1 hmR,
        by rw [sweepB0L1, mkSys, dfaR_pushR1]; exact mB0_cls.2.2.2.1 _ (dfaR R) hl_nz hvt⟩,
        by dsimp only [sweepB0L1, mkSys]; rw [stackBitLen_pushR1]; omega,
        4, by decide, by decide, ?_⟩
      dsimp only [sweepB0L1, mkSys]; simp only [evalCfg_mk]
      rw [eL_L1 1 l_rest, eR_pushR1]; dsimp only [vL, vR, qMode, applyView]
      exact chk 4 1 1 [1, 1] [0] [] [0, 1, 1] (eL l_rest) (eR R) rfl rfl (by decide)
  | d + 2, l_rest, R, hmL, hmR, hvt => by
      have hmid_nz : dfaL ((.L1, d) :: l_rest) ≠ 0 := fun hz =>
        (valid_dfaL_nz .mB0 _ _ hvt) (by
          change bL1 (bL1 (dfaL ((.L1, d) :: l_rest))) = 0; rw [hz]; rfl)
      have hvt_mid : validTuple .mB0 (dfaL ((.L1, d) :: l_rest)) (dfaR (pushR1 1 R)) = true := by
        rw [dfaR_pushR1]; exact mB0_cls.2.2.2.1 _ (dfaR R) hmid_nz hvt
      rcases sweepB0L1_sound d l_rest (pushR1 1 R)
        (mergedRunFrames_decrement (by decide) hmL)
        (mergedRunFrames_pushRun (by decide) 1 hmR) hvt_mid with
        ⟨hvs, hgrow, n', _, hdn', hr_sub⟩
      have hgrow0 : stackBitLen specR R ≤ stackBitLen specR (pushR1 1 R) := by
        rw [stackBitLen_pushR1]; omega
      refine ⟨hvs, by dsimp only [sweepB0L1]; exact Nat.le_trans hgrow0 hgrow,
        4 + n', by omega, by omega, ?_⟩
      have hpre : (evalCfg (mkSys .mB0 ((.L1, d + 2) :: l_rest) R)) [target_tm]⊢^{4}
          evalCfg (mkSys .mB0 ((.L1, d) :: l_rest) (pushR1 1 R)) := by
        dsimp only [mkSys]; simp only [evalCfg_mk]
        rw [eL_l1_succ (d + 1), eL_l1_succ d, eR_pushR1]; dsimp only [vL, vR, qMode, applyView]
        exact chk 4 1 1 [1, 1] [0] [] [0, 1, 1] (eL ((.L1, d) :: l_rest)) (eR R) rfl rfl (by decide)
      exact ReachesIn.trans hpre hr_sub

private def stepZ01_00 (X : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  mkSys .mB0 (peel0L (peel0L X)) ((.R1, 1) :: (.R01, 0) :: R)

private theorem stepZ01_00_sound (d1 : ℕ) (X : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hs : Starts00 X) (hmL : MergedRunFrames specL ((.Z01, d1) :: X))
    (hmR : MergedRunFrames specR R)
    (hvt : validTuple .mB0 (dfaL ((.Z01, d1) :: X)) (dfaR R) = true) :
    ValidState (stepZ01_00 X R) ∧
    ∃ n, 2 ≤ n ∧ StrictFrameProgress specL specR (mkSys .mB0 ((.Z01, d1) :: X) R) (stepZ01_00 X R) n
      ∧
      ((evalCfg (mkSys .mB0 ((.Z01, d1) :: X) R)) [target_tm]⊢^{n} evalCfg (stepZ01_00 X R)) := by
  have hnzX : dfaL X ≠ 0 := dfaL_zero_step (.Z01, d1) X (valid_dfaL_nz .mB0 _ _ hvt)
  rcases peel0L_two_zeros hs (mergedRunFrames_tail hmL) hnzX with
    ⟨hm2, he2, _, hnz2, hne2_1, hbeq2⟩
  have hvt_in : validTuple .mB0 (bL0 (bL1 (bL0 (bL0 (dfaL (peel0L (peel0L X))))))) (dfaR R)
    = true := by
    simpa [dfaL, ← hbeq2] using hvt
  refine ⟨⟨hm2, mrgR_r1_r01 hmR, mB0_cls.2.2.2.2.2.2.2.1 _ (dfaR R) hnz2 hne2_1 hvt_in⟩,
    4, by decide, progGrowR (by decide)
      (by dsimp only [stepZ01_00, mkSys]; rw [stackBitLen, fblR.1, stackBitLen, fblR.2]; omega)
      (fun _ => by dsimp only [mkSys]; rw [topFrameBitLen, fblL.2.1]; omega), ?_⟩
  dsimp only [stepZ01_00, mkSys]; simp only [evalCfg_mk]
  rw [eL_f d1 X, he2, eR_R1 1, eR_f 0 R]; dsimp only [vL, vR, qMode, applyView]
  exact chk 4 1 1 [0, 1, 0, 0] [0] [] [0, 1, 1, 0, 1]
    (eL (peel0L (peel0L X))) (eR R) rfl rfl (by decide)

private def step00 (X : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  finishMB1 (pushL1 1 (peel0L (peel0L X))) R

private theorem step00_sound (X : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hs : Starts00 X) (hmL : MergedRunFrames specL X) (hmR : MergedRunFrames specR R)
    (hvt : validTuple .mB0 (dfaL X) (dfaR R) = true) :
    ValidState (step00 X R) ∧
    ∃ n, 2 ≤ n ∧ StrictFrameProgress specL specR (mkSys .mB0 X R) (step00 X R) n ∧
      ((evalCfg (mkSys .mB0 X R)) [target_tm]⊢^{n} evalCfg (step00 X R)) := by
  have hnzX := valid_dfaL_nz .mB0 _ _ hvt
  have hnzR := valid_dfaR_nz .mB0 _ _ hvt
  rcases peel0L_two_zeros hs hmL hnzX with ⟨hm2, he2, hblX, hnz2, hne2_1, hbeq2⟩
  have hvt_in : validTuple .mB0 (bL0 (bL0 (dfaL (peel0L (peel0L X))))) (dfaR R) = true := by
    rw [hbeq2]; exact hvt
  have hvb1 := mB0_cls.2.2.2.2.2.2.2.2 _ (dfaR R) hnz2 hne2_1 hvt_in
  rcases finishMB1_sound (pushL1 1 (peel0L (peel0L X))) R
    (mergedRunFrames_pushRun (by decide) 1 hm2) hmR (fun _ => hnzR)
    (by rw [dfaL_pushL1]; exact hvb1) with ⟨hvs, hbl_b1, hpopR, nb1, hnb1, hrb1⟩
  have hgrowL : stackBitLen specL X ≤ stackBitLen specL (step00 X R).L := by
    rw [stackBitLen_pushL1] at hbl_b1; dsimp only [step00]; omega
  refine ⟨hvs, 4 + nb1, by omega, progGrowL (by omega) hgrowL
    (fun hp => by dsimp only [mkSys] at hp ⊢; have := hpopR hp; omega), ?_⟩
  have hpre : (evalCfg (mkSys .mB0 X R)) [target_tm]⊢^{4}
      ((eL (pushL1 1 (peel0L (peel0L X)))) {{1}}> ([1] +> eR R)) := by
    dsimp only [mkSys]; simp only [evalCfg_mk]
    rw [he2, eL_pushL1]; dsimp only [vL, vR, qMode, applyView]
    exact chk 4 1 1 [0, 0] [0] [1, 1] [1] (eL (peel0L (peel0L X))) (eR R) rfl rfl (by decide)
  exact ReachesIn.trans hpre hrb1

private def isHaltSys (s : Sys) : Bool :=
  match s.mode, s.R with
  | .mER, [] => true
  | .mER, (.R01, _) :: _ => true
  | _, _ => false

private def step1 (s : Sys) : Sys :=
  match s.mode with
  | .mDR =>
      match s.R with
      | [] => mkSys .mB0 (pushL1 1 s.L) []
      | (.R01, _) :: rest => finishMD0 s.L rest
      | (.R1, _) :: _ => s
  | .mER =>
      match s.R with
      | (.R1, d) :: rest => sweepERR1 d s.L rest
      | _ => s
  | .mB0 =>
      match s.L with
      | [] => finishMB1 [(.L1, 1)] s.R
      | (.L1, d) :: rest => sweepB0L1 d rest s.R
      | (.Z01, _) :: [] => mkSys .mB0 [] ((.R1, 1) :: (.R01, 0) :: s.R)
      | (.Z01, _) :: (.L1, 0) :: r2 => finishMD0 ((.Z01, 0) :: r2) s.R
      | (.Z01, _) :: (.L1, d2 + 1) :: r2 => finishMD0 ((.Z01, 0) :: (.L1, d2) :: r2) s.R
      | (.Z01, _) :: (.Z01, _) :: r2 => finishMB1 r2 ((.R1, 1) :: (.R01, 0) :: s.R)
      | (.Z01, _) :: (.Z0011, d2) :: r2 => stepZ01_00 ((.Z0011, d2) :: r2) s.R
      | (.Z01, _) :: (.Z000, d2) :: r2 => stepZ01_00 ((.Z000, d2) :: r2) s.R
      | (.Z0011, d1) :: rest => step00 ((.Z0011, d1) :: rest) s.R
      | (.Z000, d1) :: rest => step00 ((.Z000, d1) :: rest) s.R
private theorem validMB1_qr_nz : ∀ (ql : Fin 31) (qr : Fin 21),
    validMB1 ql qr = true → qr ≠ 0 := by decide

private theorem step1_sound (s : Sys) (hv : ValidState s) (hh : isHaltSys s = false) :
    ValidState (step1 s) ∧
    ∃ n, 2 ≤ n ∧ StrictFrameProgress specL specR s (step1 s) n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg (step1 s)) := by
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv hh ⊢
  rcases hv with ⟨hmL, hmR, hvt⟩
  cases m with
  | mDR =>
      cases R with
      | nil =>
          refine ⟨⟨mergedRunFrames_pushRun (by decide) 1 hmL, trivial,
            by dsimp only [step1, mkSys]; rw [dfaL_pushL1]; exact mDR_cls.1 (dfaL L) hvt⟩,
            2, by decide, progGrowL (by decide)
              (by dsimp only [step1, mkSys]; rw [stackBitLen_pushL1]; omega)
              (fun hp => nomatch hp), ?_⟩
          dsimp only [step1, mkSys]; simp only [evalCfg_mk]
          rw [eL_pushL1]; dsimp only [vL, vR, qMode, applyView]
          exact chkR 2 3 1 [] [] [1, 1] [0] (eL L) rfl rfl (by decide)
      | cons f rest =>
          rcases f with ⟨t, d⟩; cases t with
          | R1 =>
              rcases iterB1R_eq_bR1 d (dfaR rest) with ⟨w, hw⟩
              have habs := mDR_cls.2.1 (dfaL L) w
              dsimp only [dfaR] at hvt; rw [hw, habs] at hvt; nomatch hvt
          | R01 =>
              have hr_nz : dfaR rest ≠ 0 := dfaR_zero_step (.R01,
                d) rest (valid_dfaR_nz .mDR _ _ hvt)
              rcases finishMD0_sound L rest hmL (mergedRunFrames_tail hmR)
                (fun _ => hr_nz) (mDR_cls.2.2 (dfaL L) (dfaR rest) hr_nz hvt) with
                ⟨hvs, hbl, _, n, hn3, hr⟩
              refine ⟨hvs, n, by omega, progGrowL (by omega) (by dsimp only [step1]; omega)
                (fun _ => by dsimp only; rw [topFrameBitLen, fblR.2]; omega), ?_⟩
              dsimp only [step1]; simp only [evalCfg_mk]; rw [eR_f d rest]; exact hr
  | mER =>
      cases R with
      | nil => nomatch hh
      | cons f r_rest =>
          rcases f with ⟨t, d⟩; cases t with
          | R01 => nomatch hh
          | R1 =>
              rcases sweepERR1_sound d L r_rest hmL hmR hvt with ⟨hvs, _, hgrowL, _, n, hn2, hdn,
                hr⟩
              exact ⟨hvs, n, hn2, progGrowL hn2 hgrowL
                (fun _ => by dsimp only; rw [topFrameBitLen, fblR.1]; omega), hr⟩
  | mB0 =>
      have hnzR := valid_dfaR_nz .mB0 _ _ hvt
      cases L with
      | nil =>
          rcases finishMB1_sound [(.L1, 1)] R (fun h0 => nomatch h0) hmR (fun _ => hnzR)
            (mB0_cls.1 (dfaR R) hvt) with ⟨hvs, _, hpopR, nb1, hnb1, hrb1⟩
          refine ⟨hvs, 4 + nb1, by omega, progGrowL (by omega) (Nat.zero_le _)
            (fun hp => by dsimp only [step1] at hp ⊢; have := hpopR hp; omega), ?_⟩
          have hpre : (evalCfg (mkSys .mB0 [] R)) [target_tm]⊢^{4}
              ((eL [(.L1, 1)]) {{1}}> ([1] +> eR R)) := by
            dsimp only [mkSys]; simp only [evalCfg_mk]
            rw [eL_L1 1 []]; dsimp only [vL, vR, qMode, applyView]
            exact chkL 4 1 1 [] [0] [1, 1] [1] (eR R) rfl rfl (by decide)
          exact ReachesIn.trans hpre hrb1
      | cons f1 rest =>
          rcases f1 with ⟨t1, d1⟩; cases t1 with
          | L1 =>
              rcases sweepB0L1_sound d1 rest R hmL hmR hvt with ⟨hvs, hgrowR, n, hn2, hdn, hr⟩
              exact ⟨hvs, n, hn2, progGrowR hn2 hgrowR
                (fun _ => by dsimp only; rw [topFrameBitLen, fblL.1]; omega), hr⟩
          | Z0011 => exact step00_sound _ R trivial hmL hmR hvt
          | Z000 => exact step00_sound _ R trivial hmL hmR hvt
          | Z01 =>
              cases rest with
              | nil =>
                  refine ⟨⟨trivial, mrgR_r1_r01 hmR, mB0_cls.2.2.2.2.1 (dfaR R) hvt⟩,
                    4, by decide, progGrowR (by decide)
                      (by dsimp only [step1, mkSys]; rw [stackBitLen, fblR.1, stackBitLen,
                        fblR.2]; omega)
                      (fun _ => by dsimp only; rw [topFrameBitLen, fblL.2.1]; omega), ?_⟩
                  dsimp only [step1, mkSys]; simp only [evalCfg_mk]
                  rw [eL_f d1 [], eR_R1 1, eR_f 0 R]; dsimp only [vL, vR, qMode, applyView]
                  exact chkL 4 1 1 [0, 1] [0] [] [0, 1, 1, 0, 1] (eR R) rfl rfl (by decide)
              | cons f2 r2 =>
                  rcases f2 with ⟨t2, d2⟩; cases t2 with
                  | Z0011 => exact stepZ01_00_sound d1 _ R trivial hmL hmR hvt
                  | Z000 => exact stepZ01_00_sound d1 _ R trivial hmL hmR hvt
                  | Z01 =>
                      have hr2_nz : dfaL r2 ≠ 0 := dfaL_zero_step (.Z01, d2) r2
                        (dfaL_zero_step (.Z01, d1) _ (valid_dfaL_nz .mB0 _ _ hvt))
                      have hvb1 := mB0_cls.2.2.2.2.2.2.1 (dfaL r2) (dfaR R) hr2_nz hvt
                      rcases finishMB1_sound r2 ((.R1, 1) :: (.R01, 0) :: R)
                        (mergedRunFrames_tail (mergedRunFrames_tail hmL))
                        (mrgR_r1_r01 hmR) (fun _ => validMB1_qr_nz _ _ hvb1) hvb1 with
                        ⟨hvs, _, _, nb1, hnb1, hrb1⟩
                      refine ⟨hvs, 4 + nb1, by omega, progGrowR (by omega)
                        (by dsimp only [step1, finishMB1, mkSys]; rw [stackBitLen, fblR.1,
                          stackBitLen, fblR.2]; omega)
                        (fun _ => by dsimp only; rw [topFrameBitLen, fblL.2.1]; omega), ?_⟩
                      have hpre : (evalCfg (mkSys .mB0 ((.Z01, d1) :: (.Z01, d2) :: r2) R))
                          [target_tm]⊢^{4}
                          ((eL r2) {{1}}> ([1] +> eR ((.R1, 1) :: (.R01, 0) :: R))) := by
                        dsimp only [mkSys]; simp only [evalCfg_mk]
                        rw [eL_f d1, eL_f d2, eR_R1 1, eR_f 0 R];
                        dsimp only [vL, vR, qMode, applyView]
                        exact chk 4 1 1 [0, 1, 0, 1] [0] [] [1, 1, 1, 0, 1]
                          (eL r2) (eR R) rfl rfl (by decide)
                      exact ReachesIn.trans hpre hrb1
                  | L1 =>
                      cases d2 with
                      | zero =>
                          have hr2_nz : dfaL r2 ≠ 0 := dfaL_zero_step (.L1, 0) r2
                            (dfaL_zero_step (.Z01, d1) _ (valid_dfaL_nz .mB0 _ _ hvt))
                          rcases finishMD0_sound ((.Z01, 0) :: r2) R
                            (mergedRunFrames_cons_fixed rfl (mergedRunFrames_tail
                              (mergedRunFrames_tail hmL)))
                            hmR (fun _ => hnzR) (mB0_cls.2.2.2.2.2.1 (dfaL r2)
                              (dfaR R) hr2_nz hvt) with
                            ⟨hvs, hbl, hpopR, nd0, hnd0, hrd0⟩
                          have hgrowL : stackBitLen specL ((.Z01, d1) :: (.L1, 0) :: r2) ≤
                              stackBitLen specL (finishMD0 ((.Z01, 0) :: r2) R).L := by
                            rw [stackBitLen, fblL.2.1, stackBitLen, fblL.1];
                            rw [stackBitLen, fblL.2.1] at hbl; omega
                          refine ⟨hvs, 5 + nd0, by omega, progGrowL (by omega)
                            (by dsimp only [step1]; exact hgrowL)
                            (fun hp => by dsimp only [step1] at hp ⊢; have := hpopR hp; omega), ?_⟩
                          have hpre : (evalCfg (mkSys .mB0 ((.Z01, d1) :: (.L1, 0) :: r2) R))
                              [target_tm]⊢^{5}
                              ((eL ((.Z01, 0) :: r2)) {{3}}> ([0, 1] +> eR R)) := by
                            dsimp only [mkSys]; simp only [evalCfg_mk]
                            rw [eL_f d1, eL_L1 0, eL_f 0]; dsimp only [vL, vR, qMode, applyView]
                            exact chk 5 1 3 [0, 1, 1] [0] [0, 1] [0,
                              1] (eL r2) (eR R) rfl rfl (by decide)
                          exact ReachesIn.trans hpre hrd0
                      | succ k2 =>
                          have hla_nz : dfaL ((.L1, k2) :: r2) ≠ 0 := fun hz =>
                            (dfaL_zero_step (.Z01, d1) _ (valid_dfaL_nz .mB0 _ _ hvt))
                              (by change bL1 (dfaL ((.L1, k2) :: r2)) = 0; rw [hz]; rfl)
                          rcases finishMD0_sound ((.Z01, 0) :: (.L1, k2) :: r2) R
                            (mergedRunFrames_cons_fixed rfl
                              (mergedRunFrames_decrement (by decide) (mergedRunFrames_tail hmL)))
                            hmR (fun _ => hnzR)
                            (mB0_cls.2.2.2.2.2.1 (dfaL ((.L1, k2) :: r2)) (dfaR R) hla_nz hvt) with
                            ⟨hvs, hbl, hpopR, nd0, hnd0, hrd0⟩
                          have hgrowL : stackBitLen specL ((.Z01, d1) :: (.L1, k2 + 1) :: r2) ≤
                              stackBitLen specL (finishMD0 ((.Z01, 0) :: (.L1, k2) :: r2) R).L := by
                            rw [stackBitLen, fblL.2.1, stackBitLen, fblL.1]
                            rw [stackBitLen, fblL.2.1, stackBitLen, fblL.1] at hbl; omega
                          refine ⟨hvs, 5 + nd0, by omega, progGrowL (by omega)
                            (by dsimp only [step1]; exact hgrowL)
                            (fun hp => by dsimp only [step1] at hp ⊢; have := hpopR hp; omega), ?_⟩
                          have hpre : (evalCfg (mkSys .mB0 ((.Z01, d1) :: (.L1, k2 + 1) :: r2) R))
                              [target_tm]⊢^{5}
                              ((eL ((.Z01, 0) :: (.L1, k2) :: r2)) {{3}}> ([0, 1] +> eR R)) := by
                            dsimp only [mkSys]; simp only [evalCfg_mk]
                            rw [eL_f d1, eL_l1_succ k2, eL_f 0];
                            dsimp only [vL, vR, qMode, applyView]
                            exact chk 5 1 3 [0, 1, 1] [0] [0, 1] [0, 1]
                              (eL ((.L1, k2) :: r2)) (eR R) rfl rfl (by decide)
                          exact ReachesIn.trans hpre hrd0

private def popsTopB {Tok : Type*} [DecidableEq Tok] (xs xs' : List (Tok × ℕ)) : Bool :=
  match xs with
  | [] => false
  | _ :: rest => decide (rest = xs')

private def isBigPop (s : Sys) : Bool :=
  let ns := step1 s
  (popsTopB s.L ns.L && decide (18 ≤ topFrameBitLen specL s.L)) ||
  (popsTopB s.R ns.R && decide (18 ≤ topFrameBitLen specR s.R))

private def stepLoop : Sys → ℕ → Sys
  | cur, 0 => cur
  | cur, fuel + 1 =>
      if isHaltSys cur || isBigPop cur then cur
      else stepLoop (step1 cur) fuel

private theorem stepLoop_sound : ∀ (fuel : ℕ) (cur : Sys),
    ValidState cur →
    ValidState (stepLoop cur fuel) ∧
    ∃ m, ((evalCfg cur) [target_tm]⊢^{m} evalCfg (stepLoop cur fuel))
  | 0, cur, hv => ⟨hv, 0, rfl⟩
  | fuel + 1, cur, hv => by
      cases hh : isHaltSys cur
      · cases hb : isBigPop cur
        · rw [stepLoop, hh, hb]
          rcases step1_sound cur hv hh with ⟨hv1, n1, _, _, hr1⟩
          rcases stepLoop_sound fuel (step1 cur) hv1 with ⟨hv2, m, hr2⟩
          exact ⟨hv2, n1 + m, ReachesIn.trans hr1 hr2⟩
        · rw [stepLoop, hh, hb]; exact ⟨hv, 0, rfl⟩
      · rw [stepLoop, hh]; exact ⟨hv, 0, rfl⟩

private def stepMacro (s : Sys) : Option Sys :=
  if isHaltSys s then none
  else
    let s₁ := step1 s
    if decide (2 < topFrameBitLen specL s.L) ||
       decide (2 < topFrameBitLen specR s.R) ||
       decide (totalSystemBitLen specL specR s < 40) ||
       isBigPop s then
      some s₁
    else
      some (stepLoop s₁ 96)

private theorem word_run_step_sound (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') :
    ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧
      ((evalCfg s) [target_tm]⊢^{n} evalCfg s') := by
  unfold stepMacro at hsm
  cases hh : isHaltSys s
  · rw [ite_eq_right (by simp [hh])] at hsm
    rcases step1_sound s hv hh with ⟨hv1, n1, hn1, hprog1, hr1⟩
    split_ifs at hsm with hcond
    · injection hsm with hs'; subst hs'
      exact ⟨hv1, n1, hprog1, hr1⟩
    · injection hsm with hs'; subst hs'
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hcond
      rcases hcond with ⟨⟨⟨hL2, hR2⟩, _⟩, _⟩
      rcases stepLoop_sound 96 (step1 s) hv1 with ⟨hv2, m, hr2⟩
      refine ⟨hv2, n1 + m,
        ⟨by omega, fun _ _ => by omega, fun _ _ => by omega,
         fun _ => by omega, fun _ => by omega⟩,
        ReachesIn.trans hr1 hr2⟩
  · rw [ite_eq_left (by simp [hh])] at hsm; nomatch hsm

private theorem stepMacro_none_halts (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) :
    ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
      1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have hh : isHaltSys s = true := by
    unfold stepMacro at hsm
    cases h : isHaltSys s
    · rw [ite_eq_right (by simp [h])] at hsm; split_ifs at hsm
    · rfl
  rcases s with ⟨m, rL, rR, L, R⟩
  rw [fin0_eq rL, fin0_eq rR] at hv hh ⊢
  cases m with
  | mB0 | mDR => nomatch hh
  | mER =>
      cases R with
      | nil =>
          refine ⟨1, ([1] +> eL L) {{5}}> ([] +> default), by decide, by decide, ?_, rfl⟩
          simp only [evalCfg_mk]; dsimp only [vL, vR, qMode, applyView]
          exact chkR 1 4 5 [] [1] [1] [] (eL L) rfl rfl (by decide)
      | cons f rest =>
          rcases f with ⟨t, d⟩; cases t with
          | R1 => nomatch hh
          | R01 =>
              refine ⟨1, ([1] +> eL L) {{5}}> ([0, 1] +> eR rest), by decide, by decide, ?_,
                by simp [step, ListBlank.append, ListBlank.head_cons, target_tm]⟩
              simp only [evalCfg_mk]; rw [eR_f d rest]; dsimp only [vL, vR, qMode, applyView]
              exact chk 1 4 5 [] [1, 0, 1] [1] [0, 1] (eL L) (eR rest) rfl rfl (by decide)
private def s_depth (D : ℕ) : Sys :=
  mkSys .mB0 (List.replicate D (.Z000, 0) ++ [(.Z0011, 0)]) [(.R1, 1), (.R01, 0)]

private theorem mrgL_rep_z000 : ∀ D : ℕ,
    MergedRunFrames specL (List.replicate D (.Z000, 0) ++ [(.Z0011, 0)])
  | 0 => fun _ => rfl
  | D + 1 => mergedRunFrames_cons_fixed rfl (mrgL_rep_z000 D)

private theorem dfaL_rep_z000 : ∀ D : ℕ,
    dfaL (List.replicate D (.Z000, 0) ++ [(.Z0011, 0)]) = 10
  | 0 => rfl
  | D + 1 => by simp only [List.replicate_succ, List.cons_append, dfaL, dfaL_rep_z000 D]; rfl

private theorem s_depth_props (D : ℕ) :
    ValidState (s_depth D) ∧ D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨⟨mrgL_rep_z000 D, mrgR_r1_r01 trivial, ?_⟩, by simp [s_depth, mkSys]; omega⟩
  change validTuple .mB0 (dfaL (List.replicate D (.Z000, 0) ++ [(.Z0011, 0)]))
    (dfaR [(.R1, 1), (.R01, 0)]) = true
  rw [dfaL_rep_z000 D]; rfl

private def s_fam (d : ℕ) : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 2 * d)]

private theorem iterB1R_even : ∀ k : ℕ, iterB1R (2 * (k + 1)) 1 = 7
  | 0 => rfl
  | k + 1 => by
      change bR1 (bR1 (iterB1R (2 * (k + 1)) 1)) = 7
      rw [iterB1R_even k]; rfl

private theorem s_fam_valid (d : ℕ) : ValidState (s_fam d) := by
  refine ⟨mergedRunFrames_cons_fixed rfl (fun h0 => nomatch h0), (fun h0 => nomatch h0), ?_⟩
  cases d with
  | zero => rfl
  | succ k =>
      change validTuple .mER 6 (iterB1R (2 * (k + 1)) 1) = true
      rw [iterB1R_even k]; rfl

private theorem s_fam_stepMacro (d : ℕ) : stepMacro (s_fam d) = some (step1 (s_fam d)) := by
  cases d with
  | zero => rfl
  | succ k =>
      unfold stepMacro
      have hh : isHaltSys (s_fam (k + 1)) = false := rfl
      rw [ite_eq_right (by simp [hh])]
      have hgt : 2 < topFrameBitLen specR (s_fam (k + 1)).R := by
        dsimp only [s_fam, mkSys]; rw [topFrameBitLen, fblR.1]; omega
      simp [hgt]

private theorem s_fam_props (d : ℕ) :
    ValidState (s_fam d) ∧
    (∃ d₀ rest, d ≤ d₀ ∧ (s_fam d).R = (.R1, d₀) :: rest) ∧
    (∃ s', stepMacro (s_fam d) = some s' ∧ PopsTop (s_fam d).R s'.R ∧
      topFrameBitLen specR (s_fam d).R ≤ totalSystemBitLen specL specR s' + 8) := by
  have hv := s_fam_valid d
  refine ⟨hv, ⟨2 * d, [], by omega, rfl⟩, step1 (s_fam d), s_fam_stepMacro d, ?_, ?_⟩
  · rcases sweepERR1_sound (2 * d) [(.Z01, 0), (.L1, 0)] [] hv.1 hv.2.1 hv.2.2 with
      ⟨_, hr_eq, _, _, _⟩
    exact ⟨(.R1, 2 * d), by dsimp only [s_fam, step1, mkSys]; rw [hr_eq]⟩
  · rcases sweepERR1_sound (2 * d) [(.Z01, 0), (.L1, 0)] [] hv.1 hv.2.1 hv.2.2 with
      ⟨_, _, _, hgrow_ne, _⟩
    have hbl := hgrow_ne (fun h => nomatch h)
    dsimp only [s_fam, step1, mkSys]
    simp only [topFrameBitLen, totalSystemBitLen, stackBitLen, frameBitLen,
      regsBitLenAux, specL, specR, List.length, Nat.one_mul, Nat.zero_mul] at hbl ⊢
    omega

private def s₀ : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 2)]
private def iterVal (k : ℕ) (s : Sys) : Sys := (iterWordMacro stepMacro k s).getD s

private theorem iterChunk {m n : ℕ} {s s₁ s₂ : Sys}
    (h₁ : iterWordMacro stepMacro m s = some s₁)
    (h₂ : iterWordMacro stepMacro n s₁ = some s₂) :
    iterWordMacro stepMacro (m + n) s = some s₂ := by
  rw [iterWordMacro_add, h₁, Option.bind_some, h₂]

private def s20 : Sys := mkSys .mB0 [(.L1, 0), (.Z000, 0), (.Z0011, 0)] [(.R01, 0), (.R01, 0),
    (.R1, 3)]
private def s40 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 4), (.R01, 0), (.R01, 0),
    (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s60 : Sys := mkSys .mB0 [(.Z0011, 0), (.L1, 0), (.Z01, 0), (.Z000, 0), (.Z000, 0),
    (.Z01, 0), (.L1, 0)] [(.R01, 0), (.R01, 0), (.R1, 5)]
private def s80 : Sys := mkSys .mB0 [(.L1, 4), (.Z01, 0), (.Z000, 0), (.Z0011, 0),
    (.L1, 1)] [(.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3)]
private def s100 : Sys := mkSys .mB0 [(.Z01, 0), (.L1, 1), (.Z01, 0), (.Z000, 0), (.L1, 2),
    (.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.L1, 1)] [(.R1, 1), (.R01, 0), (.R1, 1)]
private def s110 : Sys := mkSys .mDR [(.Z01, 0), (.Z01, 0), (.L1, 0), (.Z000, 0),
    (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 1)]
private def s130 : Sys := mkSys .mB0 [(.L1, 1), (.Z01, 0), (.L1, 0)] [(.R01, 0), (.R01, 0),
    (.R1, 5), (.R01, 0), (.R1, 5), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s150 : Sys := mkSys .mB0 [(.Z0011, 0)] [(.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1),
    (.R01, 0), (.R1, 5), (.R01, 0), (.R1, 5), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s170 : Sys := mkSys .mB0 [(.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R1, 3), (.R01, 0),
    (.R1, 7), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R1, 1)]
private def s178 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.L1, 3), (.Z000, 0), (.Z000, 0),
    (.L1, 1)] [(.R01, 0), (.R1, 7), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 5), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s198 : Sys := mkSys .mB0 [(.L1, 1), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0)] [(.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0),
      (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s218 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z01, 0), (.L1, 4),
    (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s238 : Sys := mkSys .mB0 [(.Z000, 0), (.Z000, 0), (.L1, 1), (.Z0011, 0),
    (.L1, 1)] [(.R1, 5), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s248 : Sys := mkSys .mB0 [(.L1, 17)] [(.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s250 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 18), (.R01, 0), (.R1, 1),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s270 : Sys := mkSys .mB0 [(.L1, 3), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0),
    (.L1, 3)] [(.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s290 : Sys := mkSys .mER [(.Z01, 0), (.L1, 6)] [(.R1, 12), (.R01, 0), (.R1, 1),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s310 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0), (.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R1, 2), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0),
        (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]
private def s330 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z0011, 0),
    (.L1, 1), (.Z0011, 0), (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]
private def s350 : Sys := mkSys .mB0 [(.L1, 5), (.Z0011, 0), (.Z000, 0), (.Z000, 0), (.Z0011, 0),
    (.L1, 1)] [(.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s370 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0),
    (.Z01, 0), (.L1, 4)] [(.R1, 4), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]
private def s390 : Sys := mkSys .mB0 [(.L1, 0), (.Z01, 0), (.L1, 1), (.Z01, 0), (.Z000, 0),
    (.L1, 3), (.Z0011, 0), (.Z0011, 0), (.L1, 7)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]
private def s410 : Sys := mkSys .mB0 [(.L1, 1), (.Z0011, 0), (.L1, 5), (.Z0011, 0), (.Z000, 0),
    (.Z000, 0), (.L1, 1)] [(.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]
private def s430 : Sys := mkSys .mB0 [(.L1, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.L1, 1),
    (.Z000, 0), (.Z01, 0), (.L1, 2), (.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s450 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z0011, 0)] [(.R1, 6), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]
private def s470 : Sys := mkSys .mB0 [(.L1, 0), (.Z01, 0), (.Z000, 0), (.Z0011, 0), (.Z0011, 0),
    (.L1, 1), (.Z000, 0), (.Z01, 0), (.L1, 2), (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]
private def s490 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0),
    (.Z000, 0), (.Z000, 0), (.Z000, 0), (.L1, 3)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
            (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s510 : Sys := mkSys .mB0 [(.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.L1, 1),
    (.Z0011, 0), (.L1, 1)] [(.R1, 5), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
            (.R01, 0), (.R1, 1)]
private def s530 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0), (.Z0011, 0), (.L1, 1), (.Z0011, 0), (.L1, 1)] [(.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]
private def s550 : Sys := mkSys .mB0 [(.L1, 0), (.Z01, 0), (.L1, 1), (.Z01, 0), (.Z000, 0),
    (.L1, 7), (.Z0011, 0), (.Z000, 0), (.Z01, 0), (.L1, 4)] [(.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s570 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0), (.L1, 5)] [(.R1, 4), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s590 : Sys := mkSys .mB0 [(.Z0011, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0), (.Z000, 0),
    (.Z0011, 0)] [(.R1, 7), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s610 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z0011, 0), (.Z000, 0), (.Z000, 0),
    (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z000, 0), (.Z000, 0), (.L1, 1)] [(.R01, 0), (.R1, 3),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
            (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s630 : Sys := mkSys .mB0 [(.L1, 2), (.Z01, 0), (.Z000, 0), (.L1, 5), (.Z0011, 0),
    (.L1, 5), (.Z000, 0), (.Z000, 0), (.L1, 1)] [(.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s650 : Sys := mkSys .mB0 [(.Z0011, 0), (.Z0011, 0), (.Z0011, 0), (.L1, 1), (.Z0011, 0),
    (.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s670 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0), (.Z0011, 0), (.Z0011, 0), (.L1, 3),
    (.Z000, 0), (.Z01, 0), (.L1, 0)] [(.R1, 6), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s690 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z000, 0), (.Z000, 0), (.L1, 1),
      (.Z0011, 0)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
          (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s710 : Sys := mkSys .mB0 [(.Z0011, 0), (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z0011, 0),
    (.Z0011, 0), (.Z0011, 0)] [(.R1, 5), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s730 : Sys := mkSys .mB0 [(.L1, 17), (.Z0011, 0), (.Z0011, 0)] [(.R1, 1), (.R01, 0),
    (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s750 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.L1, 3), (.Z0011, 0), (.Z0011, 0),
    (.L1, 1), (.Z0011, 0), (.L1, 1), (.Z0011, 0)] [(.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
            (.R01, 0), (.R1, 1)]
private def s770 : Sys := mkSys .mB0 [(.L1, 11), (.Z0011, 0), (.L1, 5), (.Z0011, 0)] [(.R1, 1),
    (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s790 : Sys := mkSys .mB0 [(.L1, 0), (.Z01, 0), (.Z01, 0), (.L1, 1), (.Z01, 0),
    (.Z01, 0), (.L1, 1), (.Z01, 0), (.Z000, 0), (.L1, 3), (.Z0011, 0), (.L1, 3), (.Z000, 0),
      (.Z000, 0), (.Z0011, 0), (.L1, 1)] [(.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]
private def s810 : Sys := mkSys .mDR [(.Z01, 0), (.Z000, 0), (.Z0011, 0), (.L1, 1), (.Z000, 0),
    (.Z01, 0), (.L1, 0), (.Z0011, 0), (.Z000, 0), (.Z01, 0), (.L1, 2)] [(.R01, 0), (.R1, 3),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
            (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s830 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z000, 0), (.Z000, 0), (.Z0011, 0),
    (.Z0011, 0), (.L1, 1)] [(.R1, 6), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3),
        (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]
private def s850 : Sys := mkSys .mB0 [(.L1, 3), (.Z0011, 0), (.L1, 1), (.Z000, 0), (.Z000, 0),
    (.L1, 3), (.Z0011, 0), (.L1, 1)] [(.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0),
        (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s870 : Sys := mkSys .mB0 [(.L1, 0), (.Z000, 0), (.L1, 5), (.Z0011, 0), (.L1, 7),
    (.Z0011, 0), (.L1, 1)] [(.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
        (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
            (.R01, 0), (.R1, 1)]
private def s890 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z0011, 0), (.Z0011, 0), (.L1, 1),
    (.Z000, 0), (.Z01, 0), (.L1, 4)] [(.R1, 2), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0),
        (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
            (.R01, 0), (.R01, 0), (.R1, 1)]
private def s910 : Sys := mkSys .mB0 [(.L1, 2), (.Z01, 0), (.Z01, 0), (.L1, 1), (.Z01, 0),
    (.Z000, 0), (.L1, 3), (.Z000, 0), (.Z01, 0), (.L1, 0), (.Z0011, 0), (.L1, 1), (.Z0011, 0),
      (.L1, 3)] [(.R1, 1), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]
private def s930 : Sys := mkSys .mER [(.Z01, 0), (.L1, 2), (.Z000, 0), (.Z01, 0), (.L1, 0),
    (.Z0011, 0), (.Z0011, 0), (.L1, 5)] [(.R1, 2), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 3), (.R01, 0), (.R1, 1),
        (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
            (.R1, 1)]
private def s950 : Sys := mkSys .mB0 [(.L1, 1), (.Z000, 0), (.Z000, 0), (.Z0011, 0), (.L1, 1),
    (.Z0011, 0), (.L1, 7)] [(.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R1, 3), (.R01, 0),
          (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
            (.R01, 0), (.R1, 1)]
private def s962 : Sys := mkSys .mB0 [(.L1, 25)] [(.R1, 1), (.R01, 0), (.R1, 1), (.R01, 0),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0),
        (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1),
          (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]
private def s964 : Sys := mkSys .mER [(.Z01, 0), (.L1, 0)] [(.R1, 26), (.R01, 0), (.R1, 1),
    (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0),
      (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0),
        (.R01, 0), (.R1, 3), (.R01, 0), (.R01, 0), (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0),
          (.R1, 1), (.R01, 0), (.R01, 0), (.R01, 0), (.R1, 1)]

private theorem r20 : iterWordMacro stepMacro 20 s₀ = some s20 := rfl
private theorem r40 : iterWordMacro stepMacro 40 s₀ = some s40 := iterChunk (n := 20) r20 rfl
private theorem r60 : iterWordMacro stepMacro 60 s₀ = some s60 := iterChunk (n := 20) r40 rfl
private theorem r80 : iterWordMacro stepMacro 80 s₀ = some s80 := iterChunk (n := 20) r60 rfl
private theorem r100 : iterWordMacro stepMacro 100 s₀ = some s100 := iterChunk (n := 20) r80 rfl
private theorem r110 : iterWordMacro stepMacro 110 s₀ = some s110 := iterChunk (n := 10) r100 rfl
set_option maxRecDepth 20000 in
section
private theorem r130 : iterWordMacro stepMacro 130 s₀ = some s130 := iterChunk (n := 20) r110 rfl
private theorem r150 : iterWordMacro stepMacro 150 s₀ = some s150 := iterChunk (n := 20) r130 rfl
private theorem r170 : iterWordMacro stepMacro 170 s₀ = some s170 := iterChunk (n := 20) r150 rfl
private theorem r178 : iterWordMacro stepMacro 178 s₀ = some s178 := iterChunk (n := 8) r170 rfl
private theorem r198 : iterWordMacro stepMacro 198 s₀ = some s198 := iterChunk (n := 20) r178 rfl
private theorem r218 : iterWordMacro stepMacro 218 s₀ = some s218 := iterChunk (n := 20) r198 rfl
private theorem r238 : iterWordMacro stepMacro 238 s₀ = some s238 := iterChunk (n := 20) r218 rfl
private theorem r248 : iterWordMacro stepMacro 248 s₀ = some s248 := iterChunk (n := 10) r238 rfl
private theorem r250 : iterWordMacro stepMacro 250 s₀ = some s250 := iterChunk (n := 2) r248 rfl
private theorem r270 : iterWordMacro stepMacro 270 s₀ = some s270 := iterChunk (n := 20) r250 rfl
private theorem r290 : iterWordMacro stepMacro 290 s₀ = some s290 := iterChunk (n := 20) r270 rfl
private theorem r310 : iterWordMacro stepMacro 310 s₀ = some s310 := iterChunk (n := 20) r290 rfl
private theorem r330 : iterWordMacro stepMacro 330 s₀ = some s330 := iterChunk (n := 20) r310 rfl
private theorem r350 : iterWordMacro stepMacro 350 s₀ = some s350 := iterChunk (n := 20) r330 rfl
private theorem r370 : iterWordMacro stepMacro 370 s₀ = some s370 := iterChunk (n := 20) r350 rfl
private theorem r390 : iterWordMacro stepMacro 390 s₀ = some s390 := iterChunk (n := 20) r370 rfl
private theorem r410 : iterWordMacro stepMacro 410 s₀ = some s410 := iterChunk (n := 20) r390 rfl
private theorem r430 : iterWordMacro stepMacro 430 s₀ = some s430 := iterChunk (n := 20) r410 rfl
private theorem r450 : iterWordMacro stepMacro 450 s₀ = some s450 := iterChunk (n := 20) r430 rfl
private theorem r470 : iterWordMacro stepMacro 470 s₀ = some s470 := iterChunk (n := 20) r450 rfl
private theorem r490 : iterWordMacro stepMacro 490 s₀ = some s490 := iterChunk (n := 20) r470 rfl
private theorem r510 : iterWordMacro stepMacro 510 s₀ = some s510 := iterChunk (n := 20) r490 rfl
private theorem r530 : iterWordMacro stepMacro 530 s₀ = some s530 := iterChunk (n := 20) r510 rfl
private theorem r550 : iterWordMacro stepMacro 550 s₀ = some s550 := iterChunk (n := 20) r530 rfl
private theorem r570 : iterWordMacro stepMacro 570 s₀ = some s570 := iterChunk (n := 20) r550 rfl
private theorem r590 : iterWordMacro stepMacro 590 s₀ = some s590 := iterChunk (n := 20) r570 rfl
private theorem r610 : iterWordMacro stepMacro 610 s₀ = some s610 := iterChunk (n := 20) r590 rfl
private theorem r630 : iterWordMacro stepMacro 630 s₀ = some s630 := iterChunk (n := 20) r610 rfl
private theorem r650 : iterWordMacro stepMacro 650 s₀ = some s650 := iterChunk (n := 20) r630 rfl
private theorem r670 : iterWordMacro stepMacro 670 s₀ = some s670 := iterChunk (n := 20) r650 rfl
private theorem r690 : iterWordMacro stepMacro 690 s₀ = some s690 := iterChunk (n := 20) r670 rfl
private theorem r710 : iterWordMacro stepMacro 710 s₀ = some s710 := iterChunk (n := 20) r690 rfl
private theorem r730 : iterWordMacro stepMacro 730 s₀ = some s730 := iterChunk (n := 20) r710 rfl
private theorem r750 : iterWordMacro stepMacro 750 s₀ = some s750 := iterChunk (n := 20) r730 rfl
private theorem r770 : iterWordMacro stepMacro 770 s₀ = some s770 := iterChunk (n := 20) r750 rfl
private theorem r790 : iterWordMacro stepMacro 790 s₀ = some s790 := iterChunk (n := 20) r770 rfl
private theorem r810 : iterWordMacro stepMacro 810 s₀ = some s810 := iterChunk (n := 20) r790 rfl
private theorem r830 : iterWordMacro stepMacro 830 s₀ = some s830 := iterChunk (n := 20) r810 rfl
private theorem r850 : iterWordMacro stepMacro 850 s₀ = some s850 := iterChunk (n := 20) r830 rfl
private theorem r870 : iterWordMacro stepMacro 870 s₀ = some s870 := iterChunk (n := 20) r850 rfl
private theorem r890 : iterWordMacro stepMacro 890 s₀ = some s890 := iterChunk (n := 20) r870 rfl
private theorem r910 : iterWordMacro stepMacro 910 s₀ = some s910 := iterChunk (n := 20) r890 rfl
private theorem r930 : iterWordMacro stepMacro 930 s₀ = some s930 := iterChunk (n := 20) r910 rfl
private theorem r950 : iterWordMacro stepMacro 950 s₀ = some s950 := iterChunk (n := 20) r930 rfl
private theorem r962 : iterWordMacro stepMacro 962 s₀ = some s962 := iterChunk (n := 12) r950 rfl
private theorem r964 : iterWordMacro stepMacro 964 s₀ = some s964 := iterChunk (n := 2) r962 rfl

end

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_word_run_reduction : HasWordRunReduction target := by
  rw [target_eq_target_tm]
  refine ⟨WordMode, TokL, TokR, 0, 0, specL, specR, ValidState, evalCfg, stepMacro,
    by decide, by decide, by decide, by decide,
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun a b h => by cases a <;> cases b <;> first | rfl | nomatch h),
    (fun i => i.elim0), (fun i => i.elim0),
    ⟨[.mB0, .mER, .mDR], by decide, by decide, by decide, fun m => by cases m <;> decide⟩,
    ⟨[.L1, .Z01, .Z000, .Z0011], [.R1, .R01],
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      (fun t => match t with
        | .L1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide,
              fun h => by contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .Z01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl,
              fun h => by contradiction⟩
        | .Z000 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl,
              fun h => by contradiction⟩
        | .Z0011 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl,
              fun h => by contradiction⟩),
      (fun t => match t with
        | .R1 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide,
              fun h => by contradiction, fun _ => ⟨1, by decide, by decide⟩⟩
        | .R01 =>
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl,
              fun h => by contradiction⟩)⟩,
    (fun m => ⟨qMode m, vL m, vR m, by cases m <;> decide, by cases m <;> decide,
      Or.inr (Or.inr fun _ _ _ _ => rfl)⟩),
    (fun s hv => ⟨hv.1, hv.2.1, anchoredL_of_dfa (valid_dfaL_nz s.mode _ _ hv.2.2),
      anchoredR_all s.R⟩),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsL) (fun s => s.L)
      specL [.L1, .Z01, .Z000, .Z0011] 4
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    encHalf_isNowhereDenseFamily_of_kraft ValidState (fun s => s.regsR) (fun s => s.R)
      specR [.R1, .R01] 2
      (by decide) (fun i => i.elim0) (fun t => by cases t <;> decide)
      (by decide) (fun t => by cases t <;> decide) (by decide),
    word_run_step_sound, stepMacro_none_halts,
    ⟨s_depth, s_depth_props⟩,
    ⟨s₀, ⟨mergedRunFrames_cons_fixed rfl (fun h0 => nomatch h0), (fun h0 => nomatch h0), rfl⟩,
    by decide,
    ⟨18, by decide, chkLR 18 0 4 [] [] [0, 1, 1] [1, 1, 1, 1] rfl rfl (by decide)⟩,
    ⟨110, 178, s110, s178, by decide, by decide, by decide, r110, r178,
      by decide, by decide, by decide, by decide⟩,
    ⟨962, 964, 26, 27, s962, iterVal 1 s962, s964, iterVal 1 s964,
      by decide, by decide, by decide, by decide, by decide, r962, rfl, r964, rfl,
      Or.inl ⟨fin0_eq _, ⟨(.L1, 25), rfl⟩, by decide⟩,
      Or.inr ⟨fin0_eq _, ⟨(.R1, 26), rfl⟩, by decide⟩⟩,
    (fun _ => ⟨248, s248, iterVal 1 s248, by decide, by decide, r248, rfl,
      fin0_eq _, ⟨(.L1, 17), rfl⟩, by decide⟩),
    (fun _ => ⟨250, s250, iterVal 1 s250, by decide, by decide, r250, rfl,
      fin0_eq _, ⟨(.R1, 18), rfl⟩, by decide⟩),
    (fun i => i.elim0), (fun i => i.elim0),
    (fun m => match m with
      | .mER => ⟨0, s₀, by decide, rfl, rfl⟩
      | .mDR => ⟨1, iterVal 1 s₀, by decide, rfl, rfl⟩
      | .mB0 => ⟨2, iterVal 2 s₀, by decide, rfl, rfl⟩),
    (fun t => match t with
      | .L1 => ⟨0, iterVal 0 s₀, 0, by decide, rfl, by decide⟩
      | .Z01 => ⟨0, iterVal 0 s₀, 0, by decide, rfl, by decide⟩
      | .Z000 => ⟨1, iterVal 1 s₀, 0, by decide, rfl, by decide⟩
      | .Z0011 => ⟨14, iterVal 14 s₀, 0, by decide, rfl, by decide⟩),
    (fun t => match t with
      | .R1 => ⟨0, iterVal 0 s₀, 2, by decide, rfl, by decide⟩
      | .R01 => ⟨4, iterVal 4 s₀, 0, by decide, rfl, by decide⟩),
    Or.inr ⟨.R1, s_fam, by decide,
      ⟨0, iterVal 0 s₀, 2, by decide, rfl, by decide, by decide⟩,
      s_fam_props⟩⟩⟩
end BusyBeaver.M_1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_HHH0RD
